#!/usr/bin/env python3
"""Try working precisions of the checker for one part of a cell (2026-12-13).

The certificate of a part (factors `L(x)`, directions, witness: the files of its working directory) does not
fix the precision in which the kernel evaluates it. This script emits the data of the part again for a list of
variants `N2,W,S1,S2,FR` (order of the short context, bits of a slot, scale of the data rows, bits of the short
models, bits of the rows of the points after the binary point), evaluates each with the compiled checker
(`cells.py … emit lean`) and, if the evaluation passes, runs the kernel on the leaves.

It works in a separate tree (`ROOT`, default `~/8Opt/exp`), so the proof tree is not touched; the working
directory of the variant holds links to the files of the certificate.

  tune.py <cell[@k/n]> <variant> [<variant> …]       environment: SRCTAG (suffix of the working directory of
                                                     the certificate, default ""), KERNEL=0 (no kernel run),
                                                     STOP=1 (stop at the first variant that passes), RMAX (a
                                                     variant passes if lhs/rhs is below it, default 1),
                                                     plus the environment of `cells.py` (DEGC, GRIDHI, PERR, …)
Output: one line per variant (also appended to `<ROOT>/tune.tsv`).
"""
import os, re, subprocess, sys, time

HOME = os.path.expanduser("~")
ROOT = os.environ.get("ROOT", os.path.join(HOME, "8Opt/exp"))
PROD = os.path.join(HOME, "8Opt")
HERE = os.path.dirname(os.path.abspath(__file__))
PY = os.path.join(HOME, "Lean4CAP-data/venv/bin/python")
RMAX = float(os.environ.get("RMAX", "1"))


def workdirs(name, tag):
    if "@" in name:
        cell, part = name.split("@")
        k, n = part.split("/")
        rel = os.path.join(cell, "sub%s_%s" % (k, n))
    else:
        rel = name
    return os.path.join(PROD, "cells", rel, "work" + tag), os.path.join(ROOT, "cells", rel, "work_x")


def main():
    name = sys.argv[1]
    src, dst = workdirs(name, os.environ.get("SRCTAG", ""))
    os.makedirs(dst, exist_ok=True)
    for var in sys.argv[2:]:
        v = var.split(",")
        # links to the files of the certificate (never a file of the certificate itself: a stage that writes
        # one, as `wit` below, must find no link in its place)
        for f in os.listdir(src):
            if f.endswith(".pkl") and f != "wit8.pkl":
                p = os.path.join(dst, f)
                if os.path.islink(p) or os.path.exists(p):
                    os.remove(p)
                os.symlink(os.path.join(src, f), p)
        env = dict(os.environ)
        env.update(ROOT=ROOT, WORKTAG="_x", N2=v[0], W=v[1], S1=v[2], S2=v[3], FR=v[4])
        t0 = time.time()
        stages = ["emit", "lean"]
        if len(v) > 5:
            # a witness of another degree: computed here (`wit` writes `wit7.pkl`)
            env["DEGC"] = v[5]
            os.remove(os.path.join(dst, "wit7.pkl"))
            stages = ["wit"] + stages
        r = subprocess.run([PY, os.path.join(HERE, "cells.py"), "run", name] + stages, env=env,
                           capture_output=True, text=True)
        out = r.stdout + r.stderr
        tgen = time.time() - t0
        q = re.search(r"bounds: Q = ([0-9.einf+-]+), 2 n E = ([0-9.einf+-]+); with the bounds of the certificate lhs/rhs = ([0-9.einf+-]+)", out)
        ok = re.search(r"BOUNDS ok (\w+)", out)
        size = re.search(r"sizes \(bits\): row of a point (\d+)", out)
        g = re.search(r"g = (\d+), r = (\d+)", out)
        dig = re.search(r"digits of the test rows: log (\d+) < (\d+)", out)
        res = {"ok": ok.group(1) if ok else "-", "Q": q.group(1) if q else "-", "2nE": q.group(2) if q else "-",
               "ratio": q.group(3) if q else "-", "rowbits": size.group(1) if size else "-",
               "g": g.group(1) if g else "-", "digits": "%s<%s" % dig.groups() if dig else "-"}
        kern = "-"; leaves = ""
        # the digits of the test rows: `Dbg` prints them with the bounds of the evaluation; the check (`checkF`)
        # uses the bounds of the certificate, which are up to twice as large, so one more bit must be free
        digok = bool(dig) and int(dig.group(1)) + 2 <= int(dig.group(2))
        passed = r.returncode == 0 and ok and ok.group(1) == "true" and q and float(q.group(3)) < RMAX and digok
        if passed and os.environ.get("KERNEL", "1") != "0":
            r2 = subprocess.run([PY, os.path.join(HERE, "cells.py"), "run", name, "kernel"], env=env,
                                capture_output=True, text=True)
            o2 = r2.stdout + r2.stderr
            ts = re.findall(r"/(\w+)\.lean: ([0-9.]+) s wall, ([0-9.]+) s user, (\d+) kB", o2)
            if "KERNEL OK" in o2:
                tot = sum(float(t[1]) for t in ts)
                kind = {}
                for t in ts:
                    kind[re.sub(r"\d+$", "", t[0])] = kind.get(re.sub(r"\d+$", "", t[0]), 0) + float(t[1])
                kern = "%.1f" % tot
                leaves = " ".join("%s=%.1f" % kv for kv in sorted(kind.items()))
            else:
                kern = "FAILED"; leaves = o2.strip().split("\n")[-1][:200]
        if not passed and not q:
            leaves = " | ".join(l[:160] for l in out.strip().split("\n")[-3:])
        line = "%s\t%s\tok=%s\tQ=%s\t2nE=%s\tratio=%s\tg=%s\trowbits=%s\tdigits=%s\tgen=%.0fs\tkernel=%s\t%s" % (
            name, var, res["ok"], res["Q"], res["2nE"], res["ratio"], res["g"], res["rowbits"], res["digits"], tgen, kern, leaves)
        print(line, flush=True)
        open(os.path.join(ROOT, "tune.tsv"), "a").write(line + "\n")
        if passed and os.environ.get("STOP"):
            # the first variant that passes stays in the tree (`STOP=1`: the list is ordered by cost)
            print("CHOSEN\t%s\t%s\t%s" % (name, var, ROOT), flush=True)
            return 0
    if os.environ.get("STOP"):
        print("NONE\t%s" % name, flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())
