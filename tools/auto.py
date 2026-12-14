#!/usr/bin/env python3
"""Find the parts of a cell for which the certificate works and run the whole pipeline for each of them.

A cell is tried as a whole; if the predicted or the evaluated test fails, it is divided in two halves in `x`, and
so on. For every accepted part: generation, Lean data, evaluation with the compiled code (bounds of the rows),
and the kernel check of all parts of the check.

Usage: auto.py <cell> [<max depth> [k/n ...]]   (environment as cells.py; QMAX, RMAX: thresholds; only the parts k/n)
Result: ROOT/cells/<cell>/tree.json and the log ROOT/cells/<cell>/auto.log
"""
import json, os, re, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cells

ROOT = os.environ.get("ROOT", os.path.expanduser("~/8Opt"))
QMAX = float(os.environ.get("QMAX", "0.3"))
RMAX = float(os.environ.get("RMAX", "0.8"))
PREMAX = float(os.environ.get("PREMAX", "0.6"))
MEM = os.environ.get("MEMCAP", "60G")
HERE = os.path.dirname(os.path.abspath(__file__))


def stage(name, stages, log):
    t0 = time.time()
    r = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=" + MEM, sys.executable, os.path.join(HERE, "cells.py"), "run", name] + stages,
                       capture_output=True, text=True)
    out = r.stdout + r.stderr
    log.write("##### %s: %s (%.0f s, rc %d)\n%s\n" % (name, " ".join(stages), time.time() - t0, r.returncode, out)); log.flush()
    return r.returncode, out


def solve(cell, k, n, maxn, log, res):
    name = cell if n == 1 else "%s@%d/%d" % (cell, k, n)
    def split(why):
        print("%s: %s" % (name, why), flush=True)
        if 2 * n > maxn:
            res.append({"part": [k, n], "status": "FAILED", "why": why})
            return False
        a = solve(cell, 2 * k, 2 * n, maxn, log, res)
        b = solve(cell, 2 * k + 1, 2 * n, maxn, log, res)
        return a and b
    t0 = time.time()
    # the cheap preview of the selection decides first: a part whose preview is far from 1 is divided at once
    rc, out = stage(name, ["select"], log)
    pv = re.findall(r"witness of degree 3 in x: Perron root of sup\|C\(x\) M\(x\) - I\| = ([0-9.einf+-]+)", out)
    if rc:
        return split("generation failed")
    if pv and not float(pv[-1]) < PREMAX:
        return split("preview of the selection: Perron root %s" % pv[-1])
    rc, out = stage(name, ["family", "fit", "dirs", "wit"], log)
    m = re.search(r"Chebyshev sums: .* q = ([0-9.einf+-]+), E = 2\^([0-9.einf+-]+), 2 n E / \(1 - q\) = ([0-9.einf+-]+)", out)
    if rc or not m:
        return split("generation failed")
    q, term = float(m.group(1)), float(m.group(3))
    if not (q < QMAX and term < 0.2):
        return split("predicted q = %.4f, correction %.2e" % (q, term))
    rc, out = stage(name, ["emit", "lean"], log)
    m2 = re.search(r"with the bounds of the certificate lhs/rhs = ([0-9.einf+-]+)", out)
    if rc or not m2 or not float(m2.group(1)) < RMAX:
        return split("evaluation: %s" % ("lhs/rhs = " + m2.group(1) if m2 else "failed"))
    tg = time.time() - t0
    rc, out = stage(name, ["kernel"], log)
    m3 = re.search(r"KERNEL OK, (\d+) parts, ([0-9.]+) s user, peak ([0-9.]+) GB", out)
    if rc or not m3:
        res.append({"part": [k, n], "status": "KERNEL FAILED"})
        print("%s: kernel check failed" % name, flush=True)
        return False
    res.append({"part": [k, n], "status": "OK", "q": q, "ratio": float(m2.group(1)), "parts": int(m3.group(1)),
                "kernel_s": float(m3.group(2)), "peak_GB": float(m3.group(3)), "generation_s": round(tg)})
    print("%s: OK  q = %.4f, lhs/rhs = %s, kernel %s s in %s parts, peak %s GB (generation %.0f s)" %
          (name, q, m2.group(1), m3.group(2), m3.group(1), m3.group(3), tg), flush=True)
    return True


def main():
    cell = sys.argv[1]
    maxn = 1 << (int(sys.argv[2]) if len(sys.argv) > 2 else 4)
    d = os.path.join(ROOT, "cells", cell)
    os.makedirs(d, exist_ok=True)
    res = []
    with open(os.path.join(d, "auto.log"), "a") as log:
        if len(sys.argv) > 3:   # only the given parts `k/n`
            ok = all([solve(cell, int(v.split("/")[0]), int(v.split("/")[1]), maxn, log, res) for v in sys.argv[3:]])
        else:
            ok = solve(cell, 0, 1, maxn, log, res)
    json.dump({"cell": cell, "ok": ok, "parts": res}, open(os.path.join(d, "tree.json"), "w"), indent=1)
    print("%s: %s, %d parts, kernel %.1f s" % (cell, "COMPLETE" if ok else "INCOMPLETE", sum(1 for r in res if r["status"] == "OK"),
                                               sum(r.get("kernel_s", 0) for r in res)), flush=True)


if __name__ == "__main__":
    main()
