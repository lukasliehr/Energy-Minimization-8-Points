#!/usr/bin/env python3
"""Clean rebuild of a module of the pilot and of everything of the pilot that it imports, in a fresh build
directory: the final check that the whole chain compiles together (no stale `.olean`).

  rebuild.py <Module.Name> [<build dir>] [<jobs>]     e.g.  rebuild.py Direct8.Main build2 6

A module is built if its source is in this directory. The other modules come from the build of the existing
repository (read only), as in `lean.sh`; with `SELF=1` only from its packages (Mathlib): the directory is then
self-contained (see `fork.py`). `MEMJOB` (default 30G): memory limit of one module. `SLICE`, `MEMBUDGET`,
`MEMTAB`, `MEMRULES`, `MEMDEF`: limits of the whole build and memory-aware start of the modules (`jobmem.py`).
"""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from leanenv import FLAGS, tune
import jobmem

ROOT = os.environ.get("ROOT", os.path.expanduser("~/8Opt"))
PROJ = os.path.join(ROOT, "pilot")


def imports(mod):
    """the imports of a module that are modules of this directory (their source is here)"""
    src = open(os.path.join(PROJ, mod.replace(".", "/") + ".lean")).read()
    return [m for m in re.findall(r"^import\s+(\S+)", src, re.M)
            if os.path.exists(os.path.join(PROJ, m.replace(".", "/") + ".lean"))]


def order(root):
    seen = {}; out = []

    def visit(m):
        if m in seen:
            return
        seen[m] = imports(m)
        for d in seen[m]:
            visit(d)
        out.append(m)
    sys.setrecursionlimit(10000)
    visit(root)
    return out, seen


def main():
    root = sys.argv[1]
    bdir = sys.argv[2] if len(sys.argv) > 2 else "build2"
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    mods, deps = order(root)
    base = os.path.join(ROOT, "baseline", ".lake")
    # `SELF=1`: no module comes from the build of the published repository (its packages, Mathlib, do)
    lp = [os.path.join(PROJ, bdir)] + ([] if os.environ.get("SELF") else [os.path.join(base, "build", "lib", "lean")])
    pk = os.path.join(base, "packages")
    lp += [os.path.join(pk, p, ".lake", "build", "lib", "lean") for p in sorted(os.listdir(pk))]
    env = tune(dict(os.environ)); env["LEAN_PATH"] = ":".join(lp)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env["PATH"]
    done = set(); failed = []; t0 = time.time()
    rssdir = os.path.join(PROJ, bdir, ".rss"); os.makedirs(rssdir, exist_ok=True)
    print("%d modules" % len(mods), flush=True)

    def job(m):
        f = m.replace(".", "/") + ".lean"
        o = os.path.join(bdir, m.replace(".", "/"))
        os.makedirs(os.path.dirname(os.path.join(PROJ, o)), exist_ok=True)
        return jobmem.Job(m, os.environ.get("MEMJOB", "30G"), ["lean"] + FLAGS + ["-o", o + ".olean", "-i", o + ".ilean", f], rssdir)

    def build(j):
        t = time.time()
        r = subprocess.run(j.argv, cwd=PROJ, env=env, capture_output=True, text=True)
        return (j.module, r.returncode, time.time() - t, (r.stdout + r.stderr)) + j.measure()

    # a module starts as soon as its imports are done (until 2026-12-12 the modules were built in waves, which
    # cost wall time, not CPU time) and its memory fits (`jobmem.py`)
    running = {}; started = set()
    with ThreadPoolExecutor(jobs) as ex:
        while len(done) < len(mods) and not failed:
            used = jobmem.committed(list(running.values()))
            for m in mods:
                if m not in started and len(running) < jobs and all(d in done for d in deps[m]) and \
                        jobmem.fits(m, used, len(running)):
                    j = job(m); used += j.est
                    running[ex.submit(build, j)] = j; started.add(m)
            if not running:
                break
            fin, _ = wait(list(running), timeout=5, return_when=FIRST_COMPLETED)
            for f in fin:
                m, rc, dt, out, gb, cpu = f.result()
                del running[f]
                ax = [l for l in out.split("\n") if "depends on axioms" in l]
                print("%-60s %6.1f s %5.2f GB %6.1f cpu%s%s" % (m, dt, gb, cpu, "" if not rc else "  FAILED", ("  " + ax[0][-70:]) if ax else ""), flush=True)
                if rc:
                    failed.append(m); print(out[:3000])
                done.add(m)
    print("##### rebuild of %s: %s, %d modules, %.0f s" % (root, "FAILED " + " ".join(failed) if failed else "OK", len(done), time.time() - t0), flush=True)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
