#!/usr/bin/env python3
"""Incremental build of a module of the pilot in a build directory (default `pilot/build`).

A module is compiled if its `.olean` is missing or older than its source or than the `.olean` of one of the
modules of this directory that it imports, or if one of these is compiled. The build stops at the first module
that fails and prints its messages.

  mk.py <Module.Name> [<Module.Name> ...]      e.g.  mk.py Direct8.V2.CompD
  mk.py -n <Module.Name>                       only list what would be compiled

Environment: ROOT (default ~/8Opt), MEMCAP (default 30G), BUILD (default build), ERRLINES (default 60),
JOBS (default 1: modules in parallel), KEEPGOING (`KEEPGOING=1`: after a failure
compile what does not depend on the failed module and list all failures at the end), SELF (`SELF=1`: only the modules of this directory and the packages of
the existing repository, Mathlib; otherwise the modules without a source here come from the build of the
existing repository, read only, as in `lean.sh`).
The final check of a state of the sources is `rebuild.py` (fresh build directory), not this script.
`SLICE`, `MEMBUDGET`, `MEMTAB`, `MEMRULES`, `MEMDEF`: limits of the whole build and memory-aware start of the
modules (`jobmem.py`).
"""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from leanenv import FLAGS, tune
import jobmem

ROOT = os.environ.get("ROOT", os.path.expanduser("~/8Opt"))
PROJ = os.path.join(ROOT, "pilot")
BUILD = os.environ.get("BUILD", "build")
MEM = os.environ.get("MEMCAP", "30G")
ERRLINES = int(os.environ.get("ERRLINES", "60"))
JOBS = int(os.environ.get("JOBS", "1"))
SELF = bool(os.environ.get("SELF"))


def src(m):
    return os.path.join(PROJ, m.replace(".", "/") + ".lean")


def olean(m):
    return os.path.join(PROJ, BUILD, m.replace(".", "/") + ".olean")


def imports(m):
    """the imports that are modules of this directory; without `SELF` only those of `Direct8`"""
    out = re.findall(r"^import\s+(\S+)", open(src(m)).read(), re.M)
    return [x for x in out if (os.path.exists(src(x)) if SELF else x.startswith("Direct8."))]


def order(roots):
    seen = {}; out = []

    def visit(m):
        if m in seen:
            return
        seen[m] = imports(m)
        for d in seen[m]:
            visit(d)
        out.append(m)
    sys.setrecursionlimit(100000)
    for r in roots:
        visit(r)
    return out, seen


def mtime(f):
    return os.path.getmtime(f) if os.path.exists(f) else None


def main():
    args = sys.argv[1:]
    dry = args and args[0] == "-n"
    if dry:
        args = args[1:]
    mods, deps = order(args)
    base = os.path.join(ROOT, "baseline", ".lake")
    lp = [os.path.join(PROJ, BUILD)] + ([] if SELF else [os.path.join(base, "build", "lib", "lean")])
    pk = os.path.join(base, "packages")
    lp += [os.path.join(pk, p, ".lake", "build", "lib", "lean") for p in sorted(os.listdir(pk))]
    env = tune(dict(os.environ)); env["LEAN_PATH"] = ":".join(lp)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env["PATH"]
    stale = set()
    for m in mods:
        o = mtime(olean(m))
        if o is None or o < mtime(src(m)) or any(d in stale or (mtime(olean(d)) or 0) > o for d in deps[m]):
            stale.add(m)
    todo = [m for m in mods if m in stale]
    if dry:
        for m in todo:
            print("would compile", m)
        print("##### %d modules would be compiled" % len(todo))
        return 0
    t0 = time.time()
    rssdir = os.path.join(PROJ, BUILD, ".rss"); os.makedirs(rssdir, exist_ok=True)

    def job(m):
        os.makedirs(os.path.dirname(olean(m)), exist_ok=True)
        ob = olean(m)[:-6]
        return jobmem.Job(m, MEM, ["lean"] + FLAGS + ["-o", ob + ".olean", "-i", ob + ".ilean", m.replace(".", "/") + ".lean"], rssdir)

    def build(j):
        t = time.time()
        r = subprocess.run(j.argv, cwd=PROJ, env=env, capture_output=True, text=True)
        return (j.module, r.returncode, time.time() - t, (r.stdout + r.stderr).strip()) + j.measure()

    done = set(); running = {}; n = 0; failed = None; bad = set(); started = set()
    keep = bool(os.environ.get("KEEPGOING"))
    with ThreadPoolExecutor(JOBS) as ex:
        while (len(done) < len(todo) or running) and not failed:
            used = jobmem.committed(list(running.values()))
            for m in todo:
                if m not in done and m not in started and len(running) < JOBS and \
                        all(d not in stale or d in done for d in deps[m]) and jobmem.fits(m, used, len(running)):
                    j = job(m); used += j.est
                    running[ex.submit(build, j)] = j; started.add(m)
            if not running:
                break
            fin, _ = wait(list(running), timeout=5, return_when=FIRST_COMPLETED)
            for f in fin:
                m, rc, dt, out, gb, cpu = f.result()
                del running[f]
                n += 1
                ax = [l for l in out.split("\n") if "depends on axioms" in l]
                print("%-58s %6.1f s %5.2f GB %6.1f cpu%s%s" % (m, dt, gb, cpu, "" if not rc else "  FAILED", ("  " + ax[0][-70:]) if ax else ""), flush=True)
                if rc:
                    if os.path.exists(olean(m)):
                        os.remove(olean(m))
                    print("\n".join(out.split("\n")[:ERRLINES]))
                    if keep:
                        bad.add(m)
                    else:
                        failed = m
                else:
                    done.add(m)
                    warn = [l for l in out.split("\n") if "warning" in l or "sorry" in l]
                    if warn:
                        print("\n".join(warn[:6]))
    if bad:
        print("##### FAILED (KEEPGOING): %d modules failed: %s; %d compiled, %d not reached, %.0f s"
              % (len(bad), " ".join(sorted(bad)), len(done), len(todo) - len(done) - len(bad), time.time() - t0))
        return 1
    if failed:
        print("##### FAILED at %s after %d modules, %.0f s" % (failed, n, time.time() - t0))
        return 1
    print("##### %s: %d modules compiled, %.0f s" % ("up to date" if not n else "OK", n, time.time() - t0))
    return 0


if __name__ == "__main__":
    sys.exit(main())
