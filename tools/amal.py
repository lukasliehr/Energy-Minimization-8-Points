#!/usr/bin/env python3
"""Amalgamated build with repair: `merge.py`, then the incremental build of the amalgamated tree; a group that
does not compile loses the module in whose text the first error is (it stays a module of its own: `keep.txt`),
and the two steps are repeated.

  amal.py [<root module>]          environment: ROOT (default ~/8Opt), SRC (the tree that is amalgamated, default
                                   ROOT/pilot), AMAL (default ~/8Opt/amal), JOBS (24),
                                   BUILD (buildA), TIMES (log with the times of the modules), ROUNDS (8),
                                   and the variables of `merge.py` (IMPGRAPH, OLEANS, CAP, SLOW, CROSS)

Why a group can fail: its files see the declarations of the files before them in the group and all imports of
the group, which a file of the original tree may not import (a name becomes ambiguous, a `simp` finds another
lemma). The statement that is proved is not affected by this: `Direct8/StmtHash.lean` compares it.
"""
import os, re, subprocess, sys

ROOT = os.environ.get("ROOT", os.path.expanduser("~/8Opt"))
AMAL = os.environ.get("AMAL", os.path.join(ROOT, "amal"))
BUILD = os.environ.get("BUILD", "buildA")
JOBS = os.environ.get("JOBS", "24")
ROUNDS = int(os.environ.get("ROUNDS", "8"))
TOOLS = os.path.dirname(os.path.abspath(__file__))
rootmod = sys.argv[1] if len(sys.argv) > 1 else "Direct8.Full"
keepfile = os.path.join(AMAL, "keep.txt")
os.makedirs(AMAL, exist_ok=True)
if not os.path.exists(os.path.join(AMAL, "baseline")):
    os.symlink(os.path.join(ROOT, "baseline"), os.path.join(AMAL, "baseline"))


def lean_env():
    base = os.path.join(ROOT, "baseline", ".lake")
    lp = [os.path.join(AMAL, "pilot", BUILD)]
    pk = os.path.join(base, "packages")
    lp += [os.path.join(pk, p, ".lake", "build", "lib", "lean") for p in sorted(os.listdir(pk))]
    env = dict(os.environ); env["LEAN_PATH"] = ":".join(lp)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env["PATH"]
    return env


for rnd in range(1, ROUNDS + 1):
    env = dict(os.environ); env["KEEPFILE"] = keepfile
    r = subprocess.run([sys.executable, os.path.join(TOOLS, "merge.py"), os.environ.get("SRC", os.path.join(ROOT, "pilot")),
                        os.path.join(AMAL, "pilot"), rootmod], env=env, capture_output=True, text=True)
    print("--- round %d: %s" % (rnd, r.stdout.strip().split("\n")[0]), flush=True)
    if r.returncode:
        print(r.stdout, r.stderr); sys.exit(1)
    env = dict(os.environ); env.update(ROOT=AMAL, SELF="1", BUILD=BUILD, JOBS=JOBS, KEEPGOING="1", ERRLINES="12")
    log = os.path.join(ROOT, "cells", "logs", "amal_round%d.log" % rnd)
    with open(log, "w") as f:
        rc = subprocess.run([sys.executable, os.path.join(TOOLS, "mk.py"), rootmod], env=env, stdout=f,
                            stderr=subprocess.STDOUT).returncode
    last = open(log).read().strip().split("\n")[-1]
    print("    " + last[:300], flush=True)
    if rc == 0:
        print("##### amalgamated build OK after %d rounds; kept apart: %d modules" % (
            rnd, len(open(keepfile).read().split()) if os.path.exists(keepfile) else 0))
        sys.exit(0)
    m = re.search(r"modules failed: (.*?); ", last)
    failed = m.group(1).split() if m else []
    groups = {}
    for l in open(os.path.join(AMAL, "pilot", "MERGED.txt")):
        a = l.rstrip("\n").split("\t")
        groups[a[0]] = a[2].split()
    new = []
    for g in failed:
        if g not in groups:
            print("    %s is not a group: a failure of the sources" % g); sys.exit(1)
        f = g.replace(".", "/") + ".lean"
        # with the memory limit of the build: a failed elaboration can run away (13 December: 100 GB)
        sl = ["--slice=" + os.environ["SLICE"]] if os.environ.get("SLICE") else []
        out = subprocess.run(["systemd-run", "--user", "--scope", "-q"] + sl + ["-p", "MemoryMax=" + os.environ.get("MEMCAP", "30G"),
                              "lean", f], cwd=os.path.join(AMAL, "pilot"), env=lean_env(), capture_output=True, text=True)
        txt = out.stdout + out.stderr
        em = re.search(r"^%s:(\d+):\d+: error" % re.escape(f), txt, re.M)
        if not em:
            print("    no error line for %s:\n%s" % (g, txt[:1500])); sys.exit(1)
        line = int(em.group(1))
        mod = None
        for i, l in enumerate(open(os.path.join(AMAL, "pilot", f))):
            if i + 1 > line:
                break
            mm = re.match(r"^-- ===================== (\S+) =====================", l)
            if mm:
                mod = mm.group(1)
        err = txt[em.start():em.start() + 300].replace("\n", " | ")
        print("    %s: error in the text of %s: %s" % (g, mod, err[:220]), flush=True)
        new.append(mod)
    with open(keepfile, "a") as f:
        f.write("".join(x + "\n" for x in new))
print("##### no success after %d rounds" % ROUNDS)
sys.exit(1)
