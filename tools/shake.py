#!/usr/bin/env python3
"""Remove the theorems that the proof does not use from the modules of the tree.

`Direct8/Shake.lean` lists every declaration of the project with its lines in the source and the flag whether
`Direct8.all_s_global_optimality` reaches it (`shake.txt`). This script writes a copy of the tree in which the
lines of the unused theorems are empty (so the numbers of the lines stay), builds it, and puts a theorem back when
the build asks for it (a name in a tactic that the final term does not contain, a `simp` lemma that is applied by
`rfl`): the build is repeated until it passes. Definitions are never removed, and nothing is removed from
`Direct8`.

  shake.py <tree> <copy> [<root module>]     environment: LIST (default <tree>/shake.txt), ROOT of the copy for
                                             the build is the parent of <copy>; JOBS (24), BUILD (buildS), ROUNDS (12)
The files `kept.txt` (theorems that had to stay) and `removed.txt` are written next to the copy.
"""
import os, re, shutil, subprocess, sys

SRC = os.path.abspath(os.path.expanduser(sys.argv[1]))
DST = os.path.abspath(os.path.expanduser(sys.argv[2]))
ROOTMOD = sys.argv[3] if len(sys.argv) > 3 else "Direct8.Full"
LIST = os.environ.get("LIST", os.path.join(SRC, "shake.txt"))
BUILD = os.environ.get("BUILD", "buildS")
JOBS = os.environ.get("JOBS", "24")
ROUNDS = int(os.environ.get("ROUNDS", "12"))
TOOLS = os.path.dirname(os.path.abspath(__file__))
PARENT = os.path.dirname(DST)
KEPT = os.path.join(PARENT, "kept.txt")
SHAKE_ROOTS = ("AllS", "Blueprint", "ThomsonCompact", "Lean_Code", "ThomsonNegative")


def path(m, base):
    return os.path.join(base, m.replace(".", "/") + ".lean")


def load():
    decls = {}
    for l in open(LIST):
        mod, a, b, u, kind, name = l.rstrip("\n").split("\t")
        decls.setdefault(mod, []).append((int(a), int(b), u == "1", kind, name))
    return decls


def closure(root):
    seen = {}; order = []

    def visit(m):
        if m in seen:
            return
        src = open(path(m, SRC)).read()
        seen[m] = [x for x in re.findall(r"^import\s+(\S+)", src, re.M) if os.path.exists(path(x, SRC))]
        for d in seen[m]:
            visit(d)
        order.append(m)
    sys.setrecursionlimit(100000)
    visit(root)
    return order


def closure_keep(order, decls, keep):
    """the theorems that stay because a declaration that stays mentions them (`shake.txt.deps`): everything that
    a used declaration, a definition, a theorem with an attribute or a theorem of `keep` reaches"""
    deps = {}
    if os.path.exists(LIST + ".deps"):
        for l in open(LIST + ".deps"):
            a = l.rstrip("\n").split("\t")
            deps[a[0]] = a[1].split() if len(a) > 1 and a[1] else []
    stay = set(keep)
    for m in order:
        shake = m.split(".")[0] in SHAKE_ROOTS
        lines = open(path(m, SRC)).read().split("\n") if shake else []
        for a, b, u, kind, name in decls.get(m, []):
            if not shake or u or kind != "thm":
                stay.add(name)
            elif "@[" in "\n".join(lines[a - 1:b]) or (a >= 2 and lines[a - 2].lstrip().startswith("@[")):
                stay.add(name)
            elif re.search(r":=\s*(?:by\s+)?rfl\s*$", "\n".join(lines[a - 1:b]).rstrip()):
                stay.add(name)       # applied by `simp`/`rw` as a definitional step, which leaves no trace
    todo = list(stay)
    while todo:
        x = todo.pop()
        for y in deps.get(x, []):
            if y not in stay:
                stay.add(y); todo.append(y)
    return stay


THM = re.compile(r"^\s*(?:(?:private|protected|nonrec|noncomputable)\s+)*(?:theorem|lemma)\b")
OTHER = re.compile(r"^(?:namespace|section|end|open|variable|universe|def|abbrev|instance|structure|inductive|class|"
                   r"mutual|attribute|macro|syntax|notation|local|scoped|export|#|set_option(?!.*\bin\s*$))\b")


def plain_theorem(lines, a, b):
    """the lines a..b (from 1) are one theorem: after a doc comment the keyword, and no other command inside"""
    i = a - 1
    if lines[i].lstrip().startswith("/--"):
        while i < b and "-/" not in lines[i]:
            i += 1
        i += 1
    if i >= b or not THM.match(lines[i]):
        return False
    return not any(OTHER.match(l) for l in lines[i + 1:b])


def write_tree(order, decls, keep):
    """the copy: unused theorems (not in `keep`) are blank lines; returns the removed names by module"""
    keep = closure_keep(order, decls, keep)
    removed = {}; texts = {}
    for m in order:
        lines = open(path(m, SRC)).read().split("\n")
        rm = []
        if m.split(".")[0] in SHAKE_ROOTS:
            ds = decls.get(m, [])
            # a range is removed if all declarations with this range are unused theorems
            byrange = {}
            for a, b, u, kind, name in ds:
                byrange.setdefault((a, b), []).append((u, kind, name))
            for (a, b), xs in byrange.items():
                if all((not u) and kind == "thm" for u, kind, name in xs) and not any(name in keep for u, kind, name in xs):
                    # a theorem with an attribute (`simp`, `ext`, …) can act without being named: it stays
                    if "@[" in "\n".join(lines[a - 1:b]) or (a >= 2 and lines[a - 2].lstrip().startswith("@[")):
                        continue
                    # no other declaration may overlap the range (a theorem inside a `mutual` or a `where`)
                    if any(not (b2 < a or a2 > b) for (a2, b2) in byrange if (a2, b2) != (a, b)):
                        continue
                    if not plain_theorem(lines, a, b):
                        continue
                    for i in range(a - 1, b):
                        lines[i] = ""
                    # the lines `set_option … in`, `open … in` before the theorem belong to it
                    i = a - 2
                    while i >= 0 and re.match(r"^\s*(?:set_option|open|omit|include)\b.*\bin\s*$", lines[i]):
                        lines[i] = ""; i -= 1
                    rm.extend(name for u, kind, name in xs)
        texts[m] = lines
        if rm:
            removed[m] = rm
    # the commands `#check`, `#print axioms` that name a removed theorem (in any module)
    short = {n.split(".")[-1] for v in removed.values() for n in v} | {n for v in removed.values() for n in v}
    for m in order:
        lines = texts[m]
        if m.split(".")[0] in SHAKE_ROOTS:
            for i, l in enumerate(lines):
                mm = re.match(r"^#(?:print axioms|check|print)\s+@?(\S+)\s*$", l)
                if mm and (mm.group(1) in short or mm.group(1).split(".")[-1] in short):
                    lines[i] = ""
        text = "\n".join(lines)
        p = path(m, DST)
        if not (os.path.exists(p) and open(p).read() == text):
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, "w").write(text)
    return removed


def main():
    decls = load()
    order = closure(ROOTMOD)
    keep = set(open(KEPT).read().split()) if os.path.exists(KEPT) else set()
    os.makedirs(DST, exist_ok=True)
    for f in ("lean-toolchain",):
        if not os.path.exists(os.path.join(DST, f)):
            shutil.copy2(os.path.join(SRC, f), os.path.join(DST, f))
    if not os.path.exists(os.path.join(PARENT, "baseline")):
        os.symlink(os.path.join(os.path.dirname(SRC), "baseline"), os.path.join(PARENT, "baseline"))
    allnames = {}
    for m, ds in decls.items():
        for a, b, u, kind, name in ds:
            allnames.setdefault(name.split(".")[-1], set()).add(name)
            allnames.setdefault(name, set()).add(name)
    for rnd in range(1, ROUNDS + 1):
        removed = write_tree(order, decls, keep)
        n = sum(len(v) for v in removed.values())
        print("--- round %d: %d theorems removed in %d modules, %d kept back" % (rnd, n, len(removed), len(keep)), flush=True)
        if os.environ.get("NOBUILD"):
            return 0
        env = dict(os.environ); env.update(ROOT=PARENT, SELF="1", BUILD=BUILD, JOBS=JOBS, KEEPGOING="1", ERRLINES="400")
        log = os.path.join(PARENT, "shake_round%d.log" % rnd)
        with open(log, "w") as f:
            rc = subprocess.run([sys.executable, os.path.join(TOOLS, "mk.py"), ROOTMOD], env=env, stdout=f,
                                stderr=subprocess.STDOUT).returncode
        txt = open(log).read()
        print("    " + txt.strip().split("\n")[-1][:300], flush=True)
        if rc == 0:
            open(os.path.join(PARENT, "removed.txt"), "w").write(
                "".join("%s\t%s\n" % (m, x) for m, v in sorted(removed.items()) for x in v))
            print("##### OK after %d rounds: %d theorems removed, %d had to stay" % (rnd, n, len(keep)))
            return 0
        # names that the build misses
        miss = set()
        for pat in (r"[Uu]nknown identifier [`'‘]([^`'’]+)[`'’]", r"[Uu]nknown constant [`'‘]([^`'’]+)[`'’]",
                    r"unknown (?:declaration|theorem|attribute target) [`'‘]([^`'’]+)[`'’]"):
            miss |= set(re.findall(pat, txt))
        removed_names = {x for v in removed.values() for x in v}
        new = set()
        for x in miss:
            x = x.strip()
            cands = allnames.get(x, set()) | allnames.get(x.split(".")[-1], set())
            new |= (cands & removed_names)
        if not new:
            # no name to restore: put back all removed theorems of the modules that failed
            m = re.search(r"modules failed: (.*?); ", txt)
            failed = m.group(1).split() if m else []
            for fm in failed:
                new |= set(removed.get(fm, []))
            print("    no missing name found; the theorems of %s stay" % " ".join(failed), flush=True)
            if not new:
                print(txt[-3000:]); return 1
        print("    put back: %d theorems (%s …)" % (len(new), ", ".join(sorted(new))[:200]), flush=True)
        keep |= new
        open(KEPT, "w").write("\n".join(sorted(keep)) + "\n")
    print("##### no success after %d rounds" % ROUNDS)
    return 1


if __name__ == "__main__":
    sys.exit(main())
