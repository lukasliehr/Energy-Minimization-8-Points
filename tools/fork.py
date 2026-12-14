#!/usr/bin/env python3
"""Copy the modules of the published repository that the new proof uses into the tree of the pilot, with the
imports of the modules that it does not use replaced by their own imports.

  fork.py <deps file> [<destination, default ROOT/pilot>]

`<deps file>`: the modules with a declaration that `Direct8.all_s_global_optimality` uses (`Direct8/Deps.lean`
writes it: one line `module<TAB>number of used constants`). A module of the published repository is kept if it
has a used declaration, if a module of `Direct8` imports it, or if a declaration of a kept module mentions one
of its constants (`MODGRAPH`); an import of another module of the repository is
replaced, recursively, by the imports of that module (so the kept modules and the library modules that were
visible stay visible, the declarations of the dropped modules do not). The sources are not changed otherwise.
The result is built by `rebuild.py` with `SELF=1` (no module comes from the build of the published repository).
"""
import os, re, sys

ROOT = os.environ.get("ROOT", os.path.expanduser("~/8Opt"))
base = os.path.join(ROOT, "baseline")
dest = sys.argv[2] if len(sys.argv) > 2 else os.path.join(ROOT, "pilot")
SRC = {"Lean_Code": "LeanCode/LargeS", "ThomsonCompact": "LeanCode/AllS", "AllS": "LeanCode/AllS", "Blueprint": "LeanCode/AllS"}
imp_re = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»']+)\s*$")

mods = {}
for lib, src in SRC.items():
    b = os.path.join(base, src)
    top = os.path.join(b, lib + ".lean")
    if os.path.isfile(top):
        mods[lib] = top
    for dp, dn, fn in os.walk(os.path.join(b, lib)):
        for f in fn:
            if f.endswith(".lean"):
                p = os.path.join(dp, f)
                mods[os.path.relpath(p, b)[:-5].replace(os.sep, ".")] = p


def split(path):
    """(imports, rest of the file) of a source: the import lines are at the top, between comments or blank lines"""
    lines = open(path, encoding="utf-8").read().split("\n")
    imps = []; k = 0; depth = 0
    for k, l in enumerate(lines):
        st = l.strip()
        if depth:
            depth += l.count("/-") - l.count("-/")
            continue
        m = imp_re.match(l)
        if m:
            imps.append((k, m.group(1))); continue
        if st == "" or st.startswith("--"):
            continue
        if st.startswith("/-"):
            depth = l.count("/-") - l.count("-/")
            continue
        break
    last = imps[-1][0] if imps else -1
    head = [l for j, l in enumerate(lines[:last + 1]) if not imp_re.match(l)]
    return [m for _, m in imps], "\n".join(head + lines[last + 1:])


def main():
    used = set()
    for l in open(sys.argv[1]):
        m = l.split("\t")[0]
        if m in mods:
            used.add(m)
    # the modules of the published repository that a module of Direct8 imports
    for dp, dn, fn in os.walk(os.path.join(ROOT, "pilot", "Direct8")):
        for f in fn:
            if f.endswith(".lean"):
                for l in open(os.path.join(dp, f), encoding="utf-8").read().split("\n")[:60]:
                    m = imp_re.match(l)
                    if m and m.group(1) in mods:
                        used.add(m.group(1))
    for extra in os.environ.get("KEEP", "").split():
        used.add(extra)
    # A kept module is compiled as a whole, so the modules that any of its declarations mentions are kept too
    # (`MODGRAPH`: the file of `Direct8/ModGraph.lean`, one line `module<TAB>mentioned modules`).
    if os.environ.get("MODGRAPH"):
        g = {}
        for l in open(os.environ["MODGRAPH"]):
            m, _, r = l.rstrip("\n").partition("\t")
            g[m] = r.split()
        n0 = len(used); stack = list(used)
        while stack:
            m = stack.pop()
            for x in g.get(m, []):
                if x in mods and x not in used:
                    used.add(x); stack.append(x)
        print("modules with a used declaration (or imported by Direct8): %d; with the modules that they mention: %d" % (n0, len(used)))
    cache = {}
    srcs = {}

    def parts(m):
        if m not in srcs:
            srcs[m] = split(mods[m])
        return srcs[m]

    def expand(m, seen):
        """what an import of the dropped module `m` is replaced by"""
        if m in cache:
            return cache[m]
        out = []
        for i in parts(m)[0]:
            if i in used or i not in mods:
                out.append(i)
            elif i not in seen:
                out += expand(i, seen | {i})
        cache[m] = out
        return out

    n = 0; dropped = set()
    for m in sorted(used):
        imps, rest = parts(m)
        new = []
        for i in imps:
            if i in used or i not in mods:
                new.append(i)
            else:
                dropped.add(i); new += expand(i, {i})
        seen = set(); out = []
        for i in new:
            if i not in seen and i != m:
                seen.add(i); out.append(i)
        f = os.path.join(dest, m.replace(".", os.sep) + ".lean")
        os.makedirs(os.path.dirname(f), exist_ok=True)
        text = "\n".join("import " + i for i in out) + "\n" + rest
        if not os.path.exists(f) or open(f, encoding="utf-8").read() != text:
            open(f, "w", encoding="utf-8").write(text)
        n += 1
    print("kept %d modules of the published repository in %s; imports of %d dropped modules replaced" % (n, dest, len(dropped)))


if __name__ == "__main__":
    main()
