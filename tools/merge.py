#!/usr/bin/env python3
"""Amalgamation of the sources of the pilot: many small modules become few large ones.

Every module pays for loading its imports (1.3 s with the part of Mathlib that the proof uses), and the proof has
more than a thousand modules that do little else. This script writes a second source tree in which groups of
modules are one module each: the text of the files of a group, in the order of the imports, each in a `section`
of its own (so that `open`, `variable`, `set_option` and local notations keep their scope), under the union of the
imports. Nothing else changes; the tree that is edited stays the one with the small files.

  merge.py <source tree> <destination tree> [<root module>]      e.g.  merge.py ~/8Opt/pilot ~/8Opt/amal/pilot

A group is a set of modules that (1) all load Mathlib or all do not (`LIGHT=0`: only the first kind), (2) are not slow (`SLOW`, default 12 s in the log `TIMES`),
(3) can be one module without a cycle in the graph of the groups, and (4) together stay below `CAP` seconds
(default 45; the time of a module minus the 1.3 s of its imports). First the modules of one directory are joined,
then groups that follow each other in the order of the imports (`CROSS=0`: not).
`KEEP`: regular expression of modules that stay alone. `MERGED.txt` in the destination lists the groups.
"""
import os, re, shutil, sys

SRC = os.path.abspath(os.path.expanduser(sys.argv[1]))
DST = os.path.abspath(os.path.expanduser(sys.argv[2]))
ROOTMOD = sys.argv[3] if len(sys.argv) > 3 else "Direct8.Full"
TIMES = os.environ.get("TIMES", "")
SLOW = float(os.environ.get("SLOW", "12"))
CAP = float(os.environ.get("CAP", "45"))
CROSS = os.environ.get("CROSS", "1") != "0"
# the soundness files of the packed arithmetic import single files of Mathlib; in a group they would see the imports
# of the whole group (all of Mathlib), and `push_cast` takes another path there (`SoundMul`: a cast lemma of the
# sum of a mapped list): they stay modules of their own, with their own imports
KEEP = re.compile(os.environ.get("KEEP", r"^(ThomsonCompact\.Packed|ThomsonNegative\.Compact\.Packed)\."))
KEEPFILE = os.environ.get("KEEPFILE", "")            # a file with modules that stay alone (one in a line)
APART = set(open(KEEPFILE).read().split()) if KEEPFILE and os.path.exists(KEEPFILE) else set()
OVER = 1.3            # seconds of a module that are its imports
OVER_LIGHT = 0.15     # the same for a module that does not load Mathlib
# `LIGHT=1`: modules that do not load Mathlib are merged too, in groups of their own (the checks of the negative part
# are 3300 such modules: 0.15 s each for loading and writing). Default 0 since 2026-12-14: measured side by side on
# the same server (cells/logs/rebuildH1.* against rebuildG21.*), the negative part took 5370 s with `LIGHT=1
# LIGHTCAP=2` (1496 modules) against 4586 s without (3405 modules). Two causes: an importer of one member of a group
# imports the group with the union of the imports of its members (all 612 map chunks needed `MapKernel` and got
# `Concrete.All`, whose imports are the merged `Certificate` and `Bridges` groups: 1.3 s and 0.66 GB per chunk became
# 1.9 s and 1.95 GB), and merged check modules are 5–40 % slower than the same modules alone (the kernel keeps the
# memory of the earlier checks of a module). Only groups of data and stub modules were faster (136 s in all).
LIGHT = os.environ.get("LIGHT", "0") != "0"
# only modules of these roots (default: the negative part) are merged when they do not load Mathlib: the cells of
# `Direct8` keep one module per leaf, because a process keeps the peak memory of its largest leaf (up to 10 GB) and
# twenty merged cells at once exhausted the memory of the server (13 December)
LIGHT_ROOTS = tuple(os.environ.get("LIGHTROOTS", "ThomsonNegative").split(","))
# the kernel does not give back the memory of a `decide +kernel` before the next declaration of the same module:
# a group of the checks of the negative part (122 modules, 45 s) took 22.4 GB, the same modules alone 1–2 GB each.
# Groups of modules without Mathlib therefore stay below `LIGHTCAP` seconds of work (default 2: at most about 5 GB
# for the contraction checks, 1.3 GB each at 0.6 s).
LIGHTCAP = float(os.environ.get("LIGHTCAP", "2"))
# modules of this root are never in a group with other modules (`APARTROOT`, default the negative part)
APARTROOT = os.environ.get("APARTROOT", "ThomsonNegative.")
# groups of `APARTROOT` only within one directory (`CROSSAPART=1`: also across): a group across directories made the
# files of `Inverse` see the second `allBelow` of `Certificate/FactorKernel.lean`; the failed elaboration then
# evaluated the checks and took the memory of the server
CROSSAPART = os.environ.get("CROSSAPART", "0") != "0"
HEAVY_ROOTS = ("Mathlib", "MathPart")
MERGE_ROOTS = ("AllS", "Blueprint", "ThomsonCompact", "Lean_Code", "Direct8", "ThomsonNegative")


def path(m, base=SRC):
    return os.path.join(base, m.replace(".", "/") + ".lean")


def read(m):
    return open(path(m)).read()


IMP = re.compile(r"^import\s+(\S+)", re.M)


def all_imports(m):
    return IMP.findall(read(m))


def graph(root):
    deps = {}; order = []; ext = {}

    def visit(m):
        if m in deps:
            return
        imps = all_imports(m)
        deps[m] = [x for x in imps if os.path.exists(path(x))]
        ext[m] = [x for x in imps if not os.path.exists(path(x))]
        for d in deps[m]:
            visit(d)
        order.append(m)
    sys.setrecursionlimit(100000)
    visit(root)
    return order, deps, ext


def weights(order, deps, ext):
    """heavy[m]: the `.olean` files of the modules outside the tree that m loads have at least `HEAVYGB` (default
    2.5) GB. Needs the import graph of these modules (`IMPGRAPH`, written by `Direct8/ImpNeed.lean`) and their
    `.olean` files (`OLEANS`: directories, separated by `:`); without `IMPGRAPH`: every module that imports a
    module of Mathlib."""
    ig = os.environ.get("IMPGRAPH", "")
    if not ig:
        heavy = {}
        for m in order:
            heavy[m] = any(x.split(".")[0] in HEAVY_ROOTS for x in ext[m]) or any(heavy[d] for d in deps[m])
        return heavy
    imps = {}
    for l in open(os.path.expanduser(ig)):
        a = l.rstrip("\n").split("\t")
        imps[a[0]] = a[1].split() if len(a) > 1 and a[1] else []
    roots = [r for r in os.environ.get("OLEANS", "").split(":") if r]

    def osize(m):
        rel = m.replace(".", "/"); tot = 0
        for r in roots:
            for suf in (".olean", ".olean.server", ".olean.private"):
                q = os.path.join(r, rel + suf)
                if os.path.exists(q):
                    tot += os.path.getsize(q)
        return tot
    idx = {}; size = []; clo = {}

    def cl(x):
        """bit set of the closure of an outside module"""
        st = [x]
        while st:
            y = st[-1]
            if y in clo:
                st.pop(); continue
            todo = [z for z in imps.get(y, []) if z not in clo]
            if todo:
                st.extend(todo); continue
            if y not in idx:
                idx[y] = len(size); size.append(osize(y))
            b = 1 << idx[y]
            for z in imps.get(y, []):
                b |= clo[z]
            clo[y] = b; st.pop()
        return clo[x]
    thr = float(os.environ.get("HEAVYGB", "2.5")) * 1e9
    bits = {}; heavy = {}
    for m in order:
        b = 0
        for x in ext[m]:
            b |= cl(x)
        for d in deps[m]:
            b |= bits[d]
        bits[m] = b
        w = 0; i = 0; bb = b
        while bb:
            if bb & 1:
                w += size[i]
            bb >>= 1; i += 1
        heavy[m] = w >= thr
    return heavy


def scan(body):
    """the scopes that the text leaves open at its end, as the list of the `end` lines that close them; None if the
    scopes of the text cannot be followed"""
    stack = []; depth = 0
    for line in body.split("\n"):
        # block comments (nested); a line is code if it starts outside a comment
        code = depth == 0
        i = 0
        while True:
            a = line.find("/-", i); b = line.find("-/", i)
            if depth == 0:
                c = line.find("--", i)
                if c != -1 and (a == -1 or c < a):
                    break
            if a == -1 and b == -1:
                break
            if a != -1 and (b == -1 or a < b):
                depth += 1; i = a + 2
            else:
                depth = max(0, depth - 1); i = b + 2
        if not code:
            continue
        m = re.match(r"^(?:(?:noncomputable|public|private|protected|meta)\s+)*section\b\s*(\S*)", line)
        if m:
            stack.append(("section", m.group(1))); continue
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:
            stack.append(("namespace", m.group(1))); continue
        if re.match(r"^mutual\b", line):
            stack.append(("mutual", "")); continue
        m = re.match(r"^end\b\s*(\S*)", line)
        if m:
            if not stack:
                return None
            kind, name = stack.pop()
            if kind != "mutual" and name != m.group(1):
                return None
    if depth:
        return None
    return ["end " + name if name else "end" for kind, name in reversed(stack) if kind != "mutual"] \
        if all(k != "mutual" for k, _ in stack) else None


def split(m):
    """(comment before the imports, body after the imports)"""
    src = read(m)
    last = 0
    for mm in IMP.finditer(src):
        last = mm.end()
    first = IMP.search(src)
    head = src[:first.start()] if first else ""
    body = src[last:] if first else src
    return head, body


def main():
    order, deps, ext = graph(ROOTMOD)
    pos = {m: i for i, m in enumerate(order)}
    times = {}
    if TIMES:
        for l in open(os.path.expanduser(TIMES)):
            mm = re.match(r"^(\S+)\s+([0-9.]+) s", l)
            if mm:
                times[mm.group(1)] = float(mm.group(2))
    # modules that load (most of) the part of Mathlib that the proof uses: the size of the files of their imports
    heavy = weights(order, deps, ext)
    closers = {}

    def mergeable(m):
        if m == ROOTMOD or not (heavy[m] or (LIGHT and m.split(".")[0] in LIGHT_ROOTS)) or \
                m.split(".")[0] not in MERGE_ROOTS or KEEP.search(m) or m in APART:
            return False
        if times.get(m, 0.0) > SLOW:
            return False
        if m not in closers:
            closers[m] = scan(split(m)[1])
        return closers[m] is not None

    net = lambda m: max(0.1, times.get(m, 2.0) - (OVER if heavy[m] else OVER_LIGHT))
    # groups: union-find over modules; gdeps on demand
    grp = {m: m for m in order}

    def find(m):
        while grp[m] != m:
            grp[m] = grp[grp[m]]; m = grp[m]
        return m
    members = {m: [m] for m in order}
    gtime = {m: net(m) for m in order}
    gdep = {m: set(deps[m]) for m in order}        # groups that the group depends on (representatives, lazily normalised)
    rdep = {m: set() for m in order}
    for m in order:
        for d in deps[m]:
            rdep[d].add(m)

    def norm(s, g):
        out = {find(x) for x in s}; out.discard(g); return out

    def reaches(a, b, skip_direct):
        """is there a chain of dependencies from the group a to the group b (not the direct one if skip_direct)?"""
        seen = set(); st = [x for x in norm(gdep[a], a) if not (skip_direct and x == b)]
        while st:
            x = st.pop()
            if x == b:
                return True
            if x in seen:
                continue
            seen.add(x)
            gdep[x] = norm(gdep[x], x)
            # a dependency can only lead to b if it is not before b in the order of the first members
            st.extend(gdep[x])
        return False

    def union(a, b):
        a, b = find(a), find(b)
        if a == b:
            return True
        if gtime[a] + gtime[b] > (CAP if heavy[a] else LIGHTCAP):
            return False
        if heavy[a] != heavy[b]:        # groups load Mathlib all or none
            return False
        if a.startswith(APARTROOT) != b.startswith(APARTROOT):
            # the negative part does not import the proof for s >= 0: a group of both would make it wait
            return False
        if reaches(a, b, True) or reaches(b, a, True):
            return False
        grp[b] = a
        members[a] += members.pop(b)
        gtime[a] += gtime.pop(b)
        gdep[a] = norm(gdep[a] | gdep.pop(b), a)
        return True

    cand_all = [m for m in order if mergeable(m)]
    # first the modules that load Mathlib (2.3 s each to load), then the others (0.15 s): groups of the light
    # modules made first would block joins of the heavy ones (a join must not close a cycle of groups)
    for cand in ([m for m in cand_all if heavy[m]], [m for m in cand_all if not heavy[m]]):
        # 1. the modules of one directory
        bydir = {}
        for m in cand:
            bydir.setdefault(m.rsplit(".", 1)[0], []).append(m)
        for d, ms in bydir.items():
            heads = []
            for m in ms:
                for h in heads:
                    if union(h, m):
                        break
                else:
                    heads.append(find(m))
        # 2. groups that follow each other in the order of the imports
        if CROSS:
            reps = sorted({find(m) for m in cand}, key=lambda g: min(pos[x] for x in members[g]))
            # one list of open groups per kind (negative part or not): the groups of one kind must not push the
            # groups of the other kind out of the window of the last 12
            open_groups = {}
            for g in reps:
                g = find(g)
                if g.startswith(APARTROOT) and not CROSSAPART:
                    continue
                og = open_groups.setdefault(g.startswith(APARTROOT), [])
                for h in reversed(og[-12:]):
                    if find(h) != g and union(h, g):
                        break
                else:
                    og.append(g)
    groups = {g: sorted(ms, key=lambda x: pos[x]) for g, ms in members.items() if len(ms) > 1}
    # names of the merged modules
    name = {}; used = set(order)
    for g, ms in sorted(groups.items(), key=lambda kv: pos[kv[1][0]]):
        dirs = {}
        for m in ms:
            dirs[m.rsplit(".", 1)[0]] = dirs.get(m.rsplit(".", 1)[0], 0) + 1
        d = max(dirs, key=lambda k: (dirs[k], -len(k)))
        k = 0
        while True:
            cand_name = d + ".All" + (str(k) if k else "")
            if cand_name not in used:
                break
            k += 1
        used.add(cand_name)
        for m in ms:
            name[m] = cand_name
    target = lambda m: name.get(m, m)
    # write the destination tree: only the files that changed (the build goes by the time of the files); the
    # `.lean` files of an earlier run that are no longer part of the tree are removed
    os.makedirs(DST, exist_ok=True)
    for f in ("lean-toolchain", "lean.sh", "leanS.sh"):
        if os.path.exists(os.path.join(SRC, f)) and not os.path.exists(os.path.join(DST, f)):
            shutil.copy2(os.path.join(SRC, f), os.path.join(DST, f))
    written = set()

    def put(p, text):
        written.add(os.path.abspath(p))
        if os.path.exists(p) and open(p).read() == text:
            return
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "w").write(text)

    def out_imports(ms, own):
        seen = [];
        for m in ms:
            for x in all_imports(m):
                t = target(x)
                if t != own and t not in seen:
                    seen.append(t)
        return seen
    n_files = 0
    for m in order:
        if m in name:
            continue
        head, body = split(m)
        put(path(m, DST), head + "".join("import %s\n" % x for x in out_imports([m], m)) + body)
        n_files += 1
    listing = []
    for g, ms in sorted(groups.items(), key=lambda kv: pos[kv[1][0]]):
        nm = name[ms[0]]
        parts = ["".join("import %s\n" % x for x in out_imports(ms, nm)),
                 "\n/-! Amalgamation (`tools/pilot/merge.py`) of %d modules, in this order:\n%s\n-/\n" % (
                     len(ms), "\n".join("  " + m for m in ms))]
        for m in ms:
            head, body = split(m)
            parts.append("\n-- ===================== %s =====================\nsection\n%s%s\n%s\nend\n" % (
                m, head, body.rstrip("\n"), "\n".join(closers[m])))
        put(path(nm, DST), "".join(parts))
        n_files += 1
        listing.append("%s\t%.1f\t%s" % (nm, gtime[find(ms[0])], " ".join(ms)))
    open(os.path.join(DST, "MERGED.txt"), "w").write("\n".join(listing) + "\n")
    stale = 0
    for root, dirs, files in os.walk(DST):
        dirs[:] = [d for d in dirs if not (root == DST and (d.startswith("build") or d == "work"))]
        for f in files:
            q = os.path.abspath(os.path.join(root, f))
            if f.endswith(".lean") and q not in written:
                os.remove(q); stale += 1
    if stale:
        print("removed %d files of an earlier run" % stale)
    nh = sum(1 for m in order if heavy[m])
    nh2 = sum(1 for m in order if heavy[m] and m not in name) + sum(1 for ms in groups.values() if heavy[ms[0]])
    print("%d modules (%d load Mathlib) -> %d modules (%d load Mathlib); %d groups with %d modules; not followed: %d"
          % (len(order), nh, n_files, nh2, len(groups), sum(len(v) for v in groups.values()),
             sum(1 for m in closers if closers[m] is None)))
    big = sorted(groups.values(), key=len, reverse=True)[:5]
    for ms in big:
        print("  %-55s %3d modules, %.0f s" % (name[ms[0]], len(ms), gtime[find(ms[0])]))


if __name__ == "__main__":
    main()
