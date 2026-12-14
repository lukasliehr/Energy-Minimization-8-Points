#!/usr/bin/env python3
"""Tables of the negative part defined by a match on literal patterns with many arms
(`def f : Nat → X` with `| k1 => e1 … | km => em | _ => d`, increasing literal keys) as balanced binary trees of `Nat.blt`
comparisons (2026-12-13).

The kernel evaluates such a match by walking through the arms of the compiled matcher: a lookup in a table of
69 arms costs about 0.4 ms, and the checks of the negative part do millions of them (a module of the inverse
entries spends a third of its time there). A tree of `Bool.rec … (Nat.blt j m)` needs 7 comparisons on small
numbers. The new definition has the same name, type and value for every argument (a key `k`: `e_k`, else `d`; the
tree runs over `0 … max key` with `d` at the indices without an arm);
nothing in the proofs unfolds these tables by their equations (checked: only `decide +kernel` evaluates them).

  negtables.py [<tree>] [--min 13]     default ~/8Opt/pilot/ThomsonNegative; idempotent (trees are not matches)
"""
import os, re, sys

args = [a for a in sys.argv[1:] if not a.startswith("--")]
T = os.path.expanduser(args[0] if args else "~/8Opt/pilot/ThomsonNegative")
MIN = int(sys.argv[sys.argv.index("--min") + 1]) if "--min" in sys.argv else 13
HEAD = re.compile(r"^((?:noncomputable )?(?:private )?)def (\S+) : Nat → (.+)$")
ARM = re.compile(r"^  \| (\d+|_) => (.+)$")
IDX = "tblIdx"


def tree(lo, hi, leaf, comp=False):
    """`Bool.rec` for the kernel; `cond` in computable definitions (the code generator does not compile `Bool.rec`)"""
    if hi - lo == 1:
        return leaf[lo]
    mid = (lo + hi) // 2
    if comp:
        return "(cond (Nat.blt %s %d) %s %s)" % (IDX, mid, tree(lo, mid, leaf, comp), tree(mid, hi, leaf, comp))
    return "(Bool.rec %s %s (Nat.blt %s %d))" % (tree(mid, hi, leaf), tree(lo, mid, leaf), IDX, mid)


nfile = ntab = nskip = 0
for dp, dn, fn in os.walk(T):
    for f in sorted(fn):
        if not f.endswith(".lean"):
            continue
        p = os.path.join(dp, f)
        lines = open(p).read().split("\n")
        out = []; i = 0; changed = False
        while i < len(lines):
            m = HEAD.match(lines[i])
            if not m:
                out.append(lines[i]); i += 1; continue
            j = i + 1; arms = []
            while j < len(lines) and lines[j].startswith("  | "):
                a = ARM.match(lines[j])
                arms.append(a.groups() if a else None); j += 1
            keys = [int(a[0]) for a in arms[:-1]] if all(arms) and all(a[0] != "_" for a in arms[:-1]) else []
            ok = len(arms) >= MIN and all(arms) and arms[-1][0] == "_" and \
                keys == sorted(set(keys)) and keys and keys[-1] < 4 * len(keys) + 16 and \
                not (i > 0 and lines[i - 1].startswith("@[")) and \
                not (j < len(lines) and re.match(r"^\s*(termination_by|decreasing_by)", lines[j])) and \
                not re.search(r"\b%s\b" % IDX, " ".join(a[1] for a in arms))
            if len(arms) >= MIN and not ok:
                nskip += 1
                print("skipped %s:%d %s" % (os.path.relpath(p, T), i + 1, m.group(2)))
            if not ok:
                out.extend(lines[i:j]); i = j; continue
            # sparse tables: the indices without an arm get the default value
            n = keys[-1] + 1
            val = {int(a[0]): a[1] for a in arms[:-1]}
            leaf = ["(%s)" % val.get(k, arms[-1][1]) for k in range(n)]
            out.append("%sdef %s (%s : Nat) : %s :=" % (m.group(1), m.group(2), IDX, m.group(3)))
            if "noncomputable" in m.group(1):
                out.append("  Bool.rec (%s) %s (Nat.blt %s %d)" % (arms[-1][1], tree(0, n, leaf), IDX, n))
            else:
                out.append("  cond (Nat.blt %s %d) %s (%s)" % (IDX, n, tree(0, n, leaf, True), arms[-1][1]))
            ntab += 1; changed = True; i = j
        if changed:
            open(p, "w").write("\n".join(out))
            nfile += 1
print("rewrote %d tables in %d files, skipped %d" % (ntab, nfile, nskip))
