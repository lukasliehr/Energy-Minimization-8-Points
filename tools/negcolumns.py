#!/usr/bin/env python3
"""The column checks of the factored matrix identities of the negative part
(`ThomsonNegative/Structure/Factored/<family>/ColumnNN`: `theorem column_N : columnCheck N = true := by decide
+kernel`, one module per column) as one `decide +kernel` per group of at most `G` columns (2026-12-13).

All columns of a family evaluate the same left matrix at the radix; the kernel caches these values inside one
declaration only. One declaration for a family of 15 columns costs 0.46 of the separate ones, for 36 columns
0.43, but 10 GB of memory: hence groups of at most `G` (default 12) columns, of equal size. The first module of
a group gets `columns_<lo>_<hi> : allBelow n (fun j => columnCheck (Nat.add lo j)) = true` and the single
theorems `column_N` (same names and statements, by `allBelow_at`, no evaluation); the other modules of the group
only import it, so that the importers (`MatrixIdentities`, `HighIdentities`) are unchanged.

  negcolumns.py [<tree>]        default ~/8Opt/pilot; idempotent
"""
import os, re, sys

T = os.path.expanduser(sys.argv[1] if len(sys.argv) > 1 else "~/8Opt/pilot")
G = int(os.environ.get("G", "12"))
D = os.path.join(T, "ThomsonNegative/Structure/Factored")
TH = re.compile(r"^theorem column_(\d+) : columnCheck (\d+) ?= ?true := by decide \+kernel$")
NS = "ThomsonNegative.Structure.Factored"
for fam in sorted(os.listdir(D)):
    fd = os.path.join(D, fam)
    if not os.path.isfile(os.path.join(fd, "Config.lean")):
        continue
    cols = sorted(int(m.group(1)) for m in (re.match(r"^Column(\d+)\.lean$", f) for f in os.listdir(fd)) if m)
    n = len(cols)
    assert cols == list(range(n)), (fam, cols)
    width = len(re.match(r"^Column(\d+)\.lean$", sorted(f for f in os.listdir(fd) if f.startswith("Column"))[0]).group(1))
    fname = lambda j: os.path.join(fd, "Column%0*d.lean" % (width, j))
    mod = lambda j: "%s.%s.Column%0*d" % (NS, fam, width, j)
    first = open(fname(0)).read()
    if "allBelow_at" in first:
        print("%-20s already converted" % fam); continue
    head = None
    for j in cols:
        src = open(fname(j)).read().rstrip("\n").split("\n")
        assert src[-1] == "end %s.%s" % (NS, fam), (fam, j, src[-1])
        t = TH.match(src[-2])
        assert t and int(t.group(1)) == j and int(t.group(2)) == j, (fam, j, src[-2])
        h = src[:-2]
        assert head is None or h == head, (fam, j, "header")
        head = h
    assert head[0] == "import %s.%s.Config" % (NS, fam) and head[1] == "namespace %s.%s" % (NS, fam), head
    ng = -(-n // G)
    sizes = [n // ng + (1 if i < n % ng else 0) for i in range(ng)]
    lo = 0
    for sz in sizes:
        hi = lo + sz
        p = "(fun j => columnCheck (Nat.add %d j))" % lo
        out = [head[0], "import ThomsonNegative.Structure.Packed.AllBelowAt"] + \
              [l.replace("set_option maxHeartbeats 100000000", "set_option maxHeartbeats 0") for l in head[1:]] + [
              "/-- the columns %d to %d in one declaration (`tools/pilot/negcolumns.py`) -/" % (lo, hi - 1),
              "theorem columns_%d_%d : ThomsonNegative.Structure.Exact.allBelow %d %s=true := by decide +kernel" % (lo, hi - 1, sz, p)]
        for j in range(lo, hi):
            out.append("theorem column_%d : columnCheck %d=true :=\n  ThomsonNegative.Structure.Exact.allBelow_at %d %s columns_%d_%d %d (by decide)"
                       % (j, j, sz, p, lo, hi - 1, j - lo))
        out.append("end %s.%s" % (NS, fam))
        open(fname(lo), "w").write("\n".join(out) + "\n")
        for j in range(lo + 1, hi):
            open(fname(j), "w").write("import %s\n\n/-! `column_%d` is proved in `%s` (`tools/pilot/negcolumns.py`). -/\n" % (mod(lo), j, mod(lo)))
        lo = hi
    print("%-20s %2d columns -> groups %s" % (fam, n, sizes))
