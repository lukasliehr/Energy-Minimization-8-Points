#!/usr/bin/env python3
"""Write `Part.lean` of the parts and `Spec/<cell>.lean` of cells again (the parts of the check are compiled).

  respec.py <cell>[:k/n,k/n,...] ...        without arguments: all cells, with the parts of their `Spec` module
"""
import os, re, sys, time
import cells, spec

def parts_of(cell):
    f = os.path.join(os.environ.get("ROOT", os.path.expanduser("~/8Opt")), "pilot", "Direct8", "Cells", "Spec", cell + ".lean")
    return ["%s/%s" % m for m in re.findall(r"import Direct8\.Cells\.%s_p(\d+)of(\d+)\.Part" % cell, open(f).read())]

def one(item):
    cell, _, ps = item.partition(":")
    parts = ps.split(",") if ps else parts_of(cell)
    for pt in parts:
        if spec.part(cell if pt == "0/1" else "%s@%s" % (cell, pt)):
            return 1
    return spec.cell(cell, parts)

if __name__ == "__main__":
    items = sys.argv[1:] or [cc[1] for cc in cells.CELLS]
    t0 = time.time()
    bad = [it for it in items if one(it)]
    print("##### failed: %s; %.0f s" % (" ".join(bad) or "none", time.time() - t0), flush=True)
