#!/usr/bin/env python3
"""Recheck cells with the current checker and prove their `Blueprint.CellSpec` (version 2).

  specq.py <cell>[:k/n,k/n,...] ...

For every part: compile the inputs and the data, the parts of the check (kernel), `Part.lean`; then the cell.
`LEAVES=1`: write the parts of the check again before (from the stored output of the debug evaluation).
"""
import os, sys, time
import cells, spec

def one(item):
    cell, _, ps = item.partition(":")
    parts = ps.split(",") if ps else ["0/1"]
    t0 = time.time()
    for pt in parts:
        name = cell if pt == "0/1" else "%s@%s" % (cell, pt)
        L = cells.lean_names(name)
        for f in (os.path.join("Direct8", "Cells", "Inputs", L["mod"] + ".lean"), os.path.join("Direct8", "Cells", L["tag"], "Data.lean")):
            rc, out = spec.lean(L["proj"], f)
            print(out.split("\n")[-1][:300], flush=True)
            if rc:
                print(out[:3000]); return 1
        if os.environ.get("LEAVES") and cells.leaves_stage(name, cells.environment(name)[0]):
            return 1
        if cells.kernel_stage(name) or spec.part(name):
            return 1
    rc = spec.cell(cell, parts)
    print("##### %s: %s, %.0f s" % (cell, "failed" if rc else "done", time.time() - t0), flush=True)
    return rc

if __name__ == "__main__":
    bad = [it for it in sys.argv[1:] if one(it)]
    print("##### failed: %s" % (" ".join(bad) or "none"), flush=True)
