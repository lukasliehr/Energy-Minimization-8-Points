#!/usr/bin/env python3
"""Unique name for the second `allBelow` of the negative part (2026-12-14).

The negative part has two definitions with the same body, `ThomsonNegative.Structure.Exact.allBelow`
(`Structure/Packed/IdentityKernel.lean`) and `ThomsonNegative.Certificate.allBelow` (`Certificate/FactorKernel.lean`).
Which one a bare `allBelow` means depends on the namespace and on what is imported: in a namespace below
`ThomsonNegative.Certificate` the second one wins as soon as `FactorKernel` is in the environment. In a merged group
(`merge.py`) the environment is the union of the imports, so statements such as
`Certificate.Correction.Inverse.lifts_checked_0` changed their meaning, and the elaboration of their users ran away.
This tool renames `ThomsonNegative.Certificate.allBelow` to `allBelowC`: in every module whose compiled declarations
use it (`Direct8/AllBelowUsers.lean` writes the list: module, users of `Certificate`, users of `Structure.Exact`)
every bare token `allBelow` becomes `allBelowC`. No module uses both, which the tool checks. Names and statements of
all theorems stay the same up to the name of the definition.

  negrename.py <allbelow_users.txt> [<tree>]          (tree default ~/8Opt/pilot); idempotent
"""
import os, re, sys

users = sys.argv[1]
tree = sys.argv[2] if len(sys.argv) > 2 else os.path.expanduser("~/8Opt/pilot")
tok = re.compile(r"(?<![\w.'])allBelow(?![\w'])")
mods = []
for l in open(users):
    m, c, s = l.rstrip("\n").split("\t")
    if int(c):
        assert not int(s), "a module uses both definitions: " + m
        mods.append(m)
changed = 0; tokens = 0
for m in sorted(mods):
    p = os.path.join(tree, m.replace(".", "/") + ".lean")
    t = open(p).read()
    if "allBelow" not in t:
        continue
    new, k = tok.subn("allBelowC", t)
    if k:
        open(p, "w").write(new)
        changed += 1; tokens += k
print("%d modules use Certificate.allBelow; %d files changed, %d tokens renamed" % (len(mods), changed, tokens))
