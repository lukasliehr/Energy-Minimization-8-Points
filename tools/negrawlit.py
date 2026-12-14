#!/usr/bin/env python3
"""Big hexadecimal numerals in the data definitions of the negative part as raw literals (2026-12-13).

`noncomputable def x : Nat := 0x…` elaborates the numeral through `OfNat Nat 0x…`, a type class problem of its
own for every literal: a module of the rows (27 definitions, 123 kB) spends 0.46 s on it. Written as
`(nat_lit 0x…)` the value is the raw literal that the instance unfolds to (the same value, definitionally equal;
the kernel checks see the literal directly): 0.11 s. Only lines that start a definition are changed, and only
numerals with at least `MIN` (20) hexadecimal digits; theorem statements are not touched.

  negrawlit.py [<tree>]       default ~/8Opt/pilot/ThomsonNegative; idempotent
"""
import os, re, sys

T = os.path.expanduser(sys.argv[1] if len(sys.argv) > 1 else "~/8Opt/pilot/ThomsonNegative")
MIN = int(os.environ.get("MIN", "20"))
DEF = re.compile(r"^(?:noncomputable )?(?:private )?def \S+ ")
LIT = re.compile(r"(?<![A-Za-z0-9_.])(0x[0-9a-fA-F]{%d,})(?![0-9a-fA-F])" % MIN)
nf = nl = 0
for dp, dn, fn in os.walk(T):
    for f in fn:
        if not f.endswith(".lean"):
            continue
        p = os.path.join(dp, f)
        lines = open(p).read().split("\n")
        ch = False
        for i, l in enumerate(lines):
            if DEF.match(l) and ":=" in l and "nat_lit" not in l:
                a, b = l.split(":=", 1)
                b2, k = LIT.subn(r"(nat_lit \1)", b)
                if k:
                    lines[i] = a + ":=" + b2; nl += k; ch = True
        if ch:
            open(p, "w").write("\n".join(lines)); nf += 1
print("raw literals: %d numerals in %d files" % (nl, nf))
