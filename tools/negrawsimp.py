#!/usr/bin/env python3
"""The coordinate identities of the raw entries (`ThomsonNegative/Certificate/Bridges/RawEntries*`,
`rawEntry_…_coordinates`) with a fixed `simp only` set instead of the default simp set (2026-12-13).

The published proof ends with `simp [sparsePolynomial, rawEntry_…, coordinateMonomial, powerTable00, …] <;> ring`
after evaluation at a point; most of the time of a module is this `simp` with the whole default simp set. The set
below is the one that `simp?` reports, made generic (all 102 `fullTag_NNN` and all 13 power tables): a module
of 15 identities 36.9 s → 21.2 s. Statements unchanged.

  negrawsimp.py [<tree>]     default ~/8Opt/pilot; idempotent
"""
import os, re, sys

T = os.path.expanduser(sys.argv[1] if len(sys.argv) > 1 else "~/8Opt/pilot")
D = os.path.join(T, "ThomsonNegative/Certificate/Bridges")
GENERIC = ("Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, "
           "coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, "
           "map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, "
           "MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, "
           "map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero")
TAGS = ", ".join("fullTag_%03d" % i for i in range(102))
TABLES = ", ".join("powerTable%02d" % i for i in range(13))
PAT = re.compile(r"^  simp \[sparsePolynomial,(rawEntry_\d+_\d+_\d+),coordinateMonomial,(powerTable\d\d(?:,powerTable\d\d)*)\] <;> ring$", re.M)
tot = 0
for f in sorted(os.listdir(D)):
    if not re.match(r"^RawEntries\d+_\d+\.lean$", f):
        continue
    p = os.path.join(D, f)
    src = open(p).read()
    ncoord = len(re.findall(r"^theorem rawEntry_\S+_coordinates ", src, re.M))
    found = PAT.findall(src)
    for e, tabs in found:
        assert all(int(t[10:]) < 13 for t in tabs.split(",")), (f, tabs)
    out, n = PAT.subn(lambda m: "  simp only [%s, %s, %s, %s]\n  ring" % (m.group(1), GENERIC, TAGS, TABLES), src)
    done = src.count("simp only [rawEntry_")
    if n + done != ncoord:
        print("%-22s %2d coordinate proofs: other shape, skipped" % (f, ncoord))
        continue
    if n:
        open(p, "w").write(out)
    tot += n
    print("%-22s %2d coordinate proofs, %2d rewritten" % (f, ncoord, n))
print("rewrote %d proofs" % tot)
