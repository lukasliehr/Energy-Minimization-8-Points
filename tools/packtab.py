#!/usr/bin/env python3
"""Packed tables for the kernel (`ThomsonCompact/TailC/Pack.lean`, `N_radical_pack.lean`).

A number `x0 + x1 √2 + x2 z + x3 √2 z` of the tables has the coefficients
`a0 = x0 + x1/2, a1 = x2/7 + x3/14, a2 = x1/14, a3 = x3/98` in the powers of `G = 7 z`. A table gets one common
denominator `D`; an entry is the pair (positive parts, negative parts) of the integers `D a_i` as digits in base
`2^128`, in a slot of 1024 bits of a natural number (a row).

  parse_q4(text, name)      the literal `def <name> : List … Q4 := […]` of a Lean file, as nested lists of 4-tuples
  to_g(x)                   the coefficients in the powers of G
  pack_rows(rows)           (D, [natural number of each row]) for a list of rows of entries (4-tuples of Fractions)
"""
import re
from fractions import Fraction as Fr
from math import lcm

T = 1 << 128
B = 1 << 48


def parse_q4(text, name):
    m = re.search(r"def %s\b[^\n]*:=\s*\n?\s*(\[.*)" % re.escape(name), text)
    if not m:
        raise KeyError(name)
    lit = m.group(1).split("\n")[0].strip()
    # (a, b, c, d) with rationals (p/q), possibly in parentheses
    lit = re.sub(r"\((-?\d+)/(\d+)\)", r"Fr(\1,\2)", lit)
    lit = re.sub(r"(?<![\w(,.])(-?\d+)/(\d+)", r"Fr(\1,\2)", lit)
    return eval(lit, {"Fr": Fr})


def to_g(x):
    x0, x1, x2, x3 = (Fr(v) for v in x)
    return (x0 + x1 / 2, x2 / 7 + x3 / 14, x1 / 14, x3 / 98)


def from_g(a):
    a0, a1, a2, a3 = a
    return (a0 - 7 * a2, 14 * a2, 7 * a1 - 49 * a3, 98 * a3)


def pack_entry(c):
    """four integers -> the slot (positive part + 2^512 negative part)"""
    p = n = 0
    for i, v in enumerate(c):
        assert abs(v) < B, "digit too large: %d" % v
        if v >= 0:
            p += v << (128 * i)
        else:
            n += (-v) << (128 * i)
    return p + (n << 512)


def pack_rows(rows, D=None):
    g = [[to_g(x) for x in row] for row in rows]
    if D is None:
        D = 1
        for row in g:
            for a in row:
                for v in a:
                    D = lcm(D, v.denominator)
    out = []
    for row in g:
        r = 0
        for i, a in enumerate(row):
            c = [v * D for v in a]
            assert all(v.denominator == 1 for v in c)
            r += pack_entry([int(v) for v in c]) << (1024 * i)
        out.append(r)
    return D, out


def unpack(row, i):
    s = row >> (1024 * i)
    p = s & ((1 << 512) - 1); n = (s >> 512) & ((1 << 512) - 1)
    return [((p >> (128 * k)) & (T - 1)) - ((n >> (128 * k)) & (T - 1)) for k in range(4)]


def flat(x):
    """a nested list of entries as one row"""
    if isinstance(x, tuple):
        return [x]
    return [e for y in x for e in flat(y)]
