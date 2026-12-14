#!/usr/bin/env python3
"""Comparison of timed clean builds (2026-12-14): sums of the module times by part, the processor time of the
modules that both builds share (a control of the conditions), and the largest families of a part.

  abcompare.py <log A> <log B> [<log C, older, wall times only>]     logs of rebuild.py
A line of a log: `<module>  <wall> s  [<GB> GB  <cpu> cpu]` (the bracket since 2026-12-14). Parts: the negative part
(`ThomsonNegative.*`) and the rest (the proof for `s >= 0` with `Direct8/Full.lean`).
"""
import collections, re, sys

LINE = re.compile(r"^(\S+)\s+([0-9.]+) s(?:\s+([0-9.na]+) GB\s+([0-9.na]+) cpu)?")


def load(f):
    out = {}
    for l in open(f):
        m = LINE.match(l)
        if m and "." in m.group(1) or (m and m.group(1) == "MathPart"):
            wall = float(m.group(2)); cpu = float(m.group(4)) if m.group(4) else None
            gb = float(m.group(3)) if m.group(3) else None
            out[m.group(1)] = (wall, cpu, gb)
    return out


def part(m):
    return "negative" if m.startswith("ThomsonNegative.") else "s>=0"


def sums(d):
    s = collections.defaultdict(lambda: [0, 0.0, 0.0])
    for m, (w, c, g) in d.items():
        p = s[part(m)]; p[0] += 1; p[1] += w; p[2] += c if c is not None else w
    return s


logs = [load(f) for f in sys.argv[1:]]
for f, d in zip(sys.argv[1:], logs):
    print("== %s: %d modules" % (f, len(d)))
    for k, (n, w, c) in sorted(sums(d).items()):
        print("   %-9s %5d modules  wall %7.0f s  cpu %7.0f s" % (k, n, w, c))
A, B = logs[0], logs[1]
common = [m for m in A if m in B]
ca = sum(A[m][1] or A[m][0] for m in common); cb = sum(B[m][1] or B[m][0] for m in common)
print("modules in both A and B: %d; cpu A %.0f s, B %.0f s, A/B %.3f" % (len(common), ca, cb, ca / cb))
if len(logs) > 2:
    C = logs[2]
    for name, X in (("A", A), ("B", B)):
        cm = [m for m in X if m in C and part(m) == "s>=0"]
        x = sum(X[m][1] or X[m][0] for m in cm); c = sum(C[m][0] for m in cm)
        print("s>=0 modules of %s also in C: %d; cpu %s %.0f s, wall C %.0f s, ratio %.3f" % (name, len(cm), name, x, c, x / c))
for name, X in (("A", A), ("B", B)):
    fam = collections.defaultdict(list)
    for m, (w, c, g) in X.items():
        if part(m) == "negative":
            fam[re.sub(r"\d+", "N", m)].append(c if c is not None else w)
    print("largest families of the negative part in %s (count, cpu sum, max):" % name)
    for k, v in sorted(fam.items(), key=lambda kv: -sum(kv[1]))[:15]:
        print("   %5d %7.0f %6.1f  %s" % (len(v), sum(v), max(v), k))
