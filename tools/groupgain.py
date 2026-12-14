#!/usr/bin/env python3
"""Gain or loss of each merged group (2026-12-14): the processor time of the group in build A against the sum of the
times of its members in build B (same conditions), by family of the members.

  groupgain.py <MERGED.txt of A> <log A> <log B> [<prefix>]
"""
import collections, re, sys

LINE = re.compile(r"^(\S+)\s+([0-9.]+) s(?:\s+([0-9.na]+) GB\s+([0-9.na]+) cpu)?")


def load(f):
    out = {}
    for l in open(f):
        m = LINE.match(l)
        if m and m.group(4):
            out[m.group(1)] = (float(m.group(4)), float(m.group(3)))
    return out


groups = {}
for l in open(sys.argv[1]):
    a = l.rstrip("\n").split("\t")
    groups[a[0]] = a[2].split()
A, B = load(sys.argv[2]), load(sys.argv[3])
pre = sys.argv[4] if len(sys.argv) > 4 else "ThomsonNegative."
fam = collections.defaultdict(lambda: [0, 0, 0.0, 0.0, 0.0, 0.0])   # groups, members, cpu A, cpu B, max GB A, sum GB B
for g, ms in groups.items():
    if not g.startswith(pre) or g not in A or not all(m in B for m in ms):
        continue
    kinds = sorted(set(re.sub(r"\d+", "N", m.split(".")[-1]) for m in ms))
    k = re.sub(r"\d+", "N", ".".join(ms[0].split(".")[:-1])) + ": " + "+".join(kinds)[:60]
    f = fam[k]
    f[0] += 1; f[1] += len(ms); f[2] += A[g][0]; f[3] += sum(B[m][0] for m in ms)
    f[4] = max(f[4], A[g][1]); f[5] = max(f[5], sum(B[m][1] for m in ms))
tot = [0, 0, 0.0, 0.0]
print("groups members  cpu A  cpu B   A/B  maxGB_A  family: kinds of members")
for k, f in sorted(fam.items(), key=lambda kv: -(kv[1][2] - kv[1][3])):
    print("%5d %6d %7.0f %7.0f %5.2f %6.1f  %s" % (f[0], f[1], f[2], f[3], f[2] / f[3], f[4], k))
    for i in range(4):
        tot[i] += f[i]
print("total: %d groups, %d members, cpu A %.0f, B %.0f, A/B %.3f" % (tot[0], tot[1], tot[2], tot[3], tot[2] / tot[3]))
