#!/usr/bin/env python3
"""Check the model of the Lean definitions against the coefficient tensors of the package (floating point).

    PKG8=<package> explore1.py

For a height `a` and random symmetric matrices `W`, the polynomial `gramPoly a 6 pivots W` is evaluated at
integer points in two ways: with `model6` (the kernels, as the Lean definitions state them) and with the
tensors of `SymmetricFinite/invariant_raw.py` in the coordinates `sigma, e2, e3`. The two must agree.
"""
import os, sys, math, random
import numpy as np, mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model6 as M
import invariant_raw
from fractions import Fraction as F

mp.mp.prec = 300
r2 = mp.sqrt(2)
a = mp.mpf("0.3140893678")


def solve(Mx, Y):
    A = mp.matrix(Mx); B = mp.matrix(Y)
    return ((mp.inverse(A.T * A) * A.T) * B).T.tolist()    # rows: free features


Cs = [M.coefficients(b, a, r2, solve) for b in M.SCALARS]
for b, C in zip(M.SCALARS, Cs):
    rows = b.contact_system(M.nodes(a, r2))
    worst = max(abs(row[fr] - sum(C[f][v] * row[pv] for v, pv in enumerate(b.pivots))) for row in rows for f, fr in enumerate(b.free))
    print(f"{b.name:14s} free {b.n:3d} pivots {len(b.pivots):3d}  largest value of a kernel feature at a contact triple: {mp.nstr(worst, 3)}")
ratios = [M.moment_ratio(k, a) for k in range(M.d)]

random.seed(1)
Ws = []
for n in M.BLOCK_DIMS:
    A0 = np.array([[random.uniform(-1, 1) for _ in range(n)] for _ in range(n)])
    Ws.append((A0 + A0.T) / 2)


def gram_model(x):
    tot = mp.mpf(0)
    for k in range(M.d):
        K = M.eval_moment(k, x, ratios[k])
        tot += sum(mp.mpf(float(Ws[k][i, j])) * K[i][j] for i in range(len(K)) for j in range(len(K)))
    for bi, (b, C) in enumerate(zip(M.SCALARS, Cs)):
        K = M.eval_scalar(b, [mp.mpf(v) for v in x], C)
        W = Ws[M.d + bi]
        tot += sum(mp.mpf(float(W[i, j])) * K[i][j] for i in range(b.n) for j in range(b.n))
    return tot


def gram_tensor(x):
    """The same polynomial from the tensors in invariant coordinates and the bases with the pivot rows."""
    tags = invariant_raw.invariant_tags(M.D)
    sg, e2, e3 = sum(x), x[0] * x[1] + x[0] * x[2] + x[1] * x[2], x[0] * x[1] * x[2]
    mono = [mp.mpf(sg) ** i * mp.mpf(e2) ** j * mp.mpf(e3) ** k for i, j, k in tags]
    tot = mp.mpf(0)
    datas = invariant_raw.moment_data(M.d)
    for k in range(M.d):
        m = M.d - k + 1; p = M.MOMENT_PIVOTS[k]; free = [f for f in range(m) if f != p]
        B = np.zeros((m, len(free)), dtype=object)
        for j, f in enumerate(free):
            B[f, j] = mp.mpf(1); B[p, j] = ratios[k][j]
        full = B @ np.array([[mp.mpf(float(v)) for v in row] for row in Ws[k]], dtype=object) @ B.T
        raw = datas[k]["raw"]
        for t in range(len(tags)):
            tot += mono[t] * sum(int(raw[t, i, j]) * full[i, j] for i in range(m) for j in range(m) if raw[t, i, j]) / datas[k]["den"]
    bi = 0
    for kind, dd in (("s3", M.d), ("s2", M.d - 1), ("s3", M.d - 2)):
        desc = M.canonical.basis(kind, dd)
        for g, dat in enumerate(invariant_raw.raw_symmetry(kind, dd, M.D)):
            if not desc["frees"][g]:
                continue
            b = M.SCALARS[bi]; C = Cs[bi]; W = Ws[M.d + bi]; bi += 1
            n_all = len(desc["tags"][g])
            B = np.zeros((n_all, b.n), dtype=object)
            for f, fr in enumerate(b.free):
                B[fr, f] = mp.mpf(1)
                for v, pv in enumerate(b.pivots):
                    B[pv, f] = -C[f][v]
            full = B @ np.array([[mp.mpf(float(v)) for v in row] for row in W], dtype=object) @ B.T
            raw = dat["raw"]
            for t in range(len(tags)):
                nz = np.nonzero(raw[t])
                tot += mono[t] * sum(int(raw[t, i, j]) * full[i, j] for i, j in zip(*nz)) / dat["den"]
    return tot


for x in [(0, 0, 0), (1, 0, 0), (1, -1, 2), (2, 1, -2), (3, -1, 1)]:
    g1, g2 = gram_model(x), gram_tensor(x)
    print(f"point {x}: model {mp.nstr(g1, 15)}   tensors {mp.nstr(g2, 15)}   difference {mp.nstr(abs(g1 - g2), 3)}")
