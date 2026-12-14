#!/usr/bin/env python3
"""An exact model of the Lean definitions of the Gram map for the degree 12 (`d = 6`).

The blocks, in the order of `GramBlock 6` of the Lean proof: the moment blocks `F0 … F5` with the pivots
`[0, 3, 2, 1, 0, 0]`, and the scalar blocks `m0Plus, m0Sign, m0Standard, m1Even, m1Odd, mdetPlus, mdetStandard`
(`mdetSign` has dimension 0). The raw features are those of `SymmetricFinite/canonical.py` of the certificate
package of the published repository, which the Lean definitions mirror (`N_named_features.lean`).

`eval_block(b, p, C)` is the matrix `K` with `K[i][j] = eval p (gramKernel a 6 pivots b i j)`, where `C` are the
coefficients of the kernel features of the block at the height `a`: a feature is its raw feature minus a
combination of the pivot features that vanishes at all contact triples.
"""
import itertools, os, sys
from fractions import Fraction as F

PKG = os.environ.get("PKG8", "LeanCode/CertificatesLean/package")
for sub in ("", "SymmetricFinite", "Finite/kernel"):
    sys.path.insert(0, os.path.join(os.path.abspath(PKG), sub))
import canonical                                  # noqa: E402
from analytic_basis import moment_coefficients    # noqa: E402

D = int(os.environ.get("DEG", "12"))
d = D // 2
# the pivots of the Lean interfaces (`ThomsonCompact/Interface/D12 .. D18.lean`)
MOMENT_PIVOTS = {6: [0, 3, 2, 1, 0, 0], 7: [0, 1, 0, 1, 0, 0, 0], 8: [0, 1, 0, 1, 0, 0, 0, 0],
                 9: [0, 1, 0, 1, 0, 0, 0, 0, 0]}[d]
PERMS = list(itertools.permutations(range(3)))
# contact orbits: labels of the nodes A, B, C, D = 0, 1, 2, 3 (`contactRepresentative`)
ORBITS = [(0, 0, 1), (0, 2, 2), (0, 3, 3), (0, 2, 3), (1, 2, 3)]
CONTACT_LABELS = sorted({tuple(o[i] for i in s) for o in ORBITS for s in PERMS})


def pev(poly, x):
    """The value of a polynomial `{(i, j, k): c}` at the point `x`."""
    out = 0
    for (i, j, k), c in poly.items():
        out += c * x[0] ** i * x[1] ** j * x[2] ** k
    return out


def nodes(a, r2):
    return [a, 2 * a - 1, -a + (1 - a) / r2, -a - (1 - a) / r2]


X = canonical.X
ONE = canonical.ONE
EDGE = canonical.add(ONE, canonical.scale(F(-1), canonical.mul(X[0], X[0])))            # 1 - u^2
DET = canonical.add(canonical.add(ONE, canonical.scale(F(2), canonical.E3)),
                    canonical.scale(F(-1), canonical.add(canonical.add(canonical.mul(X[0], X[0]), canonical.mul(X[1], X[1])),
                                                         canonical.mul(X[2], X[2]))))


class Scalar:
    """A scalar block: raw features with one or two components, pivots, free rows, weight."""
    def __init__(self, name, comps, pivots, free, weight, third):
        self.name, self.comps, self.pivots, self.free, self.weight, self.third = name, comps, pivots, free, weight, third
        self.n = len(free)

    def contact_system(self, nd):
        """Rows: the contact triples (and the components); columns: all raw features."""
        rows = []
        for lab in CONTACT_LABELS:
            x = [nd[l] for l in lab]
            for comp in self.comps:
                rows.append([pev(q, x) for q in comp])
        return rows


def scalar_blocks():
    out = []
    for prefix, kind, dd, weight in (("m0", "s3", d, ONE), ("m1", "s2", d - 1, EDGE), ("mdet", "s3", d - 2, DET)):
        b = canonical.basis(kind, dd)
        if kind == "s3":
            out.append(Scalar(prefix + "Plus", [b["groups"][0]], b["pivots"][0], b["frees"][0], weight, False))
            out.append(Scalar(prefix + "Sign", [b["groups"][1]], b["pivots"][1], b["frees"][1], weight, False))
            out.append(Scalar(prefix + "Standard", [b["groups"][2], b["groups"][3]], b["pivots"][2], b["frees"][2], weight, True))
        else:
            out.append(Scalar(prefix + "Even", [b["groups"][0]], b["pivots"][0], b["frees"][0], weight, False))
            out.append(Scalar(prefix + "Odd", [b["groups"][1]], b["pivots"][1], b["frees"][1], weight, False))
    return [b for b in out if b.n]


SCALARS = scalar_blocks()
BLOCK_NAMES = ["F%d" % k for k in range(d)] + [b.name for b in SCALARS]
BLOCK_DIMS = [d - k for k in range(d)] + [b.n for b in SCALARS]


def kernel_q():
    """`kernelQPoly k` for `k < d`."""
    qb = canonical.add(X[2], canonical.scale(F(-1), canonical.mul(X[0], X[1])))
    aa = canonical.mul(canonical.add(ONE, canonical.scale(F(-1), canonical.mul(X[0], X[0]))),
                       canonical.add(ONE, canonical.scale(F(-1), canonical.mul(X[1], X[1]))))
    q = [ONE, qb]
    for _ in range(2, d):
        q.append(canonical.add(canonical.scale(F(2), canonical.mul(qb, q[-1])), canonical.scale(F(-1), canonical.mul(aa, q[-2]))))
    return q


KQ = kernel_q()


def kernel_s(k, i, j, x):
    """`eval x (kernelSPoly k i j)`: the average over the six permutations of the coordinates."""
    tot = 0
    for s in PERMS:
        y = [x[s[0]], x[s[1]], x[s[2]]]
        tot += y[0] ** i * y[1] ** j * pev(KQ[k], y)
    return tot / 6 if not isinstance(tot, int) else F(tot, 6)


def kernel_r(k, i, j, x):
    """`eval x (kernelRPoly k i j)`."""
    out = 6 * kernel_s(k, i, j, x)
    for c in range(3):
        out += kernel_s(k, i, j, [x[c], x[c], 1])
    if k == 0:
        out += F(1, 7)
    return out


def moment_p(k, i, a):
    out = 0
    for c in reversed(moment_coefficients(k, i)):
        out = out * a + c
    return out


def moment_ratio(k, a):
    """The row of the pivot of `momentKernelMatrix`: `-P[k, f] / P[k, p]` for the free rows `f`."""
    m = d - k + 1
    p = MOMENT_PIVOTS[k]
    return [-moment_p(k, f, a) / moment_p(k, p, a) for f in range(m) if f != p]


def eval_moment(k, x, ratio):
    """`K[i][j] = eval x (momentBilinearKernel a 6 pivots k i j)` for the free columns `i, j`."""
    m = d - k + 1
    p = MOMENT_PIVOTS[k]
    free = [f for f in range(m) if f != p]
    R = [[kernel_r(k, r, c, x) for c in range(m)] for r in range(m)]
    n = len(free)
    # column i of the nullspace matrix: e_{free i} + ratio_i e_p
    K = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            K[i][j] = (R[free[i]][free[j]] + ratio[i] * R[p][free[j]] + ratio[j] * R[free[i]][p] + ratio[i] * ratio[j] * R[p][p])
    return K


def features(b, x, C):
    """The values at `x` of the kernel features of the scalar block `b`, one list for each component.
    `C[f][v]` is the coefficient of the pivot feature `v` in the feature of the free row `f`."""
    out = []
    for comp in b.comps:
        raw = [pev(q, x) for q in comp]
        out.append([raw[fr] - sum(C[f][v] * raw[pv] for v, pv in enumerate(b.pivots)) for f, fr in enumerate(b.free)])
    return out


def eval_scalar(b, x, C):
    """`K[i][j] = eval x (scalarBilinearKernel b a 6 i j)`: the average over the permutations of
    `weight * (f0_i f0_j + (1/3) f1_i f1_j)` (the second term only for the standard blocks)."""
    n = b.n
    K = [[0] * n for _ in range(n)]
    for s in PERMS:
        y = [x[s[0]], x[s[1]], x[s[2]]]
        w = pev(b.weight, y)
        fs = features(b, y, C)
        for i in range(n):
            for j in range(n):
                v = fs[0][i] * fs[0][j]
                if b.third:
                    v += fs[1][i] * fs[1][j] / 3
                K[i][j] += w * v
    return [[v / 6 for v in row] for row in K]


def coefficients(b, a, r2, solve):
    """The coefficients `C[f][v]` at the height `a`: the kernel features vanish at all contact triples.
    `solve(M, Y)` returns the least squares solutions of `M c = y` for the columns of `Y`."""
    rows = b.contact_system(nodes(a, r2))
    M = [[row[pv] for pv in b.pivots] for row in rows]
    Y = [[row[fr] for fr in b.free] for row in rows]
    return solve(M, Y)
