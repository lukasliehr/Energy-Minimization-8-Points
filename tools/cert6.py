#!/usr/bin/env python3
"""Floating-point tools for a certificate of one cell of degree 12: the centre solution.

The functions are those of `tools/exp_cell.py`, as a module: the coefficient map in the retained invariant
coordinates (tensors of the package), the target, a semidefinite program and the analytic centre.
"""
import math, os, sys
import numpy as np, mpmath as mp
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model6 as M
import invariant_quotient, invariant_raw, kernels, canonical

mp.mp.prec = 400
r2 = mp.sqrt(2)
D, d = M.D, M.d
# the profile in the order of the Lean proof: multiplicities of the nodes -1, D, B, C, A
PROFILE = tuple(int(v) for v in os.environ.get("PROFILE", "5,2,2,2,2").split(","))
assert sum(PROFILE) == D + 1, "profile and degree do not fit"
# a sub-cell `x = SUBX0 + SUBLAM y`, `y in [-1, 1]`, of the cell (for the published family)
SUBX0 = F(os.environ.get("SUBX0", "0"))
SUBLAM = F(os.environ.get("SUBLAM", "1"))
# Riesz-balanced targets: the multiplier `(s/c) (3/2)^((s-c)/2)` (`balancedMultiplier c s`), `CR = 0`: none
CR = int(os.environ.get("CR", "0"))
TAGS = invariant_quotient.coordinate_tags(D)
nr = len(TAGS)


def Fsa(s, a):
    q = 1 + s / 2
    dA, dB = 2 * (1 - a), 4 * (1 - a)
    dC, dD = 2 - r2 + (2 + r2) * a, 2 + r2 + (2 - r2) * a
    return 16 * dA ** (-q) + 16 * dB ** (-q) - 8 * (2 + r2) * dC ** (-q) - 8 * (2 - r2) * dD ** (-q)


def root(s):
    return mp.findroot(lambda a: Fsa(mp.mpf(s), a), (mp.mpf("0.262"), mp.mpf("0.333")), solver="anderson", tol=mp.mpf(2) ** (-380))


def beta(s):
    s = mp.mpf(s)
    return (s / CR) * mp.mpf(3) ** ((s - CR) / 2) / mp.mpf(2) ** ((s - CR) / 2) if CR else mp.mpf(1)


def hermite(s, a, mult=None):
    """The coefficients of `beta` times the Hermite polynomial of `phi_s`: nodes A, B, C, D, -1 with multiplicities."""
    s = mp.mpf(s)
    if mult is None:
        mult = (PROFILE[4], PROFILE[2], PROFILE[3], PROFILE[1], PROFILE[0])
    nd = M.nodes(a, r2) + [mp.mpf(-1)]
    def phi(t, j):
        dd = 2 - 2 * t
        if j == 0:
            return (dd ** (-s / 2) - 1) / s
        c = mp.mpf(1)
        for i in range(1, j):
            c *= (s + 2 * i)
        return c * dd ** (-s / 2 - j)
    rows, rhs = [], []
    for t, m in zip(nd, mult):
        for j in range(m):
            rows.append([mp.ff(n, j) * t ** (n - j) if n >= j else mp.mpf(0) for n in range(D + 1)])
            rhs.append(phi(t, j))
    sol = mp.lu_solve(mp.matrix(rows), mp.matrix(rhs))
    b = beta(s)
    return mp.matrix([b * v for v in sol])


def target(s, a):
    hc = hermite(s, a)
    out = []
    for tag in TAGS:
        n = tag[0] + 2 * tag[1] + 3 * tag[2]
        c = invariant_raw.power_sum(n).get(tag, 0)
        out.append(float(hc[n] * mp.mpf(F(c).numerator) / F(c).denominator / 3))
    return np.array(out)


def fq(x):
    return mp.mpf(int(x.p)) / mp.mpf(int(x.q))


def evalR(r, a):
    def pe(p):
        v = mp.mpf(0)
        for i in reversed(range(len(p))):
            v = v * a + fq(p[i])
        return v
    return (pe(r.p) + r2 * pe(r.q)) / pe(r.d)


def bases(a):
    out = []
    for k in range(d):
        m = d - k + 1; p = M.MOMENT_PIVOTS[k]; free = [i for i in range(m) if i != p]
        ratio = M.moment_ratio(k, a)
        B = np.zeros((m, len(free)))
        for j, f in enumerate(free):
            B[f, j] = 1.0
            B[p, j] = float(ratio[j])
        out.append(B)
    for kind, dd in (("s3", d), ("s2", d - 1), ("s3", d - 2)):
        desc = canonical.basis(kind, dd)
        sym = kernels.symbolic_kernels(kind, dd)
        for g in range(3 if kind == "s3" else 2):
            if desc["frees"][g]:
                out.append(np.array([[float(evalR(x, a)) for x in row] for row in sym[g]]))
    return out


def raws():
    out = [(dat["raw"].astype(float), dat["den"]) for dat in invariant_quotient.moment_data(d)]
    for kind, dd in (("s3", d), ("s2", d - 1), ("s3", d - 2)):
        desc = canonical.basis(kind, dd)
        for g, dat in enumerate(invariant_quotient.raw_symmetry(kind, dd, D)):
            if desc["frees"][g]:
                out.append((dat["raw"].astype(float), dat["den"]))
    return out


RAW = raws()
SHAPES = list(zip(M.BLOCK_NAMES, M.BLOCK_DIMS))


def coefficient_map(a):
    cols = []
    for B, (raw, den) in zip(bases(a), RAW):
        G = np.einsum("mi,rmn,nj->rij", B, raw, B) / den
        n = B.shape[1]
        for j in range(n):
            for i in range(j + 1):
                cols.append(G[:, i, j] if i == j else math.sqrt(2) * G[:, i, j])
    return np.array(cols).T


def unvec(w, shapes=SHAPES):
    out, off = [], 0
    for name, n in shapes:
        W = np.zeros((n, n))
        for j in range(n):
            for i in range(j + 1):
                v = w[off]; off += 1
                W[i, j] = W[j, i] = v if i == j else v / math.sqrt(2)
        out.append(W)
    return out


def vec(Ws):
    out = []
    for W in Ws:
        n = W.shape[0]
        for j in range(n):
            for i in range(j + 1):
                out.append(W[i, j] if i == j else math.sqrt(2) * W[i, j])
    return np.array(out)


def vec_identity():
    return vec([np.eye(n) for _, n in SHAPES])


def solve_sdp(A, b):
    import clarabel, scipy.sparse as sp
    nv = A.shape[1]
    rs = 1.0 / np.maximum(np.abs(A).max(axis=1), 1e-300)
    rows = [sp.hstack([sp.csc_matrix(A * rs[:, None]), sp.csc_matrix((A.shape[0], 1))])]
    rhs = [b * rs]; cones = [clarabel.ZeroConeT(A.shape[0])]; off = 0
    for name, n in SHAPES:
        k = n * (n + 1) // 2
        Eye = np.zeros(k); idx = 0
        for j in range(n):
            for i in range(j + 1):
                Eye[idx] = 1.0 if i == j else 0.0; idx += 1
        rows.append(sp.hstack([sp.csc_matrix((k, off)), -sp.identity(k, format="csc"), sp.csc_matrix((k, nv - off - k)), sp.csc_matrix(Eye[:, None])]))
        rhs.append(np.zeros(k)); cones.append(clarabel.PSDTriangleConeT(n)); off += k
    q = np.zeros(nv + 1); q[-1] = -1.0
    st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 400
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv + 1, nv + 1)), q, sp.vstack(rows, format="csc"), np.concatenate(rhs), cones, st).solve()
    return np.array(sol.x[:-1]), sol.x[-1], str(sol.status)


def transform(A, Ls):
    """The map in the coordinates `V = L^-1 W L^-T`."""
    cols, off = [], 0
    for (name, n), L in zip(SHAPES, Ls):
        k = n * (n + 1) // 2
        Ab = A[:, off:off + k]; off += k
        G = np.zeros((A.shape[0], n, n)); idx = 0
        for j in range(n):
            for i in range(j + 1):
                v = Ab[:, idx] if i == j else Ab[:, idx] / math.sqrt(2); idx += 1
                G[:, i, j] = v; G[:, j, i] = v
        H = np.einsum("ia,rij,jb->rab", L, G, L)
        for j in range(n):
            for i in range(j + 1):
                cols.append(H[:, i, j] if i == j else math.sqrt(2) * H[:, i, j])
    return np.array(cols).T


# ---------------------------------------------------------------- the published certificate as a start
_PUB = {}


def published(cell):
    """The Gram family of the published certificate of the cell (`AnalyticFinite/witnesses/<cell>.capd.xz`):
    `W_b(x) = sum_i b_i(x) F_i F_i^T / 4^fb + delta K K^T` with the Bernstein polynomials
    `b_i(x) = binom(n, i) (1 + x)^i (1 - x)^(n - i) / 2^n`. The blocks and their coordinates are those of
    `model6` (checked: orders, pivots; the identity holds up to the correction of the published proof).
    Returns (n, [(order, [integer matrices F_i F_i^T], fb, floor matrix as fractions)])."""
    if cell in _PUB:
        return _PUB[cell]
    sys.path.insert(0, os.path.join(os.path.abspath(M.PKG), "Finite/kernel"))
    import codec
    r = codec.load(os.path.join(os.path.abspath(M.PKG), "AnalyticFinite/witnesses/%s.capd.xz" % cell))
    assert r["degree"] == D and [int(p) for p in r["moment_pivots"]] == M.MOMENT_PIVOTS, "published witness: degree or pivots"
    assert [b["order"] for b in r["blocks"]] == M.BLOCK_DIMS, "published witness: block orders"
    assert [b["name"].lower().replace("_", "") for b in r["blocks"]] == [x.lower() for x in M.BLOCK_NAMES], "block names"
    deg = int(r["bernstein_degree"]); fb = int(r["factor_bits"]); mbits = int(r["metric_bits"]); fe = int(r["floor_exponent"])
    blocks = []
    for b in r["blocks"]:
        n = b["order"]
        K = [[F(0)] * n for _ in range(n)]
        for i in range(n):
            K[i][i] = F(2) ** int(b["K_diagonal_exponents"][i])
            for j in range(i):
                K[i][j] = F(int(b["K_strict_lower"][i][j]), 2 ** mbits)
        floor = [[F(2) ** fe * sum(K[i][k] * K[j][k] for k in range(min(i, j) + 1)) for j in range(n)] for i in range(n)]
        squares = []
        for packed in b["F"]:
            Fm = [[int(packed[i][j]) if j <= i else 0 for j in range(n)] for i in range(n)]
            squares.append([[sum(Fm[i][k] * Fm[j][k] for k in range(min(i, j) + 1)) for j in range(n)] for i in range(n)])
        blocks.append((n, squares, fb, floor))
    _PUB[cell] = (deg, blocks)
    return _PUB[cell]


def published_gram(cell, x):
    """The matrices `W_b(x)` of the published family, as mpmath matrices."""
    deg, blocks = published(cell)
    x = mp.mpf(SUBX0.numerator) / SUBX0.denominator + mp.mpf(SUBLAM.numerator) / SUBLAM.denominator * mp.mpf(x)
    bern = [mp.binomial(deg, i) * (1 + x) ** i * (1 - x) ** (deg - i) / mp.mpf(2) ** deg for i in range(deg + 1)]
    out = []
    for n, squares, fb, floor in blocks:
        W = mp.matrix(n, n)
        sc = mp.mpf(2) ** (-2 * fb)
        for i in range(n):
            for j in range(i + 1):
                v = mp.fsum(bern[t] * squares[t][i][j] for t in range(deg + 1)) * sc + mp.mpf(floor[i][j].numerator) / floor[i][j].denominator
                W[i, j] = v; W[j, i] = v
        out.append(W)
    return out


def published_factors(cell, x):
    """Cholesky factors of the published family at `x`, as lists of rows of mpmath numbers."""
    out = []
    for W in published_gram(cell, x):
        L = mp.cholesky(W); n = W.rows
        out.append([[L[i, j] for j in range(n)] for i in range(n)])
    return out


def spec_all(vv):
    return [np.abs(np.linalg.eigvalsh(Mx)).max() if Mx.shape[0] else 0.0 for Mx in unvec(vv)]


# cut-off of the singular values in the least squares of the centring (relative; default of numpy if not set)
RCOND = float(os.environ["RCOND"]) if os.environ.get("RCOND") else None
# stop the centring when the steps are below `CSTALL` and do not decrease any more (`CSTALL=0`: never)
CSTALL = float(os.environ.get("CSTALL", "1e-3"))


def centre_from(s, a0, Ls, itmax=300, tol=1e-10, rcond=RCOND):
    """Damped Newton iteration for the analytic centre of the feasible matrices at the exponent `s`, from the
    Cholesky factors `Ls` of positive definite matrices (which need not be feasible). The iteration stops at the
    level of the rounding errors (`CSTALL`: below this size, when the steps do not decrease any more). If it does
    not converge with the default cut-off of the singular values of the least squares (the system is badly
    conditioned for the large degrees), it starts again with the cut-off `1e-18`."""
    A0 = coefficient_map(a0); b0 = target(s, a0)
    rs = 1.0 / np.abs(A0).max(axis=1)
    e = vec_identity()
    size = float("inf"); hist = []; Ls0 = Ls
    for it in range(itmax):
        At = transform(A0, Ls) * rs[:, None]
        res = b0 * rs - At @ e
        lsq = np.linalg.lstsq(At, np.column_stack([At @ e, res]), rcond=rcond)[0]
        step = (e - lsq[:, 0]) + lsq[:, 1]
        size = max(spec_all(step))
        alpha = min(1.0, 0.5 / size) if size > 0 else 1.0
        Ls = [L @ np.linalg.cholesky(V) for L, V in zip(Ls, unvec(e + alpha * step))]
        if size < tol:
            break
        hist.append(size)
        if CSTALL and len(hist) > 8 and size < CSTALL and size > 0.7 * min(hist[-6:-1]):
            break
        if rcond is None and len(hist) > 60 and min(hist[-20:]) > 1e-2:
            return centre_from(s, a0, Ls0, itmax, tol, 1e-18)
    return Ls, it + 1, size


def centre(s):
    """The analytic centre of the feasible matrices at the exponent `s`: Cholesky factors `L` of the blocks.
    `START=sdp`: from the solution of a semidefinite program; `START=pub`: the factors of the published family at
    the centre of the cell (`CELL`), `START=pubc`: the analytic centre, from the published family."""
    a0 = root(s)
    start = os.environ.get("START", "sdp")
    if start in ("pub", "pubc"):
        Lp = published_factors(os.environ["CELL"], 0)
        Ls = [np.array([[float(v) for v in row] for row in L]) for L in Lp]
        if start == "pub":
            return a0, Ls, "published", 0, 0.0
        Ls, its, size = centre_from(s, a0, Ls)
        return a0, Ls, "published, centred", its, size
    A0 = coefficient_map(a0); b0 = target(s, a0)
    v, t, status = solve_sdp(A0, b0)
    Ls = [np.linalg.cholesky(V) for V in unvec(v)]
    Ls, its, size = centre_from(s, a0, Ls)
    return a0, Ls, status, its, size
