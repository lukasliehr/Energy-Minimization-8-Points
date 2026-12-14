#!/usr/bin/env python3
"""Numerical study of the pilot certificate in the form that the Lean checker uses.

Functionals: `f -> f(p) - f(0)` for rational points `p` (sorted triples of multiples of 1/GRIDDEN in [-1, 1]).
Unknowns: the entries `W_b[i][j]`, `i <= j`, of the Gram matrices in the coordinates of the Lean definitions.
The exact tables `K_b[m][n](p)` of the raw kernels are computed with fractions (`model6`), the matrices of the
kernel features `N_b(a)` in floating point.

Usage: pipe.py <s-centre> <s-halfwidth> [fit-degree]        (environment: PKG8, GRIDDEN, WORK)
"""
import itertools, math, os, pickle, sys
import numpy as np, mpmath as mp
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model6 as M
import cert6 as C6

GRIDDEN = int(os.environ.get("GRIDDEN", "4"))
WORK = os.environ.get("WORK", ".")
r2 = mp.sqrt(2)
d = M.d


# the largest numerator of a coordinate (`GRIDHI > GRIDDEN`: points outside of the cube, for the degree 18)
GRIDHI = int(os.environ.get("GRIDHI", str(GRIDDEN)))


def candidates():
    g = [F(i, GRIDDEN) for i in range(-GRIDDEN, GRIDHI + 1)]
    return [p for p in itertools.combinations_with_replacement(g, 3) if any(p)]


# ---------------------------------------------------------------- exact raw tables
def raw_scalar(b, x):
    """`K[m][n] = (1/6) sum_perm w (r0_m r0_n + r1_m r1_n / 3)` at the point `x`, for all raw features."""
    nraw = len(b.comps[0])
    K = [[F(0)] * nraw for _ in range(nraw)]
    for s in M.PERMS:
        y = [x[s[0]], x[s[1]], x[s[2]]]
        w = M.pev(b.weight, y)
        for ci, comp in enumerate(b.comps):
            raw = [M.pev(q, y) for q in comp]
            ww = w / 3 if ci == 1 else w
            for m in range(nraw):
                wm = ww * raw[m]
                if wm:
                    row = K[m]
                    for n in range(m, nraw):
                        row[n] += wm * raw[n]
    return [[K[min(m, n)][max(m, n)] / 6 for n in range(nraw)] for m in range(nraw)]


def qvals(y):
    """`kernelQPoly k` at the point `y`, `k < d`."""
    qb = y[2] - y[0] * y[1]
    aa = (1 - y[0] * y[0]) * (1 - y[1] * y[1])
    q = [F(1), qb]
    for _ in range(2, d):
        q.append(2 * qb * q[-1] - aa * q[-2])
    return q


def raw_moment(x):
    """`R[k][i][j] = eval x (kernelRPoly k i j)`, `i, j <= d - k`."""
    out = []
    pts = [(list(x), 6)] + [([x[c], x[c], F(1)], 1) for c in range(3)]
    acc = [[[F(0)] * (d - k + 1) for _ in range(d - k + 1)] for k in range(d)]
    for pt, wt in pts:
        for s in M.PERMS:
            y = [pt[s[0]], pt[s[1]], pt[s[2]]]
            q = qvals(y)
            pw0 = [y[0] ** i for i in range(d + 1)]
            pw1 = [y[1] ** i for i in range(d + 1)]
            for k in range(d):
                c = F(wt, 6) * q[k]
                if c:
                    for i in range(d - k + 1):
                        ci = c * pw0[i]
                        for j in range(d - k + 1):
                            acc[k][i][j] += ci * pw1[j]
    acc[0] = [[v + F(1, 7) for v in row] for row in acc[0]]
    return acc


def _at(x):
    return [np.array(t, dtype=object) for t in raw_moment(x)] + [np.array(raw_scalar(b, x), dtype=object) for b in M.SCALARS]


def _tab(p):
    zero = _at((F(0), F(0), F(0)))
    return [(t - z).astype(float) for t, z in zip(_at(p), zero)]


def tables(points):
    """For every point the list of the raw tables of the blocks, as float arrays, minus the tables at 0.
    The tables depend on the degree only: they are kept in `TABDIR`."""
    fn = os.path.join(os.environ.get("TABDIR", WORK), "rawtab_d%d_g%d%s.pkl" % (M.D, GRIDDEN, "" if GRIDHI == GRIDDEN else "_h%d" % GRIDHI))
    if os.path.exists(fn):
        return pickle.load(open(fn, "rb"))
    from multiprocessing import Pool
    with Pool(int(os.environ.get("PROCS", "28"))) as pool:
        tabs = pool.map(_tab, points, chunksize=4)
    out = dict(zip(points, tabs))
    pickle.dump(out, open(fn + ".tmp%d" % os.getpid(), "wb"))
    os.replace(fn + ".tmp%d" % os.getpid(), fn)
    return out


# ---------------------------------------------------------------- the matrices of the kernel features
def lstsq_mp(Mx, Y):
    A = mp.matrix(Mx); B = mp.matrix(Y)
    X = (mp.inverse(A.T * A) * A.T) * B
    return [[X[v, f] for v in range(X.rows)] for f in range(X.cols)]


def nmats(a):
    """`N_b(a)`: rows raw features, columns free features, as float arrays (computed with mpmath)."""
    out = []
    for k in range(d):
        m = d - k + 1; p = M.MOMENT_PIVOTS[k]; free = [i for i in range(m) if i != p]
        ratio = M.moment_ratio(k, a)
        B = np.zeros((m, len(free)))
        for j, f in enumerate(free):
            B[f, j] = 1.0
            B[p, j] = float(ratio[j])
        out.append(B)
    for b in M.SCALARS:
        Cf = M.coefficients(b, a, r2, lstsq_mp)
        nraw = len(b.comps[0])
        B = np.zeros((nraw, b.n))
        for f, fr in enumerate(b.free):
            B[fr, f] = 1.0
            for v, pv in enumerate(b.pivots):
                B[pv, f] = -float(Cf[f][v])
        out.append(B)
    return out


def unknowns():
    out = []
    for bi, n in enumerate(M.BLOCK_DIMS):
        for i in range(n):
            for j in range(i, n):
                out.append((bi, i, j))
    return out


UNK = unknowns()


def sysmat(Ns, TAB, points):
    """`A[p][u]`: the value of the functional `p` at the Gram polynomial of the unknown `u` (factor 2 off the diagonal)."""
    A = np.zeros((len(points), len(UNK)))
    for r, p in enumerate(points):
        col = 0
        for bi, n in enumerate(M.BLOCK_DIMS):
            K = Ns[bi].T @ TAB[p][bi] @ Ns[bi]
            for i in range(n):
                for j in range(i, n):
                    A[r, col] = K[i, j] if i == j else 2 * K[i, j]
                    col += 1
    return A


def rhs(s, a, points):
    hc = C6.hermite(s, a)
    out = []
    for p in points:
        v = mp.mpf(0)
        for j in range(1, M.D + 1):
            v += hc[j] * sum(mp.mpf(int(c.numerator)) / int(c.denominator) ** 1 for c in [x ** j for x in p])
        out.append(float(v / 3))
    return np.array(out)


def wvec(Ws):
    return np.array([Ws[bi][i, j] for (bi, i, j) in UNK])


def wmat(w):
    out = [np.zeros((n, n)) for n in M.BLOCK_DIMS]
    for v, (bi, i, j) in zip(w, UNK):
        out[bi][i, j] = out[bi][j, i] = v
    return out


def main():
    sc, sh = float(sys.argv[1]), float(sys.argv[2])
    deg = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    cand = candidates()
    TAB = tables(cand)
    print("candidate points: %d (denominator %d); unknowns %d" % (len(cand), GRIDDEN, len(UNK)))
    a0, Ls, status, its, size = C6.centre(sc)
    W0 = [L @ L.T for L in Ls]
    N0 = nmats(a0)
    Aall = sysmat(N0, TAB, cand)
    ball = rhs(sc, a0, cand)
    w0 = wvec(W0)
    print("centre: SDP %s, residual of the evaluation equations at all candidates: %.2e (rhs up to %.2e)" %
          (status, np.abs(Aall @ w0 - ball).max(), np.abs(ball).max()))
    print("rank of the evaluation map on the candidates: singular values", np.linalg.svd(Aall, compute_uv=False)[[0, 97, 98, 99, 100 if len(cand) > 100 else 99]])
    # metric scaling of the unknowns: sqrt(W_ii W_jj)
    dsc = np.array([math.sqrt(W0[bi][i, i] * W0[bi][j, j]) for (bi, i, j) in UNK])
    import scipy.linalg as sl
    # points: pivoted QR on the rows
    As = Aall * dsc[None, :]
    _, _, prow = sl.qr(As.T, pivoting=True, mode="economic")
    pts = [cand[i] for i in prow[:100]]
    A0 = Aall[prow[:100]]
    b0 = ball[prow[:100]]
    for label, allowed in (("all blocks", None), ("moment, sign and plus blocks", {0, 1, 2, 3, 4, 5, 6, 7, 11})):
        cols = [u for u, (bi, i, j) in enumerate(UNK) if allowed is None or bi in allowed]
        Q, R, pc = sl.qr((A0 * dsc[None, :])[:, cols], pivoting=True, mode="economic")
        J = [cols[i] for i in pc[:100]]
        MJ = A0[:, J] * dsc[J][None, :]
        sv = np.linalg.svd(MJ, compute_uv=False)
        print("pivot unknowns (%s): cond %.3e; by block: %s" % (label, sv[0] / sv[-1],
              {M.BLOCK_NAMES[b]: sum(1 for u in J if UNK[u][0] == b) for b in sorted({UNK[u][0] for u in J})}))
        Cw = np.linalg.inv(MJ)
        # the variation over the cell
        worst = np.zeros((100, 100)); corr = np.zeros(100)
        fam = []
        xs = [math.cos(math.pi * (2 * k + 1) / 18) for k in range(9)]
        for x in xs:
            s = sc + sh * x
            a = C6.root(s)
            Nx = nmats(a)
            Ax = sysmat(Nx, TAB, pts)
            bx = rhs(s, a, pts)
            worst = np.maximum(worst, np.abs(Cw @ (Ax[:, J] * dsc[J][None, :]) - np.eye(100)))
            fam.append((x, Ax, bx))
        ev = np.linalg.eigvals(worst)
        print("  sup over the cell of |C M(x) - I|: max row sum %.3f, Perron root %.3f" % (worst.sum(axis=1).max(), np.abs(ev).max()))
        # Perron scaling
        vals, vecs = np.linalg.eig(worst + 1e-9)
        v = np.abs(vecs[:, np.argmax(np.abs(vals))].real)
        print("  with the scaling by the Perron vector: max row sum %.3f" % ((worst @ v) / v).max())
        if allowed is None:
            keep = (J, dsc, Cw, v, fam)
    # the solution family in the metric (minimal change of L^-1 W L^-T), and its fit
    J, dsc, Cw, v, fam = keep
    sols = []
    Linv = [np.linalg.inv(L) for L in Ls]
    for x, Ax, bx in fam:
        # unknowns in the metric: W = L V L^T, minimal Frobenius norm of V - I
        cols = []
        for (bi, i, j) in UNK:
            E = np.zeros((M.BLOCK_DIMS[bi],) * 2); E[i, j] = E[j, i] = 1.0 if i != j else 1.0
            if i != j:
                E = E / math.sqrt(2)
            cols.append(wvec([Ls[bi] @ E @ Ls[bi].T if b == bi else np.zeros((n, n)) for b, n in enumerate(M.BLOCK_DIMS)]))
        Tm = np.array(cols).T if not sols else Tm_cache[0]
        if not sols:
            Tm_cache = [Tm]
        dv = np.linalg.lstsq(Ax @ Tm, bx - Ax @ w0, rcond=None)[0]
        sols.append(w0 + Tm @ dv)
    X = np.array([f[0] for f in fam])
    S = np.array(sols)
    for dg in (2, 3, 4):
        co = np.polynomial.polynomial.polyfit(X, S, dg)
        err = np.abs(np.polynomial.polynomial.polyval(X, co).T - S)
        res = 0.0; cmax = 0.0
        for k, (x, Ax, bx) in enumerate(fam):
            wfit = np.polynomial.polynomial.polyval(x, co)
            rho = bx - Ax @ wfit
            cc = Cw @ rho
            res = max(res, np.abs(rho).max()); cmax = max(cmax, np.abs(cc / v).max() if False else np.abs(cc).max())
        print("fit of degree %d: max error %.2e; residual %.2e; pivot correction (scaled unknowns) up to %.2e" % (dg, err.max(), res, cmax))
    pickle.dump({"points": pts, "J": J, "dsc": dsc, "a0": a0, "Ls": Ls}, open(os.path.join(WORK, "pipe_%s.pkl" % sys.argv[1]), "wb"))


if __name__ == "__main__":
    main()
