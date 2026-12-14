#!/usr/bin/env python3
"""The formulation by evaluations at integer points, for the cell `s in [sc - sh, sc + sh]` (floating point).

Rows: the functionals `f -> f(p) - f(0)` for integer points `p`. Columns: the entries of the symmetric matrices.
The script selects 100 points and 100 entries ("pivot unknowns"), and measures the matrix of the system of the
correction over the cell.
"""
import os, sys, math, itertools, pickle
import numpy as np, mpmath as mp, scipy.linalg as sla
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model6 as M, cert6 as Cx
from fractions import Fraction as F

sc, sh = float(sys.argv[1]), float(sys.argv[2])
R = int(os.environ.get("PTS", "4"))
cand = [p for p in itertools.combinations_with_replacement(range(-R, R + 1), 3) if p != (0, 0, 0)]
print(f"cell [{sc - sh}, {sc + sh}], {len(cand)} candidate points with coordinates in [-{R}, {R}]")


def lsq(Mx, Y):
    A = mp.matrix(Mx); B = mp.matrix(Y)
    return ((mp.inverse(A.T * A) * A.T) * B).T.tolist()


# exact raw kernels at the points: Kraw[b][p] for the scalar blocks (all raw features), R for the moment blocks
def raw_scalar(b, x):
    n = len(b.comps[0])
    K = [[F(0)] * n for _ in range(n)]
    for s in M.PERMS:
        y = [x[s[0]], x[s[1]], x[s[2]]]
        w = M.pev(b.weight, y)
        raws = [[M.pev(q, y) for q in comp] for comp in b.comps]
        for i in range(n):
            for j in range(i, n):
                v = raws[0][i] * raws[0][j]
                if b.third:
                    v += raws[1][i] * raws[1][j] / 3
                K[i][j] += w * v
    for i in range(n):
        for j in range(i, n):
            K[i][j] /= 6; K[j][i] = K[i][j]
    return K


cache = os.environ.get("RAWCACHE", "/tmp/raw6.pkl")
if os.path.exists(cache):
    KR, KM = pickle.load(open(cache, "rb"))
else:
    pts = [(0, 0, 0)] + cand
    KR = {(bi, p): raw_scalar(b, [F(v) for v in p]) for bi, b in enumerate(M.SCALARS) for p in pts}
    KM = {(k, p): [[M.kernel_r(k, r, c, [F(v) for v in p]) for c in range(M.d - k + 1)] for r in range(M.d - k + 1)] for k in range(M.d) for p in pts}
    pickle.dump((KR, KM), open(cache, "wb"))
mx = max(abs(v) for K in KR.values() for row in K for v in row)
print(f"raw kernels: largest absolute value {float(mx):.3e}, largest denominator {max(v.denominator for K in KR.values() for row in K for v in row)}")


def bmats(a):
    """The matrices `B` (all raw features x free features) at the height `a`, as float arrays."""
    out = []
    for k in range(M.d):
        m = M.d - k + 1; p = M.MOMENT_PIVOTS[k]; free = [f for f in range(m) if f != p]
        ratio = M.moment_ratio(k, a)
        B = np.zeros((m, len(free)))
        for j, f in enumerate(free):
            B[f, j] = 1.0; B[p, j] = float(ratio[j])
        out.append(B)
    for b in M.SCALARS:
        C = M.coefficients(b, a, Cx.r2, lsq)
        B = np.zeros((len(b.comps[0]), b.n))
        for f, fr in enumerate(b.free):
            B[fr, f] = 1.0
            for v, pv in enumerate(b.pivots):
                B[pv, f] = -float(C[f][v])
        out.append(B)
    return out


def tofl(K):
    return np.array([[float(v) for v in row] for row in K])


KRf = {key: tofl(K) for key, K in KR.items()}
KMf = {key: tofl(K) for key, K in KM.items()}


def eval_map(a, points):
    """Rows: `f(p) - f(0)` for the points; columns: the entries of the blocks (scaled vectorization)."""
    Bs = bmats(a)
    rows = []
    for p in points:
        row = []
        for bi in range(len(M.BLOCK_DIMS)):
            if bi < M.d:
                K = Bs[bi].T @ (KMf[bi, p] - KMf[bi, (0, 0, 0)]) @ Bs[bi]
            else:
                K = Bs[bi].T @ (KRf[bi - M.d, p] - KRf[bi - M.d, (0, 0, 0)]) @ Bs[bi]
            n = K.shape[0]
            for j in range(n):
                for i in range(j + 1):
                    row.append(K[i, j] if i == j else math.sqrt(2) * K[i, j])
        rows.append(row)
    return np.array(rows)


def target_vals(s, a, points):
    hc = Cx.hermite(s, a)
    return np.array([float(sum(hc[j] * (mp.mpf(p[0]) ** j + mp.mpf(p[1]) ** j + mp.mpf(p[2]) ** j) for j in range(1, M.D + 1)) / 3) for p in points])


a0, Ls, status, its, size = Cx.centre(sc)
print(f"centre: a = {float(a0):.10f}; SDP {status}; {its} Newton steps, last {size:.1e}")
E0 = eval_map(a0, cand)                      # 164 x 827
t0 = target_vals(sc, a0, cand)
Et = Cx.transform(E0, Ls)                   # in the metric of the centre: the solution is the identity
e = Cx.vec_identity()
rowscale = 1.0 / np.abs(Et).max(axis=1)
print(f"identity check at the centre: max |E vec(I) - t| / |t| over the candidate points = {np.max(np.abs(Et @ e - t0) / np.abs(t0)):.2e}")
sv = np.linalg.svd(Et * rowscale[:, None], compute_uv=False)
print(f"rank of the evaluation map on the candidate points: singular values {sv[0]:.2e} ... {sv[99]:.2e} | {sv[100]:.2e}")
# choose 100 points (pivoted QR on the rows), then 100 unknowns (pivoted QR on the columns)
Q, Rr, piv = sla.qr((Et * rowscale[:, None]).T, pivoting=True)
rows = np.sort(piv[:100])
points = [cand[i] for i in rows]
Ep = Et[rows] * rowscale[rows, None]
Q, Rr, pivc = sla.qr(Ep, pivoting=True)
J = np.sort(pivc[:100])
M0 = Ep[:, J]
P0 = np.linalg.inv(M0)
print(f"selected points: largest coordinate {max(max(abs(v) for v in p) for p in points)}; system: cond {np.linalg.cond(M0):.2e}, norm of the inverse {np.linalg.norm(P0, 2):.2e}")
for x in (-1.0, 1.0):
    s = sc + sh * x; a = Cx.root(s)
    Ex = Cx.transform(eval_map(a, points), Ls) * rowscale[rows, None]
    E = P0 @ Ex[:, J] - np.eye(100)
    print(f"  x = {x:+.0f}: |P M(x) - I|: inf-norm {np.abs(E).sum(axis=1).max():.3e}, Perron root of the absolute values {np.abs(np.linalg.eigvals(np.abs(E))).max():.3e}, spectral radius {np.abs(np.linalg.eigvals(E)).max():.3e}")
    res = target_vals(s, a, points) * rowscale[rows] - Ex @ e
    cpiv = np.zeros(len(e)); cpiv[J] = np.linalg.solve(Ex[:, J], res)
    print(f"           pivot correction of the centre solution: spectral norm per block at most {max(Cx.spec_all(cpiv)):.3e}")
pickle.dump(dict(points=points, J=J.tolist(), Ls=Ls, a0=a0, rows=rows.tolist()), open(os.environ.get("OUT", "/tmp/explore2.pkl"), "wb"))
blk = []
off = 0
for name, n in Cx.SHAPES:
    k = n * (n + 1) // 2
    blk.append((name, int(((J >= off) & (J < off + k)).sum()))); off += k
print("pivot unknowns per block:", blk)
