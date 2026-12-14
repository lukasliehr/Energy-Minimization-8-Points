#!/usr/bin/env python3
"""Certificate generator for one cell of degree 12 in the factor form (pilot).

The certificate on the cell `s = s0 + h x`, `x in [-1, 1]`:
  * `L_b(x)`: lower triangular matrices of polynomials, one for each of the 13 Gram blocks; the Gram matrices
    are `W_b = L_b (I + Delta_b) L_b^T` with a correction `Delta` supported on 100 pivot entries;
  * 100 points `p`: the functionals are `f -> f(p) - f(0)`;
  * a polynomial left witness `C(x)` of the 100 x 100 system of the corrections.
All quantities are computed with mpmath at Chebyshev nodes and interpolated.

Usage: gen6.py <stage> ...   (environment: PKG8, WORK, GRIDDEN=8, NODES, PROCS)
  centres  s0 h            the analytic centres of the whole cell at the nodes -> CENFILE
  family   s0 h            the solution family at the nodes  -> WORK/fam.pkl
  fit      degL degC       the polynomials and the predicted margins -> WORK/cert.pkl
"""
import itertools, math, os, pickle, sys
from fractions import Fraction as F
from multiprocessing import Pool
import numpy as np, mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model6 as M
import cert6 as C6

mp.mp.prec = 320
WORK = os.environ.get("WORK", ".")
NODES = int(os.environ.get("NODES", "28"))
PROCS = int(os.environ.get("PROCS", "28"))
d = M.d
r2 = mp.sqrt(2)
NB = len(M.BLOCK_DIMS)
NMOM = d
# the left witness of the first version of the certificate (pivot units): only on request
V1WIT = bool(os.environ.get("V1WIT"))


def mpq(x):
    return mp.mpf(x.numerator) / x.denominator if isinstance(x, F) else mp.mpf(x)


# ------------------------------------------------------------------ exact values of the raw features
def raw_values(points):
    """For the origin and the points: the exact values needed by all blocks.
    scalar[b][pi] = list over the 6 permutations of (weight, [raw component 0], [raw component 1] or None)
    moment[pi]    = list of (factor, u, v, [q_k]) over the 4 base points and the 6 permutations"""
    allp = [(F(0), F(0), F(0))] + list(points)
    scalar = [[] for _ in M.SCALARS]
    moment = []
    for p in allp:
        for bi, b in enumerate(M.SCALARS):
            rows = []
            for s in M.PERMS:
                y = [p[s[0]], p[s[1]], p[s[2]]]
                rows.append((M.pev(b.weight, y), [M.pev(q, y) for q in b.comps[0]],
                             [M.pev(q, y) for q in b.comps[1]] if b.third else None))
            scalar[bi].append(rows)
        rows = []
        for pt, wt in [(list(p), 6)] + [([p[c], p[c], F(1)], 1) for c in range(3)]:
            for s in M.PERMS:
                y = [pt[s[0]], pt[s[1]], pt[s[2]]]
                qb = y[2] - y[0] * y[1]
                aa = (1 - y[0] * y[0]) * (1 - y[1] * y[1])
                q = [F(1), qb]
                for _ in range(2, d):
                    q.append(2 * qb * q[-1] - aa * q[-2])
                rows.append((F(wt, 6), y[0], y[1], q))
        moment.append(rows)
    return scalar, moment


def lstsq_mp(Mx, Y):
    A = mp.matrix(Mx); B = mp.matrix(Y)
    X = mp.lu_solve(A.T * A, A.T * B) if B.cols == 1 else (mp.inverse(A.T * A) * A.T) * B
    return [[X[v, f] for v in range(X.rows)] for f in range(X.cols)]


def kernel_data(s):
    """The height and the coefficients of all kernel features at the exponent `s`."""
    a = C6.root(s)
    ratios = [M.moment_ratio(k, a) for k in range(d)]
    coefs = [M.coefficients(b, a, r2, lstsq_mp) for b in M.SCALARS]
    return a, ratios, coefs


def feature_values(RAW, ratios, coefs):
    """The values of the kernel features: for the block `b` a list over the point-permutations of
    (factor, [f_i] , [f_i] or None) for the scalar blocks and (factor, [g_i(u)], [g_i(v)]) for the moment blocks."""
    scalar, moment = RAW
    out = []
    for k in range(d):
        m = d - k + 1; p = M.MOMENT_PIVOTS[k]; free = [i for i in range(m) if i != p]
        rows = []
        for pi in range(len(moment)):
            for (fac, u, v, q) in moment[pi]:
                c = fac * q[k]
                if c == 0:
                    rows.append(None)
                    continue
                pu = [mpq(u ** r) for r in range(m)]; pv = [mpq(v ** r) for r in range(m)]
                rows.append((mpq(c), [pu[f] + ratios[k][i] * pu[p] for i, f in enumerate(free)],
                             [pv[f] + ratios[k][i] * pv[p] for i, f in enumerate(free)]))
        out.append(rows)
    for bi, b in enumerate(M.SCALARS):
        rows = []
        Cf = coefs[bi]
        for pi in range(len(scalar[bi])):
            for (w, r0, r1) in scalar[bi][pi]:
                if w == 0:
                    rows.append(None)
                    continue
                def feat(raw):
                    rw = [mpq(x) for x in raw]
                    return [rw[fr] - mp.fsum(Cf[f][v] * rw[pv] for v, pv in enumerate(b.pivots)) for f, fr in enumerate(b.free)]
                rows.append((mpq(w) / 6, feat(r0), feat(r1) if r1 is not None else None))
        out.append(rows)
    return out


def per_point(bi):
    return 24 if bi < d else 6


def transformed(FV, Ls):
    """`phi = L^T f` for all blocks and point-permutations."""
    out = []
    for bi in range(NB):
        L = Ls[bi]; n = M.BLOCK_DIMS[bi]
        rows = []
        for row in FV[bi]:
            if row is None:
                rows.append(None); continue
            fac, f0, f1 = row
            def tr(f):
                return [mp.fsum(L[i][k] * f[i] for i in range(k, n)) for k in range(n)]
            rows.append((fac, tr(f0), tr(f1) if f1 is not None else None))
        out.append(rows)
    return out


def gamma(PH, bi, pi):
    """The symmetric matrix `Gamma_b(p)`: `<Gamma, V> = eval p (gramPoly (L V L^T))` (block `b`)."""
    n = M.BLOCK_DIMS[bi]
    G = [[mp.mpf(0)] * n for _ in range(n)]
    pp = per_point(bi)
    third = (bi >= d) and M.SCALARS[bi - d].third
    for row in PH[bi][pi * pp:(pi + 1) * pp]:
        if row is None:
            continue
        fac, a, b = row
        if bi < d:
            for i in range(n):
                fa = fac * a[i]
                for j in range(n):
                    G[i][j] += fa * b[j]
        else:
            for i in range(n):
                fa = fac * a[i]
                for j in range(n):
                    G[i][j] += fa * a[j]
            if third:
                for i in range(n):
                    fa = fac * b[i] / 3
                    for j in range(n):
                        G[i][j] += fa * b[j]
    if bi < d:
        G = [[(G[i][j] + G[j][i]) / 2 for j in range(n)] for i in range(n)]
    if bi == 0:
        # the constant 1/7 of `kernelRPoly 0`: `g_i(1) g_j(1) / 7`, the same at all points
        pass
    return G


def functionals(PH, npts, const0=None):
    """`Gm[p][b]` = `Gamma_b(p) - Gamma_b(0)` for the points `p = 1 .. npts`."""
    out = []
    zero = [gamma(PH, bi, 0) for bi in range(NB)]
    for pi in range(1, npts + 1):
        row = []
        for bi in range(NB):
            G = gamma(PH, bi, pi); n = M.BLOCK_DIMS[bi]
            row.append([[G[i][j] - zero[bi][i][j] for j in range(n)] for i in range(n)])
        out.append(row)
    return out


def rhs(s, a, points):
    hc = C6.hermite(s, a)
    out = []
    for p in points:
        v = mp.mpf(0)
        for j in range(1, M.D + 1):
            v += hc[j] * mpq(sum(x ** j for x in p))
        out.append(v / 3)
    return out, hc


def gram_rows(flat):
    """`A A^T` for the rows `flat` of mpmath numbers (exact integer product of fixed point numbers if flint is there)."""
    try:
        from flint import fmpz_mat
    except ImportError:
        A = mp.matrix(flat)
        return A * A.T
    P = mp.mp.prec + 80
    m, n = len(flat), len(flat[0])
    Ai = fmpz_mat(m, n, [int(mp.floor(mp.ldexp(v, P) + mp.mpf(1) / 2)) for row in flat for v in row])
    Hi = Ai * Ai.transpose()
    H = mp.matrix(m, m)
    for i in range(m):
        for j in range(m):
            H[i, j] = mp.ldexp(mp.mpf(int(Hi[i, j])), -2 * P)
    return H


def node_job(args):
    """One Chebyshev node: the solution `V = I + Delta` of minimal norm in the metric of `L0`
    (`L0 = None`: in the metric of the published family at the node)."""
    x, s0, h, points, L0 = args
    if L0 is None:
        L0 = C6.published_factors(os.environ["CELL"], x)
    RAW = raw_values(points)
    s = mp.mpf(s0) + mp.mpf(h) * x
    a, ratios, coefs = kernel_data(s)
    FV = feature_values(RAW, ratios, coefs)
    PH = transformed(FV, L0)
    Gm = functionals(PH, len(points))
    b, hc = rhs(s, a, points)
    r = [b[p] - mp.fsum(Gm[p][bi][i][i] for bi in range(NB) for i in range(M.BLOCK_DIMS[bi])) for p in range(len(points))]
    flat = [[Gm[p][bi][i][j] for bi in range(NB) for i in range(M.BLOCK_DIMS[bi]) for j in range(M.BLOCK_DIMS[bi])] for p in range(len(points))]
    H = gram_rows(flat)
    lam = mp.lu_solve(H, mp.matrix(r))
    ncol = len(flat[0])
    dl = [mp.fsum(flat[p][c] * lam[p] for p in range(len(points))) for c in range(ncol)]
    V = []; o = 0
    for bi in range(NB):
        n = M.BLOCK_DIMS[bi]
        V.append(mp.matrix(n, n))
        for i in range(n):
            for j in range(n):
                V[bi][i, j] = dl[o] + (1 if i == j else 0); o += 1
    Lx = []
    for bi in range(NB):
        n = M.BLOCK_DIMS[bi]
        Cb = mp.cholesky(V[bi])
        Lb = mp.matrix(L0[bi]) * Cb
        Lx.append([[Lb[i, j] for j in range(n)] for i in range(n)])
    return {"x": x, "s": s, "a": a, "ratios": ratios, "coefs": coefs, "L": Lx,
            "dmax": max(abs(v) for v in dl),
            "res": max(abs(mp.fsum(flat[p][c] * dl[c] for c in range(ncol)) - r[p]) for p in range(0, len(points), 7))}


def cheb_nodes(n):
    return [mp.cos(mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)]


def centre_job(args):
    """The analytic centre at one node (floating point), from the published family at the node."""
    x, s0, h = args
    s = mp.mpf(s0) + mp.mpf(h) * x
    a = C6.root(s)
    Lp = C6.published_factors(os.environ["CELL"], x)
    Ls = [np.array([[float(v) for v in row] for row in L]) for L in Lp]
    Ls, its, size = C6.centre_from(s, a, Ls, itmax=int(os.environ.get("CITMAX", "400")), tol=1e-11)
    return Ls, its, size


def stage_centres():
    """The analytic centres of the whole cell at the nodes (floating point) -> `CENFILE`, with the sizes of the
    Chebyshev coefficients of their path: the degree `DEGM` of the metric is the one where they reach the floor
    of the rounding errors of the centring."""
    s0, h = sys.argv[2], sys.argv[3]
    assert C6.SUBX0 == 0 and C6.SUBLAM == 1, "the centres are those of the whole cell"
    xs = cheb_nodes(NODES)
    with Pool(PROCS) as pool:
        cen = pool.map(centre_job, [(x, s0, h) for x in xs])
    print("analytic centres at the nodes: up to %d Newton steps, last steps up to %.1e" % (max(c[1] for c in cen), max(c[2] for c in cen)))
    xf = np.array([float(x) for x in xs])
    pickle.dump({"xs": xf, "cen": [c[0] for c in cen]}, open(os.environ["CENFILE"], "wb"))
    vals = np.concatenate([np.array([c[0][bi].reshape(-1) for c in cen]) for bi in range(NB)], axis=1)
    co = np.polynomial.chebyshev.chebfit(xf, vals, NODES - 1)
    print("Chebyshev coefficients of the path of the centres, largest entry by degree:")
    print(" ".join("%.1e" % v for v in np.abs(co).max(axis=1)))


def stage_family():
    s0, h = sys.argv[2], sys.argv[3]
    sel = pickle.load(open(os.path.join(WORK, "pipe2_%s.pkl" % s0), "rb"))
    points = sel["points"]
    L0 = [[[mp.mpf(float(v)) for v in row] for row in L] for L in sel["Ls"]]
    xs = cheb_nodes(NODES)
    start = os.environ.get("START", "sdp")
    metric = [L0] * len(xs)
    if start == "pub":
        metric = [None] * len(xs)
    elif start == "pubc":
        # the path of the analytic centres at the nodes (floating point), smoothed by a polynomial fit: the metric
        cenfile = os.environ.get("CENFILE")
        degm = int(os.environ.get("DEGM", "14"))
        if cenfile:
            # The centres of the whole cell at its nodes (computed once, kept in `CENFILE`), fitted in the variable
            # of the whole cell: the metric of every part is the same polynomial. The centres are known up to the
            # rounding errors of the centring (1e-4 for the degree 18), so the fit has a small degree: a metric of
            # a degree above the one of `L(x)` carries this noise into the family.
            if os.path.exists(cenfile):
                cd = pickle.load(open(cenfile, "rb"))
                print("analytic centres of the whole cell: %d nodes from %s" % (len(cd["xs"]), cenfile))
            else:
                assert C6.SUBX0 == 0 and C6.SUBLAM == 1, "CENFILE is written by a run on the whole cell"
                with Pool(PROCS) as pool:
                    cen = pool.map(centre_job, [(x, s0, h) for x in xs])
                print("analytic centres at the nodes: up to %d Newton steps, last steps up to %.1e" % (max(c[1] for c in cen), max(c[2] for c in cen)))
                cd = {"xs": np.array([float(x) for x in xs]), "cen": [c[0] for c in cen]}
                pickle.dump(cd, open(cenfile, "wb"))
            xc = np.array(cd["xs"])
            xw = np.array([float(C6.SUBX0) + float(C6.SUBLAM) * float(x) for x in xs])
            metric = [[] for _ in xs]
            worst = 0.0
            for bi in range(NB):
                n = M.BLOCK_DIMS[bi]
                vals = np.array([c[bi].reshape(-1) for c in cd["cen"]])
                co = np.polynomial.chebyshev.chebfit(xc, vals, degm)
                worst = max(worst, np.abs(np.polynomial.chebyshev.chebval(xc, co).T - vals).max())
                fit = np.polynomial.chebyshev.chebval(xw, co).T
                for k in range(len(xs)):
                    Lk = fit[k].reshape(n, n)
                    metric[k].append([[mp.mpf(float(Lk[i, j])) if j <= i else mp.mpf(0) for j in range(n)] for i in range(n)])
            print("polynomial metric of degree %d on the whole cell: max deviation from the centres %.2e" % (degm, worst))
        else:
            with Pool(PROCS) as pool:
                cen = pool.map(centre_job, [(x, s0, h) for x in xs])
            print("analytic centres at the nodes: up to %d Newton steps, last steps up to %.1e" % (max(c[1] for c in cen), max(c[2] for c in cen)))
            xf = np.array([float(x) for x in xs])
            metric = [[] for _ in xs]
            worst = 0.0
            for bi in range(NB):
                n = M.BLOCK_DIMS[bi]
                vals = np.array([c[0][bi].reshape(-1) for c in cen])                      # nodes x n^2
                co = np.polynomial.chebyshev.chebfit(xf, vals, degm)
                fit = np.polynomial.chebyshev.chebval(xf, co).T
                worst = max(worst, np.abs(fit - vals).max())
                for k in range(len(xs)):
                    Lk = fit[k].reshape(n, n)
                    metric[k].append([[mp.mpf(float(Lk[i, j])) if j <= i else mp.mpf(0) for j in range(n)] for i in range(n)])
            print("polynomial metric of degree %d: max deviation from the centres %.2e" % (degm, worst))
    with Pool(PROCS) as pool:
        res = pool.map(node_job, [(x, s0, h, points, metric[k]) for k, x in enumerate(xs)])
    print("nodes %d: max |Delta| %.3e, residual of the solve %.1e" % (NODES, float(max(r["dmax"] for r in res)), float(max(r["res"] for r in res))))
    pickle.dump({"s0": s0, "h": h, "points": points, "J": sel["J"], "L0": L0, "nodes": res}, open(os.path.join(WORK, "fam.pkl"), "wb"))


# ------------------------------------------------------------------ interpolation
def cheb_fit(xs, vals, deg):
    """Monomial coefficients of the polynomial of degree `deg` that is the truncated Chebyshev interpolant of the
    values at the Chebyshev nodes `xs` (`vals`: list of equal-length vectors)."""
    n = len(xs)
    m = len(vals[0])
    # Chebyshev coefficients c_j = (2 - [j = 0]) / n * sum_k v_k T_j(x_k)
    T = [[mp.cos(j * mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)] for j in range(deg + 1)]
    cc = [[(1 if j == 0 else 2) * mp.fsum(vals[k][e] * T[j][k] for k in range(n)) / n for e in range(m)] for j in range(deg + 1)]
    # Chebyshev -> monomial
    mono = [[mp.mpf(0)] * (deg + 1) for _ in range(deg + 1)]
    for j in range(deg + 1):
        if j == 0:
            mono[0][0] = mp.mpf(1)
        elif j == 1:
            mono[1][1] = mp.mpf(1)
        else:
            for i in range(deg + 1):
                mono[j][i] = (2 * mono[j - 1][i - 1] if i > 0 else 0) - mono[j - 2][i]
    out = []
    for e in range(m):
        out.append([mp.fsum(cc[j][e] * mono[j][i] for j in range(deg + 1)) for i in range(deg + 1)])
    return out


def pval(co, x):
    v = mp.mpf(0)
    for c in reversed(co):
        v = v * x + c
    return v


def dyadic(v, bits):
    return mp.floor(v * mp.mpf(2) ** bits + mp.mpf(1) / 2) / mp.mpf(2) ** bits


def second_job(args):
    x, s0, h, points, J, Lco, node = args
    RAW = raw_values(points)
    a, ratios, coefs = node["a"], node["ratios"], node["coefs"]
    FV = feature_values(RAW, ratios, coefs)
    Lx = []; o = 0
    for bi in range(NB):
        n = M.BLOCK_DIMS[bi]
        Lb = [[mp.mpf(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                Lb[i][j] = pval(Lco[o], x); o += 1
        Lx.append(Lb)
    PH = transformed(FV, Lx)
    Gm = functionals(PH, len(points))
    b, hc = rhs(node["s"], a, points)
    rho = [b[p] - mp.fsum(Gm[p][bi][i][i] for bi in range(NB) for i in range(M.BLOCK_DIMS[bi])) for p in range(len(points))]
    Mx = mp.matrix(len(points), len(J))
    for p in range(len(points)):
        for jj, (bi, i, j) in enumerate(J):
            Mx[p, jj] = Gm[p][bi][i][j] * (1 if i == j else 2)
    return {"x": x, "rho": rho, "M": Mx, "Minv": mp.inverse(Mx) if V1WIT else None,
            "dmin": min(Lx[bi][i][i] for bi in range(NB) for i in range(M.BLOCK_DIMS[bi]))}


def stage_fit():
    degL, degC = int(sys.argv[2]), int(sys.argv[3])
    bitsL = int(os.environ.get("BITSL", "200"))
    fam = pickle.load(open(os.path.join(WORK, "fam.pkl"), "rb"))
    nodes = fam["nodes"]; xs = [n["x"] for n in nodes]
    vals = [[n["L"][bi][i][j] for bi in range(NB) for i in range(M.BLOCK_DIMS[bi]) for j in range(i + 1)] for n in nodes]
    Lco = cheb_fit(xs, vals, degL)
    Lco = [[dyadic(c, bitsL) for c in co] for co in Lco]
    fiterr = max(abs(pval(Lco[e], x) - v[e]) for x, v in zip(xs, vals) for e in range(len(Lco)))
    print("L(x): %d polynomials of degree %d, max fit error at the nodes %.2e, max |coefficient| %.3e" %
          (len(Lco), degL, float(fiterr), float(max(abs(c) for co in Lco for c in co))))
    with Pool(PROCS) as pool:
        sec = pool.map(second_job, [(n["x"], fam["s0"], fam["h"], fam["points"], fam["J"], Lco, n) for n in nodes])
    print("residual of the Gram identity at the nodes: %.2e; min diagonal of L: %.2e" %
          (float(max(abs(v) for r in sec for v in r["rho"])), float(min(r["dmin"] for r in sec))))
    if not V1WIT:
        pickle.dump({"fam": {k_: fam[k_] for k_ in ("s0", "h", "points", "J")}, "Lco": Lco,
                     "nodes": [{k_: n[k_] for k_ in ("x", "s", "a", "ratios", "coefs")} for n in nodes]},
                    open(os.path.join(WORK, "cert.pkl"), "wb"))
        return
    nJ = len(fam["J"])
    inv = [[r["Minv"][i, j] for i in range(nJ) for j in range(nJ)] for r in sec]
    Cco = cheb_fit(xs, inv, degC)
    # the test matrix at the nodes
    worst = np.zeros((nJ, nJ)); cr = np.zeros(nJ)
    for r in sec:
        Cx = mp.matrix(nJ, nJ)
        for i in range(nJ):
            for j in range(nJ):
                Cx[i, j] = pval(Cco[i * nJ + j], r["x"])
        Sx = Cx * r["M"] - mp.eye(nJ)
        worst = np.maximum(worst, np.abs(np.array(Sx.tolist(), dtype=float)))
        cr = np.maximum(cr, np.abs(np.array((Cx * mp.matrix(r["rho"])).tolist(), dtype=float)).ravel())
    vals_, vecs = np.linalg.eig(worst + 1e-30)
    k = np.argmax(np.abs(vals_))
    v = np.abs(vecs[:, k].real)
    v = v / v.max()
    v = np.maximum(v, 1e-6)
    q = ((worst @ v) / v).max()
    delta = (cr / v).max() / (1 - q) if q < 1 else float("inf")
    pert = [np.zeros((n, n)) for n in M.BLOCK_DIMS]
    for jj, (bi, i, j) in enumerate(fam["J"]):
        pert[bi][i, j] += delta * v[jj]
        if i != j:
            pert[bi][j, i] += delta * v[jj]
    print("witness of degree %d: Perron root %.4f, scaled row sums up to %.4f; correction bound %.3e; "
          "row sums of the perturbation of the identity up to %.3e" % (degC, np.abs(vals_).max(), q, delta, max(p.sum(axis=1).max() for p in pert)))
    print("max |C| %.3e; scaling vector from %.2e to %.2e" % (float(max(abs(c) for co in Cco for c in co)), v.min(), v.max()))
    pickle.dump({"fam": {k_: fam[k_] for k_ in ("s0", "h", "points", "J")}, "Lco": Lco, "Cco": Cco, "v": v, "q": q, "delta": delta,
                 "nodes": [{k_: n[k_] for k_ in ("x", "s", "a", "ratios", "coefs")} for n in nodes]},
                open(os.path.join(WORK, "cert.pkl"), "wb"))


if __name__ == "__main__":
    {"family": stage_family, "fit": stage_fit, "centres": stage_centres}[sys.argv[1]]()
