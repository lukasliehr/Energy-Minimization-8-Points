#!/usr/bin/env python3
"""Certificate generator, version 2 (band directions).

The corrections are `W_b = L_b (I + sum_j c_j D_j) L_b^T` with directions that the kernel gets from few products:
  * moment blocks: symmetric units `E_ij + E_ji` (`E_ii` on the diagonal);
  * scalar blocks: `T_d = sum_k (E_{k+d,k} + E_{k,k+d})` (so `T_0 = 2 I`) and `H_e = sum_{i+k=e} E_ik`.

Usage: gen7.py <stage> ...   (environment as gen6.py; needs WORK/fam.pkl and WORK/cert.pkl of gen6.py)
  dirs              the matrix of all candidate directions at the nodes, selection of 100 -> WORK/dirs7.pkl
  fit degC          left witness of degree degC, predicted kernel test values           -> WORK/wit7.pkl
"""
import math, os, pickle, sys
from multiprocessing import Pool
import numpy as np, mpmath as mp, scipy.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model6 as M
import gen6 as G
import cert6 as C6

mp.mp.prec = 320
WORK = G.WORK
d = M.d
NB = G.NB
NR = C6.nr
EMAX = int(os.environ.get("EMAX", "8"))


def candidates():
    out = []
    for bi, n in enumerate(M.BLOCK_DIMS):
        if bi < d:
            out += [("U", bi, (i, j)) for i in range(n) for j in range(i, n)]
        else:
            out += [("T", bi, dd) for dd in range(n)] + [("H", bi, e) for e in range(2 * n - 1)]
    return out


def dmat(cand):
    """The entries `(i, j, value)` of the symmetric matrix of a direction."""
    kind, bi, par = cand
    n = M.BLOCK_DIMS[bi]
    if kind == "U":
        i, j = par
        return [(i, i, 1)] if i == j else [(i, j, 1), (j, i, 1)]
    if kind == "T":
        return [(k + par, k, 1) for k in range(n - par)] + [(k, k + par, 1) for k in range(n - par)]
    return [(i, par - i, 1) for i in range(n) if 0 <= par - i < n]


def lmats(Lco, x):
    Lx = []; o = 0
    for bi in range(NB):
        n = M.BLOCK_DIMS[bi]
        Lb = [[mp.mpf(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                Lb[i][j] = G.pval(Lco[o], x); o += 1
        Lx.append(Lb)
    return Lx


def dirs_job(args):
    x, points, Lco, node, cands = args
    RAW = G.raw_values(points)
    FV = G.feature_values(RAW, node["ratios"], node["coefs"])
    PH = G.transformed(FV, lmats(Lco, x))
    Gm = G.functionals(PH, len(points))
    b, _ = G.rhs(node["s"], node["a"], points)
    rho = [b[p] - mp.fsum(Gm[p][bi][i][i] for bi in range(NB) for i in range(M.BLOCK_DIMS[bi])) for p in range(len(points))]
    Mx = [[mp.fsum(Gm[p][c[1]][i][j] * v for (i, j, v) in dmat(c)) for c in cands] for p in range(len(points))]
    return {"x": x, "rho": rho, "M": Mx}


def stage_dirs():
    fam = pickle.load(open(os.path.join(WORK, "fam.pkl"), "rb"))
    cert = pickle.load(open(os.path.join(WORK, "cert.pkl"), "rb"))
    nodes = cert["nodes"]; points = fam["points"]; Lco = cert["Lco"]
    cands = candidates()
    with Pool(G.PROCS) as pool:
        res = pool.map(dirs_job, [(n["x"], points, Lco, n, cands) for n in nodes])
    kc = min(range(len(nodes)), key=lambda k: abs(nodes[k]["x"]))
    M0 = np.array([[float(v) for v in row] for row in res[kc]["M"]])
    Vt = np.linalg.svd(M0, full_matrices=False)[2][:NR]
    mode = os.environ.get("FORCE", "all")
    if os.environ.get("DIRSEL") == "eq":
        # selection on the columns scaled to the norm 1 (the right singular vectors of `M0` are noise in double
        # precision when its singular values span more than 16 orders: degree 18)
        cn = np.linalg.norm(M0, axis=0); cn[cn == 0] = 1.0
        Me = M0 / cn[None, :]
        forced = [] if mode == "none" else [u for u, c in enumerate(cands) if (c[0] == "U" and (mode == "all" or c[2][0] == c[2][1])) or (c[0] == "T" and c[2] == 0)]
        rest = [u for u in range(len(cands)) if u not in forced]
        Vp = Me[:, rest]
        if forced:
            Q, Rf = np.linalg.qr(Me[:, forced])
            print("forced directions %d: smallest diagonal entry of R %.2e" % (len(forced), np.abs(np.diag(Rf)).min()))
            Vp = Vp - Q @ (Q.T @ Vp); Vp = Vp - Q @ (Q.T @ Vp)
        _, _, pc = sl.qr(Vp, pivoting=True, mode="economic")
        J = forced + [rest[i] for i in pc[:NR - len(forced)]]
    elif mode == "none":
        _, _, pc = sl.qr(Vt, pivoting=True, mode="economic")
        import pipe2 as P2
        J = P2.maxvol(Vt, list(pc[:NR]))
    else:
        # forced: the diagonal units (or all units) of the moment blocks and T_0 of the scalar blocks
        forced = [u for u, c in enumerate(cands) if (c[0] == "U" and (mode == "all" or c[2][0] == c[2][1])) or (c[0] == "T" and c[2] == 0)]
        rest = [u for u in range(len(cands)) if u not in forced]
        Q, _ = np.linalg.qr(Vt[:, forced])
        Vp = Vt[:, rest] - Q @ (Q.T @ Vt[:, rest])
        _, _, pc = sl.qr(Vp, pivoting=True, mode="economic")
        J = forced + [rest[i] for i in pc[:NR - len(forced)]]
    J = sorted(J, key=lambda u: (cands[u][1], cands[u][0] != "T", u))
    sv = np.linalg.svd(M0[:, J], compute_uv=False)
    by = {}
    for u in J:
        key = M.BLOCK_NAMES[cands[u][1]] + ":" + cands[u][0]
        by[key] = by.get(key, 0) + 1
    print("candidates %d; selected %d: cond %.3e; %s" % (len(cands), NR, sv[0] / sv[-1], by))
    print("residual of the Gram identity at the nodes: %.2e" % float(max(abs(v) for r in res for v in r["rho"])))
    pickle.dump({"dirs": [cands[u] for u in J], "points": points,
                 "nodes": [{"x": r["x"], "rho": r["rho"], "M": [[row[u] for u in J] for row in r["M"]]} for r in res]},
                open(os.path.join(WORK, "dirs7.pkl"), "wb"))


def inv_job(Mx):
    return mp.inverse(mp.matrix(Mx)).tolist()


def stage_fit():
    degC = int(sys.argv[2])
    D = pickle.load(open(os.path.join(WORK, "dirs7.pkl"), "rb"))
    nodes = D["nodes"]; xs = [n["x"] for n in nodes]; nJ = len(D["dirs"])
    with Pool(G.PROCS) as pool:
        invs = pool.map(inv_job, [n["M"] for n in nodes])
    Cco = G.cheb_fit(xs, [[r[i][j] for i in range(nJ) for j in range(nJ)] for r in invs], degC)
    # the polynomials M(x), rho(x) in the monomial basis (interpolation at all nodes)
    dM = len(xs) - 1
    Mco = G.cheb_fit(xs, [[n["M"][p][j] for p in range(nJ) for j in range(nJ)] for n in nodes], dM)
    Rco = G.cheb_fit(xs, [n["rho"] for n in nodes], dM)
    Mc = np.array([[float(c) for c in co] for co in Mco]).reshape(nJ, nJ, dM + 1)
    Cc = np.array([[float(c) for c in co] for co in Cco]).reshape(nJ, nJ, degC + 1)
    Rc = np.array([[float(c) for c in co] for co in Rco])
    # T(x) = C(x) M(x) - I coefficientwise; sup norm at the nodes for comparison
    Tc = np.zeros((nJ, nJ, dM + degC + 1))
    for k in range(degC + 1):
        Tc[:, :, k:k + dM + 1] += np.einsum("ip,pjl->ijl", Cc[:, :, k], Mc)
    Tc[np.arange(nJ), np.arange(nJ), 0] -= 1
    csum = np.abs(Tc).sum(axis=2)
    xf = np.array([float(x) for x in xs])
    pw = xf[:, None] ** np.arange(dM + degC + 1)[None, :]
    sup = np.abs(np.einsum("ijl,xl->xij", Tc, pw)).max(axis=0)
    def perron(Wm):
        vals, vecs = np.linalg.eig(Wm + 1e-30)
        k = np.argmax(np.abs(vals))
        v = np.abs(vecs[:, k].real); v = np.maximum(v / v.max(), 1e-9)
        return np.abs(vals).max(), v
    r_sup, _ = perron(sup); r_cs, v = perron(csum)
    # the same in the Chebyshev basis: `|p(x)| <= sum |a_j|` for `p = sum a_j T_j`
    import numpy.polynomial.chebyshev as npc
    P2C = np.array([np.pad(npc.poly2cheb(np.eye(dM + degC + 1)[k]), (0, dM + degC + 1))[:dM + degC + 1] for k in range(dM + degC + 1)])
    chsum = np.abs(Tc @ P2C).sum(axis=2)
    r_ch, vch = perron(chsum)
    ech = [min(EMAX, max(0, int(round(-math.log2(t))))) for t in vch]
    dch = np.array([2.0 ** -e for e in ech])
    ecc = np.zeros((nJ, dM + degC + 1))
    for k in range(degC + 1):
        ecc[:, k:k + dM + 1] += Cc[:, :, k] @ Rc
    Ech = (np.abs(ecc @ P2C).sum(axis=1) / dch).max()
    qch = ((chsum @ dch) / dch).max()
    print("Chebyshev sums: Perron root %.4f; with the scaling q = %.4f, E = 2^%.1f, 2 n E / (1 - q) = %.3e" %
          (r_ch, qch, math.log2(Ech), 2 * nJ * Ech / (1 - qch) if qch < 1 else float("inf")))
    es = [min(EMAX, max(0, int(round(-math.log2(t))))) for t in v]
    dsc = np.array([2.0 ** -e for e in es])
    q = ((csum @ dsc) / dsc).max()
    ec = np.zeros((nJ, dM + degC + 1))
    for k in range(degC + 1):
        ec[:, k:k + dM + 1] += Cc[:, :, k] @ Rc
    E = (np.abs(ec).sum(axis=1) / dsc).max()
    cn = (np.abs(Cc).sum(axis=(1, 2)) / dsc).max()
    print("witness of degree %d: Perron root of sup|C M - I| at the nodes %.4f, of the coefficient sums %.4f" % (degC, r_sup, r_cs))
    print("with the scaling 2^-e (e = %d .. %d): row sums of the coefficient sums q = %.4f; bound of C rho: E = 2^%.1f; "
          "2 n E / (1 - q) = %.3e; witness row norms up to 2^%.1f" % (min(es), max(es), q, math.log2(E), 2 * nJ * E / (1 - q) if q < 1 else float("inf"), math.log2(cn)))
    pickle.dump({"dirs": D["dirs"], "points": D["points"], "Cco": Cco, "es": es, "q": q, "E": E},
                open(os.path.join(WORK, "wit7.pkl"), "wb"))


if __name__ == "__main__":
    {"dirs": stage_dirs, "fit": stage_fit}[sys.argv[1]]()
