#!/usr/bin/env python3
"""Numerical study of the factor form of the certificate: `W(x) = L(x) (I + Delta) L(x)^T`.

Pivot directions `L (E_ij + E_ji) L^T`; functionals `f(p) - f(0)`; one constant left witness for the cell.
Usage: pipe2.py <s-centre> <s-halfwidth> [fit-degree]     (environment as for pipe.py)
"""
import math, os, pickle, sys
import numpy as np, scipy.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model6 as M, cert6 as C6, pipe as P

UNK = P.UNK
NB = len(M.BLOCK_DIMS)
NR = C6.nr
OFF = np.cumsum([0] + [n * (n + 1) // 2 for n in M.BLOCK_DIMS])


def tmat(Ls):
    """Columns: the plain vector of `L E L^T`, `E = E_ii` or `E_ij + E_ji`, for all `(b, i <= j)`."""
    T = np.zeros((len(UNK), len(UNK)))
    for u, (bi, i, j) in enumerate(UNK):
        L = Ls[bi]
        Wm = np.outer(L[:, i], L[:, j])
        Wm = Wm + Wm.T if i != j else Wm
        n = M.BLOCK_DIMS[bi]
        iu = np.triu_indices(n)
        T[OFF[bi]:OFF[bi + 1], u] = Wm[iu]
    return T


def maxvol(Vt, J, tol=1.02, itmax=5000):
    """Swap columns until all entries of `V_J^-1 V` are at most `tol` in absolute value."""
    J = list(J)
    B = np.linalg.solve(Vt[:, J], Vt)
    for it in range(itmax):
        i, k = np.unravel_index(np.argmax(np.abs(B)), B.shape)
        if abs(B[i, k]) <= tol:
            break
        J[i] = k
        B = np.linalg.solve(Vt[:, J], Vt) if it % 50 == 49 else B - np.outer(B[:, k] - np.eye(len(J))[:, i], B[i, :]) / B[i, k]
    print("maxvol: %d swaps, max entry %.3f, smallest singular value of V_J %.3e" % (it, np.abs(B).max(), np.linalg.svd(Vt[:, J], compute_uv=False)[-1]))
    return J


def preview(sc, sh, deg, pts, TAB, T0, Ls, J, Cw):
    nx = int(os.environ.get('NX', '11'))
    xs = [math.cos(math.pi * (2 * k + 1) / (2 * nx)) for k in range(nx)]
    w0 = P.wvec([L @ L.T for L in Ls])
    fam = []
    for x in xs:
        s = sc + sh * x
        a = C6.root(s)
        Ax = P.sysmat(P.nmats(a), TAB, pts)
        bx = P.rhs(s, a, pts)
        dv = np.linalg.lstsq(Ax @ T0, bx - Ax @ w0, rcond=None)[0]
        Wx = P.wmat(w0 + T0 @ dv)
        fam.append((x, Ax, bx, [np.linalg.cholesky(Wb) for Wb in Wx]))
    X = np.array([f[0] for f in fam])
    Lstack = np.array([np.concatenate([L[np.tril_indices(L.shape[0])] for L in f[3]]) for f in fam])
    for dg in sorted({2, 3, 4, deg}):
        co = np.polynomial.polynomial.polyfit(X, Lstack, dg)
        worst = np.zeros((NR, NR)); cmax = 0.0; res = 0.0; dmin = 1e9
        rows = []
        for k, (x, Ax, bx, Lx) in enumerate(fam):
            lv = np.polynomial.polynomial.polyval(x, co)
            Lfit = []; o = 0
            for n in M.BLOCK_DIMS:
                Lb = np.zeros((n, n)); Lb[np.tril_indices(n)] = lv[o:o + n * (n + 1) // 2]; o += n * (n + 1) // 2
                Lfit.append(Lb); dmin = min(dmin, np.diag(Lb).min())
            Tx = T0 if os.environ.get("FIXDIR") else tmat(Lfit)
            Mx = (Ax @ Tx)[:, J]
            worst = np.maximum(worst, np.abs(Cw @ Mx - np.eye(NR)))
            rho = bx - Ax @ P.wvec([Lb @ Lb.T for Lb in Lfit])
            cc = Cw @ rho
            rows.append(np.abs(cc)); res = max(res, np.abs(rho).max())
        vals, vecs = np.linalg.eig(worst + 1e-12)
        v = np.abs(vecs[:, np.argmax(np.abs(vals))].real)
        q = ((worst @ v) / v).max()
        cs = np.max(np.array(rows), axis=0)
        delta = (cs / v).max() / (1 - q) if q < 1 else float("inf")
        # the perturbation of the identity: |Delta_ij| <= delta v_j for the pivot (i, j)
        pert = [np.zeros((n, n)) for n in M.BLOCK_DIMS]
        for jj, u in enumerate(J):
            bi, i, j = UNK[u]
            pert[bi][i, j] += delta * v[jj]
            if i != j:
                pert[bi][j, i] += delta * v[jj]
        pm = max(p.sum(axis=1).max() for p in pert)
        print("fit degree %d: residual %.2e; max row sum of sup|C M - I| %.3f, Perron root %.3f; scaled q %.3f; "
              "correction bound %.2e; row sum of the perturbation of I %.2e; min diag L %.2e" %
              (dg, res, worst.sum(axis=1).max(), np.abs(vals).max(), q, delta, pm, dmin))
    # polynomial witnesses: fit of the inverses of M(x) (directions of the fit of degree `deg`)
    co = np.polynomial.polynomial.polyfit(X, Lstack, deg)
    Ms = []
    for k, (x, Ax, bx, Lx) in enumerate(fam):
        lv = np.polynomial.polynomial.polyval(x, co)
        Lfit = []; o = 0
        for n in M.BLOCK_DIMS:
            Lb = np.zeros((n, n)); Lb[np.tril_indices(n)] = lv[o:o + n * (n + 1) // 2]; o += n * (n + 1) // 2
            Lfit.append(Lb)
        Ms.append((Ax @ tmat(Lfit))[:, J])
    inv = np.array([np.linalg.inv(Mx) for Mx in Ms]).reshape(len(Ms), -1)
    for wd in (0, 1, 2, 3):
        cw = np.polynomial.polynomial.polyfit(X, inv, wd)
        worst = np.zeros((NR, NR))
        for x, Mx in zip(X, Ms):
            Cx = np.polynomial.polynomial.polyval(x, cw).reshape(NR, NR)
            worst = np.maximum(worst, np.abs(Cx @ Mx - np.eye(NR)))
        vals = np.linalg.eigvals(worst + 1e-12)
        print("witness of degree %d in x: Perron root of sup|C(x) M(x) - I| = %.4f" % (wd, np.abs(vals).max()))


def main():
    sc, sh = float(sys.argv[1]), float(sys.argv[2])
    deg = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    cand = P.candidates()
    TAB = P.tables(cand)
    cenfile = os.environ.get("CENFILE")
    if cenfile and os.path.exists(cenfile):
        # the metric of `gen6.py family`: the fit of the centres of the whole cell, at the centre of the part
        cd = pickle.load(open(cenfile, "rb")); degm = int(os.environ.get("DEGM", "14"))
        a0 = C6.root(sc); Ls = []
        for bi, n in enumerate(M.BLOCK_DIMS):
            co = np.polynomial.chebyshev.chebfit(np.array(cd["xs"]), np.array([c[bi].reshape(-1) for c in cd["cen"]]), degm)
            Ls.append(np.tril(np.polynomial.chebyshev.chebval(float(C6.SUBX0), co).reshape(n, n)))
        print("metric: the fit of degree %d of the centres of the whole cell (%s)" % (degm, cenfile))
    else:
        a0, Ls, status, its, size = C6.centre(sc)
    N0 = P.nmats(a0)
    Aall = P.sysmat(N0, TAB, cand)
    ball = P.rhs(sc, a0, cand)
    T0 = tmat(Ls)
    Am = Aall @ T0
    errs = None
    if os.environ.get("PERR"):
        # The test multiplies the witness with the bounds of the errors of the rows of the points: the points are
        # selected on the rows divided by these bounds to the power `PERRW` (`perr.pkl` of the stage `perr` of an
        # earlier certificate of the cell; the bounds depend little on the selection).
        pe = pickle.load(open(os.environ["PERR"], "rb"))
        den = P.GRIDDEN
        errs = np.array([float(pe["tab"][tuple(int(c * den) + den for c in p)][0] + pe["origin"][0]) for p in cand]) / 2.0 ** pe["fr"]
        wts = (errs / np.median(errs)) ** float(os.environ.get("PERRW", "1"))
        print("weights of the points from the bounds of their errors: 2^%.1f ... 2^%.1f (median 1)" % (math.log2(wts.min()), math.log2(wts.max())))
        Am = Am / wts[:, None]
    _, _, prow = sl.qr(Am.T, pivoting=True, mode="economic")
    pts = [cand[i] for i in prow[:NR]]
    A0 = Aall[prow[:NR]]
    mode = os.environ.get("PIVMODE", "white")
    if mode == "white":
        Vt = np.linalg.svd(A0 @ T0, full_matrices=False)[2]
        _, _, pc = sl.qr(Vt, pivoting=True, mode="economic")
    else:
        _, _, pc = sl.qr(A0 @ T0, pivoting=True, mode="economic")
    J = list(pc[:NR])
    if mode == "white" and not os.environ.get("NOMAXVOL"):
        J = maxvol(Vt, J)
    MJ = (A0 @ T0)[:, J]
    sv = np.linalg.svd(MJ, compute_uv=False)
    print("points: %d of %d; pivot directions: cond %.3e; by block %s" % (NR, len(cand), sv[0] / sv[-1],
          {M.BLOCK_NAMES[b]: sum(1 for u in J if UNK[u][0] == b) for b in sorted({UNK[u][0] for u in J})}))
    Cw = np.linalg.inv(MJ)
    print("witness: max |C| = %.3e, max row sum %.3e; max |M| = %.3e" % (np.abs(Cw).max(), np.abs(Cw).sum(axis=1).max(), np.abs(MJ).max()))
    if errs is not None:
        es_ = errs[prow[:NR]]
        ae = (np.abs(Cw) @ es_) / 1536
        print("errors of the selected points: 2^%.1f ... 2^%.1f (median 2^%.1f); witness times errors (rows, scale of the test): "
              "max %.3e, median %.3e" % (math.log2(es_.min()), math.log2(es_.max()), math.log2(np.median(es_)), ae.max(), np.median(ae)))
        print("points outside of the cube: %d; with a coordinate of modulus 1: %d" % (
            sum(1 for p in pts if max(abs(c) for c in p) > 1), sum(1 for p in pts if max(abs(c) for c in p) == 1)))
    # the solution family and its Cholesky factors (a preview of the fits; not needed by the later stages)
    xs = []; fam = []
    try:
        preview(sc, sh, deg, pts, TAB, T0, Ls, J, Cw)
    except np.linalg.LinAlgError as e:
        print("preview skipped: the family in the fixed metric is not positive definite on the cell (%s)" % e)
    pickle.dump({"points": pts, "J": [UNK[u] for u in J], "a0": a0, "Ls": Ls, "xs": [], "Lfam": []}, open(os.path.join(P.WORK, "pipe2_%s.pkl" % sys.argv[1]), "wb"))


if __name__ == "__main__":
    main()
