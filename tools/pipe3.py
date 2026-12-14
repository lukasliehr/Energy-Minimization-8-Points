#!/usr/bin/env python3
"""Numerical study of band directions for the corrections: `L T L^T` with `T` a sum of symmetric units along
a diagonal (Toeplitz, from one product `A * reverse(A)`) or an antidiagonal (Hankel, from `A * A`).

Usage: pipe3.py <s-centre> <s-halfwidth> [mode]   mode: toep | hank | both     (needs pipe2_<s-centre>.pkl)
"""
import math, os, pickle, sys
import numpy as np, scipy.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model6 as M, cert6 as C6, pipe as P, pipe2 as P2

UNK = P.UNK
IDX = {u: k for k, u in enumerate(UNK)}


def directions(mode):
    """List of (label, {unknown index: weight})."""
    out = []
    for b, n in enumerate(M.BLOCK_DIMS):
        if mode.startswith("mix") and b < 6:
            for i in range(n):
                for j in range(i, n):
                    out.append((("U", b, (i, j)), {IDX[(b, i, j)]: 1.0}))
            continue
        if mode.startswith("mix:") and b >= 6:
            fams = mode[4:].split(",")
            seen = set()
            def put(lab, col):
                key = frozenset(col.items())
                if col and key not in seen:
                    seen.add(key); out.append((lab, col))
            for f in fams:
                if f == "T":
                    for d in range(n):
                        put(("T", b, d), {IDX[(b, i, i + d)]: 1.0 for i in range(n - d)})
                elif f == "H":
                    for e in range(2 * n - 1):
                        put(("H", b, e), {IDX[(b, i, e - i)]: 1.0 for i in range(n) if i <= e - i < n})
                elif f[0] == "S":
                    r = int(f[1:])
                    if r < n:
                        for j in range(n):
                            put(("S", b, (r, j)), {IDX[(b, min(r, j), max(r, j))]: 1.0})
                elif f[0] == "M":   # Toeplitz with the first factor masked to the index class i % q == r
                    q, r = int(f[1]), int(f[2])
                    for d in range(-(n - 1), n):
                        put(("M", b, (q, r, d)), {IDX[(b, min(i, i + d), max(i, i + d))]: 1.0
                                                  for i in range(n) if 0 <= i + d < n and i % q == r})
            continue
        if mode == "mixstar" and b >= 6:
            for d in range(n):
                out.append((("T", b, d), {IDX[(b, i, i + d)]: 1.0 for i in range(n - d)}))
            for j in range(1, n):
                out.append((("S", b, j), {IDX[(b, 0, j)]: 1.0}))
            continue
        if mode in ("toep", "both", "mix", "mixboth"):
            for d in range(n):
                out.append((("T", b, d), {IDX[(b, i, i + d)]: 1.0 for i in range(n - d)}))
        if mode in ("hank", "both", "mixboth"):
            for e in range(2 * n - 1):
                col = {}
                for i in range(n):
                    j = e - i
                    if i <= j < n:
                        col[IDX[(b, i, j)]] = 1.0
                out.append((("H", b, e), col))
    return out


def smat(dirs):
    S = np.zeros((len(UNK), len(dirs)))
    for k, (_, col) in enumerate(dirs):
        for u, w in col.items():
            S[u, k] = w
    return S


def main():
    sc, sh = float(sys.argv[1]), float(sys.argv[2])
    mode = sys.argv[3] if len(sys.argv) > 3 else "toep"
    D = pickle.load(open(os.path.join(P.WORK, "pipe2_%s.pkl" % sys.argv[1]), "rb"))
    pts, xs, Lfam = D["points"], D["xs"], D["Lfam"]
    TAB = P.tables(P.candidates())
    dirs = directions(mode)
    S = smat(dirs)
    print("mode %s: %d candidate directions" % (mode, len(dirs)))
    # interpolation of the family of factors (nodes xs)
    X = np.array(xs)
    Lstack = np.array([np.concatenate([L[np.tril_indices(L.shape[0])] for L in f]) for f in Lfam])
    co = np.polynomial.polynomial.polyfit(X, Lstack, len(xs) - 1)

    def at(x):
        s = sc + sh * x
        a = C6.root(s)
        Ax = P.sysmat(P.nmats(a), TAB, pts)
        lv = np.polynomial.polynomial.polyval(x, co)
        Lfit = []; o = 0
        for n in M.BLOCK_DIMS:
            Lb = np.zeros((n, n)); Lb[np.tril_indices(n)] = lv[o:o + n * (n + 1) // 2]; o += n * (n + 1) // 2
            Lfit.append(Lb)
        return Ax @ P2.tmat(Lfit) @ S

    M0 = at(0.0)
    sv = np.linalg.svd(M0, compute_uv=False)
    print("all candidates at the centre: singular values %.3e ... %.3e (rank 100 needs the 100th: %.3e)" % (sv[0], sv[-1], sv[99]))
    Vt = np.linalg.svd(M0, full_matrices=False)[2]
    _, _, pc = sl.qr(Vt[:100], pivoting=True, mode="economic")
    J = list(pc[:100])
    if len(dirs) > 100:
        J = P2.maxvol(Vt[:100], J)
    svJ = np.linalg.svd(M0[:, J], compute_uv=False)
    print("selected 100: cond %.3e; by block %s" % (svJ[0] / svJ[-1],
          {M.BLOCK_NAMES[b]: sum(1 for k in J if dirs[k][0][1] == b) for b in range(len(M.BLOCK_DIMS))}))
    nfit = 13
    xf = [math.cos(math.pi * (2 * k + 1) / (2 * nfit)) for k in range(nfit)]
    Mf = [at(x)[:, J] for x in xf]
    xt = list(np.linspace(-1, 1, 15))
    Mt = [at(x)[:, J] for x in xt]
    inv = np.array([np.linalg.inv(Mx) for Mx in Mf]).reshape(len(Mf), -1)
    for wd in (0, 1, 2, 3, 4, 5, 6):
        cw = np.polynomial.polynomial.polyfit(np.array(xf), inv, wd)
        worst = np.zeros((100, 100))
        for x, Mx in zip(xf + xt, Mf + Mt):
            Cx = np.polynomial.polynomial.polyval(x, cw).reshape(100, 100)
            worst = np.maximum(worst, np.abs(Cx @ Mx - np.eye(100)))
        vals = np.linalg.eigvals(worst + 1e-12)
        print("witness of degree %d in x: Perron root of sup|C(x) M(x) - I| = %.4f; max row sum %.4f; max |C| %.2e" %
              (wd, np.abs(vals).max(), worst.sum(axis=1).max(), np.abs(cw).max()))
    pickle.dump({"dirs": [dirs[k][0] for k in J]}, open(os.path.join(P.WORK, "pipe3_%s_%s.pkl" % (sys.argv[1], mode)), "wb"))


if __name__ == "__main__":
    main()
