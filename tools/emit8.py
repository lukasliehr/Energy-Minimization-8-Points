#!/usr/bin/env python3
"""Emit the Lean data of the certificate in the format of version 2 (`Direct8/V2/Data.lean`).

Input: WORK/cert.pkl (gen6.py: nodes, the factors `L`), WORK/dirs7.pkl (gen7.py dirs, FORCE=diag).
The data rows are the rows of `N L`, divided by the scale of the raw feature (`kap` in Lean), with integer
coefficients at the scale `2^-S1`; the rows of the pivot features are fits of the exact rows.

Usage: emit8.py <out.lean>    (environment as emit6.py; W, S1, SU, SC, DG, DEGC optional)
"""
import math, os, pickle, sys
from multiprocessing import Pool
import numpy as np, mpmath as mp, scipy.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model6 as M
import gen6 as G
import emit6 as E6

mp.mp.prec = 320
WORK = G.WORK
d = M.d
ORDER = int(os.environ.get("ORDER", "17"))
# the order of the short context
N2 = int(os.environ.get("N2", "21"))
W = int(os.environ.get("W", "256"))
S1 = int(os.environ.get("S1", "64"))
S2 = int(os.environ.get("S2", "64"))
B2 = (W - 2) // 2
SU = int(os.environ.get("SU", "100"))
SC = int(os.environ.get("SC", "24"))
DG = int(os.environ.get("DG", str(N2)))
DU = int(os.environ.get("DU", str(N2)))
DEGC = int(os.environ.get("DEGC", "4"))
EMAX = int(os.environ.get("EMAX", "8"))
DL = int(os.environ.get("DEGL", "10"))
# the rows of the points keep `FR` bits after the binary point: their rounding allowance (`8 g` units per block)
# is multiplied with the witness in the test
FR = int(os.environ.get("FR", "64"))
RND = 2 * S1 - FR
assert max(DL, DG, DU) <= N2
GS = 2 * N2 + 1 + DEGC
K = 1536
r2 = mp.sqrt(2)
# the Lean namespace of the data and the description of the cell (or of the part of a cell)
NS = os.environ.get("NS", "Direct8.V2.Data")
CELLDESC = "the cell `%s`" % os.environ.get("CELL", "base_A_05") + (", part %s" % os.environ["CELLSUB"] if os.environ.get("CELLSUB") else "")


def kappa(t):
    kind, i, j, k = t
    wt = i + 2 * j + 3 * k if kind <= 3 else i + j + 2 * k
    return {0: 8 ** wt, 1: 8 ** (3 + wt), 2: 27 * 8 ** (1 + wt), 3: 27 * 8 ** (2 + wt), 4: 8 ** wt, 5: 8 ** (1 + wt)}[kind]


def grouping(tags):
    """Groups `(start kind, shape)` and the order of the tags that the Lean generator `groupsSc` produces."""
    groups = []; order = []
    for kind in sorted({t[0] for t in tags}):
        ts = sorted([t for t in tags if t[0] == kind], key=lambda t: (t[3], t[2], t[1]))
        shape = []
        for k in range(max(t[3] for t in ts) + 1):
            row = []; j = 0
            while True:
                iset = sorted(t[1] for t in ts if t[3] == k and t[2] == j)
                if not iset:
                    break
                assert iset == list(range(len(iset))), (kind, k, j, iset)
                row.append(len(iset)); j += 1
            assert row and sum(row) == sum(1 for t in ts if t[3] == k), (kind, k)
            shape.append(row)
        groups.append((kind, shape)); order += ts
    return groups, order


def rnd(v, bits):
    return int(mp.floor(v * mp.mpf(2) ** bits + mp.mpf(1) / 2))


def lit(co):
    """The number `2 |v| + sign` of the signed integer `sum c_t 2^(W t)`."""
    v = sum(int(c) << (W * t) for t, c in enumerate(co))
    return 2 * abs(v) + (1 if v < 0 else 0)


M64 = (1 << 64) - 1
DEFS = []
NC = "" if os.environ.get("COMPUTABLE") else "noncomputable "


def limbs(n):
    out = []
    while True:
        out.append(str(n & M64)); n >>= 64
        if n == 0:
            break
    return ",".join(reversed(out))


def nll(name, rows):
    """Define `name : List (List Nat)` with the fast elaborator; returns the name."""
    # `natss_def` (Direct8/V2/NatLit.lean): the list of literals for the kernel, a parser of the string for the code generator
    DEFS.append(('%sdef %s : List (List Nat) := natss%% "%s"\n' if NC else '%snatss_def %s "%s"\n')
                % (NC, name, ";".join(" ".join(limbs(x) for x in row) for row in rows)))
    return name


def pq(co, bits):
    P = Q = 0
    for t, v in enumerate(co):
        z = rnd(v, bits)
        if z >= 0:
            P |= z << (W * t)
        else:
            Q |= (-z) << (W * t)
    return "(0x%x, 0x%x)" % (P, Q)


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def ft(f):
    return "⟨%d, %d, %d, %d⟩" % f


def grp(gs):
    return lst("(%d, %s)" % (k, lst(lst(str(c) for c in row) for row in sh)) for k, sh in gs)


def pvi(co, x):
    """value of the integer polynomial `co / 2^S1`"""
    v = mp.mpf(0)
    for c in reversed(co):
        v = v * x + c
    return v / mp.mpf(2) ** S1


def inv_job(Mx):
    return mp.inverse(mp.matrix(Mx)).tolist()


def main():
    out = sys.argv[1]
    E6.crosscheck()
    cert = pickle.load(open(os.path.join(WORK, "cert.pkl"), "rb"))
    D7 = pickle.load(open(os.path.join(WORK, "dirs7.pkl"), "rb"))
    nodes = cert["nodes"]; xs = [n["x"] for n in nodes]
    kc = min(range(len(xs)), key=lambda k: abs(xs[k]))
    Lco = cert["Lco"]
    Lidx = {}; o = 0
    for bi, n in enumerate(M.BLOCK_DIMS):
        for i in range(n):
            for j in range(i + 1):
                Lidx[(bi, i, j)] = o; o += 1
    dirs = D7["dirs"]; pts = D7["points"]
    assert all(abs(float(n7["x"]) - float(x)) < 1e-30 for n7, x in zip(D7["nodes"], xs))
    cbmax = 0
    gerr = 0.0

    def block_rows(bi, n, tags_free, kap_free, pivrows):
        """`tags_free[i]`, `kap_free[i]`: the free feature `i`; `pivrows`: list of (kap, coefficient functions at the
        nodes: f(node index, i)), sign included. Returns the integer polynomials: free[i][k], piv[v][k]."""
        nonlocal cbmax, gerr
        Li = [[[rnd(c / kap_free[i], S1) for c in Lco[Lidx[(bi, i, k)]]] for k in range(i + 1)] for i in range(n)]
        Lv = [[[kap_free[i] * pvi(Li[i][k], x) for k in range(i + 1)] for i in range(n)] for x in xs]
        pv = []
        for kp, cf in pivrows:
            vals = [[mp.fsum(Lv[nn][i][k] * cf(nn, i) for i in range(k, n)) / kp for k in range(n)] for nn in range(len(xs))]
            co = G.cheb_fit(xs, vals, DG)
            ci = [[rnd(c, S1) for c in cok] for cok in co]
            gerr = max(gerr, max(abs(float(pvi(ci[k], x) - vals[nn][k])) for nn, x in enumerate(xs) for k in range(n)))
            pv.append(ci)
        for row in Li + pv:
            for blk in row:
                cbmax = max(cbmax, max(abs(c) for c in blk).bit_length())
        return Li, pv

    # ---------------------------------------------------------------- moment blocks
    ms = []; npos = 0
    for k in range(d):
        n = d - k; m = n + 1; p = M.MOMENT_PIVOTS[k]
        free = [r for r in range(m) if r != p]
        Li, pv = block_rows(k, n, free, [8 ** (r + k) for r in free],
                            [(8 ** (p + k), lambda nn, i, k=k: nodes[nn]["ratios"][k][i])])
        rows = [None] * m
        for i, r in enumerate(free):
            rows[r] = Li[i]
        rows[p] = pv[0]
        mine = [(u, dr) for u, dr in enumerate(dirs) if dr[1] == k]
        assert [u for u, _ in mine] == list(range(npos, npos + len(mine))), "directions of a block are not consecutive"
        npos += len(mine)
        gath = [(dr[2][0] + n * dr[2][1], dr[2][0] == dr[2][1]) for u, dr in mine]
        assert all(dr[0] == "U" for dr in dirs if dr[1] == k)
        ms.append("  ⟨%d,\n   %s,\n   %s⟩" % (n, nll("msRows%d" % k, [[lit(b) for b in row] for row in rows]),
                  lst("(%d, %s)" % (s, "true" if dg else "false") for s, dg in gath)))
    nmom = 1 + sum(1 for dr in dirs if dr[1] < d)
    assert nmom == 1 + npos
    # ---------------------------------------------------------------- scalar blocks
    ss = []; famorder = {}
    for si, (name, wk, third, raw, piv, fam) in enumerate(E6.BLOCKS):
        bi = d + si; n = M.BLOCK_DIMS[bi]
        free = [f for f in raw if f not in piv]
        assert len(free) == n
        groups, order = grouping(raw)
        Li, pv = block_rows(bi, n, free, [kappa(f) for f in free],
                            [(kappa(pt), lambda nn, i, si=si, v=v: -nodes[nn]["coefs"][si][i][v]) for v, pt in enumerate(piv)])
        rows = [pv[piv.index(t)] if t in piv else Li[free.index(t)] for t in order]
        mine = [(u, dr) for u, dr in enumerate(dirs) if dr[1] == bi]
        assert [u for u, _ in mine] == list(range(npos, npos + len(mine))), "directions of a block are not consecutive"
        npos += len(mine)
        gath = [((dr[0] == "H"), (dr[2] if dr[0] == "H" else n - 1 + dr[2])) for u, dr in mine]
        ss.append("  ⟨%d, %d, %s, %s, %d, %s,\n   %s,\n   %s,\n   %s⟩" % (
            n, wk, "true" if third else "false", "true" if fam >= 3 else "false", fam, grp(groups),
            lst(str(order.index(t)) for t in free), nll("ssRows%d" % si, [[lit(b) for b in row] for row in rows]),
            lst("(%s, %d)" % ("true" if h else "false", s) for h, s in gath)))
        fg, fo = grouping(piv)
        assert famorder.setdefault(fam, (fg, fo)) == (fg, fo)
    print("data rows: bits of the coefficients up to %d; fit error of the pivot rows at the nodes %.2e (degree %d)" % (cbmax, gerr, DG))
    # ---------------------------------------------------------------- contact families
    assert npos == len(dirs)
    fams = []; cbU = 0
    for fam in range(5):
        fg, fo = famorder[fam]
        rows_all = E6.fam_rows(fam)
        def vmat(rows, a):
            nd = M.nodes(a, r2)
            return [[kappa(f) * E6.ft_eval(f, c, [nd[l] for l in lab], mp.mpf(1) / 3) for f in fo] for (lab, c) in rows]
        V0 = np.array([[float(v) for v in r] for r in vmat(rows_all, nodes[kc]["a"])])
        _, _, pivr = sl.qr(V0.T, pivoting=True, mode="economic")
        sel = [rows_all[i] for i in sorted(pivr[:V0.shape[1]])]
        nR = len(sel)
        inv = []
        for nd_ in nodes:
            U = mp.inverse(mp.matrix(vmat(sel, nd_["a"])))      # pivots x rows
            inv.append([U[v, r] for v in range(nR) for r in range(nR)])
        Uco = G.cheb_fit(xs, inv, DU)
        Ui = [[rnd(c, SU) for c in co] for co in Uco]
        cbU = max(cbU, max(abs(c) for co in Ui for c in co).bit_length())
        err = 0
        for nd_ in nodes:
            Vx = mp.matrix(vmat(sel, nd_["a"]))
            Ux = mp.matrix(nR, nR)
            for v in range(nR):
                for r in range(nR):
                    Ux[v, r] = G.pval([mp.mpf(c) for c in Ui[v * nR + r]], nd_["x"]) / mp.mpf(2) ** SU
            err = max(err, mp.mnorm(Ux * Vx - mp.eye(nR), 1), mp.mnorm(Ux * Vx - mp.eye(nR), mp.inf))
        print("family %d: %d pivots; |U V - I| at the nodes %.2e; max |U| 2^%.1f" %
              (fam, nR, float(err), math.log2(max(abs(c) for co in Ui for c in co)) - SU))
        fams.append("  ⟨%s, %s,\n   %s,\n   %s⟩" % ("true" if fam >= 3 else "false", grp(fg),
                    lst("(%d, %d, %d, %s)" % (lab[0], lab[1], lab[2], "true" if c else "false") for lab, c in sel),
                    nll("famU%d" % fam, [[lit(Ui[v * nR + r]) for r in range(nR)] for v in range(nR)])))
    # ---------------------------------------------------------------- moment pivots: reciprocals
    rw = []
    for k in range(d):
        p = M.MOMENT_PIVOTS[k]
        vals = [[1 / E6.moment_p_lean(k, p, nd_["a"])] for nd_ in nodes]
        rw.append(pq(G.cheb_fit(xs, vals, N2)[0], S2))
    # ---------------------------------------------------------------- the left witness
    nJ = len(dirs)
    lam = [2 if (dr[0] == "U" and dr[2][0] == dr[2][1]) else 1 for dr in dirs]
    with Pool(G.PROCS) as pool:
        invs = pool.map(inv_job, [[[K * lam[j] * n7["M"][p][j] for j in range(nJ)] for p in range(nJ)] for n7 in D7["nodes"]])
    Cco = G.cheb_fit(xs, [[r[i][j] for i in range(nJ) for j in range(nJ)] for r in invs], DEGC)
    dM = len(xs) - 1
    Mco = G.cheb_fit(xs, [[K * lam[j] * n7["M"][p][j] for p in range(nJ) for j in range(nJ)] for n7 in D7["nodes"]], dM)
    Mc = np.array([[float(c) for c in co] for co in Mco]).reshape(nJ, nJ, dM + 1)
    Cc = np.array([[float(c) for c in co] for co in Cco]).reshape(nJ, nJ, DEGC + 1)
    nT = dM + DEGC + 1
    Tc = np.zeros((nJ, nJ, nT))
    for k in range(DEGC + 1):
        Tc[:, :, k:k + dM + 1] += np.einsum("ip,pjl->ijl", Cc[:, :, k], Mc)
    Tc[np.arange(nJ), np.arange(nJ), 0] -= 1
    # The test: `Q_i = sum_j 2^(e_i - e_j) t_ij + 2^(e_i) sum_p |C_ip| errM_p`, `E_i = 2^(e_i) (r_i + sum_p |C_ip| errR_p)`
    # with the sums `t_ij`, `r_i` of the Chebyshev coefficients of `C M - I` and of `C (2 K rho)`, and it needs
    # `max Q_i + n max E_i < 1`. The exponents scale the rows up: they reduce the first term of `Q_i` (down to the
    # Perron root of `t`) and increase all the others, so they are chosen for the sum, with the bounds of the
    # errors of the rows (`PERR`: the table of the stage `perr`; otherwise the rounding allowance of the rows).
    import numpy.polynomial.chebyshev as npc
    P2C = np.array([np.pad(npc.poly2cheb(np.eye(nT)[k]), (0, nT))[:nT] for k in range(nT)])
    chsum = np.abs(Tc @ P2C).sum(axis=2)
    Rco = G.cheb_fit(xs, [[2 * K * v for v in n7["rho"]] for n7 in D7["nodes"]], dM)
    Rc = np.array([[float(c) for c in co] for co in Rco])
    ecc = np.zeros((nJ, nT))
    for k in range(DEGC + 1):
        ecc[:, k:k + dM + 1] += Cc[:, :, k] @ Rc
    eres = np.abs(ecc @ P2C).sum(axis=1)
    cs = np.abs(Cc).sum(axis=2)
    floor = 16.0 * GS * (nJ + 1) / 2.0 ** FR
    eMp = np.full(nJ, floor); eRp = np.full(nJ, floor)
    perr = os.environ.get("PERR")
    if perr and os.path.exists(perr):
        pe = pickle.load(open(perr, "rb"))
        for i, pt in enumerate(pts):
            em, er = pe["tab"][tuple(int(c * 8) + 8 for c in pt)]
            eMp[i] = max(floor, (em + pe["origin"][0]) / 2.0 ** pe["fr"]); eRp[i] = max(floor, (er + pe["origin"][1]) / 2.0 ** pe["fr"])
    aerr = cs @ eMp; berr = cs @ eRp

    def score(es_):
        sc_ = 2.0 ** np.array(es_)
        return ((chsum / sc_[None, :]).sum(axis=1) + aerr) * sc_, (eres + berr) * sc_

    vals_, vecs = np.linalg.eig(chsum + 1e-30)
    v = np.abs(vecs[:, np.argmax(np.abs(vals_))].real); v = np.maximum(v / v.max(), 1e-9)
    best = None
    for emax_ in range(EMAX + 1):
        for theta in ((0.0,) if emax_ == 0 else (0.25, 0.5, 0.75, 1.0)):
            es_ = [min(emax_, max(0, int(round(-theta * math.log2(t))))) for t in v]
            Q_, E_ = score(es_)
            if best is None or Q_.max() + nJ * E_.max() < best[0]:
                best = (Q_.max() + nJ * E_.max(), es_, emax_, theta)
    es = best[1]
    Q0, E0 = score([0] * nJ); Q1, E1 = score(es)
    print("witness of degree %d: Perron root of the Chebyshev sums %.4f; without scaling Q = %.4f (errors %.4f), n E = %.4f "
          "(errors %.4f)" % (DEGC, np.abs(vals_).max(), Q0.max(), aerr.max(), nJ * E0.max(), nJ * berr.max()))
    print("exponents %d .. %d (limit %d, damping %.2f): predicted Q = %.4f, n E = %.4f, sum %.4f%s" %
          (min(es), max(es), best[2], best[3], Q1.max(), nJ * E1.max(), best[0], "" if perr else " (rounding allowance only: no table of the errors)"))
    EMAXC = max(es)
    if os.environ.get("ESEL") == "perron":
        # the rule of the first 29 cells (2026-12-11): the Perron vector of the sums of the coefficients of the powers
        csum = np.abs(Tc).sum(axis=2)
        vals_, vecs = np.linalg.eig(csum + 1e-30)
        v = np.abs(vecs[:, np.argmax(np.abs(vals_))].real); v = np.maximum(v / v.max(), 1e-9)
        es = [min(EMAX, max(0, int(round(-math.log2(t))))) for t in v]
        dsc = np.array([2.0 ** -e for e in es])
        print("witness of degree %d: predicted q = %.4f (Perron root of the coefficient sums %.4f); exponents %d .. %d" %
              (DEGC, ((csum @ dsc) / dsc).max(), np.abs(vals_).max(), min(es), max(es)))
        EMAXC = EMAX
    cint = [[[rnd(c * 2 ** es[j], SC) for c in Cco[j * nJ + p]] for p in range(nJ)] for j in range(nJ)]
    cbC = max(abs(c) for row in cint for ci in row for c in ci).bit_length()
    nll("crows", [[sum((c + 2 ** (cbC + 1)) << (W * t) for t, c in enumerate(ci)) for ci in row] for row in cint])
    print("witness: bits of the coefficients up to %d (scale 2^-%d)" % (cbC, SC))
    pickle.dump({"cint": cint, "es": es, "Mc": Mc, "SC": SC, "dirs": dirs, "chsum": chsum, "eres": eres, "cs": cs},
                open(os.path.join(WORK, "wit8.pkl"), "wb"))
    with open(out, "w") as f:
        f.write("import Direct8.V2.Stage2\nimport Direct8.V2.NatLit\n/-! Certificate of %s (degree %d), version 2. Generated by `tools/pilot/emit8.py`. -/\n"
                "set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace %s\nopen ThomsonCompact.Packed Direct8 Direct8.V2\n\n"
                "/-- the short context: order %d, slots of the rows -/\ndef c2 : Ctx := mkCtx %d %d %d %d\n\n"
                % (CELLDESC, M.D, NS, N2, N2, S2, B2, W))
        for dd in DEFS:
            f.write(dd + "\n")
        f.write(NC + "def fams : List Direct8.V2.Fam2 := [\n" + ",\n".join(fams) + "]\n\n")
        f.write("def rw : List (Nat × Nat) := " + lst(rw) + "\n\n")
        f.write(NC + "def ms : List Direct8.V2.MSpec := [\n" + ",\n".join(ms) + "]\n\n")
        f.write(NC + "def ss : List Direct8.V2.SSpec := [\n" + ",\n".join(ss) + "]\n\n")
        f.write("def pts : List (Nat × Nat × Nat) := " + lst("(%d, %d, %d)" % tuple(int(c * 8) + 8 for c in p) for p in pts) + "\n\n")
        # the coordinates of the points are `Y / 8`, `Y` in `{-8, ..., cube}` (outside of the cube for the degree 18)
        cube = max([8] + [int(c * 8) for p in pts for c in p])
        assert min(int(c * 8) for p in pts for c in p) >= -8 and cube <= 10
        f.write("def es : List Nat := " + lst(str(e) for e in es) + "\n\n")
        f.write((NC + "/-- the certificate without the bounds of its rows -/\ndef cert0 : Direct8.V2.Cert2 :=\n  { d := %d, g := %d, r := %d, S1 := %d, SU := %d, cb := %d, cbU := %d, r2 := %d, fams := fams, rw := rw, mpiv := %s,\n"
                 "    ms := ms, ss := ss, pts := pts,%s es := es, emax := %d, nC := %d, SC := %d, cbC := %d, C := crows,\n    rbB := 0, eB := 0, qB := 0, eT := 0 }\n\n")
                % (M.d, GS, RND, S1, SU, cbmax + 1, cbU + 1, int(mp.floor(mp.mpf(2) ** S2 / r2)), lst(str(p) for p in M.MOMENT_PIVOTS),
                   "" if cube == 8 else " cube := %d," % cube, EMAXC, DEGC + 1, SC, cbC + 1))
        f.write("end " + NS + "\n")
    print("wrote %s (%.2f MB): W = %d, g = %d, r = %d, moment directions %d" % (out, os.path.getsize(out) / 1e6, W, GS, RND, nmom - 1))


if __name__ == "__main__":
    main()
