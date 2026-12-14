#!/usr/bin/env python3
"""Emit the Lean data of the pilot certificate (`Direct8/Data.lean`) from `WORK/cert.pkl`.

Adds the witnesses of stage A (inverses of the contact systems, reciprocals of the moment pivots), brings the
pivots into the order of the blocks and scales the left witness.

Usage: emit6.py <out.lean>      (environment: PKG8, WORK, LEANSRC = LeanCode/AllS of the repository)
"""
import itertools, math, os, pickle, re, sys
from fractions import Fraction as F
import numpy as np, mpmath as mp, scipy.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model6 as M
import gen6 as G

mp.mp.prec = 320
WORK = os.environ.get("WORK", ".")
LEANSRC = os.environ["LEANSRC"]
S2, B2, W2, N2 = 64, 96, 194, 17
EMAX = int(os.environ.get("EMAX", "8"))
r2 = mp.sqrt(2)
d = M.d


# ------------------------------------------------------------------ the tag lists of the Lean proof
def lean_taglist(name):
    src = open(os.path.join(LEANSRC, "AllS/Units/N_FI/N_kernels/N_finite_layout_linkage.lean")).read()
    m = re.search(r"theorem %s : \w+ \d+ = \[([^\]]*)\]" % name, src)
    return [tuple(int(v) for v in t.split(",")) for t in re.findall(r"\(([^)]*)\)", m.group(1))]


INV = {k: lean_taglist("invariantTagList_%d" % k) for k in range(1, 10)}
PAR = {k: lean_taglist("parityTagList_%d" % k) for k in range(3, 10)}
EVEN_F, ODD_F = [4, 3, 3, 2], [3, 3, 2, 1]


def std_tags(dd):
    return [(2,) + t for t in INV[dd - 1]] + [(3,) + t for t in INV[dd - 2]]


def blocks():
    """(name, weight kind, third, raw features (kind, i, j, k), pivot features, family) in the order of the
    scalar blocks of the Lean proof with positive dimension."""
    inv_p = [(0, i, 0, 0) for i in range(5)]
    sgn_p = [(1, i, 0, 0) for i in range(2)]
    std_p = [(2, i, 0, 0) for i in range(4)] + [(3, i, 0, 0) for i in range(3)]
    ev_p = [(4, i, j, 0) for i in range(4) for j in range(EVEN_F[i])]
    od_p = [(5, i, j, 0) for i in range(4) for j in range(ODD_F[i])]
    out = [("m0Plus", 0, False, [(0,) + t for t in INV[d]], inv_p, 0),
           ("m0Sign", 0, False, [(1,) + t for t in INV[d - 3]], sgn_p, 1),
           ("m0Standard", 0, True, std_tags(d), std_p, 2),
           ("m1Even", 1, False, [(4,) + t for t in PAR[d - 1]], ev_p, 3),
           ("m1Odd", 1, False, [(5,) + t for t in PAR[d - 2]], od_p, 4),
           ("mdetPlus", 2, False, [(0,) + t for t in INV[d - 2]], inv_p, 0),
           ("mdetSign", 2, False, [(1,) + t for t in INV[d - 5]], sgn_p, 1),
           ("mdetStandard", 2, True, std_tags(d - 2), std_p, 2)]
    return [b for b in out if len(b[3]) > len(b[4])]


BLOCKS = blocks()
FAMPIV = {b[5]: b[4] for b in BLOCKS}


def ft_eval(f, comp, y, third):
    kind, i, j, k = f
    s1 = y[0] + y[1] + y[2]
    if kind <= 3:
        base = s1 ** i * (y[0] * y[1] + y[0] * y[2] + y[1] * y[2]) ** j * (y[0] * y[1] * y[2]) ** k
    else:
        base = y[0] ** i * (y[1] + y[2]) ** j * (y[1] * y[2]) ** k
    if kind in (0, 4):
        return base
    if kind == 1:
        return (y[0] - y[1]) * (y[0] - y[2]) * (y[1] - y[2]) * base
    if kind == 5:
        return (y[1] - y[2]) * base
    P = [y[t] - s1 * third for t in range(3)]
    if kind == 2:
        return (P[1] - P[2] if comp else P[0]) * base
    sq = (P[0] ** 2 + P[1] ** 2 + P[2] ** 2) * third
    return ((P[1] ** 2 - sq) - (P[2] ** 2 - sq) if comp else P[0] ** 2 - sq) * base


def crosscheck():
    """The features of the tags are the raw features of `model6` (the certificate package), in the same order."""
    pts = [[F(1, 3), F(-2, 5), F(3, 7)], [F(-1, 2), F(5, 8), F(1, 9)]]
    for (name, wk, third, raw, piv, fam), b in zip(BLOCKS, M.SCALARS):
        assert name == b.name and len(raw) == len(b.comps[0]), name
        for y in pts:
            for ci, comp in enumerate(b.comps):
                for m, f in enumerate(raw):
                    assert ft_eval(f, ci == 1, y, F(1, 3)) == M.pev(comp[m], y), (name, m, f)
        assert [raw.index(p) for p in piv] == list(b.pivots), name
        assert [m for m in range(len(raw)) if raw[m] not in piv] == list(b.free), name
    assert len(BLOCKS) == len(M.SCALARS)
    print("raw features of the Lean tag lists agree with the certificate package (%d blocks)" % len(BLOCKS))


# ------------------------------------------------------------------ stage A witnesses
LABELS = sorted({tuple(o[i] for i in s) for o in M.ORBITS for s in M.PERMS})


def fam_rows(fam):
    comps = [False, True] if fam == 2 else [False]
    return [(lab, c) for lab in LABELS for c in comps]


def fam_matrix(fam, rows, a):
    nd = M.nodes(a, r2)
    third = mp.mpf(1) / 3
    return [[ft_eval(f, c, [nd[l] for l in lab], third) for f in FAMPIV[fam]] for (lab, c) in rows]


def moment_p_lean(k, i, a):
    """`momentP k i a` of the Lean definition."""
    ct = M.nodes(a, r2)
    def R(c, dd):
        return mp.fsum(mp.binomial(k, j) * c ** (k - j) * dd ** j * (-1) ** (j // 2) * a ** ((k - j - k % 2) // 2)
                       for j in range(0, k + 1, 2))
    if k == 0:
        return 1 + 2 * ct[0] ** i + ct[1] ** i + 2 * ct[2] ** i + 2 * ct[3] ** i
    return (2 ** k * a ** (k // 2) * ct[1] ** i + 2 * ct[0] ** i * R(mp.mpf(1), mp.mpf(1))
            + 2 * ct[2] ** i * R(-1 - 1 / r2, 1 / r2) + 2 * ct[3] ** i * R(-1 + 1 / r2, 1 / r2))


def to_int(v, bits=S2):
    return int(mp.floor(v * mp.mpf(2) ** bits + mp.mpf(1) / 2))


def pq(co):
    """Packed positive and negative parts of a polynomial with the coefficients `co` (scale 2^-S2)."""
    P = Q = 0
    for k, v in enumerate(co):
        z = to_int(v)
        assert abs(z) < 2 ** (B2 - 1), "coefficient too large: %s" % mp.nstr(v, 8)
        if z >= 0:
            P |= z << (W2 * k)
        else:
            Q |= (-z) << (W2 * k)
    return P, Q


def tm(co):
    P, Q = pq(co)
    return "T 0x%x 0x%x" % (P, Q)


def ft(f):
    return "⟨%d, %d, %d, %d⟩" % f


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def main():
    out = sys.argv[1]
    crosscheck()
    cert = pickle.load(open(os.path.join(WORK, "cert.pkl"), "rb"))
    nodes = cert["nodes"]; xs = [n["x"] for n in nodes]
    kc = min(range(len(xs)), key=lambda k: abs(xs[k]))
    lines = []
    # --- families
    fams = []
    for fam in range(5):
        rows = fam_rows(fam)
        V0 = np.array([[float(v) for v in r] for r in fam_matrix(fam, rows, nodes[kc]["a"])])
        _, _, piv = sl.qr(V0.T, pivoting=True, mode="economic")
        sel = [rows[i] for i in sorted(piv[:V0.shape[1]])]
        n = len(sel)
        inv = []
        for nd_ in nodes:
            U = mp.inverse(mp.matrix(fam_matrix(fam, sel, nd_["a"])))
            inv.append([U[i, j] for i in range(n) for j in range(n)])
        Uco = G.cheb_fit(xs, inv, N2)
        Uco = [[G.dyadic(c, S2 - 2) for c in co] for co in Uco]
        err = 0
        for nd_ in nodes:
            Vx = mp.matrix(fam_matrix(fam, sel, nd_["a"]))
            Ux = mp.matrix(n, n)
            for i in range(n):
                for j in range(n):
                    Ux[i, j] = G.pval(Uco[i * n + j], nd_["x"])
            err = max(err, mp.mnorm(Ux * Vx - mp.eye(n), mp.inf))
        print("family %d: %d pivots, rows %s; cond(V) %.2e; max |U| %.3e; |U V - I| at the nodes %.2e" %
              (fam, n, [(lab, int(c)) for lab, c in sel][:3], np.linalg.cond(V0[sorted(piv[:n])]),
               float(max(abs(c) for co in Uco for c in co)), float(err)))
        fams.append("  ⟨%s,\n   %s,\n   %s⟩" % (lst(ft(f) for f in FAMPIV[fam]),
                    lst("(%d, %d, %d, %s)" % (lab[0], lab[1], lab[2], "true" if c else "false") for lab, c in sel),
                    lst(lst(tm(Uco[i * n + j]) for j in range(n)) for i in range(n))))
    # --- moments
    rw = []
    for k in range(d):
        p = M.MOMENT_PIVOTS[k]
        vals = []
        for nd_ in nodes:
            a = nd_["a"]
            Pp = moment_p_lean(k, p, a)
            free = [i for i in range(d - k + 1) if i != p]
            for i, f in enumerate(free):
                assert abs(-moment_p_lean(k, f, a) / Pp - nd_["ratios"][k][i]) < mp.mpf(10) ** (-60), "moment ratio"
            vals.append([1 / Pp])
        co = [G.dyadic(c, S2 - 2) for c in G.cheb_fit(xs, vals, N2)[0]]
        rw.append(tm(co))
    print("moment ratios of the Lean definition agree with the package (6 blocks)")
    # --- pivots in the order of the blocks, scaling
    J = cert["fam"]["J"]; nJ = len(J)
    order = sorted(range(nJ), key=lambda u: (J[u][0], u))
    v = np.array(cert["v"])
    es = [min(EMAX, max(0, int(round(-math.log2(v[u]))))) for u in range(nJ)]
    Lco = cert["Lco"]
    Lidx = {}; o = 0
    for bi, n in enumerate(M.BLOCK_DIMS):
        for i in range(n):
            for j in range(i + 1):
                Lidx[(bi, i, j)] = o; o += 1
    def lcols(bi):
        n = M.BLOCK_DIMS[bi]
        return lst(lst(tm(Lco[Lidx[(bi, i, k)]]) for i in range(k, n)) for k in range(n))
    def pivs(bi):
        return lst("(%d, %d)" % (J[u][1], J[u][2]) for u in order if J[u][0] == bi)
    ms = ["  ⟨%s,\n   %s⟩" % (pivs(k), lcols(k)) for k in range(d)]
    ss = []
    for si, (name, wk, third, raw, piv, fam) in enumerate(BLOCKS):
        free = [f for f in raw if f not in piv]
        ss.append("  ⟨%d, %s, %s,\n   %s, %d, %s,\n   %s⟩" % (wk, "true" if third else "false", lst(ft(f) for f in free),
                  lst(ft(f) for f in piv), fam, pivs(d + si), lcols(d + si)))
    # --- the left witness: rows = pivots (in the new order), columns = points; row i scaled by 2^e_i
    Cco = cert["Cco"]; nC = len(Cco[0])
    cw = B2 + 2
    crows = []
    cmax = 0
    for u in order:
        row = []
        for k in range(nC):
            x = 0
            for l in range(nJ):
                val = Cco[u * nJ + l][k] * 2 ** es[u]
                q = to_int(abs(val))
                cmax = max(cmax, q)
                x |= ((q << 1) | (1 if val < 0 else 0)) << (cw * l)
            row.append("0x%x" % x)
        crows.append("  " + lst(row))
    assert cmax < 2 ** B2, "witness scalar too large"
    print("left witness: degree %d, max |entry| 2^%.1f; scaling exponents %d .. %d" % (nC - 1, math.log2(cmax) - S2, min(es), max(es)))
    pts = cert["fam"]["points"]
    r2i = int(mp.floor(mp.mpf(2) ** S2 / r2))
    with open(out, "w") as f:
        f.write("import Direct8.Kernel\n/-! Certificate of the cell `base_A_05` (degree 12, `s = 1 + 3/5 x`) in factor form. Generated by\n"
                "`tools/pilot/emit6.py`. -/\nset_option maxRecDepth 100000\nnamespace Direct8.Data\nopen ThomsonCompact.Packed Direct8\n\n"
                "/-- the short context of the linear algebra -/\ndef c2 : Ctx := mkCtx %d %d %d %d\n\n"
                "/-- a polynomial with the packed positive and negative coefficients -/\ndef T (p q : Nat) : TM := ofPQ c2 p q 0\n\n" % (N2, S2, B2, W2))
        f.write("def fams : List Fam := [\n" + ",\n".join(fams) + "]\n\n")
        f.write("def rw : List TM := " + lst(rw) + "\n\n")
        f.write("def ms : List MSpec := [\n" + ",\n".join(ms) + "]\n\n")
        f.write("def ss : List SSpec := [\n" + ",\n".join(ss) + "]\n\n")
        f.write("def pts : List (Int × Int × Int) := " + lst("(%d, %d, %d)" % tuple(int(c * 24) for c in p) for p in pts) + "\n\n")
        f.write("def es : List Nat := " + lst(str(es[u]) for u in order) + "\n\n")
        f.write("def crows : List (List Nat) := [\n" + ",\n".join(crows) + "]\n\n")
        f.write("def cert : Cert :=\n  { r2 := %d, fams := fams, rw := rw, mpiv := %s, ms := ms, ss := ss, pts := pts, es := es,\n"
                "    cw := %d, nC := %d, C := crows }\n\nend Direct8.Data\n" % (r2i, lst(str(p) for p in M.MOMENT_PIVOTS), cw, nC))
    print("wrote %s (%.2f MB)" % (out, os.path.getsize(out) / 1e6))


if __name__ == "__main__":
    main()
