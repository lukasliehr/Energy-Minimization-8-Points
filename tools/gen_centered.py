#!/usr/bin/env python3
"""The centred contact Gram (`ThomsonCompact/TailC/Centered`) on the packed arithmetic (`N_radical_pack.lean`).

The mirror of `Defs.lean` is evaluated here in exact integers; written into `ThomsonCompact/TailC/Centered`:

  PackData.lean     the packed tables: for each Fourier mode `j` the 128 quantities of which `gramZ j k` is a
                    weighted sum of products, the weights, the right sides; with the lemmas that the entries
                    are the images of the mirror (`azK`, the kernel compares)
  PackRows.lean     the 256 identities by the packed arithmetic, and `rows : ∀ j, rowOk j`

  gen_centered.py <tree>
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from packtab import pack_entry, B

sys.set_int_max_str_digits(0)
TREE = sys.argv[1] if len(sys.argv) > 1 else "."
OUT = os.path.join(TREE, "ThomsonCompact/TailC/Centered")
D = 98

# ---- ℤ√2 = pairs of integers
def zm(x, y): return (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def za(x, y): return (x[0] + y[0], x[1] + y[1])
def zn(x): return (-x[0], -x[1])
def zs_(x, y): return za(x, zn(y))
def zi(n): return (n, 0)
Z0 = (0, 0)
# ---- AZ = pairs of ℤ√2
def aa(x, y): return (za(x[0], y[0]), za(x[1], y[1]))
def an(x): return (zn(x[0]), zn(x[1]))
def asub(x, y): return aa(x, an(y))
def mul7(x, y):
    return (za(zm(zi(7), zm(x[0], y[0])), zm((-1, 2), zm(x[1], y[1]))), zm(zi(7), za(zm(x[0], y[1]), zm(x[1], y[0]))))
def zs(z, x): return (zm(z, x[0]), zm(z, x[1]))
def em(z): return (z, Z0)
hZ1 = (Z0, (1, 0))
A0 = (Z0, Z0)

acZ = [(2, 0), (0, 1), Z0, (0, -1), (-2, 0), (0, -1), Z0, (0, 1)]
asZ = [Z0, (0, 1), (2, 0), (0, 1), Z0, (0, -1), (-2, 0), (0, -1)]
lsZ = [zi(v) for v in (1, -1, 1, -1, 1, -1, 1, -1)]
c2Z = [zi(v) for v in (1, 0, -1, 0, 1, 0, -1, 0)]
s2Z = [zi(v) for v in (0, 1, 0, -1, 0, 1, 0, -1)]


def msrZ(j, i):
    return [zi(2), acZ[i], asZ[i], zm(zi(2), c2Z[i]), zm(zi(2), s2Z[i]), zm(lsZ[i], acZ[i]), zn(zm(lsZ[i], asZ[i])),
            zm(zi(2), lsZ[i])][j]


def qZ(j, i, b): return msrZ(j[0], i) if b == j[1] else Z0
def ccZ(b): return (0, 1) if b == 0 else Z0
def csZ(b): return (0, 1) if b == 0 else (2, 0)
def cpZ(b): return zi(-1) if b == 0 else zi(1)
aZ = (-1, 2)
def dZ(b): return za(zm(aZ, ccZ(b)), zm(zs_(zi(14), zm(zi(2), aZ)), cpZ(b)))
def cnext(e): return (e[0] + (1 if e[1] == 0 else 2)) % 8


def fZ(e, j):
    q = lambda i, b: qZ(j, i, b)
    e1, t = e; n = cnext(e); cc = ccZ(t); cs = csZ(t); d = dZ(t)
    return [aa(em(zs_(zm(zi(2), zm(aZ, q(e1, 0))), zm(zi(7), zm(cc, q(n, 0))))), zs(zm(zi(7), zm(cs, q(n, 1))), hZ1)),
            asub(em(zs_(zm(zi(2), zm(aZ, q(e1, 1))), zm(d, q(n, 1)))), zs(zm(zi(7), zm(cs, q(n, 0))), hZ1)),
            asub(em(zs_(zm(zi(2), zm(aZ, q(n, 0))), zm(zi(7), zm(cc, q(e1, 0))))), zs(zm(zi(7), zm(cs, q(e1, 1))), hZ1)),
            aa(em(zs_(zm(zi(2), zm(aZ, q(n, 1))), zm(d, q(e1, 1)))), zs(zm(zi(7), zm(cs, q(e1, 0))), hZ1))]


def rotZ(r, i, b):
    if r == 0:
        return zs(zn(zm(lsZ[i], acZ[i])), hZ1) if b == 0 else em(zm(lsZ[i], asZ[i]))
    return zs(zn(zm(lsZ[i], asZ[i])), hZ1) if b == 0 else em(zn(zm(lsZ[i], acZ[i])))


def fdZ(X, V, e):
    e1, t = e; n = cnext(e)
    return aa(aa(asub(zs(zm(zi(7), ccZ(t)), mul7(X(e1, 0), V(n, 0))), zs(csZ(t), mul7(mul7(hZ1, X(e1, 0)), V(n, 1)))),
                 zs(csZ(t), mul7(mul7(hZ1, X(e1, 1)), V(n, 0)))), zs(dZ(t), mul7(X(e1, 1), V(n, 1))))


def gZ7(X, V, e):
    e1, t = e; n = cnext(e)
    s = aa(aa(mul7(X(e1, 0), V(e1, 0)), mul7(X(e1, 1), V(e1, 1))), aa(mul7(X(n, 0), V(n, 0)), mul7(X(n, 1), V(n, 1))))
    return asub(asub(zs(zm(zi(2), aZ), s), fdZ(X, V, e)), fdZ(V, X, e))


def qA(j): return lambda i, b: em(qZ(j, i, b))


def bZ(e, j):
    q = lambda i, b: qZ(j, i, b)
    e1, t = e; n = cnext(e)
    u = zs_(zs_(zm(zi(4), zm(aZ, za(q(e1, 0), q(n, 0)))), zm(zi(14), zm(ccZ(t), q(n, 0)))), zm(zi(14), zm(ccZ(t), q(e1, 0))))
    v = zs_(zm(zi(14), zm(csZ(t), q(n, 1))), zm(zi(14), zm(csZ(t), q(e1, 1))))
    return aa(em(u), zs(v, hZ1))


mPartner = [0, 2, 1, 4, 3, 6, 5, 7]
mSinZ = [zi(v) for v in (0, 1, -1, 1, -1, 1, -1, 0)]
def mswZ(j): return zi(8) if j in (0, 7) else zi(4)
def mswN(j): return zi(1) if j in (0, 7) else zi(2)
mPhiZ = [Z0, (-7, 7), (-7, 7), (0, 7), (0, 7), (7, 7), (7, 7), (0, 14)]
mMerZ = [Z0, (-3, 13), (-3, 13), (12, 11), (12, 11), (3, 1), (3, 1), (-24, 6)]
mBetaZ = [Z0, (21, 7), (21, 7), (0, 7), (0, 7), (-7, -7), (-7, -7), Z0]
cPhiZ = [(3892, 2996), (9590, -1099), (9590, -1099), (9478, 1428), (9478, 1428), (7406, 3759), (7406, 3759), (12488, 700)]
cMerZ = [(10976, 2744), (15714, 1689), (15714, 1689), (13690, 5240), (13690, 5240), (10282, 4027), (10282, 4027),
         (10884, -2224)]
cBetaZ = [Z0, (2702, 4249), (2702, 4249), (3318, -1246), (3318, -1246), (-3066, -1267), (-3066, -1267), Z0]


def entry(j, k, phi, mer, beta):
    if j == k:
        return em(zm(mswZ(j[0]), phi[j[0]] if j[1] == 0 else mer[j[0]]))
    if j[0] == mPartner[k[0]] and j[1] != k[1]:
        return zs(zm(zm(zm(mswZ(j[0]), beta[j[0]]), mSinZ[j[0]]), zi(1) if j[1] == 0 else zi(-1)), hZ1)
    return A0


def hZ(j, k): return entry(j, k, mPhiZ, mMerZ, mBetaZ)
def qEZ(j, k): return entry(j, k, cPhiZ, cMerZ, cBetaZ)
def kwZ(e): return zi(2) if e[1] == 0 else (2, 1)
wZ = (3, -1); tZ = (4, -1)

IDX = [(p, t) for p in range(8) for t in range(2)]          # the index t + 2 p of a pair
idx = lambda e: e[1] + 2 * e[0]


def gcoords(x):
    """the coefficients (× 98) of an element of the mirror in the powers of G = 7 z"""
    (a, b), (c, d) = x
    return [98*a + 49*b, 14*c + 7*d, 7*b, d]


def slot(x):
    c = gcoords(x)
    assert all(abs(v) < B for v in c), c
    return pack_entry(c)


def row(xs):
    r = 0
    for i, x in enumerate(xs):
        r += slot(x) << (1024 * i)
    return r


def fin8(p): return "(%d : Fin 8)" % p
def pair(e): return "((%d : Fin 8), (%d : Fin 2))" % e


def main():
    U = []
    for j in IDX:
        s = [None] * 128
        for e in IDX:
            f = fZ(e, j)
            for c in range(4):
                s[4 * idx(e) + c] = f[c]
            for r in range(2):
                s[64 + 16 * r + idx(e)] = gZ7(lambda i, b: rotZ(r, i, b), qA(j), e)
            s[96 + idx(e)] = bZ(e, j)
        for jp in IDX:
            s[112 + idx(jp)] = hZ(j, jp)
        U.append(s)
    # the weights of the slots: the value and its expression in Lean
    seven = zi(7)
    SC = [None] * 128; SX = [None] * 128
    for e in IDX:
        for c in range(4):
            SC[4 * idx(e) + c] = em(zm(zm(kwZ(e), zi(1568)), seven))
            SX[4 * idx(e) + c] = "kzK (kwZ %s) * kzK 1568 * ofRat 7" % pair(e)
        for r in range(2):
            SC[64 + 16 * r + idx(e)] = em(zn(zm(zm(kwZ(e), wZ), seven)))
            SX[64 + 16 * r + idx(e)] = "-(kzK (kwZ %s) * kzK wZ * ofRat 7)" % pair(e)
        SC[96 + idx(e)] = em(zn(zm(zm(kwZ(e), zi(49)), seven)))
        SX[96 + idx(e)] = "-(kzK (kwZ %s) * kzK 49 * ofRat 7)" % pair(e)
    for jp in IDX:
        SC[112 + idx(jp)] = em(zn(zm(zm(zm(zi(112), mswN(jp[0])), tZ), seven)))
        SX[112 + idx(jp)] = "-(kzK (112 * mswN %s * tZ) * ofRat 7)" % fin8(jp[0])
    QE = [[zs(zi(3136), qEZ(j, k)) for k in IDX] for j in IDX]
    mx = max(abs(v) for s in U for x in s for v in gcoords(x))
    print("largest digit of the tables: %d bits" % mx.bit_length())
    head = '''set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace ThomsonCompact.TailC.Centered
open ThomsonCompact.TailC.PK Finset
open Blueprint.Thomson.Tail.Implementation Blueprint.Thomson.Tail.Implementation.KQ
'''
    sc_lemmas = "\n".join("theorem vcSc_%d : dec vcD (scE %d) = %s := by\n  rw [← decQ_eq]; decide +kernel" % (l, l, SX[l])
                          for l in range(128))
    g_lemmas = "\n".join('''theorem vcG_dec_%d_%d : ∀ (t : Fin 2) (e : Fin 8 × Fin 2),
    azK (gZ7 (rotZ %d) (qA (%s, t)) e) = decQ vcD (uE (t.val + 2 * %d) (64 + 16 * %d + (e.2.val + 2 * e.1.val))) := by
  decide +kernel
''' % (r, p, r, fin8(p), p, r) for r in range(2) for p in range(8))
    open(os.path.join(OUT, "PackData.lean"), "w").write('''import ThomsonCompact.TailC.Centered.PackK

/-!
# TailC.Centered: the packed tables of the centred Gram

Generated by `tools/pilot/gen_centered.py`. `gramZ j k` (`Defs.lean`) is a sum of 128 products `w_l u_l(j) u_l(k)`:
`u_l(j)` are the four components `fZ e j c` of each contact (64), the forms `gZ7 (rotZ r) (qA j) e` with the two
rotations (32), `bZ e j` (16) and the entries `hZ j j'` (16); `w_l` are the weights. The row `j` of `vcU` holds
`u_l(j)`, `vcSc` the weights, `vcQE` the right sides `3136 qEZ j k`, all as polynomials in `G = 7 z` with the
denominator 98 (`N_radical_pack.lean`). `vc*_dec`: the entries are the images of the mirror (the kernel compares).
-/

''' + head + '''
/-- the denominator of the packed tables -/
def vcD : ℕ := 98

theorem vcD_ne : vcD ≠ 0 := by decide

/-- the 128 quantities of each mode -/
def vcU : List ℕ := [%s]
/-- the weights of the 128 products -/
def vcSc : ℕ := %d
/-- the right sides -/
def vcQE : List ℕ := [%s]

def uE (j l : ℕ) : PN := lkE (nthR 0 vcU j) l
def scE (l : ℕ) : PN := lkE vcSc l
def qeE (j k : ℕ) : PN := lkE (nthR 0 vcQE j) k

/-! ## The entries are the images of the mirror -/

theorem vcF_dec : ∀ (j e : Fin 8 × Fin 2) (c : Fin 4),
    azK (fZ e j c) = decQ vcD (uE (j.2.val + 2 * j.1.val) (4 * (e.2.val + 2 * e.1.val) + c.val)) := by
  decide +kernel

%s
theorem vcG_dec (r : Fin 2) (j e : Fin 8 × Fin 2) :
    azK (gZ7 (rotZ r) (qA j) e) = dec vcD (uE (j.2.val + 2 * j.1.val) (64 + 16 * r.val + (e.2.val + 2 * e.1.val))) := by
  rw [← decQ_eq]
  rcases j with ⟨p, t⟩
  fin_cases r <;> fin_cases p
  exacts [%s]

theorem vcB_dec : ∀ (j e : Fin 8 × Fin 2),
    azK (bZ e j) = decQ vcD (uE (j.2.val + 2 * j.1.val) (96 + (e.2.val + 2 * e.1.val))) := by
  decide +kernel

theorem vcH_dec : ∀ (j j' : Fin 8 × Fin 2),
    azK (hZ j j') = decQ vcD (uE (j.2.val + 2 * j.1.val) (112 + (j'.2.val + 2 * j'.1.val))) := by
  decide +kernel

theorem vcQE_dec : ∀ (j k : Fin 8 × Fin 2),
    azK (zs 3136 (qEZ j k)) = decQ vcD (qeE (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val)) := by
  decide +kernel

/-! ## The weights -/

%s

end ThomsonCompact.TailC.Centered
''' % (", ".join(str(row(s)) for s in U), row(SC), ", ".join(str(row(r)) for r in QE), g_lemmas,
       ", ".join("vcG_dec_%d_%d t e" % (r, p) for r in range(2) for p in range(8)), sc_lemmas))
    keys = "\n".join('''theorem vcKey_%d_%d : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG %d (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE %d (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel
''' % (p, t, t + 2 * p, t + 2 * p) for (p, t) in IDX)
    open(os.path.join(OUT, "PackRows.lean"), "w").write('''import ThomsonCompact.TailC.Centered.PackData

/-!
# TailC.Centered: the row checks by the packed arithmetic

Generated by `tools/pilot/gen_centered.py`. `vcKey_*`: for each mode `j` and all `k` the kernel computes the sum of
the 128 products on the packed tables and compares it with the right side. `azK_gramZ`: the image of `gramZ j k`
is this sum. Together: `rows : ∀ j, rowOk j` (before: 16 modules `Row*` on the mirror itself, 18 s each).
-/

''' + head + '''
/-- the 128 products of `gramZ j k` (the modes by their numbers) -/
def fG (j k : ℕ) (l : ℕ) : PN × PN × PN := (scE l, uE j l, uE k l)

%s
theorem vcKey (j k : Fin 8 × Fin 2) :
    eqK 1 (dot3F (fG (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val)) 128) (vcD * vcD)
      (ent (qeE (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val))) = true := by
  rcases j with ⟨p, t⟩
  fin_cases p <;> fin_cases t
  exacts [%s]

theorem azK_gramZ (j k : Fin 8 × Fin 2) :
    azK (gramZ j k) = ∑ l ∈ range 128, dec vcD (fG (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val) l).1 *
      dec vcD (fG (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val) l).2.1 *
      dec vcD (fG (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val) l).2.2 := by
  simp only [gramZ, azK_sub, azK_sum, azK_zs, azK_mul7, azK_add, Fintype.sum_prod_type, Fin.sum_univ_eight,
    Fin.sum_univ_two, Fin.sum_univ_four, vcF_dec, vcG_dec, vcB_dec, vcH_dec, decQ_eq, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fG, %s]
  ring

theorem rows : ∀ j, rowOk j := by
  intro j k
  apply azK_injective
  rw [azK_gramZ, pk_close vcD_ne _ 128 (by norm_num) _ (vcKey j k), ← decQ_eq, ← vcQE_dec]

end ThomsonCompact.TailC.Centered
''' % (keys, ", ".join("vcKey_%d_%d k" % e for e in IDX), ", ".join("vcSc_%d" % l for l in range(128))))
    print("written")


if __name__ == "__main__":
    main()
