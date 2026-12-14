#!/usr/bin/env python3
"""The Gram matrices of the stress forms in the Fourier basis (`N_signed_mean/N_gram_mirror.lean`) on the packed
arithmetic (`N_radical_pack.lean`).

Writes `AllS/Units/N_GI/N_signed_mean/N_gram_pack.lean`: the integer mirrors of the three statements
(`hRowOk`, `bRowOk`, `dOk`, as before) and their proofs: the images of the sums in the field `KQ` are sums of
products of entries of two packed tables (the Fourier modes at the vertices), which the kernel computes.

  gen_grammirror.py <tree>
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from packtab import pack_entry, B
import gen_centered as C
from gen_centered import zm, za, zn, zi, zs, em, hZ1, A0, Z0, an, aa, IDX, idx, gcoords

sys.set_int_max_str_digits(0)
TREE = sys.argv[1] if len(sys.argv) > 1 else "."
OUT = os.path.join(TREE, "AllS/Units/N_GI/N_signed_mean")

cmZ = lambda b: (-2, -1) if b == 0 else (2, 0)
mRadZ = [Z0, (7, 7), (7, 7), (14, 7), (14, 7), (-7, -7), (-7, -7), (-28, -14)]
mDZ = [Z0, (-4, 8), (-4, 8), (2, 10), (2, 10), (4, 6), (4, 6), (-4, 8)]
kwT = lambda t: zi(2) if t == 0 else (2, 1)


def bEZ(j, k):
    if j[1] == 0:
        return em(zn(zm(zm(C.mswZ(j[0]), C.mBetaZ[j[0]]), C.mSinZ[j[0]]))) if k == C.mPartner[j[0]] else A0
    return zs(zm(C.mswZ(j[0]), mRadZ[j[0]]), hZ1) if k == j[0] else A0


def dEZ(j, k): return zm(C.mswZ(j), mDZ[j]) if j == k else Z0


def slot(x):
    c = gcoords(x)
    assert all(abs(v) < B for v in c), c
    return pack_entry(c)


def row(xs):
    r = 0
    for i, x in enumerate(xs):
        r += slot(x) << (1024 * i)
    return r


# ---- the scalars: for the type t of a contact ten numbers
def scalars(t):
    kw = kwT(t); s7 = zi(7)
    return [
        (em(zm(zm(kw, zm(zi(2), C.aZ)), s7)), "kzK (kwT %d) * kzK (2 * aZ) * ofRat 7"),
        (em(zn(zm(zm(kw, zm(s7, C.ccZ(t))), s7))), "-(kzK (kwT %d) * kzK (7 * ccZ %d) * ofRat 7)"),
        (zs(zm(zm(kw, C.csZ(t)), zi(49)), hZ1), "kzK (kwT %d) * kzK (csZ %d) * (ofRat 7 * ofRat 7 * azK hZ1)"),
        (an(zs(zm(zm(kw, C.csZ(t)), zi(49)), hZ1)), "-(kzK (kwT %d) * kzK (csZ %d) * (ofRat 7 * ofRat 7 * azK hZ1))"),
        (em(zn(zm(zm(kw, C.dZ(t)), s7))), "-(kzK (kwT %d) * kzK (dZ %d) * ofRat 7)"),
        (em(zn(zm(zm(s7, kw), C.csZ(t)))), "-(kzK 7 * kzK (kwT %d) * kzK (csZ %d))"),
        (zs(zn(zm(zm(s7, kw), cmZ(t))), hZ1), "-(kzK 7 * kzK (kwT %d) * kzK (cmZ %d) * azK hZ1)"),
        (em(zm(zm(s7, kw), C.csZ(t))), "kzK 7 * kzK (kwT %d) * kzK (csZ %d)"),
        (em(zm(kw, C.aZ)), "kzK (kwT %d) * kzK aZ"),
        (em(zn(zm(kw, C.aZ))), "-(kzK (kwT %d) * kzK aZ)"),
    ]


SC = scalars(0) + scalars(1)
sc_lemmas = "\n".join("theorem gmSc_%d : dec gmD (gscE %d) = %s := by\n  rw [← decQ_eq]; decide +kernel"
                      % (i, i, s[1] % tuple([i // 10] * s[1].count("%d"))) for i, s in enumerate(SC))
NXT = lambda p, t: (p + (1 if t == 0 else 2)) % 8
co = lambda i, b: b + 2 * i


# the products of one contact, by the type t of the contact, its first vertex p and its second vertex n
H_TERMS = [(0, "p", 0, "p", 0), (0, "p", 1, "p", 1), (0, "n", 0, "n", 0), (0, "n", 1, "n", 1),
           (1, "p", 0, "n", 0), (2, "p", 0, "n", 1), (3, "p", 1, "n", 0), (4, "p", 1, "n", 1),
           (1, "n", 0, "p", 0), (2, "n", 1, "p", 0), (3, "n", 0, "p", 1), (4, "n", 1, "p", 1)]


def fH_cases():
    return "\n".join("  | %d => (gscE (10 * t + %d), gqE j (%d + 2 * %s), gqE k (%d + 2 * %s))" % (m, a, xb, xi, vb, vi)
                     for m, (a, xi, xb, vi, vb) in enumerate(H_TERMS))


def fB_cases():
    terms = [(5, "n", "p", 0), (6, "n", "p", 1), (7, "p", "n", 0), (6, "p", "n", 1)]
    return "\n".join("  | %d => (gscE (10 * t + %d), gmE k %s, gqE j (%d + 2 * %s))" % (m, a, mi, xb, xi)
                     for m, (a, mi, xi, xb) in enumerate(terms))


def fD_cases():
    terms = [(8, "p", "p"), (9, "p", "n"), (9, "n", "p"), (8, "n", "n")]
    return "\n".join("  | %d => (gscE (10 * t + %d), gmE j %s, gmE k %s)" % (m, a, x, v) for m, (a, x, v) in enumerate(terms))


Q = [[em(C.qZ(j, c // 2, c % 2)) for c in range(16)] for j in IDX]
M = [[em(C.msrZ(k, i)) for i in range(8)] for k in range(8)]
HT = [[zs(zi(112), C.hZ(j, k)) for k in IDX] for j in IDX]
BT = [[zs(zi(16), bEZ(j, k)) for k in range(8)] for j in IDX]
DT = [[em(zm(zi(8), dEZ(j, k))) for k in range(8)] for j in range(8)]
nl = lambda t: "[" + ", ".join(str(row(r)) for r in t) + "]"
cn = "\n".join("theorem cnext_%d_%d : cnext ((%d : Fin 8), (%d : Fin 2)) = (%d : Fin 8) := rfl" % (p, t, p, t, NXT(p, t))
               for p in range(8) for t in range(2))
CN = ", ".join("cnext_%d_%d" % (p, t) for p in range(8) for t in range(2))
SCL = ", ".join("gmSc_%d" % i for i in range(20))
hkeys = "\n".join('''theorem gmH_key_%d_%d : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fH %d (k.2.val + 2 * k.1.val)) 192) (gmD * gmD) (ent (ghE %d (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel
''' % (p, t, t + 2 * p, t + 2 * p) for (p, t) in IDX)
NORM = "Fin.val_zero, Fin.val_one, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul"
src = '''import ThomsonCompact.TailC.Centered.PackK

/-!
# The Gram matrices of the stress forms in the Fourier basis: the integer identities

The three statements about the integer mirror (`ThomsonCompact/TailC/Centered/Defs.lean`) from which
`N_gram_mirror.lean` gets `meanH_raw`, `meanB_raw` and `meanD_raw`:

* `hRowOk j`: `Σ_e kwZ e · gZ7 (qA j) (qA k) e = 112 hZ j k` (the form `stressH`),
* `bRowOk j`: `7 Σ_e bT e j k = 16 bEZ j k` (the form `stressB`),
* `dOk`: `Σ_e dT e j k = 8 dEZ j k` (the form `stressD`).

Their images in the field `KQ` (`azK`, `kzK`) are sums of products of a scalar and two entries of the tables
`gmQ` (the Fourier modes at the vertices) and `gmM`; the kernel computes these sums on the packed tables
(`N_radical_pack.lean`). Generated by `tools/pilot/gen_grammirror.py`.
(In the published repository: 33 modules that prove the 448 entries with `norm_num` and `ring`, 1064 s.)
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace ThomsonCompact.TailC.Centered
open ThomsonCompact.TailC.PK Finset
open Blueprint.Thomson.Tail.Implementation Blueprint.Thomson.Tail.Implementation.KQ

/-! ## The statements -/

/-- The row `j` of the Gram matrix of `stressH`: `784 stressH (q_j, q_k) = 112 · (7 meanHEntry j k)`. -/
def hRowOk (j : Fin 8 × Fin 2) : Prop :=
  ∀ k : Fin 8 × Fin 2, ∑ e : Fin 8 × Fin 2, zs (kwZ e) (gZ7 (qA j) (qA k) e) = zs 112 (hZ j k)

/-- `2 contactMeridianFactor`. -/
def cmZ (b : Fin 2) : ℤ√2 := if b = 0 then ⟨-2, -1⟩ else 2

/-- `7 meanRadialFactor`, `7 meanDEigen`. -/
def mRadZ : Fin 8 → ℤ√2 := ![0, ⟨7, 7⟩, ⟨7, 7⟩, ⟨14, 7⟩, ⟨14, 7⟩, ⟨-7, -7⟩, ⟨-7, -7⟩, ⟨-28, -14⟩]
def mDZ : Fin 8 → ℤ√2 := ![0, ⟨-4, 8⟩, ⟨-4, 8⟩, ⟨2, 10⟩, ⟨2, 10⟩, ⟨4, 6⟩, ⟨4, 6⟩, ⟨-4, 8⟩]

/-- `16 ·` the term of the contact `e` of `stressB (meanTangentRaw j) (meanScalarRaw k) / packingRadius`. -/
def bT (e : Fin 8 × Fin 2) (j : Fin 8 × Fin 2) (k : Fin 8) : AZ :=
  zs (kwZ e) (zs (-(msrZ k (cnext e))) (em (csZ e.2 * qZ j e.1 0) + zs (cmZ e.2 * qZ j e.1 1) hZ1) -
    zs (msrZ k e.1) (em (-(csZ e.2 * qZ j (cnext e) 0)) + zs (cmZ e.2 * qZ j (cnext e) 1) hZ1))

/-- `7 meanBEntry j k / packingRadius`. -/
def bEZ (j : Fin 8 × Fin 2) (k : Fin 8) : AZ :=
  if j.2 = 0 then (if k = mPartner j.1 then em (-(mswZ j.1 * mBetaZ j.1 * mSinZ j.1)) else 0)
  else if k = j.1 then zs (mswZ j.1 * mRadZ j.1) hZ1 else 0

/-- The row `j` of the Gram matrix of `stressB`. -/
def bRowOk (j : Fin 8 × Fin 2) : Prop :=
  ∀ k : Fin 8, zs 7 (∑ e : Fin 8 × Fin 2, bT e j k) = zs 16 (bEZ j k)

/-- `56 ·` the term of the contact `e` of `stressD (meanScalarRaw j) (meanScalarRaw k)`. -/
def dT (e : Fin 8 × Fin 2) (j k : Fin 8) : ℤ√2 :=
  kwZ e * aZ * (msrZ j e.1 - msrZ j (cnext e)) * (msrZ k e.1 - msrZ k (cnext e))

/-- `7 meanDEntry j k`. -/
def dEZ (j k : Fin 8) : ℤ√2 := if j = k then mswZ j * mDZ j else 0

/-! ## The packed tables -/

/-- the denominator of the packed tables -/
def gmD : ℕ := 98

theorem gmD_ne : gmD ≠ 0 := by decide

/-- `qZ j i b`: the row of the mode `j`, the entry `b + 2 i` -/
def gmQ : List ℕ := %(Q)s
/-- `msrZ k i` -/
def gmM : List ℕ := %(M)s
/-- `112 hZ j k`, `16 bEZ j k`, `8 dEZ j k` -/
def gmHt : List ℕ := %(HT)s
def gmBt : List ℕ := %(BT)s
def gmDt : List ℕ := %(DT)s
/-- the scalars: ten for each type of contact -/
def gmSc : ℕ := %(SC)d

def gqE (j c : ℕ) : PN := lkE (nthR 0 gmQ j) c
def gmE (k i : ℕ) : PN := lkE (nthR 0 gmM k) i
def ghE (j k : ℕ) : PN := lkE (nthR 0 gmHt j) k
def gbE (j k : ℕ) : PN := lkE (nthR 0 gmBt j) k
def gdE (j k : ℕ) : PN := lkE (nthR 0 gmDt j) k
def gscE (l : ℕ) : PN := lkE gmSc l

theorem gmQ_dec : ∀ (j : Fin 8 × Fin 2) (i : Fin 8) (b : Fin 2),
    kzK (qZ j i b) = decQ gmD (gqE (j.2.val + 2 * j.1.val) (b.val + 2 * i.val)) := by decide +kernel

theorem gmM_dec : ∀ k i : Fin 8, kzK (msrZ k i) = decQ gmD (gmE k.val i.val) := by decide +kernel

theorem gmHt_dec : ∀ j k : Fin 8 × Fin 2,
    azK (zs 112 (hZ j k)) = decQ gmD (ghE (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val)) := by decide +kernel

theorem gmBt_dec : ∀ (j : Fin 8 × Fin 2) (k : Fin 8),
    azK (zs 16 (bEZ j k)) = decQ gmD (gbE (j.2.val + 2 * j.1.val) k.val) := by decide +kernel

theorem gmDt_dec : ∀ j k : Fin 8, kzK (8 * dEZ j k) = decQ gmD (gdE j.val k.val) := by decide +kernel

theorem kzK_qZ (j : Fin 8 × Fin 2) (i : Fin 8) (b : Fin 2) :
    kzK (qZ j i b) = dec gmD (gqE (j.2.val + 2 * j.1.val) (b.val + 2 * i.val)) := by
  rw [gmQ_dec, decQ_eq]

theorem azK_qA (j : Fin 8 × Fin 2) (i : Fin 8) (b : Fin 2) :
    azK (qA j i b) = dec gmD (gqE (j.2.val + 2 * j.1.val) (b.val + 2 * i.val)) := by
  rw [← kzK_qZ, qA, azK_em]

theorem kzK_msrZ (k i : Fin 8) : kzK (msrZ k i) = dec gmD (gmE k.val i.val) := by
  rw [gmM_dec, decQ_eq]

%(sc_lemmas)s

%(cn)s

/-! ## The form `stressH` -/

/-- the products of a contact of the type `t` from the vertex `p` to the vertex `n` -/
def fHe (j k p t n : ℕ) : ℕ → PN × PN × PN
%(fH)s
  | _ => ((0, 0), (0, 0), (0, 0))

/-- the 192 products of `Σ_e kwZ e · gZ7 (qA j) (qA k) e`: the contact `l / 12 = t + 2 p` -/
def fH (j k : ℕ) (l : ℕ) : PN × PN × PN :=
  fHe j k (l / 12 / 2) (l / 12 %% 2) ((l / 12 / 2 + 1 + l / 12 %% 2) %% 8) (l %% 12)

%(hkeys)s
theorem gmH_key (j k : Fin 8 × Fin 2) :
    eqK 1 (dot3F (fH (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val)) 192) (gmD * gmD)
      (ent (ghE (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val))) = true := by
  rcases j with ⟨p, t⟩
  fin_cases p <;> fin_cases t
  exacts [%(hkl)s]

theorem azK_hsum (j k : Fin 8 × Fin 2) :
    azK (∑ e : Fin 8 × Fin 2, zs (kwZ e) (gZ7 (qA j) (qA k) e)) =
      ∑ l ∈ range 192, dec gmD (fH (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val) l).1 *
        dec gmD (fH (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val) l).2.1 *
        dec gmD (fH (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val) l).2.2 := by
  simp only [azK_sum, azK_zs, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two, gZ7, fdZ, azK_sub, azK_add,
    azK_mul7, azK_qA, kwZ_eq, %(CN)s, %(NORM)s]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fH, fHe, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, %(SCL)s]
  ring

theorem hRowOk_all (j : Fin 8 × Fin 2) : hRowOk j := by
  intro k
  apply azK_injective
  rw [azK_hsum, pk_close gmD_ne _ 192 (by norm_num) _ (gmH_key j k), ← decQ_eq, ← gmHt_dec]

/-! ## The form `stressB` -/

/-- the products of a contact of the type `t` from the vertex `p` to the vertex `n` -/
def fBe (j k p t n : ℕ) : ℕ → PN × PN × PN
%(fB)s
  | _ => ((0, 0), (0, 0), (0, 0))

def fB (j k : ℕ) (l : ℕ) : PN × PN × PN :=
  fBe j k (l / 4 / 2) (l / 4 %% 2) ((l / 4 / 2 + 1 + l / 4 %% 2) %% 8) (l %% 4)

theorem gmB_key : ∀ (j : Fin 8 × Fin 2) (k : Fin 8),
    eqK 1 (dot3F (fB (j.2.val + 2 * j.1.val) k.val) 64) (gmD * gmD) (ent (gbE (j.2.val + 2 * j.1.val) k.val)) = true := by
  decide +kernel

theorem azK_bsum (j : Fin 8 × Fin 2) (k : Fin 8) :
    azK (zs 7 (∑ e : Fin 8 × Fin 2, bT e j k)) =
      ∑ l ∈ range 64, dec gmD (fB (j.2.val + 2 * j.1.val) k.val l).1 *
        dec gmD (fB (j.2.val + 2 * j.1.val) k.val l).2.1 * dec gmD (fB (j.2.val + 2 * j.1.val) k.val l).2.2 := by
  simp only [azK_zs, azK_sum, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two, bT, azK_sub, azK_add,
    azK_em, kzK_mul, kzK_neg, kzK_qZ, kzK_msrZ, kwZ_eq, %(CN)s, %(NORM)s]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fB, fBe, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, %(SCL)s]
  ring

theorem bRowOk_all (j : Fin 8 × Fin 2) : bRowOk j := by
  intro k
  apply azK_injective
  rw [azK_bsum, pk_close gmD_ne _ 64 (by norm_num) _ (gmB_key j k), ← decQ_eq, ← gmBt_dec]

/-! ## The form `stressD` -/

/-- the products of a contact of the type `t` from the vertex `p` to the vertex `n` -/
def fDe (j k p t n : ℕ) : ℕ → PN × PN × PN
%(fD)s
  | _ => ((0, 0), (0, 0), (0, 0))

def fD (j k : ℕ) (l : ℕ) : PN × PN × PN :=
  fDe j k (l / 4 / 2) (l / 4 %% 2) ((l / 4 / 2 + 1 + l / 4 %% 2) %% 8) (l %% 4)

theorem gmD_key : ∀ j k : Fin 8,
    eqK 1 (dot3F (fD j.val k.val) 64) (gmD * gmD) (ent (gdE j.val k.val)) = true := by
  decide +kernel

theorem kzK_dsum (j k : Fin 8) :
    kzK (∑ e : Fin 8 × Fin 2, dT e j k) =
      ∑ l ∈ range 64, dec gmD (fD j.val k.val l).1 * dec gmD (fD j.val k.val l).2.1 *
        dec gmD (fD j.val k.val l).2.2 := by
  simp only [kzK_sum, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two, dT, kzK_mul, kzK_sub, kzK_add, kzK_msrZ,
    kwZ_eq, %(CN)s, %(NORM)s]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fD, fDe, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, %(SCL)s]
  ring

theorem dOk : ∀ j k : Fin 8, ∑ e : Fin 8 × Fin 2, dT e j k = 8 * dEZ j k := by
  intro j k
  apply kzK_injective
  rw [kzK_dsum, pk_close gmD_ne _ 64 (by norm_num) _ (gmD_key j k), ← decQ_eq, ← gmDt_dec]

end ThomsonCompact.TailC.Centered
''' % dict(Q=nl(Q), M=nl(M), HT=nl(HT), BT=nl(BT), DT=nl(DT), SC=row([s[0] for s in SC]), sc_lemmas=sc_lemmas, cn=cn,
           fH=fH_cases(), fB=fB_cases(), fD=fD_cases(), hkeys=hkeys,
           hkl=", ".join("gmH_key_%d_%d k" % e for e in IDX), CN=CN, NORM=NORM, SCL=SCL)
open(os.path.join(OUT, "N_gram_pack.lean"), "w").write(src)
print("written N_gram_pack.lean", len(src))

# ---- N_gram_mirror.lean keeps the evaluation of the mirrors
f = os.path.join(OUT, "N_gram_mirror.lean")
cur = open(f).read()
if "theorem hRowOk_0_0" in cur:
    a = cur.index("/-! ## The evaluation of the mirrors -/")
    new = '''import ThomsonCompact.TailC.Centered.MirrorBase
import AllS.Units.N_GI.N_signed_mean.N_gram_pack

/-!
# The Gram matrices of the stress forms in the Fourier basis

`stressH (meanTangentRaw j) (meanTangentRaw k) = meanHEntry j k`, `stressB (meanTangentRaw j) (meanScalarRaw k) =
meanBEntry j k` and `stressD (meanScalarRaw j) (meanScalarRaw k) = meanDEntry j k`: the entries are numbers of
`ℚ(√2)[packingZHeight]` (the second one times `packingRadius`). The identities hold in the integer mirror
`AZ = ℤ√2 × ℤ√2` of `ThomsonCompact/TailC/Centered` (`N_gram_pack.lean`: `hRowOk_all`, `bRowOk_all`, `dOk`, checked
by the kernel), and the evaluation `ι` of the mirror (`MirrorBase.lean`) gives the real statements. This replaces
33 modules that proved the 448 entries one at a time with `norm_num` and `ring` (1064 s).
-/

namespace ThomsonCompact.TailC.Centered
open ThomsonCompact.TailC Finset
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation

''' + cur[a:]
    open(f, "w").write(new)
    print("rewrote N_gram_mirror.lean")
