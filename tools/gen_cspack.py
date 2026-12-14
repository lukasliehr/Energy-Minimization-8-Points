#!/usr/bin/env python3
"""The Gram matrix of the contact form in the raw boundary basis (`N_contact_spectrum`) by the packed arithmetic.

Writes `AllS/Units/N_GI/N_contact_spectrum/N_gram_pack.lean`: the coordinates of the thirteen raw vectors in the
field `KQ` (`N_radical_pack.lean`), the contact rows `lamK`, their Gram sums by `dot3F`, and
`contactGram_raw` (in the published repository thirteen modules `N_gram_row_*` of `norm_num` proofs, 343 s).

  gen_cspack.py <tree>
"""
import os, sys
from fractions import Fraction as Fr
from math import lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from packtab import to_g, pack_entry, B

sys.set_int_max_str_digits(0)
TREE = sys.argv[1] if len(sys.argv) > 1 else "."
OUT = os.path.join(TREE, "AllS/Units/N_GI/N_contact_spectrum")


def K(*x): return tuple(Fr(v) for v in x)


def mul(x, y):
    x0, x1, x2, x3 = x; y0, y1, y2, y3 = y
    return (x0*y0 + 2*x1*y1 - (x2*y2 + 2*x3*y3)/7 + 4*(x2*y3 + x3*y2)/7,
            x0*y1 + x1*y0 + 2*(x2*y2 + 2*x3*y3)/7 - (x2*y3 + x3*y2)/7,
            x0*y2 + 2*x1*y3 + x2*y0 + 2*x3*y1,
            x0*y3 + x1*y2 + x2*y1 + x3*y0)


def add(*xs):
    r = K(0, 0, 0, 0)
    for x in xs:
        r = tuple(a + b for a, b in zip(r, x))
    return r


def neg(x): return tuple(-a for a in x)
def sub(x, y): return add(x, neg(y))
def sm(c, x): return tuple(Fr(c) * a for a in x)
def prod(*xs):
    r = ONE
    for x in xs:
        r = mul(r, x)
    return r


ZERO = K(0, 0, 0, 0); ONE = K(1, 0, 0, 0)
rt = K(0, Fr(1, 2), 0, 0)                  # √2/2
z = K(0, 0, 1, 0); h = K(Fr(-1, 7), Fr(2, 7), 0, 0); kap = K(1, Fr(1, 2), 0, 0)
ac = [ONE, rt, ZERO, neg(rt), neg(ONE), neg(rt), ZERO, rt]
as_ = [ZERO, rt, ONE, rt, ZERO, neg(rt), neg(ONE), neg(rt)]
ls = [sm(v, ONE) for v in (1, -1, 1, -1, 1, -1, 1, -1)]
c2 = [sm(v, ONE) for v in (1, 0, -1, 0, 1, 0, -1, 0)]
s2 = [sm(v, ONE) for v in (0, 1, 0, -1, 0, 1, 0, -1)]


def raw(k, i, b):
    c3 = mul(ls[i], ac[i]); s3 = neg(mul(ls[i], as_[i]))
    t = [(ZERO, ONE), (ac[i], ZERO), (as_[i], ZERO), (ZERO, ac[i]), (ZERO, as_[i]), (c2[i], ZERO), (s2[i], ZERO),
         (ZERO, c2[i]), (ZERO, s2[i]), (s3, mul(z, c3)), (c3, neg(mul(z, s3))), (ls[i], ZERO), (ZERO, ls[i])]
    return t[k][b]


sin2 = [rt, ONE]; mer2 = [neg(kap), ONE]


def lam(p, t, k):
    n = (p + (1 if t == 0 else 2)) % 8
    return add(mul(sin2[t], sub(raw(k, p, 0), raw(k, n, 0))), prod(z, mer2[t], add(raw(k, p, 1), raw(k, n, 1))))


one_h = add(ONE, h)
d0 = [sm(128, prod(h, kap, kap)), sm(16, sub(ONE, rt)), sm(16, sub(ONE, rt)), sm(32, prod(h, kap, kap, add(ONE, rt))),
      sm(32, prod(h, kap, kap, add(ONE, rt))), sm(16, ONE), sm(16, ONE), sm(32, prod(h, kap, kap)),
      sm(32, prod(h, kap, kap)), sm(16, prod(one_h, one_h, add(ONE, rt))), sm(16, prod(one_h, one_h, add(ONE, rt))),
      sm(64, ONE), ZERO]
d1 = [sm(128, h), sm(32, ONE), sm(32, ONE), sm(32, h), sm(32, h), sm(64, ONE), sm(64, ONE), ZERO, ZERO,
      sm(32, prod(one_h, one_h)), sm(32, prod(one_h, one_h)), ZERO, sm(128, h)]
m1 = [neg(sm(16, mul(z, kap))), sm(32, z)]
m2 = [neg(sm(32, prod(z, kap, rt))), ZERO]


def gA(t, j, k):
    if j == k:
        return (d0 if t == 0 else d1)[j]
    if {j, k} == {1, 4}: return m1[t]
    if {j, k} == {2, 3}: return neg(m1[t])
    if {j, k} == {5, 8}: return m2[t]
    if {j, k} == {6, 7}: return neg(m2[t])
    return ZERO


# the identity that the kernel will check
for t in range(2):
    for j in range(13):
        for k in range(13):
            s = ZERO
            for p in range(8):
                s = add(s, mul(lam(p, t, j), lam(p, t, k)))
            assert sm(4, s) == gA(t, j, k), (t, j, k)
print("the Gram identities hold in exact arithmetic")

LAM = [[lam(p, t, k) for p in range(8)] for t in range(2) for k in range(13)]
GA = [[[gA(t, j, k) for k in range(13)] for j in range(13)] for t in range(2)]
SC = [ONE, sm(4, ONE)]
D = 1
for e in [x for r in LAM for x in r] + [x for a in GA for r in a for x in r] + SC:
    for v in to_g(e):
        D = lcm(D, Fr(v).denominator)
print("common denominator", D)


def row(entries):
    r = 0
    for i, e in enumerate(entries):
        c = [Fr(v) * D for v in to_g(e)]
        assert all(v.denominator == 1 and abs(v) < B for v in c)
        r += pack_entry([int(v) for v in c]) << (1024 * i)
    return r


nl = lambda t: "[" + ", ".join(str(row(r)) for r in t) + "]"
src = '''import AllS.Units.N_GI.N_contact_spectrum.N_gram_data
import AllS.Units.N_GI.N_signed_mean.N_radical_pack

/-!
# The Gram matrix of the contact form in the raw boundary basis, by the packed arithmetic

`contactGram w (contactRawVector j) (contactRawVector k) = contactGramEntry w j k` for the thirteen raw vectors.
The coordinates of the raw vectors are numbers of the field `KQ` (`rawK`), the contact rows are `-2 R · lamK`, and
the Gram matrix is `R² (S₀ + w S₁)` with `S_t = 4 Σ_p lamK (p, t) j · lamK (p, t) k`. The kernel computes the sums
`S_t` on packed tables (`csKey`) and compares them with the table `gA t`, which is `contactGramEntry` divided by
`R²`. The tables are generated by `tools/pilot/gen_cspack.py`.
(In the published repository: thirteen modules `N_gram_row_*`, each entry by `norm_num` and `ring`, 343 s.)
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace Blueprint.Thomson.Tail.Implementation
open ThomsonCompact.TailC.PK Finset KQ

/-! ## The scalars -/

/-- `contactKappa = 1 + √2/2` and `√2/2` in the field -/
def kapK : KQ := ⟨1, 1/2, 0, 0⟩
def rtK : KQ := ⟨0, 1/2, 0, 0⟩

theorem hinvR : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hs]

theorem evR_kapK : evR kapK = contactKappa := by
  rw [contactKappa_formula, kapK, evR_mk]; push_cast; ring

theorem evR_rtK : evR rtK = Real.sqrt 2 / 2 := by
  rw [rtK, evR_mk]; push_cast; ring

def acK : Fin 8 → KQ := ![1, rtK, 0, -rtK, -1, -rtK, 0, rtK]
def asK : Fin 8 → KQ := ![0, rtK, 1, rtK, 0, -rtK, -1, -rtK]
def lsK : Fin 8 → KQ := ![1, -1, 1, -1, 1, -1, 1, -1]
def c2K : Fin 8 → KQ := ![1, 0, -1, 0, 1, 0, -1, 0]
def s2K : Fin 8 → KQ := ![0, 1, 0, -1, 0, 1, 0, -1]

theorem acK_ev (i : Fin 8) : evR (acK i) = angularCos i := by
  fin_cases i <;> simp [acK, angularCos, evR_one, evR_zero, evR_neg, evR_rtK, hinvR]
theorem asK_ev (i : Fin 8) : evR (asK i) = angularSin i := by
  fin_cases i <;> simp [asK, angularSin, evR_one, evR_zero, evR_neg, evR_rtK, hinvR]
theorem lsK_ev (i : Fin 8) : evR (lsK i) = layerSign i := by
  fin_cases i <;> simp [lsK, layerSign, evR_one, evR_neg]
theorem c2K_ev (i : Fin 8) : evR (c2K i) = boundaryCos2 i := by
  fin_cases i <;> simp [c2K, boundaryCos2, evR_one, evR_zero, evR_neg]
theorem s2K_ev (i : Fin 8) : evR (s2K i) = boundarySin2 i := by
  fin_cases i <;> simp [s2K, boundarySin2, evR_one, evR_zero, evR_neg]

def sinK2 (t : Fin 2) : KQ := if t = 0 then rtK else 1
def merK2 (t : Fin 2) : KQ := if t = 0 then -kapK else 1

theorem sinK2_ev (t : Fin 2) : evR (sinK2 t) = contactSine t := by
  fin_cases t <;> simp [sinK2, contactSine, evR_rtK, evR_one, hinvR]
theorem merK2_ev (t : Fin 2) : evR (merK2 t) = contactMeridianFactor t := by
  fin_cases t <;> simp [merK2, contactMeridianFactor, evR_kapK, evR_neg, evR_one]

/-! ## The raw vectors and the contact rows -/

/-- the coordinates of the raw vector `k` -/
def rawK (k : Fin 13) (i : Fin 8) : Fin 2 → KQ :=
  (![![0, 1], ![acK i, 0], ![asK i, 0], ![0, acK i], ![0, asK i], ![c2K i, 0], ![s2K i, 0], ![0, c2K i],
     ![0, s2K i], ![-(lsK i * asK i), zK * (lsK i * acK i)], ![lsK i * acK i, -(zK * (-(lsK i * asK i)))],
     ![lsK i, 0], ![0, lsK i]] : Fin 13 → Fin 2 → KQ) k

theorem contactRawVector_apply (k : Fin 13) (i : Fin 8) (b : Fin 2) :
    (contactRawVector k) (i, b) = boundaryRawPair (boundaryBasisIndex k) i b := rfl

theorem rawK_ev (k : Fin 13) (i : Fin 8) (b : Fin 2) :
    boundaryRawPair (boundaryBasisIndex k) i b = evR (rawK k i b) := by
  fin_cases k <;> fin_cases b <;>
    simp [boundaryRawPair, boundaryBasisIndex, rawK, boundaryCos3, boundarySin3, evR_mul, evR_neg, evR_zero,
      evR_one, acK_ev, asK_ev, lsK_ev, c2K_ev, s2K_ev, evR_zK]

/-- the contact row of the raw vector `k`, divided by `-2 R` -/
def lamK (e : ContactIndex) (k : Fin 13) : KQ :=
  sinK2 e.2 * (rawK k e.1 0 - rawK k (contactNext e) 0) +
    zK * merK2 e.2 * (rawK k e.1 1 + rawK k (contactNext e) 1)

theorem contactLinear_raw (e : ContactIndex) (k : Fin 13) :
    contactLinear (contactRawVector k) e.1 (contactNext e) = -2 * packingRadius * evR (lamK e k) := by
  rw [contactLinear_cyclic_formula]
  simp only [contactRawVector_apply, rawK_ev, lamK, evR_add, evR_mul, evR_sub, sinK2_ev, merK2_ev, evR_zK]

theorem contactGram_K (w : ℝ) (j k : Fin 13) :
    contactGram w (contactRawVector j) (contactRawVector k) =
      packingRadius ^ 2 * (evR (ofRat 4 * ∑ p : Fin 8, lamK (p, 0) j * lamK (p, 0) k) +
        w * evR (ofRat 4 * ∑ p : Fin 8, lamK (p, 1) j * lamK (p, 1) k)) := by
  unfold contactGram
  rw [Fintype.sum_prod_type]
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  calc _ = ∑ p : Fin 8, (4 * packingRadius ^ 2 * (evR (lamK (p, 0) j) * evR (lamK (p, 0) k)) +
          4 * packingRadius ^ 2 * w * (evR (lamK (p, 1) j) * evR (lamK (p, 1) k))) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Fin.sum_univ_two, contactLinear_raw (p, 0) j, contactLinear_raw (p, 0) k, contactLinear_raw (p, 1) j,
          contactLinear_raw (p, 1) k]
        simp only [if_neg h10, eq_self_iff_true, if_true]
        ring
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [evR_mul, evR_sum, evR_ofRat]
        push_cast
        ring

/-! ## The table of the entries -/

def csD0 : Fin 13 → KQ :=
  ![ofRat 128 * hK * kapK * kapK, ofRat 16 * (1 - rtK), ofRat 16 * (1 - rtK),
    ofRat 32 * hK * kapK * kapK * (1 + rtK), ofRat 32 * hK * kapK * kapK * (1 + rtK), ofRat 16, ofRat 16,
    ofRat 32 * hK * kapK * kapK, ofRat 32 * hK * kapK * kapK, ofRat 16 * (1 + hK) * (1 + hK) * (1 + rtK),
    ofRat 16 * (1 + hK) * (1 + hK) * (1 + rtK), ofRat 64, 0]
def csD1 : Fin 13 → KQ :=
  ![ofRat 128 * hK, ofRat 32, ofRat 32, ofRat 32 * hK, ofRat 32 * hK, ofRat 64, ofRat 64, 0, 0,
    ofRat 32 * (1 + hK) * (1 + hK), ofRat 32 * (1 + hK) * (1 + hK), 0, ofRat 128 * hK]
def csM1 (t : Fin 2) : KQ := if t = 0 then -(ofRat 16 * zK * kapK) else ofRat 32 * zK
def csM2 (t : Fin 2) : KQ := if t = 0 then -(ofRat 32 * zK * kapK * rtK) else 0

theorem contactGramDiagonal_K (w : ℝ) (j : Fin 13) :
    contactGramDiagonal w j = packingRadius ^ 2 * (evR (csD0 j) + w * evR (csD1 j)) := by
  fin_cases j <;>
    simp [contactGramDiagonal, csD0, csD1, evR_mul, evR_add, evR_sub, evR_ofRat, evR_hK, evR_kapK, evR_rtK,
      evR_one, evR_zero] <;> ring

theorem contactGramMixed1_K (w : ℝ) :
    contactGramMixed1 w = packingRadius ^ 2 * (evR (csM1 0) + w * evR (csM1 1)) := by
  simp [contactGramMixed1, csM1, evR_mul, evR_neg, evR_ofRat, evR_zK, evR_kapK]
  ring

theorem contactGramMixed2_K (w : ℝ) :
    contactGramMixed2 = packingRadius ^ 2 * (evR (csM2 0) + w * evR (csM2 1)) := by
  simp [contactGramMixed2, csM2, evR_mul, evR_neg, evR_ofRat, evR_zK, evR_kapK, evR_rtK, evR_zero, div_eq_mul_inv,
    hinvR]
  ring

/-- `contactGramEntry` divided by `R²`: the part without `w` (`t = 0`) and the coefficient of `w` (`t = 1`) -/
def csDt (t : Fin 2) (j : Fin 13) : KQ := if t = 0 then csD0 j else csD1 j

theorem csDt_zero (j : Fin 13) : csDt 0 j = csD0 j := by simp [csDt]
theorem csDt_one (j : Fin 13) : csDt 1 j = csD1 j := by simp [csDt]

def gA (t : Fin 2) (j k : Fin 13) : KQ :=
  if j = k then csDt t j
  else if (j = 1 ∧ k = 4) ∨ (j = 4 ∧ k = 1) then csM1 t
  else if (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2) then -csM1 t
  else if (j = 5 ∧ k = 8) ∨ (j = 8 ∧ k = 5) then csM2 t
  else if (j = 6 ∧ k = 7) ∨ (j = 7 ∧ k = 6) then -csM2 t else 0

theorem contactGramEntry_K (w : ℝ) (j k : Fin 13) :
    contactGramEntry w j k = packingRadius ^ 2 * (evR (gA 0 j k) + w * evR (gA 1 j k)) := by
  unfold contactGramEntry gA
  split_ifs with h1 h2 h3 h4 h5
  · rw [csDt_zero, csDt_one]; exact contactGramDiagonal_K w j
  · exact contactGramMixed1_K w
  · rw [contactGramMixed1_K, evR_neg, evR_neg]; ring
  · exact contactGramMixed2_K w
  · rw [contactGramMixed2_K w, evR_neg, evR_neg]; ring
  · simp [evR_zero]

/-! ## The Gram sums, packed -/

/-- the denominator of the packed tables -/
def csD : ℕ := %(D)d

theorem csD_ne : csD ≠ 0 := by decide

/-- `lamK (p, t) k`: the row `13 t + k` -/
def csLam : List ℕ := %(lam)s
/-- `gA t j k` -/
def csGA : List (List ℕ) := [%(ga)s]
/-- the numbers `1` and `4` -/
def csSc : ℕ := %(sc)d

def lamE (r p : ℕ) : PN := lkE (nthR 0 csLam r) p
def gaE (t j k : ℕ) : PN := lkE (nthR 0 (nthR [] csGA t) j) k
def cscE (l : ℕ) : PN := lkE csSc l

theorem csLam_dec : ∀ (t : Fin 2) (k : Fin 13) (p : Fin 8),
    lamK (p, t) k = decQ csD (lamE (13 * t.val + k.val) p.val) := by decide +kernel

theorem csGA_dec : ∀ (t : Fin 2) (j k : Fin 13), gA t j k = decQ csD (gaE t.val j.val k.val) := by decide +kernel

theorem csSc_four : dec csD (cscE 1) = ofRat 4 := by
  rw [← decQ_eq]; decide +kernel

/-- the eight products of the Gram sum -/
def fCS (t j k : ℕ) (p : ℕ) : PN × PN × PN := (cscE 1, lamE (13 * t + j) p, lamE (13 * t + k) p)

theorem csKey : ∀ (t : Fin 2) (j k : Fin 13),
    eqK 1 (dot3F (fCS t.val j.val k.val) 8) (csD * csD) (ent (gaE t.val j.val k.val)) = true := by
  decide +kernel

theorem contactGram_sum (t : Fin 2) (j k : Fin 13) :
    ofRat 4 * ∑ p : Fin 8, lamK (p, t) j * lamK (p, t) k = gA t j k := by
  rw [csGA_dec, decQ_eq, ← pk_close csD_ne (fCS t.val j.val k.val) 8 (by norm_num) _ (csKey t j k)]
  simp only [csLam_dec, decQ_eq, Finset.mul_sum, fCS, csSc_four]
  rw [Fin.sum_univ_eq_sum_range
    (fun l => ofRat 4 * (dec csD (lamE (13 * t.val + j.val) l) * dec csD (lamE (13 * t.val + k.val) l))) 8]
  exact Finset.sum_congr rfl (fun l _ => by ring)

theorem contactGram_raw (w : ℝ) (j k : Fin 13) :
    contactGram w (contactRawVector j) (contactRawVector k)=contactGramEntry w j k := by
  rw [contactGram_K, contactGramEntry_K, contactGram_sum 0 j k, contactGram_sum 1 j k]

#print axioms contactGram_raw
end Blueprint.Thomson.Tail.Implementation
''' % dict(D=D, lam=nl(LAM), ga=", ".join(nl(a) for a in GA), sc=row(SC))
open(os.path.join(OUT, "N_gram_pack.lean"), "w").write(src)
print("written", len(src))
