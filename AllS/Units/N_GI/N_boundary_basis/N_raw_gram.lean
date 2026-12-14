import AllS.Units.N_GI.N_contact_taylor.All
import AllS.Units.N_GI.N_signed_mean.All


/-!
# The Gram matrix of the raw boundary basis

`boundaryRaw_gram`: the sixteen raw boundary vectors are orthogonal, with the norms `boundaryWeight`.
In the published repository every one of the 256 entries is a goal for `norm_num`, `field_simp` and `ring` (53 s).
Here the coordinates of the vectors are numbers `a + b √2 + (c + d √2) z` of the tower (`Q4`, `z =
packingZHeight`; the last vector is `packingRadius` times such a vector): `brgRaw_eval` says so, from the values
of the angular tables (`brg*_eval`, eight cases each). The kernel computes the 256 entries of the Gram matrix of
these coordinates at once, on numerators that are natural numbers (`N_radical_nat.lean`), and `brgGram_val`
compares them with the weights. (Not in the published repository: added for the time of the build.)
-/

noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

/-- the value of a number of the tower -/
def brgEv (x : Q4) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * √2 + (x.2.2.1 : ℝ) * packingZHeight + (x.2.2.2 : ℝ) * √2 * packingZHeight

theorem brgEv_eq (x : Q4) : brgEv x = meanRadicalEval (qv x) := by
  obtain ⟨a, b, c, d⟩ := x
  simp [brgEv, meanRadicalEval, qv]

theorem brgEv_mul (x y : Q4) : brgEv (mulQ x y) = brgEv x * brgEv y := by
  rw [brgEv_eq, brgEv_eq, brgEv_eq, ← mul_qv, meanRadicalEval_mul]

/-- `brgEv` as an additive map -/
def brgEvHom : Q4 →+ ℝ where
  toFun := brgEv
  map_zero' := by simp [brgEv]
  map_add' x y := by
    obtain ⟨a, b, c, d⟩ := x
    obtain ⟨a', b', c', d'⟩ := y
    simp only [brgEv, Prod.mk_add_mk, Rat.cast_add]
    ring

theorem brgEv_sum {ι : Type*} (s : Finset ι) (f : ι → Q4) : brgEv (∑ x ∈ s, f x) = ∑ x ∈ s, brgEv (f x) :=
  map_sum brgEvHom f s

theorem brgEv_neg (x : Q4) : brgEv (-x) = -brgEv x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [brgEv, Prod.neg_mk, Rat.cast_neg]
  ring

theorem brgEv_zero : brgEv ((0, 0, 0, 0) : Q4) = 0 := by simp [brgEv]

theorem brgEv_one : brgEv ((1, 0, 0, 0) : Q4) = 1 := by simp [brgEv]

/-! The angular tables in the tower (`1/√2 = √2/2`). -/

def brgCos : Fin 8 → Q4 :=
  ![(1, 0, 0, 0), (0, 1/2, 0, 0), (0, 0, 0, 0), (0, -1/2, 0, 0), (-1, 0, 0, 0), (0, -1/2, 0, 0), (0, 0, 0, 0),
    (0, 1/2, 0, 0)]
def brgSin : Fin 8 → Q4 :=
  ![(0, 0, 0, 0), (0, 1/2, 0, 0), (1, 0, 0, 0), (0, 1/2, 0, 0), (0, 0, 0, 0), (0, -1/2, 0, 0), (-1, 0, 0, 0),
    (0, -1/2, 0, 0)]
def brgSgn : Fin 8 → Q4 :=
  ![(1, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0),
    (-1, 0, 0, 0)]
def brgC2 : Fin 8 → Q4 :=
  ![(1, 0, 0, 0), (0, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0), (-1, 0, 0, 0),
    (0, 0, 0, 0)]
def brgS2 : Fin 8 → Q4 :=
  ![(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0),
    (-1, 0, 0, 0)]
/-- `boundaryCos3 = layerSign · angularCos` -/
def brgC3 : Fin 8 → Q4 :=
  ![(1, 0, 0, 0), (0, -1/2, 0, 0), (0, 0, 0, 0), (0, 1/2, 0, 0), (-1, 0, 0, 0), (0, 1/2, 0, 0), (0, 0, 0, 0),
    (0, -1/2, 0, 0)]
/-- `boundarySin3 = -layerSign · angularSin` -/
def brgS3 : Fin 8 → Q4 :=
  ![(0, 0, 0, 0), (0, 1/2, 0, 0), (-1, 0, 0, 0), (0, 1/2, 0, 0), (0, 0, 0, 0), (0, -1/2, 0, 0), (1, 0, 0, 0),
    (0, -1/2, 0, 0)]
/-- `packingZHeight · boundaryCos3` -/
def brgZC3 : Fin 8 → Q4 :=
  ![(0, 0, 1, 0), (0, 0, 0, -1/2), (0, 0, 0, 0), (0, 0, 0, 1/2), (0, 0, -1, 0), (0, 0, 0, 1/2), (0, 0, 0, 0),
    (0, 0, 0, -1/2)]
/-- `packingZHeight · boundarySin3` -/
def brgZS3 : Fin 8 → Q4 :=
  ![(0, 0, 0, 0), (0, 0, 0, 1/2), (0, 0, -1, 0), (0, 0, 0, 1/2), (0, 0, 0, 0), (0, 0, 0, -1/2), (0, 0, 1, 0),
    (0, 0, 0, -1/2)]

theorem brg_inv_sqrt_two : (√(2:ℝ))⁻¹ = √2 / 2 := by
  have hs : √(2:ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : √(2:ℝ) ≠ 0 := by positivity
  field_simp
  linarith

theorem brgCos_eval (i : Fin 8) : brgEv (brgCos i) = angularCos i := by
  fin_cases i <;> simp [brgCos, brgEv, angularCos, brg_inv_sqrt_two] <;> ring

theorem brgSin_eval (i : Fin 8) : brgEv (brgSin i) = angularSin i := by
  fin_cases i <;> simp [brgSin, brgEv, angularSin, brg_inv_sqrt_two] <;> ring

theorem brgSgn_eval (i : Fin 8) : brgEv (brgSgn i) = layerSign i := by
  fin_cases i <;> simp [brgSgn, brgEv, layerSign]

theorem brgC2_eval (i : Fin 8) : brgEv (brgC2 i) = boundaryCos2 i := by
  fin_cases i <;> simp [brgC2, brgEv, boundaryCos2]

theorem brgS2_eval (i : Fin 8) : brgEv (brgS2 i) = boundarySin2 i := by
  fin_cases i <;> simp [brgS2, brgEv, boundarySin2]

theorem brgC3_eval (i : Fin 8) : brgEv (brgC3 i) = boundaryCos3 i := by
  fin_cases i <;> simp [brgC3, brgEv, boundaryCos3, layerSign, angularCos, brg_inv_sqrt_two] <;> ring

theorem brgS3_eval (i : Fin 8) : brgEv (brgS3 i) = boundarySin3 i := by
  fin_cases i <;> simp [brgS3, brgEv, boundarySin3, layerSign, angularSin, brg_inv_sqrt_two] <;> ring

theorem brgZC3_eval (i : Fin 8) : brgEv (brgZC3 i) = packingZHeight * boundaryCos3 i := by
  fin_cases i <;> simp [brgZC3, brgEv, boundaryCos3, layerSign, angularCos, brg_inv_sqrt_two] <;> ring

theorem brgZS3_eval (i : Fin 8) : brgEv (brgZS3 i) = packingZHeight * boundarySin3 i := by
  fin_cases i <;> simp [brgZS3, brgEv, boundarySin3, layerSign, angularSin, brg_inv_sqrt_two] <;> ring

/-! The raw vectors in the tower. -/

/-- the coordinates of `boundaryRaw k` at the vertex `i` in the tower (the last vector divided by
`packingRadius`) -/
def brgRaw (k : Fin 16) (i : Fin 8) : Fin 2 → Q4 :=
  (![![(0, 0, 0, 0), (1, 0, 0, 0)], ![brgCos i, (0, 0, 0, 0)], ![brgSin i, (0, 0, 0, 0)],
     ![(0, 0, 0, 0), brgCos i], ![(0, 0, 0, 0), brgSin i],
     ![brgC2 i, (0, 0, 0, 0)], ![brgS2 i, (0, 0, 0, 0)], ![(0, 0, 0, 0), brgC2 i], ![(0, 0, 0, 0), brgS2 i],
     ![brgS3 i, brgZC3 i], ![brgC3 i, -brgZS3 i], ![brgSgn i, (0, 0, 0, 0)], ![(0, 0, 0, 0), brgSgn i],
     ![-brgZC3 i, -brgS3 i], ![brgZS3 i, -brgC3 i], ![(1, 0, 0, 0), (0, 0, 0, 0)]] : Fin 16 → Fin 2 → Q4) k

/-- the factor of the vector `k` outside of the tower -/
def brgF (k : Fin 16) : ℝ := if k = 15 then packingRadius else 1

theorem brgRaw_eval (k : Fin 16) (i : Fin 8) (c : Fin 2) :
    boundaryRawPair k i c = brgF k * brgEv (brgRaw k i c) := by
  fin_cases k <;> fin_cases c <;>
    simp [boundaryRawPair, brgRaw, brgF, brgEv_neg, brgEv_zero, brgEv_one, brgCos_eval, brgSin_eval,
      brgSgn_eval, brgC2_eval, brgS2_eval, brgC3_eval, brgS3_eval, brgZC3_eval, brgZS3_eval]

/-! The Gram matrix in the kernel. -/

theorem brgRaw_ok : ∀ (k : Fin 16) (i : Fin 8) (c : Fin 2), okQ 2 (brgRaw k i c) = true := by
  decide +kernel

theorem brgMul (j k : Fin 16) (i : Fin 8) (c : Fin 2) :
    mulQ (brgRaw j i c) (brgRaw k i c) =
      n4q (7 * 2 * 2) (n4mulZ (ratN4 2 (brgRaw j i c)) (ratN4 2 (brgRaw k i c))) :=
  mulQ_ratN4 2 2 (by norm_num) (by norm_num) _ _ (brgRaw_ok j i c) (brgRaw_ok k i c)

def brgT (j k : Fin 16) (i : Fin 8) (c : Fin 2) : N4 := n4mulZ (ratN4 2 (brgRaw j i c)) (ratN4 2 (brgRaw k i c))

def brgS (j k : Fin 16) (i : Fin 8) : N4 := n4add (brgT j k i 0) (brgT j k i 1)

/-- the numerators of the entry `(j, k)` of the Gram matrix of the coordinates, over `7 · 2 · 2` -/
def brgGram (j k : Fin 16) : N4 :=
  n4add (n4add (n4add (n4add (n4add (n4add (n4add (brgS j k 0) (brgS j k 1)) (brgS j k 2)) (brgS j k 3))
    (brgS j k 4)) (brgS j k 5)) (brgS j k 6)) (brgS j k 7)

theorem brgGram_eq (j k : Fin 16) :
    ∑ i : Fin 8, ∑ c : Fin 2, mulQ (brgRaw j i c) (brgRaw k i c) = n4q (7 * 2 * 2) (brgGram j k) := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, brgMul, brgGram, brgS, brgT, n4q_add]

/-- the weights in the tower: `4 (1 + z²) = 24/7 + (8/7) √2`; the last one divided by `packingRadius²` -/
def brgW : Fin 16 → Q4 :=
  ![(8, 0, 0, 0), (4, 0, 0, 0), (4, 0, 0, 0), (4, 0, 0, 0), (4, 0, 0, 0), (4, 0, 0, 0), (4, 0, 0, 0), (4, 0, 0, 0),
    (4, 0, 0, 0), (24/7, 8/7, 0, 0), (24/7, 8/7, 0, 0), (8, 0, 0, 0), (8, 0, 0, 0), (24/7, 8/7, 0, 0),
    (24/7, 8/7, 0, 0), (8, 0, 0, 0)]

/-- all 256 entries at once -/
theorem brgGram_val : ∀ j k : Fin 16, n4q (7 * 2 * 2) (brgGram j k) = if j = k then brgW j else (0, 0, 0, 0) := by
  decide +kernel

theorem brgW_eval (j : Fin 16) : brgF j * brgF j * brgEv (brgW j) = boundaryWeight j := by
  have hz : packingZHeight ^ 2 = (2 * √2 - 1) / 7 := packing_parameters.2.2.1
  fin_cases j <;> simp [brgF, brgW, brgEv, boundaryWeight, hz] <;> ring

theorem boundaryRaw_gram (j k : Fin 16) :
    inner ℝ (boundaryRaw j) (boundaryRaw k)=if j=k then boundaryWeight j else 0 := by
  have h1 : inner ℝ (boundaryRaw j) (boundaryRaw k) =
      ∑ i : Fin 8, ∑ c : Fin 2, boundaryRawPair j i c * boundaryRawPair k i c := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ => ?_))
    simp [boundaryRaw, mul_comm]
  have h2 : ∑ i : Fin 8, ∑ c : Fin 2, boundaryRawPair j i c * boundaryRawPair k i c =
      brgF j * brgF k * brgEv (∑ i : Fin 8, ∑ c : Fin 2, mulQ (brgRaw j i c) (brgRaw k i c)) := by
    simp only [brgRaw_eval, brgEv_sum, brgEv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ => ?_))
    ring
  rw [h1, h2, brgGram_eq, brgGram_val]
  split_ifs with h
  · subst h
    exact brgW_eval j
  · rw [brgEv_zero, mul_zero]

theorem boundaryWeight_pos (j : Fin 16) : 0<boundaryWeight j := by
  obtain ⟨hH,hR,_,_⟩ := packing_parameters
  fin_cases j <;> simp [boundaryWeight] <;> positivity

#print axioms boundaryRaw_gram
end Blueprint.Thomson.Tail.Implementation
