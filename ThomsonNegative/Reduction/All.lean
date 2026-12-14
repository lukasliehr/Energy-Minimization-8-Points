import Mathlib
import ThomsonNegative.All
import ThomsonNegative.Analytic.All

/-! Amalgamation (`tools/pilot/merge.py`) of 3 modules, in this order:
  ThomsonNegative.Reduction.SelectiveEquality
  ThomsonNegative.Reduction.CorrectionFloor
  ThomsonNegative.Reduction.Denominators
-/

-- ===================== ThomsonNegative.Reduction.SelectiveEquality =====================
section


/-!
# Strictness only on the moment directions used by equality

Nonnegativity of all certificate blocks is sufficient for the energy bound.
To extract selected vanishing moments, the distinguished block needs a positive
floor only on those coordinates. In the canonical F0 basis with pivot zero,
the first and third vertex moments are coordinates 0 and 2.
-/
noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Reduction

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def quadratic {n : ℕ} (W : Mat n) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (W.mulVec v)

def selectedFloor {n : ℕ} (S : Finset (Fin n)) (δ : ℝ) : Mat n :=
  Matrix.diagonal (fun i => if i ∈ S then δ else 0)
























































/-- Arbitrary rectangular square factors are semidefinite without any inverse test. -/
theorem factor_gram_psd {n r : ℕ} (L : Matrix (Fin n) (Fin r) ℝ) :
    (L*L.transpose).PosSemidef := by
  have h := (Matrix.PosSemidef.one (n := Fin r) (R := ℝ)).mul_mul_conjTranspose_same L
  simpa using h

/-- Positive scalar/Bernstein weights make every uncorrected block analytic. -/
theorem weighted_factor_gram_psd {n r k : ℕ} (w : Fin k → ℝ)
    (L : Fin k → Matrix (Fin n) (Fin r) ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i • (L i*(L i).transpose)).PosSemidef := by
  exact Matrix.posSemidef_sum Finset.univ (fun i _ => (factor_gram_psd (L i)).smul (hw i))



#print axioms weighted_factor_gram_psd
end ThomsonNegative.Reduction
end
end

-- ===================== ThomsonNegative.Reduction.CorrectionFloor =====================
section


/-!
# Weighted row bounds replace all corrected-block spectral tests

The finite checker only has to bound weighted absolute row sums of the
correction after congruence by the floor metric. Everything connecting those
bounds to positivity is an ordinary real-algebra theorem, independent of cells.
-/
noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Reduction

lemma weighted_two_mul_abs_le (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * |x| * |y| ≤ b / a * x^2 + a / b * y^2 := by
  apply (mul_le_mul_iff_of_pos_right (mul_pos ha hb)).mp
  have hs := sq_nonneg (b * |x| - a * |y|)
  have he : (b / a * x^2 + a / b * y^2) * (a*b) =
      b^2*x^2+a^2*y^2 := by field_simp
  rw [he]
  nlinarith [sq_abs x, sq_abs y]

/-- The weighted row-sum bound controls the quadratic form in the ordinary
Euclidean metric because the real correction is symmetric. -/
theorem quadratic_abs_le_weighted_rows {n : ℕ} (C : Mat n)
    (hC : ∀ i j, C i j = C j i) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (ρ : ℝ) (hrow : ∀ i, ∑ j, |C i j| * w j / w i ≤ ρ)
    (v : Fin n → ℝ) : |quadratic C v| ≤ ρ * ∑ i, (v i)^2 := by
  have hp (i j : Fin n) :
      2 * (|C i j| * |v i| * |v j|) ≤
        |C i j| * (w j / w i * (v i)^2 + w i / w j * (v j)^2) := by
    have h := mul_le_mul_of_nonneg_left
      (weighted_two_mul_abs_le (v i) (v j) (w i) (w j) (hw i) (hw j))
      (abs_nonneg (C i j))
    nlinarith
  have he :
      ∑ i, ∑ j, |C i j| * (w i / w j * (v j)^2) =
      ∑ i, ∑ j, |C i j| * (w j / w i * (v i)^2) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hC j i]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hp i j))
  simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum] at hsum
  rw [he] at hsum
  have hbound :
      ∑ i, ∑ j, |C i j| * (w j / w i * (v i)^2) ≤
      ρ * ∑ i, (v i)^2 := by
    calc
      _ = ∑ i, (∑ j, |C i j| * w j / w i) * (v i)^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ ≤ ∑ i, ρ * (v i)^2 := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg (v i)))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have habs : |quadratic C v| ≤ ∑ i, ∑ j, |C i j| * |v i| * |v j| := by
    simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc
      _ ≤ ∑ i, |∑ j, v i * (C i j * v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |v i * (C i j * v j)| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by simp [abs_mul, mul_comm, mul_left_comm]
  linarith














/-- The strict correction/floor inequality is a positive-definiteness proof. -/
theorem corrected_identity_posDef {n : ℕ} (C : Mat n)
    (hC : ∀ i j, C i j = C j i) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (ρ δ : ℝ) (hrow : ∀ i, ∑ j, |C i j| * w j / w i ≤ ρ)
    (hgap : ρ < δ) : (δ • (1 : Mat n) + C).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.add
    · exact (Matrix.isHermitian_one (α := ℝ)).smul (IsSelfAdjoint.all δ)
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial]
      exact hC j i
  · intro v hv
    have hs : 0 < ∑ i, (v i)^2 := by
      apply (Finset.sum_pos_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mpr
      have hv' : ∃ i, v i ≠ 0 := by
        by_contra! h
        exact hv (funext h)
      obtain ⟨i, hi⟩ := hv'
      exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have hb := quadratic_abs_le_weighted_rows C hC w hw ρ hrow v
    have hl := neg_abs_le (quadratic C v)
    have he : star v ⬝ᵥ ((δ • (1 : Mat n) + C).mulVec v) =
        δ * ∑ i, (v i)^2 + quadratic C v := by
      simp [quadratic, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct,
        Finset.mul_sum, pow_two, mul_add, Finset.sum_add_distrib, mul_left_comm]
    rw [he]
    nlinarith

/-- The floor metric can be any exactly invertible matrix. Initial factors
are arbitrary: their construction is not a premise of the proof. -/
theorem corrected_factor_block_posDef {n r k : ℕ} (K C : Mat n)
    (hK : IsUnit K) (hC : ∀ i j, C i j = C j i)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (ρ δ : ℝ)
    (hrow : ∀ i, ∑ j, |C i j| * w j / w i ≤ ρ) (hgap : ρ < δ)
    (b : Fin k → ℝ) (hb : ∀ i, 0 ≤ b i)
    (L : Fin k → Matrix (Fin n) (Fin r) ℝ) :
    ((∑ i, b i • (L i * (L i).transpose)) +
      K * (δ • (1 : Mat n) + C) * K.transpose).PosDef := by
  have hc := corrected_identity_posDef C hC w hw ρ δ hrow hgap
  have h := hc.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hK)
  simpa using h.posSemidef_add (weighted_factor_gram_psd b L hb)

/-- Direct interface for a stored inverse metric. Checking its exact product
identity and weighted row bounds proves positivity of the corrected block. -/
theorem corrected_block_of_inverse {n r k : ℕ} (K J Δ : Mat n)
    (hKJ : K * J = 1) (hΔ : ∀ i j, Δ i j = Δ j i)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (ρ δ : ℝ)
    (hrow : ∀ i, ∑ j, |(J * Δ * J.transpose) i j| * w j / w i ≤ ρ)
    (hgap : ρ < δ) (b : Fin k → ℝ) (hb : ∀ i, 0 ≤ b i)
    (L : Fin k → Matrix (Fin n) (Fin r) ℝ) :
    ((∑ i, b i • (L i * (L i).transpose)) +
      δ • (K * K.transpose) + Δ).PosDef := by
  have hDt : Δ.transpose = Δ := by ext i j; exact hΔ j i
  have hCt : (J * Δ * J.transpose).transpose = J * Δ * J.transpose := by
    simp [Matrix.transpose_mul, hDt, Matrix.mul_assoc]
  have hC (i j : Fin n) : (J * Δ * J.transpose) i j =
      (J * Δ * J.transpose) j i := by
    exact congrArg (fun A : Mat n => A j i) hCt
  have he : K * (J * Δ * J.transpose) * K.transpose = Δ := by
    calc
      _ = (K * J) * Δ * (K * J).transpose := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Δ := by rw [hKJ]; simp
  have h := corrected_factor_block_posDef K (J * Δ * J.transpose)
    (IsUnit.of_mul_eq_one _ hKJ) hC w hw ρ δ hrow hgap b hb L
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, he, add_assoc] using h

/-- Nonnegativity of all Bernstein factor weights is analytic on the cell. -/
theorem bernstein_weight_nonneg (N i : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (Nat.choose N i : ℝ) * ((1+t)/2)^i * ((1-t)/2)^(N-i) := by
  have ha : 0 ≤ (1+t)/2 := by linarith [ht.1]
  have hb : 0 ≤ (1-t)/2 := by linarith [ht.2]
  positivity

#print axioms quadratic_abs_le_weighted_rows

#print axioms corrected_identity_posDef
#print axioms corrected_factor_block_posDef
#print axioms corrected_block_of_inverse
#print axioms bernstein_weight_nonneg
end ThomsonNegative.Reduction
end
end

-- ===================== ThomsonNegative.Reduction.Denominators =====================
section


/-! Global sign proofs for every factor occurring in the hybrid correction,
contact kernels and moment pivots. All identities are checked by `ring`.
The interval is analytic, so these are not per-cell numerical gates. -/

noncomputable section
namespace ThomsonNegative.Reduction
set_option maxHeartbeats 1200000

def denominatorFactor0 (a : ℝ) : ℝ :=
  (-1:ℝ)*a^0 + (1:ℝ)*a^1

theorem denominatorFactor0_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (-1:ℝ)*denominatorFactor0 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (-1:ℝ)*denominatorFactor0 a =
      (11/16:ℝ)*t^0*(1-t)^1 +
      (2/3:ℝ)*t^1*(1-t)^0 := by
    dsimp [denominatorFactor0,t]
    ring
  rw [he]
  positivity

def denominatorFactor1 (a : ℝ) : ℝ :=
  (-1:ℝ)*a^0 + (3:ℝ)*a^1

theorem denominatorFactor1_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (-1:ℝ)*denominatorFactor1 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (-1:ℝ)*denominatorFactor1 a =
      (1/16:ℝ)*t^0*(1-t)^1 := by
    dsimp [denominatorFactor1,t]
    ring
  rw [he]
  positivity

def denominatorFactor2 (a : ℝ) : ℝ :=
  (-1:ℝ)*a^0 + (5:ℝ)*a^1

theorem denominatorFactor2_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (1:ℝ)*denominatorFactor2 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (1:ℝ)*denominatorFactor2 a =
      (9/16:ℝ)*t^0*(1-t)^1 +
      (2/3:ℝ)*t^1*(1-t)^0 := by
    dsimp [denominatorFactor2,t]
    ring
  rw [he]
  positivity

def denominatorFactor3 (a : ℝ) : ℝ :=
  (1:ℝ)*a^1

theorem denominatorFactor3_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (1:ℝ)*denominatorFactor3 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (1:ℝ)*denominatorFactor3 a =
      (5/16:ℝ)*t^0*(1-t)^1 +
      (1/3:ℝ)*t^1*(1-t)^0 := by
    dsimp [denominatorFactor3,t]
    ring
  rw [he]
  positivity

def denominatorFactor4 (a : ℝ) : ℝ :=
  (-1:ℝ)*a^0 + (-6:ℝ)*a^1 + (23:ℝ)*a^2

theorem denominatorFactor4_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (-1:ℝ)*denominatorFactor4 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (-1:ℝ)*denominatorFactor4 a =
      (161/256:ℝ)*t^0*(1-t)^2 +
      (13/12:ℝ)*t^1*(1-t)^1 +
      (4/9:ℝ)*t^2*(1-t)^0 := by
    dsimp [denominatorFactor4,t]
    ring
  rw [he]
  positivity

def denominatorFactor5 (a : ℝ) : ℝ :=
  (-1:ℝ)*a^0 + (2:ℝ)*a^1 + (7:ℝ)*a^2

theorem denominatorFactor5_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (1:ℝ)*denominatorFactor5 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (1:ℝ)*denominatorFactor5 a =
      (79/256:ℝ)*t^0*(1-t)^2 +
      (3/4:ℝ)*t^1*(1-t)^1 +
      (4/9:ℝ)*t^2*(1-t)^0 := by
    dsimp [denominatorFactor5,t]
    ring
  rw [he]
  positivity

def denominatorFactor6 (a : ℝ) : ℝ :=
  (1:ℝ)*a^0 + (-10:ℝ)*a^1 + (17:ℝ)*a^2

theorem denominatorFactor6_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (-1:ℝ)*denominatorFactor6 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (-1:ℝ)*denominatorFactor6 a =
      (119/256:ℝ)*t^0*(1-t)^2 +
      (11/12:ℝ)*t^1*(1-t)^1 +
      (4/9:ℝ)*t^2*(1-t)^0 := by
    dsimp [denominatorFactor6,t]
    ring
  rw [he]
  positivity

def denominatorFactor7 (a : ℝ) : ℝ :=
  (1:ℝ)*a^0 + (6:ℝ)*a^1 + (1:ℝ)*a^2

theorem denominatorFactor7_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (1:ℝ)*denominatorFactor7 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (1:ℝ)*denominatorFactor7 a =
      (761/256:ℝ)*t^0*(1-t)^2 +
      (73/12:ℝ)*t^1*(1-t)^1 +
      (28/9:ℝ)*t^2*(1-t)^0 := by
    dsimp [denominatorFactor7,t]
    ring
  rw [he]
  positivity

def denominatorFactor8 (a : ℝ) : ℝ :=
  (3:ℝ)*a^0 + (-30:ℝ)*a^1 + (35:ℝ)*a^2

theorem denominatorFactor8_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (-1:ℝ)*denominatorFactor8 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (-1:ℝ)*denominatorFactor8 a =
      (757/256:ℝ)*t^0*(1-t)^2 +
      (73/12:ℝ)*t^1*(1-t)^1 +
      (28/9:ℝ)*t^2*(1-t)^0 := by
    dsimp [denominatorFactor8,t]
    ring
  rw [he]
  positivity

def denominatorFactor9 (a : ℝ) : ℝ :=
  (-3:ℝ)*a^0 + (21:ℝ)*a^1 + (-45:ℝ)*a^2 + (35:ℝ)*a^3

theorem denominatorFactor9_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (1:ℝ)*denominatorFactor9 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (1:ℝ)*denominatorFactor9 a =
      (967/4096:ℝ)*t^0*(1-t)^3 +
      (99/128:ℝ)*t^1*(1-t)^2 +
      (5/6:ℝ)*t^2*(1-t)^1 +
      (8/27:ℝ)*t^3*(1-t)^0 := by
    dsimp [denominatorFactor9,t]
    ring
  rw [he]
  positivity

def denominatorFactor10 (a : ℝ) : ℝ :=
  (-1:ℝ)*a^0 + (9:ℝ)*a^1 + (-35:ℝ)*a^2 + (35:ℝ)*a^3

theorem denominatorFactor10_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (-1:ℝ)*denominatorFactor10 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (-1:ℝ)*denominatorFactor10 a =
      (2201/4096:ℝ)*t^0*(1-t)^3 +
      (5/3:ℝ)*t^1*(1-t)^2 +
      (31/18:ℝ)*t^2*(1-t)^1 +
      (16/27:ℝ)*t^3*(1-t)^0 := by
    dsimp [denominatorFactor10,t]
    ring
  rw [he]
  positivity

def denominatorFactor11 (a : ℝ) : ℝ :=
  (-1:ℝ)*a^0 + (78:ℝ)*a^2 + (-408:ℝ)*a^3 + (587:ℝ)*a^4

theorem denominatorFactor11_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (-1:ℝ)*denominatorFactor11 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (-1:ℝ)*denominatorFactor11 a =
      (15461/65536:ℝ)*t^0*(1-t)^4 +
      (2843/3072:ℝ)*t^1*(1-t)^3 +
      (43/32:ℝ)*t^2*(1-t)^2 +
      (23/27:ℝ)*t^3*(1-t)^1 +
      (16/81:ℝ)*t^4*(1-t)^0 := by
    dsimp [denominatorFactor11,t]
    ring
  rw [he]
  positivity

def denominatorFactor12 (a : ℝ) : ℝ :=
  (1:ℝ)*a^0 + (-84:ℝ)*a^1 + (1794:ℝ)*a^2 + (-19684:ℝ)*a^3 + (141983:ℝ)*a^4 + (-783016:ℝ)*a^5 + (3545180:ℝ)*a^6 + (-12904040:ℝ)*a^7 + (35253007:ℝ)*a^8 + (-67080708:ℝ)*a^9 + (81406786:ℝ)*a^10 + (-54042548:ℝ)*a^11 + (13170609:ℝ)*a^12

theorem denominatorFactor12_sign (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < (1:ℝ)*denominatorFactor12 a := by
  let t : ℝ := 48*a-15
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 < 1-t := by dsimp [t]; linarith
  have he : (1:ℝ)*denominatorFactor12 a =
      (4595562452161/281474976710656:ℝ)*t^0*(1-t)^12 +
      (672655385207/3298534883328:ℝ)*t^1*(1-t)^11 +
      (180312061579/154618822656:ℝ)*t^2*(1-t)^10 +
      (234053553803/57982058496:ℝ)*t^3*(1-t)^9 +
      (22752170065/2415919104:ℝ)*t^4*(1-t)^8 +
      (220788157/14155776:ℝ)*t^5*(1-t)^7 +
      (449020315/23887872:ℝ)*t^6*(1-t)^6 +
      (37184351/2239488:ℝ)*t^7*(1-t)^5 +
      (17912995/1679616:ℝ)*t^8*(1-t)^4 +
      (10619/2187:ℝ)*t^9*(1-t)^3 +
      (87776/59049:ℝ)*t^10*(1-t)^2 +
      (48640/177147:ℝ)*t^11*(1-t)^1 +
      (4096/177147:ℝ)*t^12*(1-t)^0 := by
    dsimp [denominatorFactor12,t]
    ring
  rw [he]
  positivity

def denominatorFactor : Fin 13 → ℝ → ℝ :=
  ![denominatorFactor0, denominatorFactor1, denominatorFactor2, denominatorFactor3, denominatorFactor4, denominatorFactor5, denominatorFactor6, denominatorFactor7, denominatorFactor8, denominatorFactor9, denominatorFactor10, denominatorFactor11, denominatorFactor12]

theorem denominatorFactor_ne_zero (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3)
    (i : Fin 13) : denominatorFactor i a ≠ 0 := by
  fin_cases i
  · change denominatorFactor0 a ≠ 0
    intro hz
    have h := denominatorFactor0_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor1 a ≠ 0
    intro hz
    have h := denominatorFactor1_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor2 a ≠ 0
    intro hz
    have h := denominatorFactor2_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor3 a ≠ 0
    intro hz
    have h := denominatorFactor3_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor4 a ≠ 0
    intro hz
    have h := denominatorFactor4_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor5 a ≠ 0
    intro hz
    have h := denominatorFactor5_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor6 a ≠ 0
    intro hz
    have h := denominatorFactor6_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor7 a ≠ 0
    intro hz
    have h := denominatorFactor7_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor8 a ≠ 0
    intro hz
    have h := denominatorFactor8_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor9 a ≠ 0
    intro hz
    have h := denominatorFactor9_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor10 a ≠ 0
    intro hz
    have h := denominatorFactor10_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor11 a ≠ 0
    intro hz
    have h := denominatorFactor11_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h
  · change denominatorFactor12 a ≠ 0
    intro hz
    have h := denominatorFactor12_sign a ha hb
    simp only [hz,mul_zero,lt_self_iff_false] at h














end ThomsonNegative.Reduction
end
end
