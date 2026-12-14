import MathPart

/-! Amalgamation (`tools/pilot/merge.py`) of 27 modules, in this order:
  Lean_Code.Definitions
  Lean_Code.Antiprism
  Lean_Code.Parameter
  Lean_Code.PackingGeometry
  Lean_Code.RankinBound
  Lean_Code.PackingPush
  Lean_Code.PackingReduction
  Lean_Code.ContactDirections
  Lean_Code.SphericalMetric
  Lean_Code.SphericalStrictMetric
  Lean_Code.CrossAlgebra
  Lean_Code.ContactCertificate
  Lean_Code.PositiveStress
  Lean_Code.Infinitesimal
  Lean_Code.ContactRankBound
  Lean_Code.LocalChart
  Lean_Code.ChartInverse
  Lean_Code.ContactGeometryGlobal
  Lean_Code.ContactSeparation
  Lean_Code.ContactComponents
  Lean_Code.SphericalTriangle
  Lean_Code.ContactGeometry
  Lean_Code.ContactCovering
  Lean_Code.VertexConcavity
  Lean_Code.VertexArea
  Lean_Code.AreaSummation
  Lean_Code.FaceIncidence
-/

-- ===================== Lean_Code.Definitions =====================
section


set_option maxHeartbeats 400000

/-!
Definitions used by the independent verification development.  They mirror
the frozen definitions in `Showcase.lean`; the final bridge unfolds both
copies and checks that the types coincide definitionally.
-/

open Real

noncomputable section

namespace SquareAntiprismVerification

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def unitSphere : Set ℝ³ := {x | ‖x‖ = 1}

local notation "𝕊²" => unitSphere

def IsConfiguration (Y : Fin 8 → ℝ³) : Prop :=
  (∀ i, Y i ∈ 𝕊²) ∧ Function.Injective Y

abbrev Configuration8 := {Y : Fin 8 → ℝ³ // IsConfiguration Y}

def E (s : ℝ) (Y : Fin 8 → ℝ³) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j, ‖Y i - Y j‖ ^ (-s)

def ℰ (s : ℝ) : ℝ :=
  ⨅ Y : Configuration8, E s Y

def Congruent (Y Z : Fin 8 → ℝ³) : Prop :=
  ∃ (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (f : Equiv.Perm (Fin 8)), ∀ i, Z i = U (Y (f i))

def r (a : ℝ) : ℝ := √(1 - a)

def h (a : ℝ) : ℝ := √a

def X (a : ℝ) : Fin 8 → ℝ³ :=
  Fin.append
    (fun j : Fin 4 => !₂[r a * cos (j * π / 2), r a * sin (j * π / 2), h a])
    (fun j : Fin 4 =>
      !₂[r a * cos (π / 4 + j * π / 2),
        r a * sin (π / 4 + j * π / 2), -h a])

def dA (a : ℝ) : ℝ := 2 * (1 - a)
def dB (a : ℝ) : ℝ := 4 * (1 - a)
def dC (a : ℝ) : ℝ := 2 - √2 + (2 + √2) * a
def dD (a : ℝ) : ℝ := 2 + √2 + (2 - √2) * a
def q (s : ℝ) : ℝ := 1 + s / 2

def F (s a : ℝ) : ℝ :=
  16 * dA a ^ (-q s) + 16 * dB a ^ (-q s)
    - 8 * (2 + √2) * dC a ^ (-q s) - 8 * (2 - √2) * dD a ^ (-q s)

def G (s a : ℝ) : ℝ :=
  8 * dA a ^ (-s / 2) + 4 * dB a ^ (-s / 2)
    + 8 * dC a ^ (-s / 2) + 8 * dD a ^ (-s / 2)

def aInf : ℝ := (2 * √2 - 1) / 7
def tau : ℝ := 2 * (1 - aInf)
def P : Fin 8 → ℝ³ := X aInf

lemma finEight_split (i : Fin 8) :
    (∃ j : Fin 4, i = Fin.castAdd 4 j) ∨ (∃ j : Fin 4, i = Fin.natAdd 4 j) := by
  refine Fin.addCases (motive := fun i : Fin (4 + 4) =>
    (∃ j : Fin 4, i = Fin.castAdd 4 j) ∨ (∃ j : Fin 4, i = Fin.natAdd 4 j)) ?_ ?_ i
  · exact fun j => Or.inl ⟨j, rfl⟩
  · exact fun j => Or.inr ⟨j, rfl⟩

theorem X_mem_unitSphere (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 8) :
    X a i ∈ unitSphere := by
  have hra : (√(1 - a)) ^ 2 = 1 - a := Real.sq_sqrt (by linarith [ha.2])
  have hha : (√a) ^ 2 = a := Real.sq_sqrt (le_of_lt ha.1)
  rcases finEight_split i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [X, Fin.append_left, unitSphere, Set.mem_setOf_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_succ, r, h, Real.norm_eq_abs, hra, hha]
    calc
      _ = (√(1 - a)) ^ 2 *
          (cos ((j : ℕ) * π / 2) ^ 2 + sin ((j : ℕ) * π / 2) ^ 2) + a := by ring
      _ = (√(1 - a)) ^ 2 + a := by rw [Real.cos_sq_add_sin_sq]; ring
      _ = 1 := by rw [hra]; ring
  · rw [X, Fin.append_right, unitSphere, Set.mem_setOf_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_succ, r, h, Real.norm_eq_abs, hra, hha]
    calc
      _ = (√(1 - a)) ^ 2 *
          (cos (π / 4 + (j : ℕ) * π / 2) ^ 2 +
            sin (π / 4 + (j : ℕ) * π / 2) ^ 2) + a := by ring
      _ = (√(1 - a)) ^ 2 + a := by rw [Real.cos_sq_add_sin_sq]; ring
      _ = 1 := by rw [hra]; ring

theorem X_injective (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) : Function.Injective (X a) := by
  intro i j hij
  have hr : 0 < r a := by
    unfold r
    exact Real.sqrt_pos.2 (by linarith [ha.2])
  have htwo : (2 : ℝ) * π / 2 = π := by ring
  have hthree : (3 : ℝ) * π / 2 = π + π / 2 := by ring
  rcases finEight_split i with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
    rcases finEight_split j with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · simp only [X, Fin.append_left] at hij
    have hx := congrArg (fun x : ℝ³ => x.ofLp (0 : Fin 3)) hij
    have hy := congrArg (fun x : ℝ³ => x.ofLp (1 : Fin 3)) hij
    have huv : u = v := by
      apply Fin.eq_of_val_eq
      fin_cases u <;> fin_cases v <;>
        simp [Real.cos_add, Real.sin_add, htwo, hthree, hr.ne'] at hx hy ⊢ <;> nlinarith
    simpa [huv]
  · simp only [X, Fin.append_left, Fin.append_right] at hij
    have hz := congrArg (fun x : ℝ³ => x.ofLp (2 : Fin 3)) hij
    simp [h] at hz
    have hh : 0 < √a := Real.sqrt_pos.2 ha.1
    linarith
  · simp only [X, Fin.append_left, Fin.append_right] at hij
    have hz := congrArg (fun x : ℝ³ => x.ofLp (2 : Fin 3)) hij
    simp [h] at hz
    have hh : 0 < √a := Real.sqrt_pos.2 ha.1
    linarith
  · simp only [X, Fin.append_right] at hij
    have hx := congrArg (fun x : ℝ³ => x.ofLp (0 : Fin 3)) hij
    have hy := congrArg (fun x : ℝ³ => x.ofLp (1 : Fin 3)) hij
    have hs2p : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have huv : u = v := by
      apply Fin.eq_of_val_eq
      fin_cases u <;> fin_cases v <;>
        simp [Real.cos_add, Real.sin_add, htwo, hthree, hr.ne'] at hx hy ⊢ <;> nlinarith
    simpa [huv]

theorem X_isConfiguration (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsConfiguration (X a) :=
  ⟨X_mem_unitSphere a ha, X_injective a ha⟩























end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.Antiprism =====================
section


set_option maxHeartbeats 800000

open Real

noncomputable section

namespace SquareAntiprismVerification

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The trigonometric definition of `X` evaluated at the eight displayed
angles. -/
def Xc (a : ℝ) : Fin 8 → ℝ³ :=
  ![!₂[r a, 0, h a],
    !₂[0, r a, h a],
    !₂[-r a, 0, h a],
    !₂[0, -r a, h a],
    !₂[r a * (√2 / 2), r a * (√2 / 2), -h a],
    !₂[-r a * (√2 / 2), r a * (√2 / 2), -h a],
    !₂[-r a * (√2 / 2), -r a * (√2 / 2), -h a],
    !₂[r a * (√2 / 2), -r a * (√2 / 2), -h a]]

theorem X_eq_Xc (a : ℝ) : X a = Xc a := by
  funext i
  rcases finEight_split i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [X, Fin.append_left]
    fin_cases j <;>
      simp [Xc, Real.cos_add, Real.sin_add, show (2 : ℝ) * π / 2 = π by ring,
        show (3 : ℝ) * π / 2 = π + π / 2 by ring]
  · rw [X, Fin.append_right]
    fin_cases j <;>
      simp [Xc, Real.cos_add, Real.sin_add, show (2 : ℝ) * π / 2 = π by ring,
        show (3 : ℝ) * π / 2 = π + π / 2 by ring] <;> ring








lemma norm_vec3_sub (x y z u v w : ℝ) :
    ‖(!₂[x, y, z] : ℝ³) - !₂[u, v, w]‖ =
      √((x - u) ^ 2 + (y - v) ^ 2 + (z - w) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

lemma finEight_pair_sum (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8 with i < j, f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 0 6 + f 0 7 +
      f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 1 6 + f 1 7 +
      f 2 3 + f 2 4 + f 2 5 + f 2 6 + f 2 7 +
      f 3 4 + f 3 5 + f 3 6 + f 3 7 +
      f 4 5 + f 4 6 + f 4 7 + f 5 6 + f 5 7 + f 6 7 := by
  simp_rw [Finset.sum_filter]
  simp only [Fin.sum_univ_eight]
  simp +decide
  ring

theorem energy_linearIsometry (s : ℝ) (Y : Fin 8 → ℝ³)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) : E s (fun i => U (Y i)) = E s Y := by
  unfold E
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [← map_sub]
  rw [U.norm_map]

lemma two_mul_pairSum_of_symmetric (f : Fin 8 → Fin 8 → ℝ)
    (hsymm : ∀ i j, f i j = f j i) :
    2 * (∑ i : Fin 8, ∑ j : Fin 8 with i < j, f i j) =
      ∑ i : Fin 8, ∑ j : Fin 8, if i = j then 0 else f i j := by
  rw [finEight_pair_sum]
  simp only [Fin.sum_univ_eight]
  simp [hsymm]
  ring

lemma offDiagSum_perm (σ : Equiv.Perm (Fin 8)) (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8, if i = j then 0 else f (σ i) (σ j)) =
      ∑ i : Fin 8, ∑ j : Fin 8, if i = j then 0 else f i j := by
  have hrewrite :
      (∑ i : Fin 8, ∑ j : Fin 8, if i = j then 0 else f (σ i) (σ j)) =
        ∑ i : Fin 8, ∑ j : Fin 8,
          if σ i = σ j then 0 else f (σ i) (σ j) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply if_congr (σ.injective.eq_iff.symm)
    · rfl
    · rfl
  rw [hrewrite]
  rw [Equiv.sum_comp σ
    (fun k => ∑ j : Fin 8, if k = σ j then 0 else f k (σ j))]
  apply Finset.sum_congr rfl
  intro i hi
  exact Equiv.sum_comp σ (fun k => if i = k then 0 else f i k)

theorem energy_permutation (s : ℝ) (Y : Fin 8 → ℝ³)
    (σ : Equiv.Perm (Fin 8)) : E s (fun i => Y (σ i)) = E s Y := by
  let f : Fin 8 → Fin 8 → ℝ := fun i j => ‖Y i - Y j‖ ^ (-s)
  have hsymm : ∀ i j, f i j = f j i := by
    intro i j
    simp only [f]
    have hsub : Y j - Y i = -(Y i - Y j) := by abel
    rw [hsub, norm_neg]
  have h₁ := two_mul_pairSum_of_symmetric (fun i j => f (σ i) (σ j))
    (fun i j => hsymm (σ i) (σ j))
  have h₂ := two_mul_pairSum_of_symmetric f hsymm
  have hp := offDiagSum_perm σ f
  unfold E
  dsimp only [f] at h₁ h₂ hp ⊢
  linarith

theorem congruent_energy {s : ℝ} {Y Z : Fin 8 → ℝ³}
    (hYZ : Congruent Y Z) : E s Z = E s Y := by
  obtain ⟨U, σ, h⟩ := hYZ
  have hz : Z = fun i => U (Y (σ i)) := funext h
  rw [hz, energy_linearIsometry, energy_permutation]

lemma sqrt_rpow_neg (x s : ℝ) (hx : 0 ≤ x) :
    (√x) ^ (-s) = x ^ (-s / 2) := by
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hx]
  congr 1
  ring

theorem energy_X_eq_G (s a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) : E s (X a) = G s a := by
  rw [X_eq_Xc]
  have hra : (√(1 - a)) ^ 2 = 1 - a := Real.sq_sqrt (by linarith [ha.2])
  have hha : (√a) ^ 2 = a := Real.sq_sqrt (le_of_lt ha.1)
  have hs2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold E
  rw [finEight_pair_sum]
  simp [Xc, norm_vec3_sub, r, h, hra, hha, hs2]
  ring_nf
  simp_rw [hra, hha, hs2]
  ring_nf
  have hdouble : √(1 - a) * 2 = √(dB a) := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))]
    congr 1
    rw [mul_pow, hra]
    unfold dB
    ring
  rw [hdouble]
  rw [show 2 - a * 2 = dA a by unfold dA; ring]
  rw [show 2 + a * 2 + a * √2 - √2 = dC a by unfold dC; ring]
  rw [show 2 + a * 2 - a * √2 + √2 = dD a by unfold dD; ring]
  rw [show 4 - a * 4 = dB a by unfold dB; ring]
  have hs2nonneg : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg 2
  have hs2lt : √(2 : ℝ) < 2 := by nlinarith [hs2]
  have hAn : 0 ≤ dA a := by unfold dA; linarith [ha.2]
  have hBn : 0 ≤ dB a := by unfold dB; linarith [ha.2]
  have hCn : 0 ≤ dC a := by unfold dC; nlinarith [ha.1]
  have hDn : 0 ≤ dD a := by unfold dD; nlinarith [ha.1]
  rw [sqrt_rpow_neg (dA a) s hAn, sqrt_rpow_neg (dB a) s hBn,
    sqrt_rpow_neg (dC a) s hCn, sqrt_rpow_neg (dD a) s hDn]
  unfold G
  ring

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.Parameter =====================
section


open Real

noncomputable section

namespace SquareAntiprismVerification

lemma sqrt_two_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

lemma sqrt_two_lt_two : √(2 : ℝ) < 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith

lemma one_lt_sqrt_two : 1 < √(2 : ℝ) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := sqrt_two_pos
  nlinarith

lemma aInf_mem_Ioo : aInf ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold aInf
  constructor
  · nlinarith [one_lt_sqrt_two]
  · nlinarith [sqrt_two_lt_two]

lemma dA_aInf : dA aInf = tau := by rfl

lemma dB_aInf : dB aInf = 2 * tau := by
  unfold dB tau
  ring

lemma dC_aInf : dC aInf = tau := by
  have hs2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold dC tau aInf
  field_simp
  nlinarith [hs2]

lemma q_pos (s : ℝ) (hs : 0 ≤ s) : 0 < q s := by
  unfold q
  linarith

lemma dA_pos {a : ℝ} (ha : a < 1) : 0 < dA a := by
  unfold dA
  linarith

lemma dB_pos {a : ℝ} (ha : a < 1) : 0 < dB a := by
  unfold dB
  linarith

lemma dC_pos {a : ℝ} (ha : 0 ≤ a) : 0 < dC a := by
  unfold dC
  have hs₂ := sqrt_two_pos
  have hs₂' := sqrt_two_lt_two
  nlinarith

lemma dD_pos {a : ℝ} (ha : 0 ≤ a) : 0 < dD a := by
  unfold dD
  have hs₂ := sqrt_two_pos
  have hs₂' := sqrt_two_lt_two
  nlinarith

lemma rpow_neg_lt_rpow_neg {x y p : ℝ} (hx : 0 < x) (hxy : x < y) (hp : 0 < p) :
    y ^ (-p) < x ^ (-p) := by
  rw [Real.rpow_neg (le_of_lt hx), Real.rpow_neg (le_of_lt (hx.trans hxy))]
  simpa only [one_div] using one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hx p)
    (Real.rpow_lt_rpow (le_of_lt hx) hxy hp)

lemma F_strictMonoOn (s : ℝ) (hs : 0 ≤ s) : StrictMonoOn (F s) (Set.Ico 0 1) := by
  intro a ha b hb hab
  have hq := q_pos s hs
  have hAa : 0 < dA a := dA_pos ha.2
  have hAb : 0 < dA b := dA_pos hb.2
  have hBa : 0 < dB a := dB_pos ha.2
  have hBb : 0 < dB b := dB_pos hb.2
  have hCa : 0 < dC a := dC_pos ha.1
  have hCb : 0 < dC b := dC_pos hb.1
  have hDa : 0 < dD a := dD_pos ha.1
  have hDb : 0 < dD b := dD_pos hb.1
  have hdA : dA b < dA a := by unfold dA; linarith
  have hdB : dB b < dB a := by unfold dB; linarith
  have hdC : dC a < dC b := by
    unfold dC
    have : 0 < 2 + √(2 : ℝ) := by positivity
    nlinarith
  have hdD : dD a < dD b := by
    unfold dD
    have : 0 < 2 - √(2 : ℝ) := sub_pos.2 sqrt_two_lt_two
    nlinarith
  have hA := rpow_neg_lt_rpow_neg hAb hdA hq
  have hB := rpow_neg_lt_rpow_neg hBb hdB hq
  have hC := rpow_neg_lt_rpow_neg hCa hdC hq
  have hD := rpow_neg_lt_rpow_neg hDa hdD hq
  have hA' : 16 * dA a ^ (-q s) < 16 * dA b ^ (-q s) :=
    mul_lt_mul_of_pos_left hA (by norm_num)
  have hB' : 16 * dB a ^ (-q s) < 16 * dB b ^ (-q s) :=
    mul_lt_mul_of_pos_left hB (by norm_num)
  have hC' : 8 * (2 + √2) * dC b ^ (-q s) < 8 * (2 + √2) * dC a ^ (-q s) :=
    mul_lt_mul_of_pos_left hC (by positivity)
  have hD' : 8 * (2 - √2) * dD b ^ (-q s) < 8 * (2 - √2) * dD a ^ (-q s) :=
    mul_lt_mul_of_pos_left hD (mul_pos (by norm_num) (sub_pos.2 sqrt_two_lt_two))
  unfold F
  linarith

lemma continuousAt_F (s a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) : ContinuousAt (F s) a := by
  have hA : ContinuousAt (fun x => dA x ^ (-q s)) a :=
    (Real.continuousAt_rpow_const (dA a) (-q s) (Or.inl (ne_of_gt (dA_pos ha1)))).comp
      (by unfold dA; fun_prop)
  have hB : ContinuousAt (fun x => dB x ^ (-q s)) a :=
    (Real.continuousAt_rpow_const (dB a) (-q s) (Or.inl (ne_of_gt (dB_pos ha1)))).comp
      (by unfold dB; fun_prop)
  have hC : ContinuousAt (fun x => dC x ^ (-q s)) a :=
    (Real.continuousAt_rpow_const (dC a) (-q s) (Or.inl (ne_of_gt (dC_pos ha0)))).comp
      (by unfold dC; fun_prop)
  have hD : ContinuousAt (fun x => dD x ^ (-q s)) a :=
    (Real.continuousAt_rpow_const (dD a) (-q s) (Or.inl (ne_of_gt (dD_pos ha0)))).comp
      (by unfold dD; fun_prop)
  unfold F
  fun_prop

lemma continuousAt_G (s a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) : ContinuousAt (G s) a := by
  have hA : ContinuousAt (fun x => dA x ^ (-s / 2)) a :=
    (Real.continuousAt_rpow_const (dA a) (-s / 2)
      (Or.inl (ne_of_gt (dA_pos ha1)))).comp
      (by unfold dA; fun_prop)
  have hB : ContinuousAt (fun x => dB x ^ (-s / 2)) a :=
    (Real.continuousAt_rpow_const (dB a) (-s / 2)
      (Or.inl (ne_of_gt (dB_pos ha1)))).comp
      (by unfold dB; fun_prop)
  have hC : ContinuousAt (fun x => dC x ^ (-s / 2)) a :=
    (Real.continuousAt_rpow_const (dC a) (-s / 2)
      (Or.inl (ne_of_gt (dC_pos ha0)))).comp
      (by unfold dC; fun_prop)
  have hD : ContinuousAt (fun x => dD x ^ (-s / 2)) a :=
    (Real.continuousAt_rpow_const (dD a) (-s / 2)
      (Or.inl (ne_of_gt (dD_pos ha0)))).comp
      (by unfold dD; fun_prop)
  unfold G
  fun_prop

/-- At the limiting packing parameter, the stationarity function is still
strictly negative.  Thus the energy-minimizing antiprism is slightly taller
than the limiting best-packing antiprism for every finite exponent. -/
lemma F_aInf_neg (s : ℝ) (hs : 0 ≤ s) : F s aInf < 0 := by
  have hq : 1 ≤ q s := by unfold q; linarith
  have hqpos : 0 < q s := q_pos s hs
  have htau : 0 < tau := by unfold tau; linarith [aInf_mem_Ioo.2]
  have h2q : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ q s :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hq
  have h2inv : (2 : ℝ) ^ (-q s) ≤ 1 / 2 := by
    rw [Real.rpow_neg (by norm_num)]
    simpa only [Real.rpow_one, one_div] using
      (inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num) (q s)) (by norm_num)).2 h2q
  have htpow : 0 < tau ^ (-q s) := Real.rpow_pos_of_pos htau _
  have hmul := mul_le_mul_of_nonneg_right h2inv (le_of_lt htpow)
  have hBpow : dB aInf ^ (-q s) = 2 ^ (-q s) * tau ^ (-q s) := by
    rw [dB_aInf, Real.mul_rpow (by norm_num) (le_of_lt htau)]
  have hDcoef : 0 < 8 * (2 - √(2 : ℝ)) := by
    exact mul_pos (by norm_num) (sub_pos.2 sqrt_two_lt_two)
  have hDpow : 0 < dD aInf ^ (-q s) :=
    Real.rpow_pos_of_pos (dD_pos (le_of_lt aInf_mem_Ioo.1)) _
  have hCcoef : 24 < 8 * (2 + √(2 : ℝ)) := by
    nlinarith [one_lt_sqrt_two]
  unfold F
  rw [dA_aInf, hBpow, dC_aInf]
  nlinarith

/-- Paper Lemma 2.1: derivative of the antiprism-family energy. -/
theorem G_deriv (s a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (G s) a = (s / 2) * F s a := by
  have hA_base : HasDerivAt dA (-2) a := by
    unfold dA
    simpa [id_eq] using ((hasDerivAt_id a).const_sub 1).const_mul 2
  have hB_base : HasDerivAt dB (-4) a := by
    unfold dB
    simpa [id_eq] using ((hasDerivAt_id a).const_sub 1).const_mul 4
  have hC_base : HasDerivAt dC (2 + √2) a := by
    unfold dC
    simpa [id_eq] using
      (((hasDerivAt_id a).const_mul (2 + √2)).const_add (2 - √2))
  have hD_base : HasDerivAt dD (2 - √2) a := by
    unfold dD
    simpa [id_eq] using
      (((hasDerivAt_id a).const_mul (2 - √2)).const_add (2 + √2))
  have hA_pow :=
    (Real.hasDerivAt_rpow_const (p := -s / 2)
      (Or.inl (ne_of_gt (dA_pos ha.2)))).comp a hA_base
  have hB_pow :=
    (Real.hasDerivAt_rpow_const (p := -s / 2)
      (Or.inl (ne_of_gt (dB_pos ha.2)))).comp a hB_base
  have hC_pow :=
    (Real.hasDerivAt_rpow_const (p := -s / 2)
      (Or.inl (ne_of_gt (dC_pos (le_of_lt ha.1))))).comp a hC_base
  have hD_pow :=
    (Real.hasDerivAt_rpow_const (p := -s / 2)
      (Or.inl (ne_of_gt (dD_pos (le_of_lt ha.1))))).comp a hD_base
  have hsum := (((hA_pow.const_mul 8).add (hB_pow.const_mul 4)).add
    (hC_pow.const_mul 8)).add (hD_pow.const_mul 8)
  have hexp : -s / 2 - 1 = -q s := by unfold q; ring
  rw [hexp] at hsum
  let gA : ℝ → ℝ := fun y => 8 * dA y ^ (-s / 2)
  let gB : ℝ → ℝ := fun y => 4 * dB y ^ (-s / 2)
  let gC : ℝ → ℝ := fun y => 8 * dC y ^ (-s / 2)
  let gD : ℝ → ℝ := fun y => 8 * dD y ^ (-s / 2)
  have hfun : ((gA + gB) + gC) + gD = G s := by
    funext x
    rfl
  have hderiv : deriv (G s) a =
      8 * (-s / 2 * dA a ^ (-q s) * (-2)) +
        4 * (-s / 2 * dB a ^ (-q s) * (-4)) +
        8 * (-s / 2 * dC a ^ (-q s) * (2 + √2)) +
        8 * (-s / 2 * dD a ^ (-q s) * (2 - √2)) := by
    rw [← hfun]
    simpa only [gA, gB, gC, gD, Function.comp_apply] using hsum.deriv
  rw [hderiv]
  unfold F
  ring

lemma F_zero_neg (s : ℝ) (hs : 0 ≤ s) : F s 0 < 0 := by
  have hq := q_pos s hs
  have hq1 : 1 ≤ q s := by unfold q; linarith
  have h2q : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ q s :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
  have h4q : (4 : ℝ) ^ (1 : ℝ) ≤ 4 ^ q s :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
  have h2inv : (2 : ℝ) ^ (-q s) ≤ 1 / 2 := by
    rw [Real.rpow_neg (by norm_num)]
    simpa only [Real.rpow_one, one_div] using
      (inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num) (q s)) (by norm_num)).2 h2q
  have h4inv : (4 : ℝ) ^ (-q s) ≤ 1 / 4 := by
    rw [Real.rpow_neg (by norm_num)]
    simpa only [Real.rpow_one, one_div] using
      (inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num) (q s)) (by norm_num)).2 h4q
  have hc0 : 0 < dC 0 := dC_pos (le_refl 0)
  have hc1 : dC 0 < 1 := by
    unfold dC
    nlinarith [one_lt_sqrt_two]
  have hcPow : 1 < dC 0 ^ (-q s) := by
    simpa only [Real.one_rpow] using rpow_neg_lt_rpow_neg hc0 hc1 hq
  have hdPow : 0 < dD 0 ^ (-q s) := Real.rpow_pos_of_pos (dD_pos (le_refl 0)) _
  have hA : 16 * dA 0 ^ (-q s) ≤ 8 := by
    norm_num [dA] at ⊢ h2inv
    linarith
  have hB : 16 * dB 0 ^ (-q s) ≤ 4 := by
    norm_num [dB] at ⊢ h4inv
    linarith
  have hC : 24 < 8 * (2 + √2) * dC 0 ^ (-q s) := by
    have hcCoef : 24 < 8 * (2 + √(2 : ℝ)) := by nlinarith [one_lt_sqrt_two]
    have hm := mul_lt_mul_of_pos_left hcPow (show 0 < 8 * (2 + √(2 : ℝ)) by positivity)
    nlinarith
  have hD : 0 < 8 * (2 - √2) * dD 0 ^ (-q s) := by
    have hc : 0 < 8 * (2 - √(2 : ℝ)) :=
      mul_pos (by norm_num) (sub_pos.2 sqrt_two_lt_two)
    exact mul_pos hc hdPow
  unfold F
  linarith

lemma F_three_fourths_pos (s : ℝ) (hs : 0 ≤ s) : F s (3 / 4) > 0 := by
  have hq := q_pos s hs
  have hA : 1 < dA (3 / 4) ^ (-q s) := by
    have h := rpow_neg_lt_rpow_neg (x := (1 / 2 : ℝ)) (y := 1) (by norm_num) (by norm_num) hq
    convert h using 1 <;> norm_num [dA, Real.one_rpow]
  have hB : dB (3 / 4) ^ (-q s) = 1 := by norm_num [dB, Real.one_rpow]
  have hcBase : 1 < dC (3 / 4) := by
    unfold dC
    nlinarith [sqrt_two_lt_two]
  have hdBase : 1 < dD (3 / 4) := by
    unfold dD
    nlinarith [sqrt_two_pos, sqrt_two_lt_two]
  have hC : dC (3 / 4) ^ (-q s) < 1 := by
    simpa only [Real.one_rpow] using
      rpow_neg_lt_rpow_neg (x := (1 : ℝ)) (y := dC (3 / 4)) (by norm_num) hcBase hq
  have hD : dD (3 / 4) ^ (-q s) < 1 := by
    simpa only [Real.one_rpow] using
      rpow_neg_lt_rpow_neg (x := (1 : ℝ)) (y := dD (3 / 4)) (by norm_num) hdBase hq
  have hA' : 16 < 16 * dA (3 / 4) ^ (-q s) :=
    by simpa only [mul_one] using
      mul_lt_mul_of_pos_left hA (by norm_num : (0 : ℝ) < 16)
  have hC' : 8 * (2 + √2) * dC (3 / 4) ^ (-q s) < 8 * (2 + √2) :=
    by
      have hc : 0 < 8 * (2 + √(2 : ℝ)) := by nlinarith [sqrt_two_pos]
      have ht := mul_lt_mul_of_pos_left hC hc
      simpa only [mul_one] using ht
  have hD' : 8 * (2 - √2) * dD (3 / 4) ^ (-q s) < 8 * (2 - √2) :=
    by
      have hd : 0 < 8 * (2 - √(2 : ℝ)) :=
        mul_pos (by norm_num) (sub_pos.2 sqrt_two_lt_two)
      have ht := mul_lt_mul_of_pos_left hD hd
      simpa only [mul_one] using ht
  unfold F
  rw [hB]
  nlinarith

/-- Paper Lemma 2.1, existence and uniqueness portion. -/
theorem F_root_exists_unique (s : ℝ) (hs : 0 ≤ s) :
    ∃! a : ℝ, a ∈ Set.Ioo 0 1 ∧ F s a = 0 := by
  have hcont : ContinuousOn (F s) (Set.Icc (0 : ℝ) (3 / 4)) := by
    intro a ha
    exact (continuousAt_F s a ha.1 (by linarith [ha.2])).continuousWithinAt
  have hz : (0 : ℝ) ∈ Set.Icc (F s 0) (F s (3 / 4)) :=
    ⟨le_of_lt (F_zero_neg s hs), le_of_lt (F_three_fourths_pos s hs)⟩
  have himage : (0 : ℝ) ∈ F s '' Set.Icc (0 : ℝ) (3 / 4) :=
    (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4) hcont) hz
  obtain ⟨a, ha, hFa⟩ := himage
  have ha0 : 0 < a := by
    rcases lt_or_eq_of_le ha.1 with h | h
    · exact h
    · subst a
      linarith [F_zero_neg s hs]
  have ha1 : a < 1 := by linarith [ha.2]
  refine ⟨a, ⟨⟨ha0, ha1⟩, hFa⟩, ?_⟩
  intro b hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hba | hab
  · have hlt := F_strictMonoOn s hs ⟨le_of_lt hb.1.1, hb.1.2⟩
        ⟨le_of_lt ha0, ha1⟩ hba
    rw [hb.2, hFa] at hlt
    exact (lt_irrefl 0 hlt)
  · have hlt := F_strictMonoOn s hs ⟨le_of_lt ha0, ha1⟩
        ⟨le_of_lt hb.1.1, hb.1.2⟩ hab
    rw [hFa, hb.2] at hlt
    exact (lt_irrefl 0 hlt)

/-- The uniquely selected stationarity parameter. -/
def aStar (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then Classical.choose (F_root_exists_unique s hs) else 0

theorem aStar_spec (s : ℝ) (hs : 0 ≤ s) :
    aStar s ∈ Set.Ioo 0 1 ∧ F s (aStar s) = 0 := by
  simp only [aStar, dif_pos hs]
  exact (Classical.choose_spec (F_root_exists_unique s hs)).1

theorem aStar_unique (s : ℝ) (hs : 0 ≤ s) (b : ℝ)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hFb : F s b = 0) : b = aStar s := by
  simp only [aStar, dif_pos hs]
  exact (Classical.choose_spec (F_root_exists_unique s hs)).2 b ⟨hb, hFb⟩















/-- Exact zero-exponent calculation in Paper Lemma 2.1. -/
theorem aStar_zero : aStar 0 = (2 * √58 - 13) / 7 := by
  let a₀ : ℝ := (2 * √58 - 13) / 7
  have hs58 : √(58 : ℝ) ^ 2 = 58 := Real.sq_sqrt (by norm_num)
  have hs58nonneg : 0 ≤ √(58 : ℝ) := Real.sqrt_nonneg 58
  have hs58low : (15 / 2 : ℝ) < √58 := by nlinarith
  have hs58high : √(58 : ℝ) < 8 := by nlinarith
  have ha₀ : a₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [a₀]
    constructor <;> nlinarith
  have hA0 : dA a₀ ≠ 0 := ne_of_gt (dA_pos ha₀.2)
  have hB0 : dB a₀ ≠ 0 := ne_of_gt (dB_pos ha₀.2)
  have hC0 : dC a₀ ≠ 0 := ne_of_gt (dC_pos (le_of_lt ha₀.1))
  have hD0 : dD a₀ ≠ 0 := ne_of_gt (dD_pos (le_of_lt ha₀.1))
  have hs2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs58cube : √(58 : ℝ) ^ 3 = 58 * √58 := by
    calc
      √(58 : ℝ) ^ 3 = √58 ^ 2 * √58 := by ring
      _ = 58 * √58 := by rw [hs58]
  have hF : F 0 a₀ = 0 := by
    norm_num [F, q, Real.rpow_neg_one]
    field_simp [hA0, hB0, hC0, hD0]
    dsimp [dA, dB, dC, dD, a₀] at *
    ring_nf at *
    nlinarith [hs58cube]
  exact (aStar_unique 0 (by norm_num) a₀ ha₀ hF).symm

lemma G_aStar_lt (s b : ℝ) (hs : 0 < s)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hne : b ≠ aStar s) :
    G s (aStar s) < G s b := by
  have hs0 : 0 ≤ s := le_of_lt hs
  have ha := (aStar_spec s hs0).1
  have hFa := (aStar_spec s hs0).2
  rcases lt_or_gt_of_ne hne with hba | hab
  · have hcont : ContinuousOn (G s) (Set.Icc b (aStar s)) := by
      intro x hx
      rcases hx with ⟨hbx, hxa⟩
      exact (continuousAt_G s x (by linarith [hb.1])
        (by linarith [ha.2])).continuousWithinAt
    have hanti : StrictAntiOn (G s) (Set.Icc b (aStar s)) := by
      apply strictAntiOn_of_deriv_neg (D := Set.Icc b (aStar s))
        (convex_Icc b (aStar s)) hcont
      intro x hx
      have hxi : x ∈ Set.Ioo b (aStar s) := by
        simpa [interior_Icc, hba.ne] using hx
      have hFx : F s x < 0 := by
        have hmono := F_strictMonoOn s hs0
          ⟨by linarith [hb.1, hxi.1], by linarith [hxi.2, ha.2]⟩
          ⟨le_of_lt ha.1, ha.2⟩ hxi.2
        rw [hFa] at hmono
        exact hmono
      rw [G_deriv s x
        ⟨by linarith [hb.1, hxi.1], by linarith [hxi.2, ha.2]⟩]
      exact mul_neg_of_pos_of_neg (by positivity) hFx
    exact hanti (by exact ⟨le_rfl, le_of_lt hba⟩)
      (by exact ⟨le_of_lt hba, le_rfl⟩) hba
  · have hcont : ContinuousOn (G s) (Set.Icc (aStar s) b) := by
      intro x hx
      rcases hx with ⟨hax, hxb⟩
      exact (continuousAt_G s x (by linarith [ha.1])
        (by linarith [hb.2])).continuousWithinAt
    have hmono : StrictMonoOn (G s) (Set.Icc (aStar s) b) := by
      apply strictMonoOn_of_deriv_pos (D := Set.Icc (aStar s) b)
        (convex_Icc (aStar s) b) hcont
      intro x hx
      have hxi : x ∈ Set.Ioo (aStar s) b := by
        simpa [interior_Icc, hab.ne] using hx
      have hFx : 0 < F s x := by
        have hmono := F_strictMonoOn s hs0
          ⟨le_of_lt ha.1, ha.2⟩
          ⟨by linarith [ha.1, hxi.1], by linarith [hxi.2, hb.2]⟩ hxi.1
        rw [hFa] at hmono
        exact hmono
      rw [G_deriv s x
        ⟨by linarith [ha.1, hxi.1], by linarith [hxi.2, hb.2]⟩]
      exact mul_pos (by positivity) hFx
    exact hmono (by exact ⟨le_rfl, le_of_lt hab⟩)
      (by exact ⟨le_of_lt hab, le_rfl⟩) hab

/-- The selected parameter uniquely minimizes energy inside the
square-antiprism family for every positive exponent. -/
theorem aStar_family_minimizer (s : ℝ) (hs : 0 < s) (b : ℝ)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    G s (aStar s) ≤ G s b ∧ (G s b = G s (aStar s) ↔ b = aStar s) := by
  by_cases hba : b = aStar s
  · subst b
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  · have hlt := G_aStar_lt s b hs hb hba
    exact ⟨le_of_lt hlt, ⟨fun heq => by linarith, fun h => (hba h).elim⟩⟩








end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PackingGeometry =====================
section


/-!
The declarations from Sections 3--4 will be added here in dependency order.
The initial scaffold deliberately contains no geometric black box.
-/

open Real

noncomputable section

namespace SquareAntiprismVerification

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A point of the sphere and an ordered eight-tuple of sphere points.  The
ambient tuple type is compact; unlike `Configuration8`, it also contains
collision limits. -/
abbrev SpherePoint := {x : ℝ³ // x ∈ unitSphere}
abbrev SphereTuple := Fin 8 → SpherePoint

lemma spherePoint_isCompact : IsCompact (unitSphere : Set ℝ³) := by
  have hset : unitSphere = Metric.sphere (0 : ℝ³) 1 := by
    ext x
    simp [unitSphere]
  rw [hset]
  exact isCompact_sphere 0 1

noncomputable instance : CompactSpace SpherePoint :=
  isCompact_iff_compactSpace.mp spherePoint_isCompact

def toSphereTuple (Y : Fin 8 → ℝ³) (hY : ∀ i, Y i ∈ unitSphere) : SphereTuple :=
  fun i => ⟨Y i, hY i⟩

def fromSphereTuple (Y : SphereTuple) : Fin 8 → ℝ³ := fun i => Y i

@[simp] lemma from_toSphereTuple (Y : Fin 8 → ℝ³)
    (hY : ∀ i, Y i ∈ unitSphere) :
    fromSphereTuple (toSphereTuple Y hY) = Y := rfl

lemma fromSphereTuple_sphere (Y : SphereTuple) :
    ∀ i, fromSphereTuple Y i ∈ unitSphere := fun i => (Y i).property

@[simp] lemma to_fromSphereTuple (Y : SphereTuple) :
    toSphereTuple (fromSphereTuple Y) (fromSphereTuple_sphere Y) = Y := by
  funext i
  exact Subtype.ext rfl

def OrbitNeighborhood (U : Set SphereTuple) : Prop :=
  ∀ Y : Fin 8 → ℝ³, ∀ hY : ∀ i, Y i ∈ unitSphere,
    Congruent Y P → toSphereTuple Y hY ∈ U

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.RankinBound =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma inner_coordinate_sum (x y : ℝ³) :
    inner ℝ x y = ∑ k : Fin 3, x k * y k := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- The Gram/Frobenius identity, proved by interchanging finite sums. -/
lemma gram_square_sum {ι : Type*} [Fintype ι] (Y : ι → ℝ³) :
    (∑ i, ∑ j, (inner ℝ (Y i) (Y j)) ^ 2) =
      ∑ k : Fin 3, ∑ l : Fin 3, (∑ i, Y i k * Y i l) ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ∑ k : Fin 3, ∑ l : Fin 3,
        (Y i k * Y i l) * (Y j k * Y j l) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [inner_coordinate_sum, pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = ∑ i, ∑ k : Fin 3, ∑ l : Fin 3, ∑ j,
        (Y i k * Y i l) * (Y j k * Y j l) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
    _ = ∑ k : Fin 3, ∑ l : Fin 3, ∑ i, ∑ j,
        (Y i k * Y i l) * (Y j k * Y j l) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]

lemma gram_square_lower_bound {ι : Type*} [Fintype ι] (Y : ι → ℝ³)
    (hY : ∀ i, ‖Y i‖ = 1) :
    (Fintype.card ι : ℝ) ^ 2 ≤ 3 * ∑ i, ∑ j, (inner ℝ (Y i) (Y j)) ^ 2 := by
  let A : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, Y i k * Y i l
  have htrace : ∑ k : Fin 3, A k k = (Fintype.card ι : ℝ) := by
    dsimp [A]
    rw [Finset.sum_comm]
    have hnorm (i : ι) : (∑ k : Fin 3, Y i k * Y i k) = 1 := by
      rw [← inner_coordinate_sum, real_inner_self_eq_norm_sq, hY i]
      norm_num
    simp only [hnorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun _ => (1 : ℝ)) (fun k => A k k)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one, htrace] at hcs
  have hdiag : (∑ k : Fin 3, A k k ^ 2) ≤ ∑ k : Fin 3, ∑ l : Fin 3, A k l ^ 2 := by
    apply Finset.sum_le_sum
    intro k hk
    exact Finset.single_le_sum (fun l hl => sq_nonneg _) (Finset.mem_univ k)
  rw [gram_square_sum]
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag (by norm_num))

/-- Rankin's elementary bound in dimension three: at most six unit vectors
can have pairwise nonpositive inner products. -/
theorem rankin_nonacute_bound {ι : Type*} [Fintype ι] (Y : ι → ℝ³)
    (hY : ∀ i, ‖Y i‖ = 1)
    (hsep : ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) ≤ 0) : Fintype.card ι ≤ 6 := by
  classical
  have hsum : 0 ≤ ∑ i, ∑ j, inner ℝ (Y i) (Y j) := by
    have h := sq_nonneg ‖∑ i, Y i‖
    rw [← real_inner_self_eq_norm_sq] at h
    rw [sum_inner] at h
    simpa only [inner_sum] using h
  have hpoint (i j : ι) :
      inner ℝ (Y i) (Y j) ^ 2 ≤ (if i = j then 2 else 0) - inner ℝ (Y i) (Y j) := by
    by_cases hij : i = j
    · subst j
      norm_num [real_inner_self_eq_norm_sq, hY]
    · have hlow : -1 ≤ inner ℝ (Y i) (Y j) := by
        have h := abs_real_inner_le_norm (Y i) (Y j)
        rw [hY i, hY j, one_mul] at h
        exact (abs_le.mp h).1
      have hhigh := hsep i j hij
      simp only [if_neg hij]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ inner ℝ (Y i) (Y j) + 1) hhigh]
  have hupp : (∑ i, ∑ j, inner ℝ (Y i) (Y j) ^ 2) ≤ 2 * (Fintype.card ι : ℝ) := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hpoint i j))
    simp only [Finset.sum_sub_distrib] at h
    have hdiag : (∑ i : ι, ∑ j : ι, if i = j then (2 : ℝ) else 0) =
        2 * (Fintype.card ι : ℝ) := by simp [mul_comm]
    rw [hdiag] at h
    linarith
  have hlow := gram_square_lower_bound Y hY
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hcardle : (Fintype.card ι : ℝ) ≤ 6 := by nlinarith
  exact_mod_cast hcardle

theorem eight_points_have_positive_inner (Y : Fin 8 → ℝ³)
    (hY : ∀ i, ‖Y i‖ = 1) : ∃ i j, i ≠ j ∧ 0 < inner ℝ (Y i) (Y j) := by
  by_contra h
  push_neg at h
  have hbound := rankin_nonacute_bound Y hY h
  norm_num at hbound

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PackingPush =====================
section


open Real Filter
noncomputable section
namespace SquareAntiprismVerification

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A normalized tangent-line version of the paper's great-circle push. -/
def packingPush (p v : ℝ³) (t : ℝ) : ℝ³ :=
  (Real.sqrt (1 + t ^ 2))⁻¹ • (p + t • v)

lemma packingPush_norm (p v : ℝ³) (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (horth : inner ℝ p v = 0) (t : ℝ) : ‖packingPush p v t‖ = 1 := by
  have hs : 0 < 1 + t ^ 2 := by positivity
  have horth' : inner ℝ v p = 0 := by rw [real_inner_comm]; exact horth
  have hnormsq : ‖p + t • v‖ ^ 2 = 1 + t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    simp [horth', horth, real_inner_self_eq_norm_sq, hp, hv]
    ring
  have hnorm : ‖p + t • v‖ = Real.sqrt (1 + t ^ 2) := by
    rw [← hnormsq, Real.sqrt_sq (norm_nonneg _)]
  rw [packingPush, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs)),
    hnorm, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs).ne']

@[simp] lemma packingPush_zero (p v : ℝ³) : packingPush p v 0 = p := by
  simp [packingPush]

lemma packingPush_continuous (p v : ℝ³) : Continuous (packingPush p v) := by
  unfold packingPush
  have hc : Continuous (fun t : ℝ => (Real.sqrt (1 + t ^ 2))⁻¹) := by
    apply Continuous.inv₀
    · fun_prop
    · intro t
      exact (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2)).ne'
  exact hc.smul (by fun_prop)

lemma packingPush_inner_lt (p v q : ℝ³) (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hpq : inner ℝ p q = c)
    (hvq : inner ℝ v q ≤ 0) : inner ℝ (packingPush p v t) q < c := by
  have hs : 1 < Real.sqrt (1 + t ^ 2) := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)
    have hn := Real.sqrt_nonneg (1 + t ^ 2)
    nlinarith [sq_pos_of_pos ht]
  rw [packingPush, inner_smul_left, inner_add_left, inner_smul_left, hpq]
  have hnum : c + t * inner ℝ v q ≤ c := by
    have := mul_nonpos_of_nonneg_of_nonpos ht.le hvq
    linarith
  calc
    _ ≤ (Real.sqrt (1 + t ^ 2))⁻¹ * c :=
      mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ < c := by
      have hi : (Real.sqrt (1 + t ^ 2))⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hs
      nlinarith

/-- A vertex whose contact directions lie in a closed semicircle can be
moved arbitrarily little so that every one of its pair constraints is strict.
The hypothesis is written directly in tangent inner products. -/
theorem pushing_vertex (Y : Fin 8 → ℝ³) (i : Fin 8) (c : ℝ)
    (hY : ∀ j, ‖Y j‖ = 1) (hc : 0 < c)
    (hbound : ∀ j, j ≠ i → inner ℝ (Y i) (Y j) ≤ c)
    (v : ℝ³) (hv : ‖v‖ = 1) (horth : inner ℝ (Y i) v = 0)
    (hcontact : ∀ j, j ≠ i → inner ℝ (Y i) (Y j) = c → inner ℝ v (Y j) ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ³, ‖p‖ = 1 ∧ dist p (Y i) < ε ∧
      ∀ j, j ≠ i → inner ℝ p (Y j) < c := by
  have hnoncontact : ∀ j : Fin 8, ∀ᶠ t : ℝ in nhds 0,
      inner ℝ (Y i) (Y j) < c → inner ℝ (packingPush (Y i) v t) (Y j) < c := by
    intro j
    by_cases hj : inner ℝ (Y i) (Y j) < c
    · have hcont : ContinuousAt (fun t => inner ℝ (packingPush (Y i) v t) (Y j)) 0 :=
        (packingPush_continuous _ _).continuousAt.inner continuousAt_const
      have h := hcont.tendsto.eventually (eventually_lt_nhds (by simpa using hj))
      filter_upwards [h] with t ht
      exact fun _ => ht
    · exact Filter.Eventually.of_forall (fun _ h => (hj h).elim)
  have hclose : ∀ᶠ t : ℝ in nhds 0, dist (packingPush (Y i) v t) (Y i) < ε := by
    have hcont : ContinuousAt (fun t => dist (packingPush (Y i) v t) (Y i)) (0 : ℝ) :=
      (packingPush_continuous (Y i) v).continuousAt.dist continuousAt_const
    exact hcont.tendsto.eventually (eventually_lt_nhds (by simpa using hε))
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp
    (hclose.and (Filter.eventually_all.mpr hnoncontact))
  let t := δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : dist t 0 < δ := by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]; dsimp [t]; linarith
  have hb := hδbound htδ
  refine ⟨packingPush (Y i) v t, packingPush_norm _ _ (hY i) hv horth t, hb.1, ?_⟩
  intro j hji
  rcases (hbound j hji).lt_or_eq with hj | hj
  · exact hb.2 j hj
  · exact packingPush_inner_lt _ _ _ c t hc ht hj (hcontact j hji hj)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PackingReduction =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def PackingInnerBound (c : ℝ) (Y : Fin 8 → ℝ³) : Prop :=
  ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) ≤ c

def packingContacts (c : ℝ) (Y : Fin 8 → ℝ³) : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun ij => ij.1 ≠ ij.2 ∧ inner ℝ (Y ij.1) (Y ij.2) = c)

@[simp] lemma mem_packingContacts (c : ℝ) (Y : Fin 8 → ℝ³) (ij : Fin 8 × Fin 8) :
    ij ∈ packingContacts c Y ↔ ij.1 ≠ ij.2 ∧ inner ℝ (Y ij.1) (Y ij.2) = c := by
  simp [packingContacts]

def PackingIrreducible (c : ℝ) (Y : Fin 8 → ℝ³) : Prop :=
  ∀ i, (∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) →
    ¬ ∃ v : ℝ³, ‖v‖ = 1 ∧ inner ℝ (Y i) v = 0 ∧
      ∀ j, j ≠ i → inner ℝ (Y i) (Y j) = c → inner ℝ v (Y j) ≤ 0

theorem pushing_configuration (Y : Fin 8 → ℝ³) (i : Fin 8) (c : ℝ)
    (hY : ∀ j, ‖Y j‖ = 1) (hc : 0 < c) (hbound : PackingInnerBound c Y)
    (hneighbors : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c)
    (v : ℝ³) (hv : ‖v‖ = 1) (horth : inner ℝ (Y i) v = 0)
    (hcontact : ∀ j, j ≠ i → inner ℝ (Y i) (Y j) = c → inner ℝ v (Y j) ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Fin 8 → ℝ³, (∀ j, ‖Z j‖ = 1) ∧ PackingInnerBound c Z ∧
      dist Z Y < ε ∧ packingContacts c Z ⊂ packingContacts c Y := by
  classical
  obtain ⟨p, hp, hpdist, hpstrict⟩ := pushing_vertex Y i c hY hc
    (fun j hj => hbound i j hj.symm) v hv horth hcontact ε hε
  let Z : Fin 8 → ℝ³ := fun j => if j = i then p else Y j
  have hZi : Z i = p := by simp [Z]
  have hZother (j : Fin 8) (hj : j ≠ i) : Z j = Y j := by simp [Z, hj]
  have hZunit : ∀ j, ‖Z j‖ = 1 := by
    intro j
    by_cases hj : j = i
    · subst j; rw [hZi]; exact hp
    · rw [hZother j hj]; exact hY j
  have hZstrict (j : Fin 8) (hj : j ≠ i) : inner ℝ (Z i) (Z j) < c := by
    rw [hZi, hZother j hj]
    exact hpstrict j hj
  have hZbound : PackingInnerBound c Z := by
    intro k l hkl
    by_cases hk : k = i
    · subst k
      exact (hZstrict l hkl.symm).le
    · by_cases hl : l = i
      · subst l
        rw [real_inner_comm]
        exact (hZstrict k hk).le
      · rw [hZother k hk, hZother l hl]
        exact hbound k l hkl
  have hZdist : dist Z Y < ε := by
    apply (dist_pi_lt_iff hε).mpr
    intro j
    by_cases hj : j = i
    · subst j; rw [hZi]; exact hpdist
    · rw [hZother j hj, dist_self]; exact hε
  have hsubset : packingContacts c Z ⊆ packingContacts c Y := by
    intro kl hkl
    obtain ⟨hne, heq⟩ := (mem_packingContacts c Z kl).mp hkl
    by_cases hk : kl.1 = i
    · rw [hk] at heq
      exact ((hZstrict kl.2 (by simpa [hk] using hne.symm)).ne heq).elim
    · by_cases hl : kl.2 = i
      · rw [hl, real_inner_comm] at heq
        exact ((hZstrict kl.1 hk).ne heq).elim
      · apply (mem_packingContacts c Y kl).mpr
        exact ⟨hne, by simpa only [hZother kl.1 hk, hZother kl.2 hl] using heq⟩
  have hne : packingContacts c Z ≠ packingContacts c Y := by
    intro heq
    obtain ⟨j, hji, hij⟩ := hneighbors
    have hmem : (i, j) ∈ packingContacts c Y := (mem_packingContacts c Y (i, j)).mpr ⟨hji.symm, hij⟩
    rw [← heq] at hmem
    have hh := ((mem_packingContacts c Z (i, j)).mp hmem).2
    exact (hZstrict j hji).ne hh
  exact ⟨Z, hZunit, hZbound, hZdist, Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hne⟩⟩




























end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactDirections =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def crossVec (x y : ℝ³) : ℝ³ :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

lemma crossVec_inner_left (x y : ℝ³) : inner ℝ (crossVec x y) x = 0 := by
  simp [crossVec, inner_coordinate_sum, Fin.sum_univ_succ]
  ring

lemma crossVec_inner_right (x y : ℝ³) : inner ℝ (crossVec x y) y = 0 := by
  simp [crossVec, inner_coordinate_sum, Fin.sum_univ_succ]
  ring

lemma crossVec_norm_sq (x y : ℝ³) :
    ‖crossVec x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - inner ℝ x y ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_coordinate_sum]
  simp [crossVec, Fin.sum_univ_succ]
  ring

/-- Two equally long nonzero tangent vectors fit in a closed tangent
semicircle, including the antipodal case. -/
lemma two_tangent_directions (p u v : ℝ³) (hp : ‖p‖ = 1)
    (hpu : inner ℝ p u = 0) (hpv : inner ℝ p v = 0)
    (hu : 0 < ‖u‖) (huv : ‖u‖ = ‖v‖) :
    ∃ w : ℝ³, ‖w‖ = 1 ∧ inner ℝ p w = 0 ∧ inner ℝ w u ≤ 0 ∧ inner ℝ w v ≤ 0 := by
  have hnormalize (w : ℝ³) (hw : 0 < ‖w‖) (hwp : inner ℝ p w = 0)
      (hwu : inner ℝ w u ≤ 0) (hwv : inner ℝ w v ≤ 0) :
      ∃ w : ℝ³, ‖w‖ = 1 ∧ inner ℝ p w = 0 ∧ inner ℝ w u ≤ 0 ∧ inner ℝ w v ≤ 0 := by
    refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), inv_mul_cancel₀ hw.ne']
    · simp [inner_smul_right, hwp]
    · simpa only [inner_smul_left, starRingEnd_apply, star_trivial] using
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hw.le) hwu
    · simpa only [inner_smul_left, starRingEnd_apply, star_trivial] using
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hw.le) hwv
  by_cases hs : u + v = 0
  · have hv : v = -u := by
      calc
        v = (u + v) - u := by abel
        _ = -u := by rw [hs, zero_sub]
    have hw : 0 < ‖crossVec p u‖ := by
      have h := crossVec_norm_sq p u
      rw [hp, hpu] at h
      nlinarith [norm_nonneg (crossVec p u), sq_pos_of_pos hu]
    apply hnormalize (crossVec p u) hw
    · rw [real_inner_comm]; exact crossVec_inner_left p u
    · exact (crossVec_inner_right p u).le
    · rw [hv, inner_neg_right, crossVec_inner_right]
      norm_num
  · have hw : 0 < ‖-(u + v)‖ := by rw [norm_neg]; exact norm_pos_iff.mpr hs
    have hinner : -‖u‖ ^ 2 ≤ inner ℝ u v := by
      have h := abs_real_inner_le_norm u v
      rw [← huv] at h
      nlinarith [(abs_le.mp h).1]
    apply hnormalize (-(u + v)) hw
    · simp [inner_neg_right, inner_add_right, hpu, hpv]
    · simp only [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm u v]
      linarith
    · simp only [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq]
      rw [← huv]
      linarith

lemma contact_tangent_norm_sq (p q : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : inner ℝ p q = c) :
    inner ℝ p (q - c • p) = 0 ∧ ‖q - c • p‖ ^ 2 = 1 - c ^ 2 := by
  have hqp : inner ℝ q p = c := (real_inner_comm p q).trans hpq
  constructor
  · simp [inner_sub_right, inner_smul_right, hpq, hp]
  · rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    rw [hpq, hqp]
    simp [real_inner_self_eq_norm_sq, hp, hq]
    ring

lemma two_contacts_semicircle (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c) :
    ∃ w : ℝ³, ‖w‖ = 1 ∧ inner ℝ p w = 0 ∧ inner ℝ w q ≤ 0 ∧ inner ℝ w r ≤ 0 := by
  have hq' := contact_tangent_norm_sq p q c hp hq hpq
  have hr' := contact_tangent_norm_sq p r c hp hr hpr
  have hpos : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc.1 (sub_pos.mpr hc.2)]
  have hunorm : 0 < ‖q - c • p‖ := by nlinarith [norm_nonneg (q - c • p)]
  have heqnorm : ‖q - c • p‖ = ‖r - c • p‖ := by
    nlinarith [norm_nonneg (q - c • p), norm_nonneg (r - c • p)]
  obtain ⟨w, hw, hpw, hwq, hwr⟩ := two_tangent_directions p (q - c • p) (r - c • p)
    hp hq'.1 hr'.1 hunorm heqnorm
  have hwp : inner ℝ w p = 0 := (real_inner_comm p w).trans hpw
  simp only [inner_sub_right, inner_smul_right, hwp, mul_zero, sub_zero] at hwq hwr
  exact ⟨w, hw, hpw, hwq, hwr⟩

/-- A nonisolated irreducible vertex has three distinct contact neighbors. -/
theorem irreducible_three_neighbors (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : ∀ j, ‖Y j‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (i : Fin 8)
    (hneighbor : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) :
    ∃ j k l : Fin 8, j ≠ i ∧ k ≠ i ∧ l ≠ i ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      inner ℝ (Y i) (Y j) = c ∧ inner ℝ (Y i) (Y k) = c ∧ inner ℝ (Y i) (Y l) = c := by
  classical
  obtain ⟨j, hji, hij⟩ := hneighbor
  have hnotpair (k : Fin 8) (hik : inner ℝ (Y i) (Y k) = c) :
      ∃ l, l ≠ i ∧ inner ℝ (Y i) (Y l) = c ∧ l ≠ j ∧ l ≠ k := by
    by_contra h
    push_neg at h
    obtain ⟨w, hw, hiw, hwj, hwk⟩ := two_contacts_semicircle (Y i) (Y j) (Y k) c
      (hY i) (hY j) (hY k) hc hij hik
    apply hirr i ⟨j, hji, hij⟩
    refine ⟨w, hw, hiw, ?_⟩
    intro l hli hil
    by_cases hlj : l = j
    · simpa [hlj] using hwj
    · have hlk := h l hli hil hlj
      simpa [hlk] using hwk
  obtain ⟨k, hki, hik, hkj, hkj'⟩ := hnotpair j hij
  obtain ⟨l, hli, hil, hlj, hlk⟩ := hnotpair k hik
  exact ⟨j, k, l, hji, hki, hli, hkj.symm, hlj.symm, hlk.symm, hij, hik, hil⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalMetric =====================
section


set_option maxHeartbeats 1000000
open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def sphereAngle (x y : ℝ³) : ℝ := Real.arccos (inner ℝ x y)

lemma unit_inner_mem_Icc (x y : ℝ³) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    inner ℝ x y ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at h
  exact abs_le.mp h

lemma sphereAngle_range (x y : ℝ³) : sphereAngle x y ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

lemma cos_sphereAngle (x y : ℝ³) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.cos (sphereAngle x y) = inner ℝ x y := by
  have h := unit_inner_mem_Icc x y hx hy
  exact Real.cos_arccos h.1 h.2

lemma sphereAngle_comm (x y : ℝ³) : sphereAngle x y = sphereAngle y x := by
  unfold sphereAngle
  rw [real_inner_comm x y]

lemma unit_projection_inner (x y z : ℝ³) (hy : ‖y‖ = 1) :
    inner ℝ (x - inner ℝ x y • y) (z - inner ℝ z y • y) =
      inner ℝ x z - inner ℝ x y * inner ℝ y z := by
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  rw [real_inner_self_eq_norm_sq, hy, real_inner_comm y z]
  ring

lemma unit_projection_norm_sq (x y : ℝ³) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - inner ℝ x y • y‖ ^ 2 = 1 - inner ℝ x y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, unit_projection_inner x y x hy, real_inner_comm x y]
  simp [hx, pow_two]

lemma unit_projection_norm (x y : ℝ³) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - inner ℝ x y • y‖ = Real.sin (sphereAngle x y) := by
  have hn := unit_projection_norm_sq x y hx hy
  have htrig := Real.sin_sq_add_cos_sq (sphereAngle x y)
  rw [cos_sphereAngle x y hx hy] at htrig
  have hsin := Real.sin_nonneg_of_mem_Icc (sphereAngle_range x y)
  nlinarith [norm_nonneg (x - inner ℝ x y • y)]

lemma sphereAngle_cos_add_bound (x y z : ℝ³) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    Real.cos (sphereAngle x y + sphereAngle y z) ≤ inner ℝ x z := by
  have hb := (abs_le.mp (abs_real_inner_le_norm (x - inner ℝ x y • y) (z - inner ℝ z y • y))).1
  rw [unit_projection_inner x y z hy, unit_projection_norm x y hx hy,
    unit_projection_norm z y hz hy, sphereAngle_comm z y] at hb
  rw [Real.cos_add, cos_sphereAngle x y hx hy, cos_sphereAngle y z hy hz]
  linarith

theorem sphereAngle_triangle (x y z : ℝ³) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    sphereAngle x z ≤ sphereAngle x y + sphereAngle y z := by
  by_cases hsum : Real.pi ≤ sphereAngle x y + sphereAngle y z
  · exact (sphereAngle_range x z).2.trans hsum
  have hsumI : sphereAngle x y + sphereAngle y z ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨add_nonneg (sphereAngle_range x y).1 (sphereAngle_range y z).1, (lt_of_not_ge hsum).le⟩
  by_contra h
  have hcos := Real.strictAntiOn_cos hsumI (sphereAngle_range x z) (lt_of_not_ge h)
  rw [cos_sphereAngle x z hx hz] at hcos
  linarith [sphereAngle_cos_add_bound x y z hx hy hz]

lemma sphereAngle_neg_right (x y : ℝ³) : sphereAngle x (-y) = Real.pi - sphereAngle x y := by
  simp only [sphereAngle, inner_neg_right, Real.arccos_neg]









end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalStrictMetric =====================
section


set_option maxHeartbeats 1500000
open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma triple_gram_identity (x y z : ℝ³) :
    inner ℝ (crossVec x y) z ^ 2 =
      inner ℝ x x * inner ℝ y y * inner ℝ z z +
        2 * inner ℝ x y * inner ℝ y z * inner ℝ x z -
        inner ℝ x x * inner ℝ y z ^ 2 - inner ℝ y y * inner ℝ x z ^ 2 -
        inner ℝ z z * inner ℝ x y ^ 2 := by
  simp only [inner_coordinate_sum]
  simp [crossVec, Fin.sum_univ_succ]
  ring

lemma unit_triple_gram_identity (x y z : ℝ³) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    inner ℝ (crossVec x y) z ^ 2 =
      1 + 2 * inner ℝ x y * inner ℝ y z * inner ℝ x z -
        inner ℝ y z ^ 2 - inner ℝ x z ^ 2 - inner ℝ x y ^ 2 := by
  rw [triple_gram_identity]
  simp [hx, hy, hz]

lemma sphereAngle_cos_add_strict (x y z : ℝ³)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (htriple : inner ℝ (crossVec x y) z ≠ 0) :
    Real.cos (sphereAngle x y + sphereAngle y z) < inner ℝ x z := by
  have hle := sphereAngle_cos_add_bound x y z hx hy hz
  refine lt_of_le_of_ne hle ?_
  intro heq
  have ha := Real.sin_sq_add_cos_sq (sphereAngle x y)
  have hb := Real.sin_sq_add_cos_sq (sphereAngle y z)
  rw [cos_sphereAngle x y hx hy] at ha
  rw [cos_sphereAngle y z hy hz] at hb
  rw [Real.cos_add, cos_sphereAngle x y hx hy, cos_sphereAngle y z hy hz] at heq
  have hgram := unit_triple_gram_identity x y z hx hy hz
  have hprod : (Real.sin (sphereAngle x y) * Real.sin (sphereAngle y z)) ^ 2 =
      (1 - inner ℝ x y ^ 2) * (1 - inner ℝ y z ^ 2) := by
    rw [mul_pow]
    have ha' : Real.sin (sphereAngle x y) ^ 2 = 1 - inner ℝ x y ^ 2 := by linarith
    have hb' : Real.sin (sphereAngle y z) ^ 2 = 1 - inner ℝ y z ^ 2 := by linarith
    rw [ha', hb']
  have hd : inner ℝ x z - inner ℝ x y * inner ℝ y z =
      -(Real.sin (sphereAngle x y) * Real.sin (sphereAngle y z)) := by linarith
  have hdsq := congrArg (fun t : ℝ => t ^ 2) hd
  nlinarith [sq_pos_of_ne_zero htriple]

theorem sphereAngle_triangle_strict (x y z : ℝ³)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (htriple : inner ℝ (crossVec x y) z ≠ 0) :
    sphereAngle x z < sphereAngle x y + sphereAngle y z := by
  refine lt_of_le_of_ne (sphereAngle_triangle x y z hx hy hz) ?_
  intro heq
  have hstrict := sphereAngle_cos_add_strict x y z hx hy hz htriple
  rw [← heq, cos_sphereAngle x z hx hz] at hstrict
  exact lt_irrefl _ hstrict

lemma crossVec_neg_right (x y : ℝ³) : crossVec x (-y) = -crossVec x y := by
  ext i
  fin_cases i <;> simp [crossVec] <;> ring

theorem sphere_triangle_perimeter_strict (x y z : ℝ³)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (htriple : inner ℝ (crossVec x y) z ≠ 0) :
    sphereAngle x y + sphereAngle y z + sphereAngle z x < 2 * Real.pi := by
  have htriple' : inner ℝ (crossVec x (-y)) z ≠ 0 := by
    simpa [crossVec_neg_right, inner_neg_left] using htriple
  have h := sphereAngle_triangle_strict x (-y) z hx (by simpa using hy) hz htriple'
  rw [sphereAngle_neg_right, sphereAngle_comm (-y) z, sphereAngle_neg_right,
    sphereAngle_comm z y] at h
  rw [sphereAngle_comm z x]
  linarith

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.CrossAlgebra =====================
section


set_option maxHeartbeats 1000000
open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma cross_inner_cross (x y z w : ℝ³) :
    inner ℝ (crossVec x y) (crossVec z w) =
      inner ℝ x z * inner ℝ y w - inner ℝ x w * inner ℝ y z := by
  simp only [inner_coordinate_sum]
  simp [crossVec, Fin.sum_univ_succ]
  ring

lemma crossVec_smul_left (a : ℝ) (x y : ℝ³) : crossVec (a • x) y = a • crossVec x y := by
  ext i
  fin_cases i <;> simp [crossVec] <;> ring

lemma crossVec_smul_right (a : ℝ) (x y : ℝ³) : crossVec x (a • y) = a • crossVec x y := by
  ext i
  fin_cases i <;> simp [crossVec] <;> ring

lemma triple_cyclic (x y z : ℝ³) :
    inner ℝ (crossVec x y) z = inner ℝ (crossVec y z) x := by
  simp only [inner_coordinate_sum]
  simp [crossVec, Fin.sum_univ_succ]
  ring

lemma cross_cross_cyclic (x y z : ℝ³) :
    crossVec (crossVec x y) (crossVec y z) = inner ℝ (crossVec x y) z • y := by
  ext i
  fin_cases i <;> simp [crossVec, inner_coordinate_sum, Fin.sum_univ_succ] <;> ring

lemma cross_normal_triple (x y z : ℝ³) :
    inner ℝ (crossVec (crossVec x y) (crossVec y z)) (crossVec z x) =
      inner ℝ (crossVec x y) z ^ 2 := by
  rw [cross_cross_cyclic, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  rw [real_inner_comm (crossVec z x) y, ← triple_cyclic y z x, ← triple_cyclic x y z]
  ring

def sphereEdgeNormal (x y : ℝ³) : ℝ³ := ‖crossVec x y‖⁻¹ • crossVec x y

lemma sphereEdgeNormal_unit (x y : ℝ³) (hne : crossVec x y ≠ 0) :
    ‖sphereEdgeNormal x y‖ = 1 := by
  have hp : 0 < ‖crossVec x y‖ := norm_pos_iff.mpr hne
  simp [sphereEdgeNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), hp.ne']

lemma triple_nonzero_cross (x y z : ℝ³) (h : inner ℝ (crossVec x y) z ≠ 0) :
    crossVec x y ≠ 0 ∧ crossVec y z ≠ 0 ∧ crossVec z x ≠ 0 := by
  have h1 : crossVec x y ≠ 0 := by intro hc; exact h (by rw [hc, inner_zero_left])
  have h2 : crossVec y z ≠ 0 := by intro hc; exact h (by rw [triple_cyclic, hc, inner_zero_left])
  have h3 : crossVec z x ≠ 0 := by intro hc; exact h (by rw [triple_cyclic, triple_cyclic, hc, inner_zero_left])
  exact ⟨h1, h2, h3⟩

theorem edge_normals_nondegenerate (x y z : ℝ³) (h : inner ℝ (crossVec x y) z ≠ 0) :
    inner ℝ (crossVec (sphereEdgeNormal x y) (sphereEdgeNormal y z)) (sphereEdgeNormal z x) ≠ 0 := by
  obtain ⟨hxy, hyz, hzx⟩ := triple_nonzero_cross x y z h
  have hnx : ‖crossVec x y‖ ≠ 0 := norm_ne_zero_iff.mpr hxy
  have hny : ‖crossVec y z‖ ≠ 0 := norm_ne_zero_iff.mpr hyz
  have hnz : ‖crossVec z x‖ ≠ 0 := norm_ne_zero_iff.mpr hzx
  simp only [sphereEdgeNormal, crossVec_smul_left, crossVec_smul_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, cross_normal_triple]
  exact mul_ne_zero (inv_ne_zero hnz) (mul_ne_zero (inv_ne_zero hny) (mul_ne_zero (inv_ne_zero hnx) (pow_ne_zero 2 h)))

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactCertificate =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

def azimuth : Fin 8 → ℝ :=
  ![0, π / 2, π, 3 * π / 2, π / 4, 3 * π / 4, 5 * π / 4, 7 * π / 4]

def layerSign : Fin 8 → ℝ := ![1, 1, 1, 1, -1, -1, -1, -1]

@[simp] lemma azimuth_0 : azimuth 0 = 0 := rfl
@[simp] lemma azimuth_1 : azimuth 1 = π / 2 := rfl
@[simp] lemma azimuth_2 : azimuth 2 = π := rfl
@[simp] lemma azimuth_3 : azimuth 3 = 3 * π / 2 := rfl
@[simp] lemma azimuth_4 : azimuth 4 = π / 4 := rfl
@[simp] lemma azimuth_5 : azimuth 5 = 3 * π / 4 := rfl
@[simp] lemma azimuth_6 : azimuth 6 = 5 * π / 4 := rfl
@[simp] lemma azimuth_7 : azimuth 7 = 7 * π / 4 := rfl
@[simp] lemma layerSign_0 : layerSign 0 = 1 := rfl
@[simp] lemma layerSign_1 : layerSign 1 = 1 := rfl
@[simp] lemma layerSign_2 : layerSign 2 = 1 := rfl
@[simp] lemma layerSign_3 : layerSign 3 = 1 := rfl
@[simp] lemma layerSign_4 : layerSign 4 = -1 := rfl
@[simp] lemma layerSign_5 : layerSign 5 = -1 := rfl
@[simp] lemma layerSign_6 : layerSign 6 = -1 := rfl
@[simp] lemma layerSign_7 : layerSign 7 = -1 := rfl

def rigidityRow (i j : Fin 8) (α β : Fin 8 → ℝ) : ℝ :=
  (1 - aInf) * sin (azimuth j - azimuth i) * (α i - α j) +
    aInf * (layerSign i * layerSign j - cos (azimuth j - azimuth i)) *
      (β i + β j)

abbrev InfinitesimalCoordinates := (Fin 8 → ℝ) × (Fin 8 → ℝ)

def InContactGauge (q : InfinitesimalCoordinates) : Prop :=
  q.1 0 = 0 ∧ q.2 0 = 0 ∧ q.2 1 = 0

/-- The thirteen rows of the nonsingular minor, in exactly the order printed
in the paper. -/
def selectedContactRows (q : InfinitesimalCoordinates) : Fin 13 → ℝ :=
  ![rigidityRow 2 3 q.1 q.2,
    rigidityRow 4 5 q.1 q.2,
    rigidityRow 6 7 q.1 q.2,
    rigidityRow 1 2 q.1 q.2,
    rigidityRow 4 7 q.1 q.2,
    rigidityRow 3 6 q.1 q.2,
    rigidityRow 5 6 q.1 q.2,
    rigidityRow 2 6 q.1 q.2,
    rigidityRow 2 5 q.1 q.2,
    rigidityRow 3 7 q.1 q.2,
    rigidityRow 0 3 q.1 q.2,
    rigidityRow 0 7 q.1 q.2,
    rigidityRow 1 5 q.1 q.2]



























































































































































































































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PositiveStress =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

def stressWeight : ℝ := 1 + 1 / √2



























































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.Infinitesimal =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def polarP (i : Fin 8) : ℝ³ :=
  !₂[r aInf * cos (azimuth i), r aInf * sin (azimuth i),
    layerSign i * h aInf]

lemma inner_vec3 (x y z u v w : ℝ) :
    inner ℝ (!₂[x, y, z] : ℝ³) (!₂[u, v, w] : ℝ³) =
      x*u + y*v + z*w := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

def tangentVector (α β : Fin 8 → ℝ) (i : Fin 8) : ℝ³ :=
  !₂[-r aInf * sin (azimuth i) * α i -
        (aInf / r aInf) * cos (azimuth i) * β i,
      r aInf * cos (azimuth i) * α i -
        (aInf / r aInf) * sin (azimuth i) * β i,
      layerSign i * h aInf * β i]










































lemma P_eq_polarP : P = polarP := by
  unfold P
  rw [X_eq_Xc]
  funext i
  fin_cases i
  · simp [polarP, Xc]
  · simp [polarP, Xc]
  · simp [polarP, Xc]
  · have hs : sin (3 * π / 2) = -1 := by
      rw [show (3 : ℝ) * π / 2 = π + π / 2 by ring, Real.sin_add]
      simp
    have hc : cos (3 * π / 2) = 0 := by
      rw [show (3 : ℝ) * π / 2 = π + π / 2 by ring, Real.cos_add]
      simp
    simp [polarP, Xc, hs, hc]
  · simp [polarP, Xc, Real.sin_pi_div_four, Real.cos_pi_div_four]
  · have hs : sin (3 * π / 4) = √2 / 2 := by
      rw [show (3 : ℝ) * π / 4 = π / 2 + π / 4 by ring, Real.sin_add]
      simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hc : cos (3 * π / 4) = -√2 / 2 := by
      rw [show (3 : ℝ) * π / 4 = π / 2 + π / 4 by ring, Real.cos_add]
      simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring
    simp [polarP, Xc, hs, hc]
    ring
  · have hs : sin (5 * π / 4) = -√2 / 2 := by
      rw [show (5 : ℝ) * π / 4 = π + π / 4 by ring, Real.sin_add]
      simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring
    have hc : cos (5 * π / 4) = -√2 / 2 := by
      rw [show (5 : ℝ) * π / 4 = π + π / 4 by ring, Real.cos_add]
      simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring
    simp [polarP, Xc, hs, hc]
    ring
  · have hs : sin (7 * π / 4) = -√2 / 2 := by
      rw [show (7 : ℝ) * π / 4 = 2 * π - π / 4 by ring, Real.sin_sub]
      simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring
    have hc : cos (7 * π / 4) = √2 / 2 := by
      rw [show (7 : ℝ) * π / 4 = 2 * π - π / 4 by ring, Real.cos_sub]
      simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp [polarP, Xc, hs, hc]
    ring

/-- Differential at `P` of the squared distance for a coordinate tangent
vector. -/
def squaredDistanceDifferential (i j : Fin 8) (α β : Fin 8 → ℝ) : ℝ :=
  2 * inner ℝ (polarP i - polarP j)
    (tangentVector α β i - tangentVector α β j)



















end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactRankBound =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

def GaugeUnit : Set InfinitesimalCoordinates :=
  {q | InContactGauge q ∧ ‖q‖ = 1}



































































































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.LocalChart =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The square-root chart from the paper, applied to one tangent vector. -/
def sphereChart (p v : ℝ³) : ℝ³ := √(1 - ‖v‖ ^ 2) • p + v

lemma sphereChart_norm (p v : ℝ³) (hp : ‖p‖ = 1)
    (hv : inner ℝ v p = 0) (hsmall : ‖v‖ ≤ 1) :
    ‖sphereChart p v‖ = 1 := by
  have hrad : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hsqrt := Real.sq_sqrt hrad
  have hpv : inner ℝ p v = 0 := by rw [real_inner_comm]; exact hv
  have hsq : ‖sphereChart p v‖ ^ 2 = 1 := by
    simp [sphereChart, norm_add_sq_real, norm_smul, inner_smul_left, hp, hpv,
      Real.norm_eq_abs, sq_abs, hsqrt]
  nlinarith [norm_nonneg (sphereChart p v)]

@[simp] lemma sphereChart_zero (p : ℝ³) : sphereChart p 0 = p := by
  simp [sphereChart]

def coordinateChart (q : InfinitesimalCoordinates) (i : Fin 8) : ℝ³ :=
  sphereChart (polarP i) (tangentVector q.1 q.2 i)











lemma tangentVector_smul (c : ℝ) (q : InfinitesimalCoordinates) (i : Fin 8) :
    tangentVector (c • q).1 (c • q).2 i = c • tangentVector q.1 q.2 i := by
  simp only [tangentVector]
  ext k
  fin_cases k <;> simp <;> ring

@[simp] lemma tangentVector_zero (i : Fin 8) : tangentVector 0 0 i = 0 := by
  ext k
  fin_cases k <;> simp [tangentVector]

@[simp] lemma coordinateChart_zero (i : Fin 8) : coordinateChart 0 i = polarP i := by
  simp [coordinateChart]

def tangentVectorLinear (i : Fin 8) : InfinitesimalCoordinates →ₗ[ℝ] ℝ³ where
  toFun q := tangentVector q.1 q.2 i
  map_add' q q' := by
    ext k
    fin_cases k <;> simp [tangentVector] <;> ring
  map_smul' c q := tangentVector_smul c q i













def chartRay (q : InfinitesimalCoordinates) (t : ℝ) (i : Fin 8) : ℝ³ :=
  let v := tangentVector q.1 q.2 i
  √(1 - t ^ 2 * ‖v‖ ^ 2) • polarP i + t • v







@[simp] lemma chartRay_zero (q : InfinitesimalCoordinates) (i : Fin 8) :
    chartRay q 0 i = polarP i := by
  simp [chartRay]














def chartSquaredDistance (q : InfinitesimalCoordinates) (t : ℝ)
    (i j : Fin 8) : ℝ := ‖chartRay q t i - chartRay q t j‖ ^ 2


















end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ChartInverse =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Orthogonal projection onto the tangent plane used by the chart. -/
def inverseSphereChart (p y : ℝ³) : ℝ³ := y - (inner ℝ y p) • p






lemma inverseSphereChart_norm_sq (p y : ℝ³) (hp : ‖p‖ = 1) (hy : ‖y‖ = 1) :
    ‖inverseSphereChart p y‖ ^ 2 = 1 - (inner ℝ y p) ^ 2 := by
  simp [inverseSphereChart, norm_sub_sq_real, norm_smul, inner_smul_right,
    hp, hy, Real.norm_eq_abs, sq_abs]
  ring






lemma sphereChart_inverse (p y : ℝ³) (hp : ‖p‖ = 1) (hy : ‖y‖ = 1)
    (hside : 0 ≤ inner ℝ y p) : sphereChart p (inverseSphereChart p y) = y := by
  have hsq : 1 - ‖inverseSphereChart p y‖ ^ 2 = (inner ℝ y p) ^ 2 := by
    rw [inverseSphereChart_norm_sq p y hp hy]
    ring
  unfold sphereChart
  rw [hsq, Real.sqrt_sq hside]
  simp [inverseSphereChart]









/-- The two tangent coordinates obtained from the horizontal components.
On the tangent plane this is inverse to `tangentVector`. -/
def tangentCoordinateInverse (V : Fin 8 → ℝ³) : InfinitesimalCoordinates :=
  (fun i => (-sin (azimuth i) * V i 0 + cos (azimuth i) * V i 1) / r aInf,
   fun i => -(r aInf / aInf) * (cos (azimuth i) * V i 0 + sin (azimuth i) * V i 1))




















































def coordinateInverse (Y : Fin 8 → ℝ³) : InfinitesimalCoordinates :=
  tangentCoordinateInverse (fun i => inverseSphereChart (polarP i) (Y i))















































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactGeometryGlobal =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma aInf_lt_one_third : aInf < (1 / 3 : ℝ) := by
  have hs := sqrt_two_lt_two
  have hs2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold aInf
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

/-- A contact `K₄` is impossible in the range relevant to the maximizing
eight-point packing.  The Gram-square bound avoids spectral machinery. -/
theorem no_four_contact_clique_of_card {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 4) (Y : ι → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : 0 ≤ c) (hcupper : c < 1 / 3)
    (heq : ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) = c) : False := by
  classical
  have hinner (i j : ι) : inner ℝ (Y i) (Y j) = if i = j then 1 else c := by
    by_cases hij : i = j
    · subst j; simp [real_inner_self_eq_norm_sq, hY]
    · simp [hij, heq i j hij]
  have h := gram_square_lower_bound Y hY
  have hrow (i : ι) : (∑ j : ι, inner ℝ (Y i) (Y j) ^ 2) = 1 + 3 * c ^ 2 := by
    have hp (j : ι) : inner ℝ (Y i) (Y j) ^ 2 =
        (if i = j then 1 - c ^ 2 else 0) + c ^ 2 := by
      rw [hinner]
      split_ifs <;> ring
    simp_rw [hp]
    simp [Finset.sum_add_distrib, hcard]
    ring
  simp only [hrow] at h
  norm_num [hcard] at h
  nlinarith






lemma norm_convex_contact_combination_sq (a b : ℝ³) (c t : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = c) :
    ‖(1 - t) • a + t • b‖ ^ 2 = 1 - 2 * t * (1 - t) * (1 - c) := by
  have hba : inner ℝ b a = c := by rw [real_inner_comm]; exact hab
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [hab, hba]
  simp [real_inner_self_eq_norm_sq, ha, hb]
  ring

lemma norm_convex_contact_combination_lower (a b : ℝ³) (c t : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = c) (hc : c ≤ 1) :
    (1 + c) / 2 ≤ ‖(1 - t) • a + t • b‖ ^ 2 := by
  rw [norm_convex_contact_combination_sq a b c t ha hb hab]
  have h := mul_nonneg (sq_nonneg (t - 1 / 2)) (sub_nonneg.mpr hc)
  nlinarith

/-- Open shorter arcs are represented by normalized strict convex
combinations.  This definition uses no angular-distance conventions. -/
def OpenContactArc (a b : ℝ³) : Set ℝ³ :=
  {q | ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    q = ‖(1 - t) • a + t • b‖⁻¹ • ((1 - t) • a + t • b)}

theorem disjoint_contact_arcs (a b d e : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) (he : ‖e‖ = 1)
    (hc : 0 < c) (hcupper : c < 1)
    (hab : inner ℝ a b = c) (hde : inner ℝ d e = c)
    (had : inner ℝ a d ≤ c) (hae : inner ℝ a e ≤ c)
    (hbd : inner ℝ b d ≤ c) (hbe : inner ℝ b e ≤ c) :
    Disjoint (OpenContactArc a b) (OpenContactArc d e) := by
  apply Set.disjoint_left.mpr
  intro q hqab hqde
  obtain ⟨t, ht, htone, hqt⟩ := hqab
  obtain ⟨u, hu, huone, hqu⟩ := hqde
  let v := (1 - t) • a + t • b
  let w := (1 - u) • d + u • e
  have hvlow : (1 + c) / 2 ≤ ‖v‖ ^ 2 :=
    norm_convex_contact_combination_lower a b c t ha hb hab hcupper.le
  have hwlow : (1 + c) / 2 ≤ ‖w‖ ^ 2 :=
    norm_convex_contact_combination_lower d e c u hd he hde hcupper.le
  have hvpos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  have hwpos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hqnorm : ‖q‖ = 1 := by
    rw [hqt]
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  have hvq : v = ‖v‖ • q := by
    rw [hqt]
    change v = ‖v‖ • (‖v‖⁻¹ • v)
    rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
  have hwq : w = ‖w‖ • q := by
    rw [hqu]
    change w = ‖w‖ • (‖w‖⁻¹ • w)
    rw [smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul]
  have hinner : inner ℝ v w = ‖v‖ * ‖w‖ := by
    conv_lhs => rw [hvq, hwq]
    simp [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hqnorm, mul_comm]
  have hupper : inner ℝ v w ≤ c := by
    dsimp [v, w]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial]
    have h₁ := mul_le_mul_of_nonneg_left had (mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ 1 - u))
    have h₂ := mul_le_mul_of_nonneg_left hae (mul_nonneg (by linarith : 0 ≤ 1 - t) hu.le)
    have h₃ := mul_le_mul_of_nonneg_left hbd (mul_nonneg ht.le (by linarith : 0 ≤ 1 - u))
    have h₄ := mul_le_mul_of_nonneg_left hbe (mul_nonneg ht.le hu.le)
    nlinarith
  rw [hinner] at hupper
  have hprod := mul_le_mul hvlow hwlow (by positivity : 0 ≤ (1 + c) / 2) (sq_nonneg _)
  nlinarith [sq_nonneg (‖v‖ * ‖w‖ - c)]

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactSeparation =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def contactNeighborsWithin (Y : Fin 8 → ℝ³) (c : ℝ) (V : Finset (Fin 8)) (i : Fin 8) : Finset (Fin 8) :=
  V.filter (fun j => j ≠ i ∧ inner ℝ (Y i) (Y j) = c)

@[simp] lemma mem_contactNeighborsWithin (Y : Fin 8 → ℝ³) (c : ℝ) (V : Finset (Fin 8)) (i j : Fin 8) :
    j ∈ contactNeighborsWithin Y c V i ↔ j ∈ V ∧ j ≠ i ∧ inner ℝ (Y i) (Y j) = c := by
  simp [contactNeighborsWithin]

lemma contactNeighborsWithin_subset_erase (Y : Fin 8 → ℝ³) (c : ℝ) (V : Finset (Fin 8)) (i : Fin 8) :
    contactNeighborsWithin Y c V i ⊆ V.erase i := by
  intro j hj
  obtain ⟨hjV, hji, hij⟩ := (mem_contactNeighborsWithin Y c V i j).mp hj
  exact Finset.mem_erase.mpr ⟨hji, hjV⟩

lemma complete_four_subset_false (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : 0 ≤ c) (hcupper : c < 1 / 3)
    (V : Finset (Fin 8)) (hV : V.card = 4)
    (hcomplete : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → inner ℝ (Y i) (Y j) = c) : False := by
  apply no_four_contact_clique_of_card (ι := V) (by simpa using hV) (fun i => Y i) c
    (fun i => hY i) hc hcupper
  intro i j hij
  exact hcomplete i i.property j j.property (fun h => hij (Subtype.ext h))

lemma three_neighbors_complete_of_card_four (Y : Fin 8 → ℝ³) (c : ℝ)
    (V : Finset (Fin 8)) (hV : V.card = 4) (i : Fin 8) (hi : i ∈ V)
    (hdegree : 3 ≤ (contactNeighborsWithin Y c V i).card) :
    ∀ j ∈ V, j ≠ i → inner ℝ (Y i) (Y j) = c := by
  have hcard : (V.erase i).card ≤ (contactNeighborsWithin Y c V i).card := by
    rw [Finset.card_erase_of_mem hi, hV]
    exact hdegree
  have heq := Finset.eq_of_subset_of_card_le (contactNeighborsWithin_subset_erase Y c V i) hcard
  intro j hj hji
  have hm : j ∈ contactNeighborsWithin Y c V i := by rw [heq]; exact Finset.mem_erase.mpr ⟨hji, hj⟩
  exact ((mem_contactNeighborsWithin Y c V i j).mp hm).2.2

/-- Every nonempty closed collection of vertices with three contact
neighbors per vertex contains at least five vertices in the packing range. -/
theorem three_neighbor_component_size (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : 0 ≤ c) (hcupper : c < 1 / 3)
    (V : Finset (Fin 8)) (hVnonempty : V.Nonempty)
    (hdegree : ∀ i ∈ V, 3 ≤ (contactNeighborsWithin Y c V i).card) : 5 ≤ V.card := by
  obtain ⟨i, hi⟩ := hVnonempty
  have hdeg := hdegree i hi
  have hle := Finset.card_le_card (contactNeighborsWithin_subset_erase Y c V i)
  rw [Finset.card_erase_of_mem hi] at hle
  by_contra h
  have hV : V.card = 4 := by omega
  apply complete_four_subset_false Y c hY hc hcupper V hV
  intro j hj k hk hjk
  exact three_neighbors_complete_of_card_four Y c V hV j hj (hdegree j hj) k hk hjk.symm

/-- A side of a possible cut vertex already needs four vertices besides
the cut vertex: a three-vertex side would force a contact `K₄`. -/
theorem contact_cut_side_size (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : 0 ≤ c) (hcupper : c < 1 / 3)
    (A : Finset (Fin 8)) (v : Fin 8) (hA : A.Nonempty) (hv : v ∉ A)
    (hdegree : ∀ i ∈ A, 3 ≤ (contactNeighborsWithin Y c (insert v A) i).card) : 4 ≤ A.card := by
  obtain ⟨i, hi⟩ := hA
  have hiV : i ∈ insert v A := Finset.mem_insert_of_mem hi
  have hdeg := hdegree i hi
  have hle := Finset.card_le_card (contactNeighborsWithin_subset_erase Y c (insert v A) i)
  rw [Finset.card_erase_of_mem hiV, Finset.card_insert_of_notMem hv] at hle
  by_contra h
  have hAcard : A.card = 3 := by omega
  have hVcard : (insert v A).card = 4 := by rw [Finset.card_insert_of_notMem hv, hAcard]
  have hfull (j : Fin 8) (hj : j ∈ A) := three_neighbors_complete_of_card_four Y c
    (insert v A) hVcard j (Finset.mem_insert_of_mem hj) (hdegree j hj)
  apply complete_four_subset_false Y c hY hc hcupper (insert v A) hVcard
  intro j hj k hk hjk
  rcases Finset.mem_insert.mp hj with rfl | hjA
  · have hkA : k ∈ A := (Finset.mem_insert.mp hk).resolve_left hjk.symm
    exact (real_inner_comm (Y k) (Y j)).trans (hfull k hkA j (Finset.mem_insert_self _ _) hjk)
  · exact hfull j hjA k hk hjk.symm

theorem contact_cut_partition_impossible (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : 0 ≤ c) (hcupper : c < 1 / 3)
    (A B : Finset (Fin 8)) (v : Fin 8) (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisjoint : Disjoint A B) (hvA : v ∉ A) (hvB : v ∉ B)
    (hdegreeA : ∀ i ∈ A, 3 ≤ (contactNeighborsWithin Y c (insert v A) i).card)
    (hdegreeB : ∀ i ∈ B, 3 ≤ (contactNeighborsWithin Y c (insert v B) i).card) : False := by
  have hAc := contact_cut_side_size Y c hY hc hcupper A v hA hvA hdegreeA
  have hBc := contact_cut_side_size Y c hY hc hcupper B v hB hvB hdegreeB
  have hcard := Finset.card_le_univ (insert v (A ∪ B))
  rw [Finset.card_insert_of_notMem (by simp [hvA, hvB]), Finset.card_union_of_disjoint hdisjoint] at hcard
  norm_num at hcard
  omega

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactComponents =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def ContactAdj (Y : Fin 8 → ℝ³) (c : ℝ) (i j : Fin 8) : Prop :=
  i ≠ j ∧ inner ℝ (Y i) (Y j) = c

lemma ContactAdj.symm {Y : Fin 8 → ℝ³} {c : ℝ} {i j : Fin 8} (h : ContactAdj Y c i j) :
    ContactAdj Y c j i := ⟨h.1.symm, (real_inner_comm (Y i) (Y j)).trans h.2⟩

abbrev ContactReachable (Y : Fin 8 → ℝ³) (c : ℝ) := Relation.ReflTransGen (ContactAdj Y c)

lemma contactReachable_symm {Y : Fin 8 → ℝ³} {c : ℝ} {i j : Fin 8}
    (h : ContactReachable Y c i j) : ContactReachable Y c j i := by
  induction h with
  | refl => exact .refl
  | tail hpath hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

def contactComponent (Y : Fin 8 → ℝ³) (c : ℝ) (i : Fin 8) : Finset (Fin 8) := by
  classical
  exact Finset.univ.filter (ContactReachable Y c i)

@[simp] lemma mem_contactComponent (Y : Fin 8 → ℝ³) (c : ℝ) (i j : Fin 8) :
    j ∈ contactComponent Y c i ↔ ContactReachable Y c i j := by
  classical
  simp [contactComponent]

lemma contactComponent_root (Y : Fin 8 → ℝ³) (c : ℝ) (i : Fin 8) : i ∈ contactComponent Y c i :=
  (mem_contactComponent Y c i i).mpr .refl

lemma contactComponent_closed (Y : Fin 8 → ℝ³) (c : ℝ) (root i j : Fin 8)
    (hi : i ∈ contactComponent Y c root) (hij : ContactAdj Y c i j) : j ∈ contactComponent Y c root :=
  (mem_contactComponent Y c root j).mpr (((mem_contactComponent Y c root i).mp hi).tail hij)

lemma reachable_nonisolated {Y : Fin 8 → ℝ³} {c : ℝ} {i j : Fin 8}
    (h : ContactReachable Y c i j) (hi : ∃ k, ContactAdj Y c i k) : ∃ k, ContactAdj Y c j k := by
  induction h with
  | refl => exact hi
  | tail hpath hstep ih => exact ⟨_, hstep.symm⟩

lemma irreducible_degree_in_closed_set (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hirr : PackingIrreducible c Y)
    (V : Finset (Fin 8)) (i : Fin 8) (hneigh : ∃ j, ContactAdj Y c i j)
    (hclosed : ∀ j, ContactAdj Y c i j → j ∈ V) :
    3 ≤ (contactNeighborsWithin Y c V i).card := by
  obtain ⟨n, hn⟩ := hneigh
  obtain ⟨j, k, l, hji, hki, hli, hjk, hjl, hkl, hij, hik, hil⟩ :=
    irreducible_three_neighbors Y c hY hc hirr i ⟨n, hn.1.symm, hn.2⟩
  have hj : j ∈ contactNeighborsWithin Y c V i := (mem_contactNeighborsWithin Y c V i j).mpr
    ⟨hclosed j ⟨hji.symm, hij⟩, hji, hij⟩
  have hk : k ∈ contactNeighborsWithin Y c V i := (mem_contactNeighborsWithin Y c V i k).mpr
    ⟨hclosed k ⟨hki.symm, hik⟩, hki, hik⟩
  have hl : l ∈ contactNeighborsWithin Y c V i := (mem_contactNeighborsWithin Y c V i l).mpr
    ⟨hclosed l ⟨hli.symm, hil⟩, hli, hil⟩
  have hsub : ({j, k, l} : Finset (Fin 8)) ⊆ contactNeighborsWithin Y c V i := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hj
    · exact hk
    · exact hl
  have hc3 : ({j, k, l} : Finset (Fin 8)).card = 3 := by simp [hjk, hjl, hkl]
  rw [← hc3]
  exact Finset.card_le_card hsub

theorem irreducible_component_size (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : 0 < c) (hcupper : c ≤ aInf)
    (hirr : PackingIrreducible c Y) (i : Fin 8) (hneigh : ∃ j, ContactAdj Y c i j) :
    5 ≤ (contactComponent Y c i).card := by
  apply three_neighbor_component_size Y c hY hc.le (hcupper.trans_lt aInf_lt_one_third)
    (contactComponent Y c i) ⟨i, contactComponent_root Y c i⟩
  intro j hj
  apply irreducible_degree_in_closed_set Y c hY ⟨hc, hcupper.trans_lt aInf_mem_Ioo.2⟩ hirr _ j
    (reachable_nonisolated ((mem_contactComponent Y c i j).mp hj) hneigh)
  intro k hcontact
  exact contactComponent_closed Y c i j k hj hcontact

lemma contactComponent_eq_of_reachable (Y : Fin 8 → ℝ³) (c : ℝ) (i j : Fin 8)
    (hij : ContactReachable Y c i j) : contactComponent Y c i = contactComponent Y c j := by
  ext k
  simp only [mem_contactComponent]
  exact ⟨fun hik => (contactReachable_symm hij).trans hik, fun hjk => hij.trans hjk⟩

theorem unique_nontrivial_contact_component (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : 0 < c) (hcupper : c ≤ aInf) (hirr : PackingIrreducible c Y)
    (i j : Fin 8) (hi : ∃ k, ContactAdj Y c i k) (hj : ∃ k, ContactAdj Y c j k) :
    contactComponent Y c i = contactComponent Y c j := by
  have hci := irreducible_component_size Y c hY hc hcupper hirr i hi
  have hcj := irreducible_component_size Y c hY hc hcupper hirr j hj
  have hinter : ((contactComponent Y c i) ∩ (contactComponent Y c j)).Nonempty := by
    by_contra h
    have hdis : Disjoint (contactComponent Y c i) (contactComponent Y c j) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    have hcard := Finset.card_le_univ ((contactComponent Y c i) ∪ (contactComponent Y c j))
    rw [Finset.card_union_of_disjoint hdis] at hcard
    norm_num at hcard
    omega
  obtain ⟨k, hk⟩ := hinter
  obtain ⟨hik, hjk⟩ := Finset.mem_inter.mp hk
  apply contactComponent_eq_of_reachable
  exact ((mem_contactComponent Y c i k).mp hik).trans
    (contactReachable_symm ((mem_contactComponent Y c j k).mp hjk))

abbrev ContactReachableWithout (Y : Fin 8 → ℝ³) (c : ℝ) (v : Fin 8) :=
  Relation.ReflTransGen (fun i j => ContactAdj Y c i j ∧ i ≠ v ∧ j ≠ v)




















































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalTriangle =====================
section


set_option maxHeartbeats 1000000
open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma crossVec_swap (x y : ℝ³) : crossVec y x = -crossVec x y := by
  ext i
  fin_cases i <;> simp [crossVec] <;> ring

lemma crossVec_norm_comm (x y : ℝ³) : ‖crossVec y x‖ = ‖crossVec x y‖ := by
  rw [crossVec_swap, norm_neg]

def sphereTangent (p q : ℝ³) : ℝ³ :=
  ‖crossVec p q‖⁻¹ • (q - inner ℝ p q • p)

def sphereVertexAngle (p q r : ℝ³) : ℝ := sphereAngle (sphereTangent p q) (sphereTangent p r)

lemma projection_norm_cross (p q : ℝ³) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖q - inner ℝ p q • p‖ = ‖crossVec p q‖ := by
  have hproj := unit_projection_norm_sq q p hq hp
  rw [real_inner_comm p q] at hproj
  have hcross := crossVec_norm_sq p q
  rw [hp, hq] at hcross
  nlinarith [norm_nonneg (q - inner ℝ p q • p), norm_nonneg (crossVec p q)]

lemma sphereTangent_unit (p q : ℝ³) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : crossVec p q ≠ 0) :
    ‖sphereTangent p q‖ = 1 := by
  have hnorm : ‖crossVec p q‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  simp [sphereTangent, norm_smul, projection_norm_cross p q hp hq, hnorm]

lemma edge_normals_tangent_inner (p q r : ℝ³) (hp : ‖p‖ = 1) :
    inner ℝ (sphereEdgeNormal r p) (sphereEdgeNormal p q) =
      -inner ℝ (sphereTangent p q) (sphereTangent p r) := by
  simp only [sphereEdgeNormal, sphereTangent, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, cross_inner_cross]
  have hproj := unit_projection_inner q p r hp
  rw [real_inner_comm p q, real_inner_comm p r] at hproj
  rw [hproj, real_inner_self_eq_norm_sq, hp, real_inner_comm p r,
    real_inner_comm q r, crossVec_norm_comm p r]
  ring

theorem vertex_angle_polar_identity (p q r : ℝ³) (hp : ‖p‖ = 1) :
    sphereAngle (sphereEdgeNormal r p) (sphereEdgeNormal p q) = Real.pi - sphereVertexAngle p q r := by
  unfold sphereAngle sphereVertexAngle
  rw [edge_normals_tangent_inner p q r hp, Real.arccos_neg]
  rfl

theorem spherical_triangle_excess_positive (p q r : ℝ³)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hnondeg : inner ℝ (crossVec p q) r ≠ 0) :
    Real.pi < sphereVertexAngle p q r + sphereVertexAngle q r p + sphereVertexAngle r p q := by
  obtain ⟨hpq, hqr, hrp⟩ := triple_nonzero_cross p q r hnondeg
  have hperim := sphere_triangle_perimeter_strict (sphereEdgeNormal p q) (sphereEdgeNormal q r)
    (sphereEdgeNormal r p) (sphereEdgeNormal_unit p q hpq) (sphereEdgeNormal_unit q r hqr)
    (sphereEdgeNormal_unit r p hrp) (edge_normals_nondegenerate p q r hnondeg)
  rw [vertex_angle_polar_identity q r p hq, vertex_angle_polar_identity r p q hr,
    vertex_angle_polar_identity p q r hp] at hperim
  linarith

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactGeometry =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

/-- The sixteen unordered contacts of the limiting antiprism. -/
def contactPair : Fin 16 → Fin 8 × Fin 8 :=
  ![(0, 1), (1, 2), (2, 3), (0, 3),
    (4, 5), (5, 6), (6, 7), (4, 7),
    (0, 4), (0, 7), (1, 4), (1, 5),
    (2, 5), (2, 6), (3, 6), (3, 7)]

def contactRows (q : InfinitesimalCoordinates) (e : Fin 16) : ℝ :=
  rigidityRow (contactPair e).1 (contactPair e).2 q.1 q.2

def contactWeight (e : Fin 16) : ℝ := if e.val < 8 then stressWeight else 1


































































def positiveContactSum (q : InfinitesimalCoordinates) : ℝ :=
  ∑ e : Fin 16, max (contactRows q e) 0






































































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactCovering =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma inner_normalized (v x : ℝ³) :
    inner ℝ (‖v‖⁻¹ • v) x = inner ℝ v x / ‖v‖ := by
  simp [inner_smul_left, div_eq_mul_inv, mul_comm]

















































lemma two_point_combination_norm_sq (a d : ℝ³) (l ν : ℝ)
    (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) :
    ‖l • a + ν • d‖ ^ 2 = l ^ 2 + ν ^ 2 + 2 * l * ν * inner ℝ a d := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  rw [real_inner_comm d a]
  simp only [real_inner_self_eq_norm_sq, ha, hd, one_pow]
  ring

lemma short_diagonal_combination_norm (a d : ℝ³) (c l ν : ℝ)
    (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) (hc : 0 < c)
    (hdiag : 2 * c ^ 2 - 1 < inner ℝ a d) (hbase : 0 < l + ν) :
    c * (l + ν) < ‖l • a + ν • d‖ := by
  have hupper : inner ℝ a d ≤ 1 := by simpa [ha, hd] using real_inner_le_norm a d
  have h₁ := mul_pos (by linarith : 0 < (1 + inner ℝ a d) / 2 - c ^ 2)
    (sq_pos_of_pos hbase)
  have h₂ := mul_nonneg (by linarith : 0 ≤ (1 - inner ℝ a d) / 2) (sq_nonneg (l - ν))
  have hs := two_point_combination_norm_sq a d l ν ha hd
  have hn := norm_nonneg (l • a + ν • d)
  nlinarith [mul_pos hc hbase]

/-- Covering either triangle of a contact rhombus by the balls at the
opposite diagonal endpoints.  Positive total base weight excludes the apex. -/
theorem contact_rhombus_triangle_covering (a b d : ℝ³) (c l μ ν : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) (hc : 0 < c)
    (hab : inner ℝ a b = c) (hdb : inner ℝ d b = c)
    (hdiag : 2 * c ^ 2 - 1 < inner ℝ a d)
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hbase : 0 < l + ν) :
    let z := ‖l • a + ν • d + μ • b‖⁻¹ • (l • a + ν • d + μ • b)
    c < inner ℝ z a ∨ c < inner ℝ z d := by
  let w := l • a + ν • d
  let v := w + μ • b
  have hwlower : c * (l + ν) < ‖w‖ := short_diagonal_combination_norm a d c l ν ha hd hc hdiag hbase
  have hwpos : 0 < ‖w‖ := (mul_pos hc hbase).trans hwlower
  have hwb : inner ℝ w b = c * (l + ν) := by
    dsimp [w]
    simp [inner_add_left, inner_smul_left, hab, hdb]
    ring
  have hvb : inner ℝ v b = c * (l + ν) + μ := by
    dsimp [v]
    simp [inner_add_left, inner_smul_left, hwb, hb]
  have hbw : inner ℝ b w = c * (l + ν) := (real_inner_comm w b).trans hwb
  have hvpos : 0 < ‖v‖ := by
    have h := real_inner_le_norm v b
    rw [hvb, hb, mul_one] at h
    nlinarith [mul_pos hc hbase]
  have hvupper : ‖v‖ ≤ ‖w‖ + μ := by
    have h := norm_add_le w (μ • b)
    simpa [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ, hb] using h
  change c < inner ℝ (‖v‖⁻¹ • v) a ∨ c < inner ℝ (‖v‖⁻¹ • v) d
  by_contra hn
  push_neg at hn
  obtain ⟨hza, hzd⟩ := hn
  rw [inner_normalized] at hza hzd
  have ha' := (div_le_iff₀ hvpos).mp hza
  have hd' := (div_le_iff₀ hvpos).mp hzd
  have h₁ := mul_le_mul_of_nonneg_left ha' hl
  have h₂ := mul_le_mul_of_nonneg_left hd' hν
  have hvw : inner ℝ v w = ‖w‖ ^ 2 + μ * c * (l + ν) := by
    dsimp [v]
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [real_inner_self_eq_norm_sq, hbw]
    ring
  have hvw' : inner ℝ v w = l * inner ℝ v a + ν * inner ℝ v d := by
    dsimp [w]
    simp [inner_add_right, inner_smul_right]
  have hbound := mul_le_mul_of_nonneg_left hvupper (mul_nonneg hc.le hbase.le)
  nlinarith [mul_pos hwpos (sub_pos.mpr hwlower)]

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.VertexConcavity =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

def vertexTent (ρ x : ℝ) : ℝ :=
  if x ≤ ρ then x / ρ else (1 - x) / (1 - ρ)

lemma vertexTent_sum_lower {ι : Type*} [Fintype ι] (x : ι → ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (m : ℤ) (hsum : ∑ i, x i = (m : ℝ) + ρ) :
    1 ≤ ∑ i, vertexTent ρ (x i) := by
  classical
  let A : ℝ := ∑ i, if x i ≤ ρ then x i else 0
  let B : ℝ := ∑ i, if x i ≤ ρ then 0 else 1 - x i
  let N : ℤ := ∑ i, if x i ≤ ρ then 0 else 1
  have hN : (N : ℝ) = ∑ i, if x i ≤ ρ then (0 : ℝ) else 1 := by
    simp [N]
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i hi => by split_ifs <;> linarith [(hx i).1])
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i hi => by split_ifs <;> linarith [(hx i).2])
  have hsplit : (∑ i, x i) = (N : ℝ) + A - B := by
    rw [hN]
    dsimp [A, B]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> ring
  have htentsum : (∑ i, vertexTent ρ (x i)) = A / ρ + B / (1 - ρ) := by
    dsimp [A, B]
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold vertexTent
    split_ifs <;> simp
  by_contra hn
  have hlt : A / ρ + B / (1 - ρ) < 1 := by rw [← htentsum]; exact lt_of_not_ge hn
  have hden : 0 < 1 - ρ := by linarith [hρ.2]
  have hAless : A < ρ := by
    have h := div_nonneg hB hden.le
    have hh : A / ρ < 1 := by linarith
    simpa using (div_lt_iff₀ hρ.1).mp hh
  have hBless : B < 1 - ρ := by
    have h := div_nonneg hA hρ.1.le
    have hh : B / (1 - ρ) < 1 := by linarith
    simpa using (div_lt_iff₀ hden).mp hh
  have hlow : (N : ℝ) - 1 < (m : ℝ) := by linarith
  have hhigh : (m : ℝ) < (N : ℝ) := by linarith
  have hi₁ : N - 1 < m := by exact_mod_cast hlow
  have hi₂ : m < N := by exact_mod_cast hhigh
  omega

lemma concave_vertexTent_lower (f : ℝ → ℝ) (ρ x : ℝ)
    (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f) (hfzero : f 0 = 0) (hfone : f 1 = 0)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    vertexTent ρ x * f ρ ≤ f x := by
  have hρmem : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
  by_cases hxρ : x ≤ ρ
  · have hw : 0 ≤ x / ρ := div_nonneg hx.1 hρ.1.le
    have hwle : x / ρ ≤ 1 := (div_le_one hρ.1).mpr hxρ
    have h := hf.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) hρmem
      (by linarith : 0 ≤ 1 - x / ρ) hw (by ring)
    have harg : (1 - x / ρ) * 0 + (x / ρ) * ρ = x := by
      field_simp [hρ.1.ne']
      ring
    simp only [smul_eq_mul] at h
    rw [harg] at h
    simpa only [hfzero, mul_zero, zero_add, vertexTent, if_pos hxρ] using h
  · have hden : 0 < 1 - ρ := by linarith [hρ.2]
    have hw : 0 ≤ (1 - x) / (1 - ρ) := div_nonneg (by linarith [hx.2]) hden.le
    have hwle : (1 - x) / (1 - ρ) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h := hf.2 hρmem (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hw
      (by linarith : 0 ≤ 1 - (1 - x) / (1 - ρ)) (by ring)
    have harg : (1 - x) / (1 - ρ) * ρ + (1 - (1 - x) / (1 - ρ)) * 1 = x := by
      field_simp
      ring
    simp only [smul_eq_mul] at h
    rw [harg] at h
    simpa only [hfone, mul_zero, add_zero, vertexTent, if_neg hxρ] using h

/-- The one-vertex concavity inequality after rescaling `[α,2α]` to
`[0,1]`.  The angle sum has a fixed nonintegral fractional part `ρ`. -/
theorem one_vertex_concavity_bound {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (ρ : ℝ) (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hfzero : f 0 = 0) (hfone : f 1 = 0) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hfρ : 0 ≤ f ρ) (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (m : ℤ) (hsum : ∑ i, x i = (m : ℝ) + ρ) :
    f ρ ≤ ∑ i, f (x i) := by
  have hsumlower := vertexTent_sum_lower x ρ hρ hx m hsum
  have hsumf := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    concave_vertexTent_lower f ρ (x i) hf hfzero hfone hρ (hx i))
  rw [← Finset.sum_mul] at hsumf
  have h := mul_le_mul_of_nonneg_right hsumlower hfρ
  simpa only [one_mul] using h.trans hsumf

lemma strictConcave_vertexTent_lt (f : ℝ → ℝ) (ρ x : ℝ)
    (hf : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f) (hfzero : f 0 = 0) (hfone : f 1 = 0)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxne : x ≠ ρ) :
    vertexTent ρ x * f ρ < f x := by
  have hρmem : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
  by_cases hxρ : x ≤ ρ
  · have hw : 0 < x / ρ := div_pos hx.1 hρ.1
    have hwlt : x / ρ < 1 := (div_lt_one hρ.1).mpr (lt_of_le_of_ne hxρ hxne)
    have h := hf.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) hρmem hρ.1.ne
      (by linarith : 0 < 1 - x / ρ) hw (by ring)
    have harg : (1 - x / ρ) * 0 + (x / ρ) * ρ = x := by
      field_simp [hρ.1.ne']
      ring
    simp only [smul_eq_mul] at h
    rw [harg] at h
    simpa only [hfzero, mul_zero, zero_add, vertexTent, if_pos hxρ] using h
  · have hden : 0 < 1 - ρ := by linarith [hρ.2]
    have hw : 0 < (1 - x) / (1 - ρ) := div_pos (by linarith [hx.2]) hden
    have hwlt : (1 - x) / (1 - ρ) < 1 := (div_lt_one hden).mpr (by linarith)
    have h := hf.2 hρmem (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hρ.2.ne hw
      (by linarith : 0 < 1 - (1 - x) / (1 - ρ)) (by ring)
    have harg : (1 - x) / (1 - ρ) * ρ + (1 - (1 - x) / (1 - ρ)) * 1 = x := by
      field_simp
      ring
    simp only [smul_eq_mul] at h
    rw [harg] at h
    simpa only [hfone, mul_zero, add_zero, vertexTent, if_neg hxρ] using h

/-- If all rhombus angles are genuine interior angles, equality at a vertex
allows only one rhombus, at the distinguished angle. -/
theorem one_vertex_concavity_equality {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (ρ : ℝ) (hf : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hfzero : f 0 = 0) (hfone : f 1 = 0) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hfρ : 0 < f ρ) (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1)
    (m : ℤ) (hsum : ∑ i, x i = (m : ℝ) + ρ) (heq : ∑ i, f (x i) = f ρ) :
    Fintype.card ι = 1 ∧ ∀ i, x i = ρ := by
  have hxclosed (i : ι) : x i ∈ Set.Icc (0 : ℝ) 1 := ⟨(hx i).1.le, (hx i).2.le⟩
  have htent := vertexTent_sum_lower x ρ hρ hxclosed m hsum
  have hall : ∀ i, x i = ρ := by
    intro i
    by_contra hne
    have hpoint (j : ι) (_ : j ∈ (Finset.univ : Finset ι)) :=
      concave_vertexTent_lower f ρ (x j) hf.concaveOn hfzero hfone hρ (hxclosed j)
    have hstrict := strictConcave_vertexTent_lt f ρ (x i) hf hfzero hfone hρ (hx i) hne
    have hsumlt := Finset.sum_lt_sum hpoint ⟨i, Finset.mem_univ _, hstrict⟩
    rw [← Finset.sum_mul, heq] at hsumlt
    have hmul := mul_le_mul_of_nonneg_right htent hfρ.le
    linarith
  have hcard : (Fintype.card ι : ℝ) * f ρ = f ρ := by
    simpa only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using heq
  have hc : (Fintype.card ι : ℝ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast hc, hall⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.VertexArea =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

lemma strictConcave_rescale (V : ℝ → ℝ) (α L : ℝ) (hα : 0 < α)
    (hV : StrictConcaveOn ℝ (Set.Icc α (2 * α)) V) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => V (α * (1 + t)) - L) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx' : α * (1 + x) ∈ Set.Icc α (2 * α) := by
    constructor <;> nlinarith [hx.1, hx.2]
  have hy' : α * (1 + y) ∈ Set.Icc α (2 * α) := by
    constructor <;> nlinarith [hy.1, hy.2]
  have hne : α * (1 + x) ≠ α * (1 + y) := by
    intro h
    have hh := mul_left_cancel₀ hα.ne' h
    apply hxy
    linarith
  have h := hV.2 hx' hy' hne ha hb hab
  have harg : α * (1 + (a * x + b * y)) = a * (α * (1 + x)) + b * (α * (1 + y)) := by
    have hh : α * (a + b) = α := by rw [hab, mul_one]
    nlinarith
  change a * (V (α * (1 + x)) - L) + b * (V (α * (1 + y)) - L) <
    V (α * (1 + (a * x + b * y))) - L
  rw [harg]
  have hL : (a + b) * L = L := by rw [hab, one_mul]
  change a * V (α * (1 + x)) + b * V (α * (1 + y)) <
    V (a * (α * (1 + x)) + b * (α * (1 + y))) at h
  nlinarith

/-- The paper's one-vertex area inequality and its equality condition.
Only the scalar strict-concavity and endpoint-area properties are assumed;
there is no contact-graph or global packing assumption here. -/
theorem one_vertex_area_reduction {ι : Type*} [Fintype ι]
    (V : ℝ → ℝ) (α L : ℝ) (hα : 2 * Real.pi / 5 < α) (hαupper : α < Real.pi / 2)
    (hV : StrictConcaveOn ℝ (Set.Icc α (2 * α)) V)
    (hleft : V α = L) (hright : V (2 * α) = L)
    (h₃ : ℕ) (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc α (2 * α))
    (hangle : (h₃ : ℝ) * α + ∑ i, θ i = 2 * Real.pi) :
    let β₀ := 2 * Real.pi - 3 * α
    0 < V β₀ - L ∧
      (Fintype.card ι : ℝ) * L + (V β₀ - L) ≤ ∑ i, V (θ i) ∧
      ((∀ i, θ i ∈ Set.Ioo α (2 * α)) →
        (∑ i, V (θ i)) = (Fintype.card ι : ℝ) * L + (V β₀ - L) →
        Fintype.card ι = 1 ∧ h₃ = 3 ∧ ∀ i, θ i = β₀) := by
  let β₀ := 2 * Real.pi - 3 * α
  let ρ := 2 * Real.pi / α - 4
  let f : ℝ → ℝ := fun t => V (α * (1 + t)) - L
  let x : ι → ℝ := fun i => θ i / α - 1
  let m : ℤ := 4 - (h₃ : ℤ) - (Fintype.card ι : ℤ)
  have hαpos : 0 < α := by linarith [Real.pi_pos]
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hlo : 4 < 2 * Real.pi / α := (lt_div_iff₀ hαpos).mpr (by linarith)
    have hhi : 2 * Real.pi / α < 5 := (div_lt_iff₀ hαpos).mpr (by linarith)
    dsimp [ρ]
    constructor <;> linarith
  have hmapρ : α * (1 + ρ) = β₀ := by
    dsimp [ρ, β₀]
    field_simp [hαpos.ne']
    ring
  have hfx (i : ι) : f (x i) = V (θ i) - L := by
    have hm : α * (1 + (θ i / α - 1)) = θ i := by field_simp; ring
    change V (α * (1 + (θ i / α - 1))) - L = V (θ i) - L
    rw [hm]
  have hfzero : f 0 = 0 := by simp [f, hleft]
  have hfone : f 1 = 0 := by
    change V (α * (1 + 1)) - L = 0
    rw [show α * (1 + 1) = 2 * α by ring, hright, sub_self]
  have hfρ : f ρ = V β₀ - L := by change V (α * (1 + ρ)) - L = _; rw [hmapρ]
  have hf : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f := strictConcave_rescale V α L hαpos hV
  have hfpos : 0 < f ρ := by
    have h := hf.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) zero_ne_one
      (by linarith [hρ.2] : 0 < 1 - ρ) hρ.1 (by ring)
    simpa [hfzero, hfone] using h
  have hx (i : ι) : x i ∈ Set.Icc (0 : ℝ) 1 := by
    have hlo : 1 ≤ θ i / α := (le_div_iff₀ hαpos).mpr (by simpa using (hθ i).1)
    have hhi : θ i / α ≤ 2 := (div_le_iff₀ hαpos).mpr (hθ i).2
    dsimp [x]
    constructor <;> linarith
  have hsum : ∑ i, x i = (m : ℝ) + ρ := by
    have hs : ∑ i, θ i = 2 * Real.pi - (h₃ : ℝ) * α := by linarith
    dsimp [x]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hs]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp [m, ρ]
    push_cast
    field_simp [hαpos.ne']
    ring
  have hbound := one_vertex_concavity_bound f ρ hf.concaveOn hfzero hfone hρ hfpos.le x hx m hsum
  have hsfx : (∑ i, f (x i)) = (∑ i, V (θ i)) - (Fintype.card ι : ℝ) * L := by
    simp only [hfx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change 0 < V β₀ - L ∧ _
  refine ⟨by simpa [hfρ] using hfpos, ?_, ?_⟩
  · rw [hfρ, hsfx] at hbound
    linarith
  · intro hinterior heq
    have hxopen (i : ι) : x i ∈ Set.Ioo (0 : ℝ) 1 := by
      have hlo : 1 < θ i / α := (lt_div_iff₀ hαpos).mpr (by simpa using (hinterior i).1)
      have hhi : θ i / α < 2 := (div_lt_iff₀ hαpos).mpr (hinterior i).2
      dsimp [x]
      constructor <;> linarith
    have heqf : (∑ i, f (x i)) = f ρ := by rw [hsfx, hfρ, heq]; ring
    obtain ⟨hcard, hall⟩ := one_vertex_concavity_equality f ρ hf hfzero hfone hρ hfpos x hxopen m hsum heqf
    have hθeq : ∀ i, θ i = β₀ := by
      intro i
      have h := congrArg (fun t : ℝ => α * (1 + t)) (hall i)
      rw [hmapρ] at h
      dsimp [x] at h
      have hm : α * (1 + (θ i / α - 1)) = θ i := by field_simp; ring
      rwa [hm] at h
    have hsθ : (∑ i, θ i) = β₀ := by simp [hθeq, hcard]
    rw [hsθ] at hangle
    have hh₃ : (h₃ : ℝ) = 3 := by dsimp [β₀] at hangle; nlinarith
    exact ⟨hcard, by exact_mod_cast hh₃, hθeq⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.AreaSummation =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

/-- The finite incidence-counting step of the eight-vertex area argument.
The geometric construction must supply the local inequalities, incidence
identities, total spherical area, and Euler identity appearing here. -/
theorem area_inequality_from_incidence
    (α β γ S₃ S₄ : ℝ) (g₃ g₄ : ℕ) (h₃ h₄ : Fin 8 → ℕ) (S : Fin 8 → ℝ)
    (hlocal : ∀ i, ((h₃ i : ℝ) + 2 * (h₄ i : ℝ)) * (3 * α - Real.pi) +
      (2 * β + 2 * γ - 6 * α) ≤ S i)
    (hincident : ∑ i, S i = 3 * S₃ + 4 * S₄)
    (htri : ∑ i, (h₃ i : ℝ) = 3 * (g₃ : ℝ))
    (hquad : ∑ i, (h₄ i : ℝ) = 4 * (g₄ : ℝ))
    (htriArea : S₃ = (g₃ : ℝ) * (3 * α - Real.pi))
    (htotal : S₃ + S₄ = 4 * Real.pi)
    (hEuler : g₃ + 2 * g₄ = 12) :
    6 * α + β + γ ≤ 4 * Real.pi ∧
      (6 * α + β + γ = 4 * Real.pi →
        ∀ i, S i = ((h₃ i : ℝ) + 2 * (h₄ i : ℝ)) * (3 * α - Real.pi) +
          (2 * β + 2 * γ - 6 * α)) := by
  let Δ := 3 * α - Real.pi
  let f := 2 * β + 2 * γ - 6 * α
  let L : Fin 8 → ℝ := fun i => ((h₃ i : ℝ) + 2 * (h₄ i : ℝ)) * Δ + f
  have hL : (∑ i, L i) = (3 * (g₃ : ℝ) + 8 * (g₄ : ℝ)) * Δ + 8 * f := by
    dsimp [L]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htri, hquad]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hE : (g₃ : ℝ) + 2 * (g₄ : ℝ) = 12 := by exact_mod_cast hEuler
  have hEΔ := congrArg (fun x : ℝ => x * Δ) hE
  have hbound : (∑ i, L i) ≤ ∑ i, S i :=
    Finset.sum_le_sum (fun i hi => hlocal i)
  rw [hL, hincident] at hbound
  constructor
  · dsimp [Δ, f] at hbound hEΔ
    nlinarith
  · intro heq
    have heqsum : (∑ i, S i) = ∑ i, L i := by
      rw [hincident, hL]
      dsimp [Δ, f] at hEΔ ⊢
      nlinarith
    have hgap : (∑ i, (S i - L i)) = 0 := by rw [Finset.sum_sub_distrib, heqsum, sub_self]
    have hnonneg (i : Fin 8) (_ : i ∈ (Finset.univ : Finset (Fin 8))) : 0 ≤ S i - L i :=
      sub_nonneg.mpr (hlocal i)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hgap
    intro i
    have hi := hall i (Finset.mem_univ i)
    exact sub_eq_zero.mp hi

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.FaceIncidence =====================
section


noncomputable section
namespace SquareAntiprismVerification

def faceCornersAt {g m : ℕ} (V : Fin g → Fin m → Fin 8) (v : Fin 8) :
    Finset (Fin g × Fin m) := Finset.univ.filter (fun p => V p.1 p.2 = v)

def faceCornerCount {g m : ℕ} (V : Fin g → Fin m → Fin 8) (v : Fin 8) : ℕ :=
  (faceCornersAt V v).card

def faceIncidentSum {g m : ℕ} (V : Fin g → Fin m → Fin 8)
    (f : Fin g → Fin m → ℝ) (v : Fin 8) : ℝ :=
  ∑ p ∈ faceCornersAt V v, f p.1 p.2

lemma sum_faceIncidentSum {g m : ℕ} (V : Fin g → Fin m → Fin 8)
    (f : Fin g → Fin m → ℝ) :
    ∑ v, faceIncidentSum V f v = ∑ i, ∑ j, f i j := by
  classical
  simp only [faceIncidentSum, faceCornersAt, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp [Fintype.sum_prod_type]

lemma faceCornerCount_eq_sum_one {g m : ℕ} (V : Fin g → Fin m → Fin 8) (v : Fin 8) :
    (faceCornerCount V v : ℝ) = faceIncidentSum V (fun _ _ => 1) v := by
  simp [faceCornerCount, faceIncidentSum]

lemma sum_faceCornerCount {g m : ℕ} (V : Fin g → Fin m → Fin 8) :
    ∑ v, (faceCornerCount V v : ℝ) = (m : ℝ) * (g : ℝ) := by
  simp only [faceCornerCount_eq_sum_one]
  rw [sum_faceIncidentSum]
  simp [mul_comm]

lemma sum_faceIncidentArea {g m : ℕ} (V : Fin g → Fin m → Fin 8) (A : Fin g → ℝ) :
    ∑ v, faceIncidentSum V (fun i _ => A i) v = (m : ℝ) * ∑ i, A i := by
  rw [sum_faceIncidentSum]
  simp [Finset.mul_sum]

lemma faceIncidentSum_const {g m : ℕ} (V : Fin g → Fin m → Fin 8) (v : Fin 8) (a : ℝ) :
    faceIncidentSum V (fun _ _ => a) v = (faceCornerCount V v : ℝ) * a := by
  simp [faceIncidentSum, faceCornerCount]






lemma faceIncidentSum_eq_subtype_sum {g m : ℕ} (V : Fin g → Fin m → Fin 8)
    (f : Fin g → Fin m → ℝ) (v : Fin 8) :
    faceIncidentSum V f v = ∑ p : ↥(faceCornersAt V v), f p.val.1 p.val.2 := by
  simp [faceIncidentSum]
  exact (Finset.sum_attach _ _).symm

lemma faceCornerCount_eq_fintype_card {g m : ℕ} (V : Fin g → Fin m → Fin 8) (v : Fin 8) :
    faceCornerCount V v = Fintype.card ↥(faceCornersAt V v) := by
  simp [faceCornerCount]

end SquareAntiprismVerification
end
end
