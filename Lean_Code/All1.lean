import Lean_Code.PackingConstants
import Lean_Code.All
import Lean_Code.ExteriorTriangle

/-! Amalgamation (`tools/pilot/merge.py`) of 21 modules, in this order:
  Lean_Code.PackingMaximum
  Lean_Code.PackingEndgame
  Lean_Code.RhombusConcavity
  Lean_Code.RhombusScalar
  Lean_Code.LocalRotations
  Lean_Code.ContactAngles
  Lean_Code.RhombusGram
  Lean_Code.RhombusRelation
  Lean_Code.RhombusBounds
  Lean_Code.OrthonormalFrame
  Lean_Code.RegularSquare
  Lean_Code.EqualityReconstruction
  Lean_Code.RhombusFace
  Lean_Code.WeakEulerArea
  Lean_Code.ContactTilingData
  Lean_Code.ContactTilingRigidity
  Lean_Code.HemisphereCoordinates
  Lean_Code.ArcEmbedding
  Lean_Code.CirclePhase
  Lean_Code.CircleOrder
  Lean_Code.CrossRotations
-/

-- ===================== Lean_Code.PackingMaximum =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def packingIndexPairs : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun ij => ij.1 ≠ ij.2)

@[simp] lemma mem_packingIndexPairs (ij : Fin 8 × Fin 8) :
    ij ∈ packingIndexPairs ↔ ij.1 ≠ ij.2 := by simp [packingIndexPairs]

lemma packingIndexPairs_nonempty : packingIndexPairs.Nonempty :=
  ⟨(0, 1), (mem_packingIndexPairs _).mpr (by decide)⟩

def packingMaxInner (Y : Fin 8 → ℝ³) : ℝ :=
  packingIndexPairs.sup' packingIndexPairs_nonempty (fun ij => inner ℝ (Y ij.1) (Y ij.2))

lemma inner_le_packingMaxInner (Y : Fin 8 → ℝ³) (i j : Fin 8) (hij : i ≠ j) :
    inner ℝ (Y i) (Y j) ≤ packingMaxInner Y :=
  Finset.le_sup' (fun ij => inner ℝ (Y ij.1) (Y ij.2)) ((mem_packingIndexPairs (i, j)).mpr hij)

lemma packingMaxInner_le_iff (Y : Fin 8 → ℝ³) (c : ℝ) :
    packingMaxInner Y ≤ c ↔ PackingInnerBound c Y := by
  constructor
  · intro h i j hij
    exact (inner_le_packingMaxInner Y i j hij).trans h
  · intro h
    exact Finset.sup'_le packingIndexPairs_nonempty _
      (fun ij hij => h ij.1 ij.2 ((mem_packingIndexPairs ij).mp hij))

lemma packingMaxInner_attained (Y : Fin 8 → ℝ³) :
    ∃ i j, i ≠ j ∧ inner ℝ (Y i) (Y j) = packingMaxInner Y := by
  obtain ⟨ij, hij, heq⟩ := Finset.exists_mem_eq_sup' packingIndexPairs_nonempty
    (fun ij => inner ℝ (Y ij.1) (Y ij.2))
  exact ⟨ij.1, ij.2, (mem_packingIndexPairs ij).mp hij, heq.symm⟩

set_option maxRecDepth 4000 in
lemma packingMaxInner_continuous : Continuous packingMaxInner := by
  have hc := Continuous.finset_sup' packingIndexPairs_nonempty
    (f := fun ij (Y : Fin 8 → ℝ³) => inner ℝ (Y ij.1) (Y ij.2))
    (by intro ij hij; fun_prop)
  convert hc using 1
  funext Y
  simp only [packingMaxInner, Finset.sup'_apply]

lemma sphere_sq_distance (x y : ℝ³) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ^ 2 = 2 - 2 * inner ℝ x y := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right]
  rw [real_inner_comm y x]
  simp only [real_inner_self_eq_norm_sq, hx, hy, one_pow]
  ring









lemma packingMaxInner_pos (Y : Fin 8 → ℝ³) (hY : ∀ i, ‖Y i‖ = 1) :
    0 < packingMaxInner Y := by
  obtain ⟨i, j, hij, hpos⟩ := eight_points_have_positive_inner Y hY
  exact hpos.trans_le (inner_le_packingMaxInner Y i j hij)

lemma packingInnerBound_configuration (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : c < 1) (hb : PackingInnerBound c Y) :
    IsConfiguration Y := by
  refine ⟨hY, ?_⟩
  intro i j heq
  by_contra hij
  have h := hb i j hij
  rw [heq, real_inner_self_eq_norm_sq, hY j] at h
  norm_num at h
  linarith





































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PackingEndgame =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

lemma tan_half_sq_identity (β : ℝ) (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Real.tan (β / 2) ^ 2 = (1 - Real.cos β) / (1 + Real.cos β) := by
  have hc : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2]⟩
  have htwo : Real.cos β = 2 * Real.cos (β / 2) ^ 2 - 1 := by
    convert Real.cos_two_mul (β / 2) using 1 <;> congr 1 <;> ring
  have hden : 0 < 1 + Real.cos β := by nlinarith [sq_pos_of_pos hc]
  rw [Real.tan_eq_sin_div_cos, div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ hc.ne') hden.ne').mpr
  nlinarith [Real.sin_sq_add_cos_sq (β / 2)]

lemma packing_polynomial_identity (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t * ((1 - (4 * (t / (1 + t)) ^ 3 - 3 * (t / (1 + t)))) /
      (1 + (4 * (t / (1 + t)) ^ 3 - 3 * (t / (1 + t))))) - 1 =
      (1 + t) * (7 * t ^ 2 + 2 * t - 1) / ((1 - t) ^ 2 * (1 + 2 * t)) := by
  have hplus : 1 + t ≠ 0 := by linarith [ht.1]
  have hminus : 1 - t ≠ 0 := by linarith [ht.2]
  have htwoplus : 1 + 2 * t ≠ 0 := by linarith [ht.1]
  have htwoplus' : 1 + t * 2 ≠ 0 := by linarith [ht.1]
  have hid : 1 + (4 * (t / (1 + t)) ^ 3 - 3 * (t / (1 + t))) =
      (1 - t) ^ 2 * (1 + 2 * t) / (1 + t) ^ 3 := by
    field_simp [hplus]
    ring
  rw [hid]
  field_simp [hplus, hminus, htwoplus, htwoplus']
  ring_nf

lemma packing_tan_polynomial_identity (t α β : ℝ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hcos : Real.cos α = t / (1 + t)) (hβeq : β = 2 * Real.pi - 3 * α)
    (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) :
    t * Real.tan (β / 2) ^ 2 - 1 =
      (1 + t) * (7 * t ^ 2 + 2 * t - 1) / ((1 - t) ^ 2 * (1 + 2 * t)) := by
  rw [tan_half_sq_identity β hβ]
  have hcb : Real.cos β = 4 * (t / (1 + t)) ^ 3 - 3 * (t / (1 + t)) := by
    rw [hβeq, Real.cos_two_pi_sub, Real.cos_three_mul, hcos]
  rw [hcb]
  exact packing_polynomial_identity t ht

/-- The complete scalar endgame from the area inequality to the exact
quadratic packing bound. -/
theorem packing_bound_from_angles (t α β γ : ℝ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hcos : Real.cos α = t / (1 + t)) (hβeq : β = 2 * Real.pi - 3 * α)
    (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) (hγ : γ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hrhombus : Real.tan (β / 2) * Real.tan (γ / 2) = 1 / t)
    (harea : 6 * α + β + γ ≤ 4 * Real.pi) : aInf ≤ t := by
  have hγβ : γ ≤ β := by linarith
  have hβhalf : β / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2]⟩
  have hγhalf : γ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hγ.1, Real.pi_pos], by linarith [hγ.2]⟩
  have htan : Real.tan (γ / 2) ≤ Real.tan (β / 2) :=
    Real.strictMonoOn_tan.monotoneOn hγhalf hβhalf (by linarith)
  have htanpos : 0 < Real.tan (β / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hβ.1]) (by linarith [hβ.2])
  have htineq : 1 ≤ t * Real.tan (β / 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left htan htanpos.le
    rw [hrhombus] at h
    have hm := mul_le_mul_of_nonneg_left h ht.1.le
    have hcancel : t * (1 / t) = 1 := by field_simp [ht.1.ne']
    rw [hcancel] at hm
    nlinarith
  have hid := packing_tan_polynomial_identity t α β ht hcos hβeq hβ
  have hden : 0 < (1 - t) ^ 2 * (1 + 2 * t) := by
    apply mul_pos (sq_pos_of_pos (by linarith [ht.2]))
    linarith [ht.1]
  have hquot : 0 ≤ (1 + t) * (7 * t ^ 2 + 2 * t - 1) /
      ((1 - t) ^ 2 * (1 + 2 * t)) := by linarith
  have hnum : 0 ≤ (1 + t) * (7 * t ^ 2 + 2 * t - 1) := by
    simpa using (le_div_iff₀ hden).mp hquot
  have hpoly : 0 ≤ 7 * t ^ 2 + 2 * t - 1 :=
    (mul_nonneg_iff_of_pos_left (by linarith [ht.1])).mp hnum
  exact scalar_packing_endgame ht.1 hpoly

theorem packing_angles_equality (α β γ : ℝ)
    (hcos : Real.cos α = aInf / (1 + aInf))
    (hβeq : β = 2 * Real.pi - 3 * α)
    (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) (hγ : γ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hrhombus : Real.tan (β / 2) * Real.tan (γ / 2) = 1 / aInf) :
    γ = β ∧ 6 * α + β + γ = 4 * Real.pi := by
  have hid := packing_tan_polynomial_identity aInf α β aInf_mem_Ioo hcos hβeq hβ
  rw [aInf_quadratic, mul_zero, zero_div] at hid
  have htanpos : 0 < Real.tan (β / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hβ.1]) (by linarith [hβ.2])
  have hprod : Real.tan (β / 2) ^ 2 = 1 / aInf := by
    apply (eq_div_iff aInf_mem_Ioo.1.ne').mpr
    nlinarith
  have htaneq : Real.tan (γ / 2) = Real.tan (β / 2) := by
    apply mul_left_cancel₀ htanpos.ne'
    rw [hrhombus, ← hprod, pow_two]
  have heq : γ / 2 = β / 2 := Real.strictMonoOn_tan.injOn
    ⟨by linarith [hγ.1, Real.pi_pos], by linarith [hγ.2]⟩
    ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2]⟩ htaneq
  constructor <;> linarith

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.RhombusConcavity =====================
section


open Real Filter
noncomputable section
namespace SquareAntiprismVerification

def rhombusDelta (b β : ℝ) : ℝ :=
  2 * Real.arctan (b * Real.cos (β / 2) / Real.sin (β / 2))

def rhombusDenominator (b β : ℝ) : ℝ :=
  Real.sin (β / 2) ^ 2 + b ^ 2 * Real.cos (β / 2) ^ 2

lemma rhombusDenominator_pos (b β : ℝ) (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) :
    0 < rhombusDenominator b β := by
  have hs : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hβ.1]) (by linarith [hβ.2, Real.pi_pos])
  unfold rhombusDenominator
  nlinarith [sq_pos_of_pos hs, mul_nonneg (sq_nonneg b) (sq_nonneg (Real.cos (β / 2)))]

lemma rhombusDelta_hasDerivAt (b β : ℝ) (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (rhombusDelta b) (-b / rhombusDenominator b β) β := by
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) β := by
    simpa using (hasDerivAt_id β).div_const 2
  have hsin := (Real.hasDerivAt_sin (β / 2)).comp β hhalf
  have hcos := (Real.hasDerivAt_cos (β / 2)).comp β hhalf
  have hs : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hβ.1]) (by linarith [hβ.2, Real.pi_pos])
  have hd := ((Real.hasDerivAt_arctan _).comp β ((hcos.const_mul b).div hsin hs.ne')).const_mul 2
  have hden := rhombusDenominator_pos b β hβ
  convert! hd using 1
  dsimp [rhombusDenominator, Function.comp_def] at hden ⊢
  field_simp [hs.ne', hden.ne']
  nlinarith [congrArg (fun x : ℝ => b * x) (Real.sin_sq_add_cos_sq (β / 2))]

lemma rhombusDelta_derivative_hasDerivAt (b β : ℝ) (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (fun x => -b / rhombusDenominator b x)
      (-b * (b ^ 2 - 1) * Real.sin (β / 2) * Real.cos (β / 2) /
        rhombusDenominator b β ^ 2) β := by
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) β := by
    simpa using (hasDerivAt_id β).div_const 2
  have hsin := (Real.hasDerivAt_sin (β / 2)).comp β hhalf
  have hcos := (Real.hasDerivAt_cos (β / 2)).comp β hhalf
  have hden := rhombusDenominator_pos b β hβ
  have hd := (hasDerivAt_const β (-b)).div ((hsin.pow 2).add ((hcos.pow 2).const_mul (b ^ 2))) hden.ne'
  convert! hd using 1
  dsimp [rhombusDenominator, Function.comp_def] at hden ⊢
  field_simp [hden.ne']
  ring

theorem rhombusDelta_strictConcave (b : ℝ) (hb : 1 < b) :
    StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) Real.pi) (rhombusDelta b) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioo _ _)
  · intro β hβ
    exact (rhombusDelta_hasDerivAt b β hβ).continuousAt.continuousWithinAt
  · intro β hβ
    have hβ' : β ∈ Set.Ioo (0 : ℝ) Real.pi := interior_subset hβ
    have heq : deriv (rhombusDelta b) =ᶠ[nhds β] (fun x => -b / rhombusDenominator b x) := by
      have hnear : ∀ᶠ x in nhds β, x ∈ Set.Ioo (0 : ℝ) Real.pi :=
        isOpen_Ioo.mem_nhds hβ'
      filter_upwards [hnear] with x hx
      exact (rhombusDelta_hasDerivAt b x hx).deriv
    change deriv (deriv (rhombusDelta b)) β < 0
    rw [((rhombusDelta_derivative_hasDerivAt b β hβ').congr_of_eventuallyEq heq).deriv]
    have hs : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [hβ'.1]) (by linarith [hβ'.2, Real.pi_pos])
    have hc : 0 < Real.cos (β / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hβ'.1, Real.pi_pos], by linarith [hβ'.2]⟩
    have hbb : 0 < b ^ 2 - 1 := by nlinarith
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by linarith : -b < 0) hbb) hs) hc
    · exact sq_pos_of_pos (rhombusDenominator_pos b β hβ')

def rhombusArea (b β : ℝ) : ℝ := 2 * β + 2 * rhombusDelta b β - 2 * Real.pi

theorem rhombusArea_strictConcave (b : ℝ) (hb : 1 < b) :
    StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) Real.pi) (rhombusArea b) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy hxy a d ha hd had
  have h := (rhombusDelta_strictConcave b hb).2 hx hy hxy ha hd had
  change a * rhombusArea b x + d * rhombusArea b y < rhombusArea b (a * x + d * y)
  change a * rhombusDelta b x + d * rhombusDelta b y < rhombusDelta b (a * x + d * y) at h
  have hπ : (a + d) * Real.pi = Real.pi := by rw [had, one_mul]
  dsimp [rhombusArea]
  nlinarith

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.RhombusScalar =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

lemma cos_two_pi_fifths : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have hsq : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith

lemma packing_equilateral_angle_range (t : ℝ) (ht : 0 < t) (hta : t ≤ aInf) :
    let α := Real.arccos (t / (1 + t))
    2 * Real.pi / 5 < α ∧ α < Real.pi / 2 ∧ Real.cos α = t / (1 + t) := by
  have htthird : t < 1 / 3 := hta.trans_lt aInf_lt_one_third
  have hden : 0 < 1 + t := by linarith
  have hratio : 0 < t / (1 + t) := div_pos ht hden
  have hquarter : t / (1 + t) < 1 / 4 := (div_lt_iff₀ hden).mpr (by linarith)
  have hcos := Real.cos_arccos (by linarith : -1 ≤ t / (1 + t)) (by linarith : t / (1 + t) ≤ 1)
  have hsqrt : 2 < Real.sqrt 5 := by
    have hs : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  have hcoslow : 1 / 4 < Real.cos (2 * Real.pi / 5) := by rw [cos_two_pi_fifths]; linarith
  refine ⟨?_, Real.arccos_lt_pi_div_two.mpr hratio, hcos⟩
  by_contra hn
  have hle : Real.arccos (t / (1 + t)) ≤ 2 * Real.pi / 5 := le_of_not_gt hn
  have hc := Real.strictAntiOn_cos.antitoneOn
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
  rw [hcos] at hc
  linarith

lemma equilateral_half_angle_relations (t α : ℝ) (ht : 0 < t)
    (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (hcos : Real.cos α = t / (1 + t)) :
    (1 / t) * Real.cos (α / 2) / Real.sin (α / 2) = Real.tan α ∧
    (1 / t) * Real.cos α / Real.sin α = Real.tan (α / 2) := by
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
  have hc : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩
  have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hsa : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    convert Real.sin_two_mul (α / 2) using 1 <;> congr 1 <;> ring
  have hca2 : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
    convert Real.cos_two_mul (α / 2) using 1 <;> congr 1 <;> ring
  have hsin2 : 2 * Real.sin (α / 2) ^ 2 = 1 - Real.cos α := by
    nlinarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hlinear : Real.cos α * (1 + t) = t :=
    (eq_div_iff (by linarith : 1 + t ≠ 0)).mp hcos
  have hstar : Real.cos α = 2 * t * Real.sin (α / 2) ^ 2 := by
    nlinarith [congrArg (fun x : ℝ => t * x) hsin2]
  constructor
  · rw [Real.tan_eq_sin_div_cos, hsa]
    field_simp [ht.ne', hs.ne', hca.ne']
    rw [hstar]
    ring
  · rw [Real.tan_eq_sin_div_cos, hsa, hstar]
    field_simp [ht.ne', hs.ne', hc.ne']

lemma rhombusDelta_endpoints (t α : ℝ) (ht : 0 < t)
    (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (hcos : Real.cos α = t / (1 + t)) :
    rhombusDelta (1 / t) α = 2 * α ∧ rhombusDelta (1 / t) (2 * α) = α := by
  have h := equilateral_half_angle_relations t α ht hα hcos
  constructor
  · unfold rhombusDelta
    rw [h.1, Real.arctan_tan (by linarith [hα.1, Real.pi_pos]) hα.2]
  · unfold rhombusDelta
    rw [show 2 * α / 2 = α by ring, h.2,
      Real.arctan_tan (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2, Real.pi_pos])]
    ring

lemma rhombusArea_endpoints (t α : ℝ) (ht : 0 < t)
    (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (hcos : Real.cos α = t / (1 + t)) :
    rhombusArea (1 / t) α = 2 * (3 * α - Real.pi) ∧
      rhombusArea (1 / t) (2 * α) = 2 * (3 * α - Real.pi) := by
  have h := rhombusDelta_endpoints t α ht hα hcos
  constructor
  · unfold rhombusArea
    rw [h.1]
    ring
  · unfold rhombusArea
    rw [h.2]
    ring

lemma rhombusDelta_mem_Ioo (b β : ℝ) (hb : 0 < b) (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) :
    rhombusDelta b β ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hs : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hβ.1]) (by linarith [hβ.2, Real.pi_pos])
  have hc : 0 < Real.cos (β / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2]⟩
  have hp := Real.arctan_pos.mpr (div_pos (mul_pos hb hc) hs)
  have hu := Real.arctan_lt_pi_div_two (b * Real.cos (β / 2) / Real.sin (β / 2))
  unfold rhombusDelta
  constructor <;> linarith

lemma rhombusDelta_tan_relation (b β : ℝ) (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Real.tan (β / 2) * Real.tan (rhombusDelta b β / 2) = b := by
  have hs : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hβ.1]) (by linarith [hβ.2, Real.pi_pos])
  have hc : 0 < Real.cos (β / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2]⟩
  unfold rhombusDelta
  rw [show 2 * Real.arctan (b * Real.cos (β / 2) / Real.sin (β / 2)) / 2 =
      Real.arctan (b * Real.cos (β / 2) / Real.sin (β / 2)) by ring,
    Real.tan_arctan, Real.tan_eq_sin_div_cos]
  field_simp [hs.ne', hc.ne']

theorem rhombusDelta_unique (b β γ : ℝ) (hb : 0 < b)
    (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) (hγ : γ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hrel : Real.tan (β / 2) * Real.tan (γ / 2) = b) : γ = rhombusDelta b β := by
  have hδ := rhombusDelta_mem_Ioo b β hb hβ
  have hp : 0 < Real.tan (β / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [hβ.1]) (by linarith [hβ.2])
  have ht : Real.tan (γ / 2) = Real.tan (rhombusDelta b β / 2) := by
    apply mul_left_cancel₀ hp.ne'
    rw [hrel, rhombusDelta_tan_relation b β hβ]
  have heq := Real.strictMonoOn_tan.injOn
    (show γ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [hγ.1, Real.pi_pos], by linarith [hγ.2]⟩)
    (show rhombusDelta b β / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [hδ.1, Real.pi_pos], by linarith [hδ.2]⟩) ht
  linarith

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.LocalRotations =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def lineReflection (u : ℝ³) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := (ℝ ∙ u).reflection

lemma lineReflection_apply (u x : ℝ³) :
    lineReflection u x = (2 * inner ℝ u x / ‖u‖ ^ 2) • u - x := by
  rw [lineReflection, Submodule.reflection_singleton_apply, two_smul]
  rw [show 2 * inner ℝ u x / ‖u‖ ^ 2 =
    inner ℝ u x / ‖u‖ ^ 2 + inner ℝ u x / ‖u‖ ^ 2 by ring, add_smul]
  norm_cast

lemma lineReflection_self (u : ℝ³) : lineReflection u u = u := by
  exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u)





lemma lineReflection_orthogonal (u x : ℝ³) (h : inner ℝ u x = 0) :
    lineReflection u x = -x := by simp [lineReflection_apply, h]

lemma lineReflection_sum (a b : ℝ³) (h : ‖a‖ = ‖b‖) :
    lineReflection (a + b) a = b := by
  by_cases hab : a + b = 0
  · have hb : b = -a := eq_neg_of_add_eq_zero_right hab
    simp [lineReflection_apply, hab, hb]
  have hn : ‖a + b‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hab))
  have hinner : 2 * inner ℝ (a + b) a = ‖a + b‖ ^ 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, norm_add_sq_real, real_inner_comm b a, h]
    ring
  have hcoef : 2 * inner ℝ (a + b) a / ‖a + b‖ ^ 2 = 1 := by rw [hinner]; exact div_self hn
  rw [lineReflection_apply, hcoef, one_smul]
  abel

/-- A continuous near-identity orthogonal alignment of equal-length vectors.
The two line reflections cancel when the vectors agree. -/
def alignVector (a b : ℝ³) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  (lineReflection (a + b)).trans (lineReflection b)

lemma alignVector_apply (a b x : ℝ³) :
    alignVector a b x = lineReflection b (lineReflection (a + b) x) := rfl

lemma alignVector_maps (a b : ℝ³) (h : ‖a‖ = ‖b‖) : alignVector a b a = b := by
  rw [alignVector_apply, lineReflection_sum a b h, lineReflection_self]































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactAngles =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def contactAngle (c : ℝ) (q r : ℝ³) : ℝ :=
  Real.arccos ((inner ℝ q r - c ^ 2) / (1 - c ^ 2))

lemma contact_tangent_inner (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c) :
    inner ℝ (q - c • p) (r - c • p) = inner ℝ q r - c ^ 2 := by
  have hqp : inner ℝ q p = c := (real_inner_comm p q).trans hpq
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  rw [hqp, hpr]
  simp only [real_inner_self_eq_norm_sq, hp, one_pow]
  ring

lemma contact_cosine_ratio_range (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c) :
    (inner ℝ q r - c ^ 2) / (1 - c ^ 2) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hq' := (contact_tangent_norm_sq p q c hp hq hpq).2
  have hr' := (contact_tangent_norm_sq p r c hp hr hpr).2
  have hnorm : ‖q - c • p‖ = ‖r - c • p‖ := by
    nlinarith [norm_nonneg (q - c • p), norm_nonneg (r - c • p)]
  have hbound := abs_real_inner_le_norm (q - c • p) (r - c • p)
  rw [← hnorm, ← pow_two, hq', contact_tangent_inner p q r c hp hpq hpr] at hbound
  have hden : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc.1 (sub_pos.mpr hc.2)]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
  constructor
  · apply (le_div_iff₀ hden).mpr
    linarith
  · exact (div_le_one hden).mpr hhi

lemma contact_angle_cos (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c) :
    Real.cos (contactAngle c q r) = (inner ℝ q r - c ^ 2) / (1 - c ^ 2) := by
  have h := contact_cosine_ratio_range p q r c hp hq hr hc hpq hpr
  exact Real.cos_arccos h.1 h.2

theorem contact_angle_cosine_identity (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c) :
    inner ℝ q r = c ^ 2 + (1 - c ^ 2) * Real.cos (contactAngle c q r) := by
  have hden : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc.1 (sub_pos.mpr hc.2)]
  rw [contact_angle_cos p q r c hp hq hr hc hpq hpr]
  field_simp [hden.ne']
  ring

lemma equilateral_cosine_ratio (c : ℝ) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    (c - c ^ 2) / (1 - c ^ 2) = c / (1 + c) := by
  have hden : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc.1 (sub_pos.mpr hc.2)]
  have hplus : 1 + c ≠ 0 := by linarith [hc.1]
  field_simp [hden.ne', hplus]
  ring

lemma equilateral_contact_angle (q r : ℝ³) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hqr : inner ℝ q r = c) :
    contactAngle c q r = Real.arccos (c / (1 + c)) := by
  rw [contactAngle, hqr, equilateral_cosine_ratio c hc]

theorem contact_angle_lower_bound (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c)
    (hqr : inner ℝ q r ≤ c) : Real.arccos (c / (1 + c)) ≤ contactAngle c q r := by
  have hden : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc.1 (sub_pos.mpr hc.2)]
  have hratio : (inner ℝ q r - c ^ 2) / (1 - c ^ 2) ≤ c / (1 + c) := by
    rw [← equilateral_cosine_ratio c hc]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have hmaxpos : 0 < c / (1 + c) := div_pos hc.1 (by linarith [hc.1])
  have hmaxlt : c / (1 + c) < 1 := (div_lt_one (by linarith [hc.1])).mpr (by linarith)
  by_contra h
  have hlt := Real.strictAntiOn_cos
    (show contactAngle c q r ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (show Real.arccos (c / (1 + c)) ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) (lt_of_not_ge h)
  rw [contact_angle_cos p q r c hp hq hr hc hpq hpr,
    Real.cos_arccos (by linarith : -1 ≤ c / (1 + c)) hmaxlt.le] at hlt
  linarith

theorem angle_sum_at_most_four (n : ℕ) (α : ℝ) (hα : 2 * Real.pi / 5 < α)
    (θ : Fin n → ℝ) (hθ : ∀ i, α ≤ θ i) (hsum : ∑ i, θ i = 2 * Real.pi) : n ≤ 4 := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hθ i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at h
  have hαpos : 0 < α := by linarith [Real.pi_pos]
  have hn : (n : ℝ) < 5 := by nlinarith
  have hnat : n < 5 := by exact_mod_cast hn
  omega

theorem contact_angle_strict_lower_bound (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c)
    (hqr : inner ℝ q r < c) : Real.arccos (c / (1 + c)) < contactAngle c q r := by
  refine lt_of_le_of_ne (contact_angle_lower_bound p q r c hp hq hr hc hpq hpr hqr.le) ?_
  intro heq
  have hcos := contact_angle_cosine_identity p q r c hp hq hr hc hpq hpr
  rw [← heq] at hcos
  have hratio : c / (1 + c) ∈ Set.Icc (-1 : ℝ) 1 := by
    have hpos := div_pos hc.1 (by linarith [hc.1] : 0 < 1 + c)
    have hlt := (div_lt_one (by linarith [hc.1] : 0 < 1 + c)).mpr (by linarith : c < 1 + c)
    exact ⟨by linarith, hlt.le⟩
  rw [Real.cos_arccos hratio.1 hratio.2] at hcos
  have hidentity : c ^ 2 + (1 - c ^ 2) * (c / (1 + c)) = c := by
    field_simp [ne_of_gt (show 0 < 1 + c by linarith [hc.1])]
    ring
  rw [hidentity] at hcos
  linarith

theorem sphereVertexAngle_eq_contactAngle (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c) :
    sphereVertexAngle p q r = contactAngle c q r := by
  have hden : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc.1 (sub_pos.mpr hc.2)]
  have hnq : ‖crossVec p q‖ ^ 2 = 1 - c ^ 2 := by
    rw [crossVec_norm_sq, hp, hq, hpq]
    ring
  have hnr : ‖crossVec p r‖ ^ 2 = 1 - c ^ 2 := by
    rw [crossVec_norm_sq, hp, hr, hpr]
    ring
  have hnorms : ‖crossVec p r‖ = ‖crossVec p q‖ := by
    nlinarith [norm_nonneg (crossVec p q), norm_nonneg (crossVec p r)]
  have hnonzero : ‖crossVec p q‖ ≠ 0 := by intro h; rw [h] at hnq; nlinarith
  unfold sphereVertexAngle sphereAngle contactAngle sphereTangent
  congr 1
  simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hpq, hpr,
    contact_tangent_inner p q r c hp hpq hpr, hnorms]
  field_simp [hnonzero, hden.ne']
  rw [hnq]
  ring

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.RhombusGram =====================
section


set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

open Real
open scoped Matrix
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def gramFour (Y : Fin 4 → ℝ³) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => inner ℝ (Y i) (Y j)

lemma gramFour_det_zero (Y : Fin 4 → ℝ³) : (gramFour Y).det = 0 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i => ![Y i 0, Y i 1, Y i 2, 0]
  have hzero : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 3 (by intro i; rfl)
  have hgram : gramFour Y = A * A.transpose := by
    ext i j
    rw [Matrix.mul_apply]
    simp [gramFour, A, Matrix.transpose, inner_coordinate_sum, Fin.sum_univ_succ]
  rw [hgram, Matrix.det_mul, hzero, zero_mul]

def rhombusGram (c x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, c, x, c], ![c, 1, c, y], ![x, c, 1, c], ![c, y, c, 1]]

lemma rhombusGram_det (c x y : ℝ) :
    (rhombusGram c x y).det = (1 - x) * (1 - y) * ((1 + x) * (1 + y) - 4 * c ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp [rhombusGram, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

lemma unit_inner_lt_one (x y : ℝ³) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    inner ℝ x y < 1 := by
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  rw [sphere_sq_distance x y hx hy] at h
  linarith

/-- The exact diagonal identity of an equilateral spherical quadrilateral.
It follows from the rank-three Gram determinant, without a geometric
classification or a spherical-area formula. -/
theorem rhombus_diagonal_identity (Y : Fin 4 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (h02 : Y 0 ≠ Y 2) (h13 : Y 1 ≠ Y 3)
    (h01 : inner ℝ (Y 0) (Y 1) = c) (h12 : inner ℝ (Y 1) (Y 2) = c)
    (h23 : inner ℝ (Y 2) (Y 3) = c) (h30 : inner ℝ (Y 3) (Y 0) = c) :
    (1 + inner ℝ (Y 0) (Y 2)) * (1 + inner ℝ (Y 1) (Y 3)) = 4 * c ^ 2 := by
  have h10 : inner ℝ (Y 1) (Y 0) = c := (real_inner_comm (Y 0) (Y 1)).trans h01
  have h21 : inner ℝ (Y 2) (Y 1) = c := (real_inner_comm (Y 1) (Y 2)).trans h12
  have h32 : inner ℝ (Y 3) (Y 2) = c := (real_inner_comm (Y 2) (Y 3)).trans h23
  have h03 : inner ℝ (Y 0) (Y 3) = c := (real_inner_comm (Y 3) (Y 0)).trans h30
  have h20 : inner ℝ (Y 2) (Y 0) = inner ℝ (Y 0) (Y 2) := real_inner_comm (Y 0) (Y 2)
  have h31 : inner ℝ (Y 3) (Y 1) = inner ℝ (Y 1) (Y 3) := real_inner_comm (Y 1) (Y 3)
  have hgram : gramFour Y = rhombusGram c (inner ℝ (Y 0) (Y 2)) (inner ℝ (Y 1) (Y 3)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gramFour, rhombusGram, hY, h01, h12, h23, h30, h10, h21, h32, h03, h20, h31]
  have hdet := gramFour_det_zero Y
  rw [hgram, rhombusGram_det] at hdet
  have hx : 1 - inner ℝ (Y 0) (Y 2) ≠ 0 := by
    linarith [unit_inner_lt_one _ _ (hY 0) (hY 2) h02]
  have hy : 1 - inner ℝ (Y 1) (Y 3) ≠ 0 := by
    linarith [unit_inner_lt_one _ _ (hY 1) (hY 3) h13]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left (mul_ne_zero hx hy))

lemma rhombus_diagonals_short_scalar (c x y : ℝ) (hc : 0 < c)
    (hx : x ∈ Set.Ico (-1 : ℝ) 1) (hy : y ∈ Set.Ico (-1 : ℝ) 1)
    (hrel : (1 + x) * (1 + y) = 4 * c ^ 2) :
    2 * c ^ 2 - 1 < x ∧ 2 * c ^ 2 - 1 < y := by
  have hxpos : 0 < 1 + x := by
    by_contra h
    have hz : 1 + x = 0 := by linarith [hx.1]
    rw [hz, zero_mul] at hrel
    nlinarith [sq_pos_of_pos hc]
  have hypos : 0 < 1 + y := by
    by_contra h
    have hz : 1 + y = 0 := by linarith [hy.1]
    rw [hz, mul_zero] at hrel
    nlinarith [sq_pos_of_pos hc]
  have h₁ := mul_pos hxpos (by linarith [hy.2] : 0 < 1 - y)
  have h₂ := mul_pos hypos (by linarith [hx.2] : 0 < 1 - x)
  constructor <;> nlinarith

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.RhombusRelation =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma rhombus_cosine_ratio_Ioo (c x : ℝ) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hxlo : 2 * c ^ 2 - 1 < x) (hxhi : x < 1) :
    (x - c ^ 2) / (1 - c ^ 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hden : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc.1 (sub_pos.mpr hc.2)]
  constructor
  · apply (lt_div_iff₀ hden).mpr
    linarith
  · apply (div_lt_one hden).mpr
    linarith

lemma rhombus_half_angle_square (c x θ : ℝ) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hx : 2 * c ^ 2 - 1 < x) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hcos : Real.cos θ = (x - c ^ 2) / (1 - c ^ 2)) :
    Real.tan (θ / 2) ^ 2 = (1 - x) / (1 + x - 2 * c ^ 2) := by
  have hC : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc.1 (sub_pos.mpr hc.2)]
  have hd : 0 < 1 + x - 2 * c ^ 2 := by linarith
  rw [tan_half_sq_identity θ hθ, hcos]
  have hplus : 1 + (x - c ^ 2) / (1 - c ^ 2) = (1 + x - 2 * c ^ 2) / (1 - c ^ 2) := by
    field_simp [hC.ne']
    ring
  have hminus : 1 - (x - c ^ 2) / (1 - c ^ 2) = (1 - x) / (1 - c ^ 2) := by
    field_simp [hC.ne']
    ring
  rw [hplus, hminus]
  field_simp [hC.ne', hd.ne']

theorem rhombus_tangent_relation_of_diagonals (c x y : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ico (-1 : ℝ) 1) (hy : y ∈ Set.Ico (-1 : ℝ) 1)
    (hrel : (1 + x) * (1 + y) = 4 * c ^ 2) :
    let β := Real.arccos ((y - c ^ 2) / (1 - c ^ 2))
    let δ := Real.arccos ((x - c ^ 2) / (1 - c ^ 2))
    β ∈ Set.Ioo (0 : ℝ) Real.pi ∧ δ ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      Real.tan (β / 2) * Real.tan (δ / 2) = 1 / c := by
  let β := Real.arccos ((y - c ^ 2) / (1 - c ^ 2))
  let δ := Real.arccos ((x - c ^ 2) / (1 - c ^ 2))
  have hshort := rhombus_diagonals_short_scalar c x y hc.1 hx hy hrel
  have hrx := rhombus_cosine_ratio_Ioo c x hc hshort.1 hx.2
  have hry := rhombus_cosine_ratio_Ioo c y hc hshort.2 hy.2
  have hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨Real.arccos_pos.mpr hry.2, Real.arccos_lt_pi.mpr hry.1⟩
  have hδ : δ ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨Real.arccos_pos.mpr hrx.2, Real.arccos_lt_pi.mpr hrx.1⟩
  have hβcos : Real.cos β = (y - c ^ 2) / (1 - c ^ 2) := Real.cos_arccos hry.1.le hry.2.le
  have hδcos : Real.cos δ = (x - c ^ 2) / (1 - c ^ 2) := Real.cos_arccos hrx.1.le hrx.2.le
  have hβsq := rhombus_half_angle_square c y β hc hshort.2 hβ hβcos
  have hδsq := rhombus_half_angle_square c x δ hc hshort.1 hδ hδcos
  have hdx : 0 < 1 + x - 2 * c ^ 2 := by linarith [hshort.1]
  have hdy : 0 < 1 + y - 2 * c ^ 2 := by linarith [hshort.2]
  have hpoly : c ^ 2 * (1 - x) * (1 - y) =
      (1 + x - 2 * c ^ 2) * (1 + y - 2 * c ^ 2) := by
    nlinarith [congrArg (fun z : ℝ => c ^ 2 * z) hrel]
  have hsquare : (Real.tan (β / 2) * Real.tan (δ / 2)) ^ 2 = (1 / c) ^ 2 := by
    rw [mul_pow, hβsq, hδsq]
    field_simp [hc.1.ne', hdx.ne', hdy.ne']
    nlinarith [hpoly]
  have hpβ : 0 < Real.tan (β / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [hβ.1]) (by linarith [hβ.2])
  have hpδ : 0 < Real.tan (δ / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [hδ.1]) (by linarith [hδ.2])
  refine ⟨hβ, hδ, ?_⟩
  nlinarith [mul_pos hpβ hpδ, one_div_pos.mpr hc.1]

/-- The spherical rhombus relation for the actual angles obtained by
projecting the four unit vertices to their tangent planes. -/
theorem contact_rhombus_relation (Y : Fin 4 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (h02 : Y 0 ≠ Y 2) (h13 : Y 1 ≠ Y 3)
    (h01 : inner ℝ (Y 0) (Y 1) = c) (h12 : inner ℝ (Y 1) (Y 2) = c)
    (h23 : inner ℝ (Y 2) (Y 3) = c) (h30 : inner ℝ (Y 3) (Y 0) = c) :
    contactAngle c (Y 1) (Y 3) ∈ Set.Ioo (0 : ℝ) Real.pi ∧
    contactAngle c (Y 0) (Y 2) ∈ Set.Ioo (0 : ℝ) Real.pi ∧
    Real.tan (contactAngle c (Y 1) (Y 3) / 2) *
      Real.tan (contactAngle c (Y 0) (Y 2) / 2) = 1 / c := by
  have hxlow : -1 ≤ inner ℝ (Y 0) (Y 2) := by
    have h := abs_real_inner_le_norm (Y 0) (Y 2)
    rw [hY 0, hY 2, one_mul] at h
    exact (abs_le.mp h).1
  have hylow : -1 ≤ inner ℝ (Y 1) (Y 3) := by
    have h := abs_real_inner_le_norm (Y 1) (Y 3)
    rw [hY 1, hY 3, one_mul] at h
    exact (abs_le.mp h).1
  exact rhombus_tangent_relation_of_diagonals c _ _ hc
    ⟨hxlow, unit_inner_lt_one _ _ (hY 0) (hY 2) h02⟩
    ⟨hylow, unit_inner_lt_one _ _ (hY 1) (hY 3) h13⟩
    (rhombus_diagonal_identity Y c hY h02 h13 h01 h12 h23 h30)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.RhombusBounds =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma equilateral_angle_Ioo (c : ℝ) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    Real.arccos (c / (1 + c)) ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  have hd : 0 < 1 + c := by linarith [hc.1]
  exact ⟨Real.arccos_pos.mpr ((div_lt_one hd).mpr (by linarith)),
    Real.arccos_lt_pi_div_two.mpr (div_pos hc.1 hd)⟩

lemma equilateral_tan_product (c α : ℝ) (hc : 0 < c)
    (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (hcos : Real.cos α = c / (1 + c)) :
    Real.tan α * Real.tan (α / 2) = 1 / c := by
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
  have hch : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩
  rw [← (equilateral_half_angle_relations c α hc hα hcos).1, Real.tan_eq_sin_div_cos (α / 2)]
  field_simp [hs.ne', hch.ne']

lemma rhombus_angle_upper_of_lower (b α β δ : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) (hδ : δ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hδlow : α ≤ δ) (hbase : Real.tan α * Real.tan (α / 2) = b)
    (hrel : Real.tan (β / 2) * Real.tan (δ / 2) = b) : β ≤ 2 * α := by
  have hαhalf : α / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩
  have hδhalf : δ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hδ.1, Real.pi_pos], by linarith [hδ.2]⟩
  have hmon : Real.tan (α / 2) ≤ Real.tan (δ / 2) :=
    Real.strictMonoOn_tan.monotoneOn hαhalf hδhalf (by linarith)
  have hposα : 0 < Real.tan (α / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [hα.1]) hαhalf.2
  have hposβ : 0 < Real.tan (β / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [hβ.1]) (by linarith [hβ.2])
  by_contra h
  have hstrict : Real.tan α < Real.tan (β / 2) := Real.strictMonoOn_tan
    ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2]⟩ (by linarith)
  have h₁ := mul_lt_mul_of_pos_right hstrict hposα
  have h₂ := mul_le_mul_of_nonneg_left hmon hposβ.le
  rw [hbase] at h₁
  rw [hrel] at h₂
  linarith
























theorem rhombusArea_strictConcave_equilateral_interval (c α : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    StrictConcaveOn ℝ (Set.Icc α (2 * α)) (rhombusArea (1 / c)) := by
  have hb : 1 < 1 / c := (lt_div_iff₀ hc.1).mpr (by linarith [hc.2])
  have h := rhombusArea_strictConcave (1 / c) hb
  have hsub : Set.Icc α (2 * α) ⊆ Set.Ioo (0 : ℝ) Real.pi := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2, hα.1, hα.2]
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  exact h.2 (hsub hx) (hsub hy) hxy ha hb hab

lemma rhombus_angle_strict_upper_of_strict_lower (b α β δ : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) (hδ : δ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hδlow : α < δ) (hbase : Real.tan α * Real.tan (α / 2) = b)
    (hrel : Real.tan (β / 2) * Real.tan (δ / 2) = b) : β < 2 * α := by
  refine lt_of_le_of_ne (rhombus_angle_upper_of_lower b α β δ hα hβ hδ hδlow.le hbase hrel) ?_
  intro heq
  have hstrict : Real.tan (α / 2) < Real.tan (δ / 2) := Real.strictMonoOn_tan
    ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.1, hα.2]⟩
    ⟨by linarith [hδ.1, Real.pi_pos], by linarith [hδ.2]⟩ (by linarith)
  have hpos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2
  rw [heq, show 2 * α / 2 = α by ring] at hrel
  have := mul_lt_mul_of_pos_left hstrict hpos
  linarith

theorem contact_rhombus_angle_strict_bounds (Y : Fin 4 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (h02 : Y 0 ≠ Y 2) (h13 : Y 1 ≠ Y 3)
    (h01 : inner ℝ (Y 0) (Y 1) = c) (h12 : inner ℝ (Y 1) (Y 2) = c)
    (h23 : inner ℝ (Y 2) (Y 3) = c) (h30 : inner ℝ (Y 3) (Y 0) = c)
    (hdiag02 : inner ℝ (Y 0) (Y 2) < c) (hdiag13 : inner ℝ (Y 1) (Y 3) < c) :
    let α := Real.arccos (c / (1 + c))
    contactAngle c (Y 1) (Y 3) ∈ Set.Ioo α (2 * α) ∧
      contactAngle c (Y 0) (Y 2) ∈ Set.Ioo α (2 * α) := by
  let α := Real.arccos (c / (1 + c))
  have hα := equilateral_angle_Ioo c hc
  have hpos : 0 < c / (1 + c) := div_pos hc.1 (by linarith [hc.1])
  have hlt : c / (1 + c) < 1 := (div_lt_one (by linarith [hc.1])).mpr (by linarith)
  have hcos : Real.cos α = c / (1 + c) := Real.cos_arccos (by linarith) hlt.le
  have hbase := equilateral_tan_product c α hc.1 hα hcos
  have h03 : inner ℝ (Y 0) (Y 3) = c := (real_inner_comm (Y 3) (Y 0)).trans h30
  have h10 : inner ℝ (Y 1) (Y 0) = c := (real_inner_comm (Y 0) (Y 1)).trans h01
  have hβlow := contact_angle_strict_lower_bound (Y 0) (Y 1) (Y 3) c (hY 0) (hY 1) (hY 3) hc h01 h03 hdiag13
  have hδlow := contact_angle_strict_lower_bound (Y 1) (Y 0) (Y 2) c (hY 1) (hY 0) (hY 2) hc h10 h12 hdiag02
  obtain ⟨hβ, hδ, hrel⟩ := contact_rhombus_relation Y c hY hc h02 h13 h01 h12 h23 h30
  exact ⟨⟨hβlow, rhombus_angle_strict_upper_of_strict_lower (1 / c) α _ _ hα hβ hδ hδlow hbase hrel⟩,
    ⟨hδlow, rhombus_angle_strict_upper_of_strict_lower (1 / c) α _ _ hα hδ hβ hβlow hbase (by simpa [mul_comm] using hrel)⟩⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.OrthonormalFrame =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def frameLinearMap (e : Fin 3 → ℝ³) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun x := ∑ i, x i • e i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]

lemma frameLinearMap_inner (e : Fin 3 → ℝ³)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) (x y : ℝ³) :
    inner ℝ (frameLinearMap e x) (frameLinearMap e y) = inner ℝ x y := by
  change inner ℝ (∑ i, x i • e i) (∑ j, y j • e j) = _
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, he]
  simp [inner_coordinate_sum, mul_comm]

def frameLinearIsometry (e : Fin 3 → ℝ³)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) : ℝ³ →ₗᵢ[ℝ] ℝ³ where
  toLinearMap := frameLinearMap e
  norm_map' x := by
    have h := frameLinearMap_inner e he x x
    simp only [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (frameLinearMap e x), norm_nonneg x]

def frameEquiv (e : Fin 3 → ℝ³)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  LinearIsometryEquiv.ofSurjective (frameLinearIsometry e he)
    (LinearMap.surjective_of_injective (f := (frameLinearIsometry e he).toLinearMap)
      (frameLinearIsometry e he).injective)

lemma frameEquiv_apply (e : Fin 3 → ℝ³)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) (x : ℝ³) :
    frameEquiv e he x = ∑ i, x i • e i := rfl

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.RegularSquare =====================
section


set_option maxHeartbeats 1500000
open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem regular_square_diagonals (Y : Fin 4 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (h02 : Y 0 ≠ Y 2) (h13 : Y 1 ≠ Y 3)
    (h01 : inner ℝ (Y 0) (Y 1) = c) (h12 : inner ℝ (Y 1) (Y 2) = c)
    (h23 : inner ℝ (Y 2) (Y 3) = c) (h30 : inner ℝ (Y 3) (Y 0) = c)
    (hangles : contactAngle c (Y 1) (Y 3) = contactAngle c (Y 0) (Y 2)) :
    inner ℝ (Y 0) (Y 2) = 2 * c - 1 ∧ inner ℝ (Y 1) (Y 3) = 2 * c - 1 := by
  have h03 : inner ℝ (Y 0) (Y 3) = c := (real_inner_comm (Y 3) (Y 0)).trans h30
  have h10 : inner ℝ (Y 1) (Y 0) = c := (real_inner_comm (Y 0) (Y 1)).trans h01
  have hb := contact_angle_cosine_identity (Y 0) (Y 1) (Y 3) c (hY 0) (hY 1) (hY 3) hc h01 h03
  have hd := contact_angle_cosine_identity (Y 1) (Y 0) (Y 2) c (hY 1) (hY 0) (hY 2) hc h10 h12
  rw [hangles] at hb
  have heq : inner ℝ (Y 1) (Y 3) = inner ℝ (Y 0) (Y 2) := hb.trans hd.symm
  have hrel := rhombus_diagonal_identity Y c hY h02 h13 h01 h12 h23 h30
  rw [heq] at hrel
  have hbound := abs_real_inner_le_norm (Y 0) (Y 2)
  rw [hY 0, hY 2, one_mul] at hbound
  have hx := (abs_le.mp hbound).1
  have hroot : inner ℝ (Y 0) (Y 2) = 2 * c - 1 := by
    nlinarith [sq_nonneg (1 + inner ℝ (Y 0) (Y 2) - 2 * c), hc.1]
  exact ⟨hroot, heq.trans hroot⟩

lemma square_gram_of_diagonals (Y : Fin 4 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1)
    (h01 : inner ℝ (Y 0) (Y 1) = c) (h12 : inner ℝ (Y 1) (Y 2) = c)
    (h23 : inner ℝ (Y 2) (Y 3) = c) (h30 : inner ℝ (Y 3) (Y 0) = c)
    (h02 : inner ℝ (Y 0) (Y 2) = 2 * c - 1) (h13 : inner ℝ (Y 1) (Y 3) = 2 * c - 1) :
    ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j := by
  have h10 := (real_inner_comm (Y 0) (Y 1)).trans h01
  have h21 := (real_inner_comm (Y 1) (Y 2)).trans h12
  have h32 := (real_inner_comm (Y 2) (Y 3)).trans h23
  have h03 := (real_inner_comm (Y 3) (Y 0)).trans h30
  have h20 := (real_inner_comm (Y 0) (Y 2)).trans h02
  have h31 := (real_inner_comm (Y 1) (Y 3)).trans h13
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rhombusGram, hY, h01, h12, h23, h30, h02, h13, h10, h21, h32, h03, h20, h31]

def squareRawFrame (Y : Fin 4 → ℝ³) : Fin 3 → ℝ³ :=
  ![Y 0 - Y 2, Y 1 - Y 3, Y 0 + Y 2]

lemma rhombusGram_regular_entry (c : ℝ) (i j : Fin 4) :
    rhombusGram c (2 * c - 1) (2 * c - 1) i j =
      if i = j then 1 else if i.val + j.val = 2 ∨ i.val + j.val = 4 then 2 * c - 1 else c := by
  fin_cases i <;> fin_cases j <;> rfl

lemma square_raw_frame_gram (Y : Fin 4 → ℝ³) (c : ℝ)
    (hgram : ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j) :
    ∀ i j, inner ℝ (squareRawFrame Y i) (squareRawFrame Y j) =
      if i = j then (if i = 2 then 4 * c else 4 * (1 - c)) else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    dsimp [squareRawFrame] <;>
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hgram,
      rhombusGram_regular_entry] <;> norm_num [Fin.ext_iff] <;> ring

lemma square_alternating_relation (Y : Fin 4 → ℝ³) (c : ℝ)
    (hgram : ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j) :
    Y 0 - Y 1 + Y 2 - Y 3 = 0 := by
  have hnorm : ‖Y 0 - Y 1 + Y 2 - Y 3‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hgram,
      rhombusGram_regular_entry]
    norm_num [Fin.ext_iff]
    ring
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Y 0 - Y 1 + Y 2 - Y 3)])

def squareFrame (Y : Fin 4 → ℝ³) (c : ℝ) : Fin 3 → ℝ³ :=
  fun i => (2 * Real.sqrt (if i = 2 then c else 1 - c))⁻¹ • squareRawFrame Y i

theorem square_frame_orthonormal (Y : Fin 4 → ℝ³) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hgram : ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j) :
    ∀ i j, inner ℝ (squareFrame Y c i) (squareFrame Y c j) = if i = j then 1 else 0 := by
  intro i j
  have hraw := square_raw_frame_gram Y c hgram i j
  simp only [squareFrame, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hraw]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    split_ifs with hi
    · have hs := Real.sq_sqrt hc.1.le
      have hn := (Real.sqrt_pos.mpr hc.1).ne'
      field_simp
      nlinarith
    · have hs := Real.sq_sqrt (by linarith [hc.2] : 0 ≤ 1 - c)
      have hn := (Real.sqrt_pos.mpr (by linarith [hc.2] : 0 < 1 - c)).ne'
      field_simp
      nlinarith
  · simp [hij]

theorem square_frame_representation (Y : Fin 4 → ℝ³) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hgram : ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j) :
    ∀ j : Fin 4, frameEquiv (squareFrame Y c) (square_frame_orthonormal Y c hc hgram)
      (Xc c (Fin.castAdd 4 j)) = Y j := by
  have hrpos : 0 < r c := Real.sqrt_pos.mpr (by linarith [hc.2])
  have hhpos : 0 < h c := Real.sqrt_pos.mpr hc.1
  have hrc : r c * (2 * r c)⁻¹ = (1 / 2 : ℝ) := by field_simp
  have hhc : h c * (2 * h c)⁻¹ = (1 / 2 : ℝ) := by field_simp
  have he0 : squareFrame Y c 0 = (2 * r c)⁻¹ • (Y 0 - Y 2) := rfl
  have he1 : squareFrame Y c 1 = (2 * r c)⁻¹ • (Y 1 - Y 3) := rfl
  have he2 : squareFrame Y c 2 = (2 * h c)⁻¹ • (Y 0 + Y 2) := rfl
  have halt := square_alternating_relation Y c hgram
  intro j
  rw [frameEquiv_apply]
  fin_cases j
  · change r c • squareFrame Y c 0 + (0 • squareFrame Y c 1 + (h c • squareFrame Y c 2 + 0)) = Y 0
    simp only [zero_smul, zero_add, add_zero, he0, he2, smul_smul, hrc, hhc]
    module
  · change 0 • squareFrame Y c 0 + (r c • squareFrame Y c 1 + (h c • squareFrame Y c 2 + 0)) = Y 1
    simp only [zero_smul, zero_add, add_zero, he1, he2, smul_smul, hrc, hhc]
    calc
      _ = Y 1 + (1 / 2 : ℝ) • (Y 0 - Y 1 + Y 2 - Y 3) := by module
      _ = Y 1 := by rw [halt]; simp
  · change (-r c) • squareFrame Y c 0 + (0 • squareFrame Y c 1 + (h c • squareFrame Y c 2 + 0)) = Y 2
    simp only [zero_smul, zero_add, add_zero, he0, he2, smul_smul, neg_mul, hrc, hhc]
    module
  · change 0 • squareFrame Y c 0 + ((-r c) • squareFrame Y c 1 + (h c • squareFrame Y c 2 + 0)) = Y 3
    simp only [zero_smul, zero_add, add_zero, he1, he2, smul_smul, neg_mul, hrc, hhc]
    calc
      _ = Y 3 + (1 / 2 : ℝ) • (Y 0 - Y 1 + Y 2 - Y 3) := by module
      _ = Y 3 := by rw [halt]; simp

theorem square_gram_congruent (Y : Fin 4 → ℝ³) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hgram : ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j) :
    ∃ U : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ j : Fin 4, U (Xc c (Fin.castAdd 4 j)) = Y j :=
  ⟨frameEquiv (squareFrame Y c) (square_frame_orthonormal Y c hc hgram),
    square_frame_representation Y c hc hgram⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.EqualityReconstruction =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)




























































lemma congruent_of_model_point_witnesses (Y : Fin 8 → ℝ³) (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hwitness : ∀ i : Fin 8, ∃ j : Fin 8, P i = U (Y j)) : Congruent Y P := by
  choose f hf using hwitness
  have hinj : Function.Injective f := by
    intro i j hij
    apply P_isConfiguration.2
    rw [hf i, hf j, hij]
  let e : Equiv.Perm (Fin 8) := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  exact ⟨U, e, hf⟩

/-- A single regular square with a contact triangle on each boundary edge
already reconstructs all eight points. Distinctness and exhaustion of the
four exterior vertices follow from the reconstruction, so no separate
classification of the cross-edge cycles is needed. -/
theorem square_triangle_witness_reconstruction (Y : Fin 8 → ℝ³) (Q : Fin 4 → Fin 8)
    (hY : ∀ i, ‖Y i‖ = 1) (hpacking : PackingInnerBound aInf Y)
    (hgram : ∀ i j : Fin 4, inner ℝ (Y (Q i)) (Y (Q j)) =
      rhombusGram aInf (2 * aInf - 1) (2 * aInf - 1) i j)
    (htriangle : ∀ j : Fin 4, ∃ k : Fin 8,
      (∀ i : Fin 4, k ≠ Q i) ∧ inner ℝ (Y (Q j)) (Y k) = aInf ∧
        inner ℝ (Y (Q (j + 1))) (Y k) = aInf) : Congruent Y P := by
  obtain ⟨U, hU⟩ := square_gram_congruent (fun j => Y (Q j)) aInf aInf_mem_Ioo hgram
  have hupper : ∀ j : Fin 4, U.symm (Y (Q j)) = Xc aInf (Fin.castAdd 4 j) := by
    intro j
    rw [← hU j, U.symm_apply_apply]
  have hlower : ∀ j : Fin 4, ∃ k : Fin 8, U.symm (Y k) = Xc aInf (Fin.natAdd 4 j) := by
    intro j
    obtain ⟨k, hk, h0, h1⟩ := htriangle j
    refine ⟨k, exterior_triangle_vertex_cyclic j (U.symm (Y k)) (by simpa using hY k) ?_ ?_ ?_⟩
    · rw [← hupper j, U.symm.inner_map_map]
      exact h0
    · rw [← hupper (j + 1), U.symm.inner_map_map]
      exact h1
    · rw [← hupper (j + 2), U.symm.inner_map_map]
      exact hpacking _ _ (Ne.symm (hk (j + 2)))
  apply congruent_of_model_point_witnesses Y U.symm
  intro i
  rw [P, X_eq_Xc]
  rcases finEight_split i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨Q j, (hupper j).symm⟩
  · obtain ⟨k, hk⟩ := hlower j
    exact ⟨k, hk.symm⟩

theorem regular_square_triangle_witness_reconstruction (Y : Fin 8 → ℝ³) (Q : Fin 4 → Fin 8)
    (hY : IsConfiguration Y) (hQ : Function.Injective Q) (hpacking : PackingInnerBound aInf Y)
    (hside : ∀ j : Fin 4, inner ℝ (Y (Q j)) (Y (Q (j + 1))) = aInf)
    (hangle : contactAngle aInf (Y (Q 1)) (Y (Q 3)) = contactAngle aInf (Y (Q 0)) (Y (Q 2)))
    (htriangle : ∀ j : Fin 4, ∃ k : Fin 8,
      (∀ i : Fin 4, k ≠ Q i) ∧ inner ℝ (Y (Q j)) (Y k) = aInf ∧
        inner ℝ (Y (Q (j + 1))) (Y k) = aInf) : Congruent Y P := by
  have hunit : ∀ j : Fin 4, ‖Y (Q j)‖ = 1 := fun j => hY.1 (Q j)
  have h01 : inner ℝ (Y (Q 0)) (Y (Q 1)) = aInf := hside 0
  have h12 : inner ℝ (Y (Q 1)) (Y (Q 2)) = aInf := hside 1
  have h23 : inner ℝ (Y (Q 2)) (Y (Q 3)) = aInf := hside 2
  have h30 : inner ℝ (Y (Q 3)) (Y (Q 0)) = aInf := hside 3
  have h02 : Y (Q 0) ≠ Y (Q 2) := fun h => (by decide : (0 : Fin 4) ≠ 2) (hQ (hY.2 h))
  have h13 : Y (Q 1) ≠ Y (Q 3) := fun h => (by decide : (1 : Fin 4) ≠ 3) (hQ (hY.2 h))
  obtain ⟨hd02, hd13⟩ := regular_square_diagonals (fun j => Y (Q j)) aInf hunit
    aInf_mem_Ioo h02 h13 h01 h12 h23 h30 hangle
  apply square_triangle_witness_reconstruction Y Q hY.1 hpacking
    (square_gram_of_diagonals (fun j => Y (Q j)) aInf hunit h01 h12 h23 h30 hd02 hd13) htriangle

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.RhombusFace =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def quadrilateralAngle (c : ℝ) (Y : Fin 4 → ℝ³) (j : Fin 4) : ℝ :=
  contactAngle c (Y (j + 3)) (Y (j + 1))

/-- Algebraic spherical excess; its use as total area is derived from
corner-angle sums and Euler's identity in the incidence argument. -/
def quadrilateralExcess (c : ℝ) (Y : Fin 4 → ℝ³) : ℝ :=
  2 * contactAngle c (Y 1) (Y 3) + 2 * contactAngle c (Y 0) (Y 2) - 2 * Real.pi

lemma contactAngle_comm (c : ℝ) (x y : ℝ³) : contactAngle c x y = contactAngle c y x := by
  unfold contactAngle
  rw [real_inner_comm x y]

lemma quadrilateralAngle_alternates (c : ℝ) (Y : Fin 4 → ℝ³) (j : Fin 4) :
    quadrilateralAngle c Y j = if j = 0 ∨ j = 2 then contactAngle c (Y 1) (Y 3)
      else contactAngle c (Y 0) (Y 2) := by
  fin_cases j
  · exact contactAngle_comm c (Y 3) (Y 1)
  · rfl
  · rfl
  · exact contactAngle_comm c (Y 2) (Y 0)

lemma quadrilateralAngle_sum (c : ℝ) (Y : Fin 4 → ℝ³) :
    ∑ j, quadrilateralAngle c Y j = quadrilateralExcess c Y + 2 * Real.pi := by
  simp only [quadrilateralAngle_alternates, Fin.sum_univ_succ]
  norm_num [Fin.ext_iff, quadrilateralExcess]
  ring

theorem quadrilateral_geometry (Y : Fin 4 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective Y)
    (hside : ∀ j : Fin 4, inner ℝ (Y j) (Y (j + 1)) = c)
    (h02 : inner ℝ (Y 0) (Y 2) < c) (h13 : inner ℝ (Y 1) (Y 3) < c) :
    ∀ j : Fin 4,
      quadrilateralAngle c Y j ∈ Set.Ioo (Real.arccos (c / (1 + c))) (2 * Real.arccos (c / (1 + c))) ∧
      quadrilateralExcess c Y = rhombusArea (1 / c) (quadrilateralAngle c Y j) := by
  have hne02 : Y 0 ≠ Y 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (hinj h)
  have hne13 : Y 1 ≠ Y 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (hinj h)
  have h01 : inner ℝ (Y 0) (Y 1) = c := hside 0
  have h12 : inner ℝ (Y 1) (Y 2) = c := hside 1
  have h23 : inner ℝ (Y 2) (Y 3) = c := hside 2
  have h30 : inner ℝ (Y 3) (Y 0) = c := hside 3
  obtain ⟨hβbound, hδbound⟩ := contact_rhombus_angle_strict_bounds Y c hY hc hne02 hne13
    h01 h12 h23 h30 h02 h13
  obtain ⟨hβ, hδ, hrel⟩ := contact_rhombus_relation Y c hY hc hne02 hne13 h01 h12 h23 h30
  have hd := rhombusDelta_unique (1 / c) _ _ (one_div_pos.mpr hc.1) hβ hδ hrel
  have hb := rhombusDelta_unique (1 / c) _ _ (one_div_pos.mpr hc.1) hδ hβ (by simpa [mul_comm] using hrel)
  intro j
  rw [quadrilateralAngle_alternates]
  split_ifs
  · refine ⟨hβbound, ?_⟩
    unfold quadrilateralExcess rhombusArea
    rw [← hd]
  · refine ⟨hδbound, ?_⟩
    unfold quadrilateralExcess rhombusArea
    rw [← hb]
    ring

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.WeakEulerArea =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

/-- The incidence summation before imposing Euler equality. Its dependence
on the excess corner count is retained explicitly. -/
theorem area_inequality_before_euler
    (α β γ S₃ S₄ : ℝ) (g₃ g₄ : ℕ) (h₃ h₄ : Fin 8 → ℕ) (S : Fin 8 → ℝ)
    (hlocal : ∀ i, ((h₃ i : ℝ) + 2 * (h₄ i : ℝ)) * (3 * α - Real.pi) +
      (2 * β + 2 * γ - 6 * α) ≤ S i)
    (hincident : ∑ i, S i = 3 * S₃ + 4 * S₄)
    (htri : ∑ i, (h₃ i : ℝ) = 3 * (g₃ : ℝ))
    (hquad : ∑ i, (h₄ i : ℝ) = 4 * (g₄ : ℝ))
    (htriArea : S₃ = (g₃ : ℝ) * (3 * α - Real.pi))
    (htotal : S₃ + S₄ = (16 - ((g₃ : ℝ) + 2 * (g₄ : ℝ))) * Real.pi) :
    3 * ((g₃ : ℝ) + 2 * (g₄ : ℝ) - 12) * α +
      4 * (6 * α + β + γ) ≤ 16 * Real.pi := by
  let L : Fin 8 → ℝ := fun i => ((h₃ i : ℝ) + 2 * (h₄ i : ℝ)) * (3 * α - Real.pi) +
    (2 * β + 2 * γ - 6 * α)
  have hL : (∑ i, L i) = (3 * (g₃ : ℝ) + 8 * (g₄ : ℝ)) * (3 * α - Real.pi) +
      8 * (2 * β + 2 * γ - 6 * α) := by
    dsimp [L]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htri, hquad]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hbound : (∑ i, L i) ≤ ∑ i, S i := Finset.sum_le_sum (fun i _ => hlocal i)
  rw [hL, hincident] at hbound
  nlinarith [htotal, htriArea]

/-- The Euler upper bound suffices: the same packing-angle endgame forces
both the optimal packing constant and the exact Euler corner count. -/
theorem packing_euler_count_eq (c : ℝ) (K : ℕ) (hc : 0 < c) (hcupper : c ≤ aInf)
    (hK : 12 ≤ K)
    (hangle :
      let α := Real.arccos (c / (1 + c))
      let β := 2 * Real.pi - 3 * α
      let γ := rhombusDelta (1 / c) β
      3 * ((K : ℝ) - 12) * α + 4 * (6 * α + β + γ) ≤ 16 * Real.pi) :
    c = aInf ∧ K = 12 := by
  let α := Real.arccos (c / (1 + c))
  let β := 2 * Real.pi - 3 * α
  let γ := rhombusDelta (1 / c) β
  have hcI : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc, hcupper.trans_lt aInf_mem_Ioo.2⟩
  have hα := packing_equilateral_angle_range c hc hcupper
  have hαpos : 0 < α := by dsimp [α]; linarith [hα.1, Real.pi_pos]
  have hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi := by
    dsimp [β, α]
    constructor <;> linarith [hα.1, hα.2.1, Real.pi_pos]
  have hγ : γ ∈ Set.Ioo (0 : ℝ) Real.pi := rhombusDelta_mem_Ioo (1 / c) β (one_div_pos.mpr hc) hβ
  have htan : Real.tan (β / 2) * Real.tan (γ / 2) = 1 / c :=
    rhombusDelta_tan_relation (1 / c) β hβ
  have hKr : (12 : ℝ) ≤ K := by exact_mod_cast hK
  have hstrong : 3 * ((K : ℝ) - 12) * α + 4 * (6 * α + β + γ) ≤ 16 * Real.pi := hangle
  have hbound : 6 * α + β + γ ≤ 4 * Real.pi := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hKr) hαpos.le]
  have hcback : aInf ≤ c := packing_bound_from_angles c α β γ hcI hα.2.2 rfl hβ hγ htan hbound
  have hceq : c = aInf := le_antisymm hcupper hcback
  have heq : 6 * α + β + γ = 4 * Real.pi := by
    have hcos : Real.cos α = aInf / (1 + aInf) := by simpa only [← hceq] using hα.2.2
    have htan' : Real.tan (β / 2) * Real.tan (γ / 2) = 1 / aInf := by rwa [← hceq]
    exact (packing_angles_equality α β γ hcos rfl hβ hγ htan').2
  have hKeq : (K : ℝ) = 12 := by nlinarith
  exact ⟨hceq, by exact_mod_cast hKeq⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactTilingData =====================
section


set_option maxHeartbeats 1500000

open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Finite contact-face data required by the area argument. Only the Euler
upper bound is an input; exact Euler equality follows from the area argument
in the packing range. This structure does not assert that a decomposition
exists. Its construction from actual boundary cycles remains separate. -/
structure ContactTilingData (Y : Fin 8 → ℝ³) (c : ℝ) where
  triCount : ℕ
  quadCount : ℕ
  tri : Fin triCount → Fin 3 → Fin 8
  quad : Fin quadCount → Fin 4 → Fin 8
  tri_injective : ∀ f, Function.Injective (tri f)
  quad_injective : ∀ f, Function.Injective (quad f)
  tri_contacts : ∀ f i j, i ≠ j → inner ℝ (Y (tri f i)) (Y (tri f j)) = c
  quad_contacts : ∀ f j, inner ℝ (Y (quad f j)) (Y (quad f (j + 1))) = c
  quad_diagonal02 : ∀ f, inner ℝ (Y (quad f 0)) (Y (quad f 2)) < c
  quad_diagonal13 : ∀ f, inner ℝ (Y (quad f 1)) (Y (quad f 3)) < c
  angle_sum : ∀ v : Fin 8,
    (faceCornerCount tri v : ℝ) * Real.arccos (c / (1 + c)) +
      faceIncidentSum quad (fun f j => quadrilateralAngle c (fun k => Y (quad f k)) j) v = 2 * Real.pi
  euler_lower_bound : 12 ≤ triCount + 2 * quadCount

namespace ContactTilingData
variable {Y : Fin 8 → ℝ³} {c : ℝ}

def alpha (_D : ContactTilingData Y c) : ℝ := Real.arccos (c / (1 + c))
def beta (D : ContactTilingData Y c) : ℝ := 2 * Real.pi - 3 * D.alpha
def gamma (D : ContactTilingData Y c) : ℝ := rhombusDelta (1 / c) D.beta
def triangleExcess (D : ContactTilingData Y c) : ℝ := 3 * D.alpha - Real.pi
def angle (D : ContactTilingData Y c) (f : Fin D.quadCount) (j : Fin 4) : ℝ :=
  quadrilateralAngle c (fun k => Y (D.quad f k)) j
def excess (D : ContactTilingData Y c) (f : Fin D.quadCount) : ℝ :=
  quadrilateralExcess c (fun k => Y (D.quad f k))
def triangleTotal (D : ContactTilingData Y c) : ℝ := D.triCount * D.triangleExcess
def quadTotal (D : ContactTilingData Y c) : ℝ := ∑ f, D.excess f
def localArea (D : ContactTilingData Y c) (v : Fin 8) : ℝ :=
  (faceCornerCount D.tri v : ℝ) * D.triangleExcess +
    faceIncidentSum D.quad (fun f _ => D.excess f) v

theorem corner_geometry (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (f : Fin D.quadCount) (j : Fin 4) :
    D.angle f j ∈ Set.Ioo D.alpha (2 * D.alpha) ∧
      D.excess f = rhombusArea (1 / c) (D.angle f j) := by
  exact quadrilateral_geometry (fun k => Y (D.quad f k)) c (fun k => hY.1 _)
    hc (hY.2.comp (D.quad_injective f)) (D.quad_contacts f)
    (D.quad_diagonal02 f) (D.quad_diagonal13 f) j

theorem total_excess_before_euler (D : ContactTilingData Y c) :
    D.triangleTotal + D.quadTotal = (16 - ((D.triCount : ℝ) + 2 * (D.quadCount : ℝ))) * Real.pi := by
  have hs := congrArg (fun f : Fin 8 → ℝ => ∑ v, f v) (funext D.angle_sum)
  change (∑ v, ((faceCornerCount D.tri v : ℝ) * D.alpha + faceIncidentSum D.quad D.angle v)) = _ at hs
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_faceCornerCount, sum_faceIncidentSum] at hs
  have hquad : (∑ f, ∑ j, D.angle f j) = D.quadTotal + (D.quadCount : ℝ) * (2 * Real.pi) := by
    simp only [angle, quadrilateralAngle_sum]
    simp [quadTotal, excess, Finset.sum_add_distrib]
  rw [hquad] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  unfold triangleTotal triangleExcess
  nlinarith

theorem sum_localArea (D : ContactTilingData Y c) :
    ∑ v, D.localArea v = 3 * D.triangleTotal + 4 * D.quadTotal := by
  simp only [localArea, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [sum_faceCornerCount, sum_faceIncidentArea]
  simp only [triangleTotal, quadTotal, Nat.cast_ofNat]
  ring

theorem local_area_reduction (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : 0 < c) (hcupper : c ≤ aInf) (v : Fin 8) :
    let f := rhombusArea (1 / c) D.beta - 2 * D.triangleExcess
    0 < f ∧
      ((faceCornerCount D.tri v : ℝ) + 2 * (faceCornerCount D.quad v : ℝ)) * D.triangleExcess + f ≤ D.localArea v ∧
      (D.localArea v = ((faceCornerCount D.tri v : ℝ) + 2 * (faceCornerCount D.quad v : ℝ)) * D.triangleExcess + f →
        faceCornerCount D.quad v = 1 ∧ faceCornerCount D.tri v = 3 ∧
          ∀ p ∈ faceCornersAt D.quad v, D.angle p.1 p.2 = D.beta) := by
  classical
  have hcI : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc, hcupper.trans_lt aInf_mem_Ioo.2⟩
  have hα := packing_equilateral_angle_range c hc hcupper
  have hαI := equilateral_angle_Ioo c hcI
  let θ : ↥(faceCornersAt D.quad v) → ℝ := fun p => D.angle p.val.1 p.val.2
  have hθ : ∀ p, θ p ∈ Set.Ioo D.alpha (2 * D.alpha) := fun p => (D.corner_geometry hY hcI _ _).1
  have hθclosed : ∀ p, θ p ∈ Set.Icc D.alpha (2 * D.alpha) := fun p => ⟨(hθ p).1.le, (hθ p).2.le⟩
  have hsumθ : (faceCornerCount D.tri v : ℝ) * D.alpha + ∑ p, θ p = 2 * Real.pi := by
    rw [← faceIncidentSum_eq_subtype_sum]
    exact D.angle_sum v
  have hsumA : (∑ p, rhombusArea (1 / c) (θ p)) = faceIncidentSum D.quad (fun f _ => D.excess f) v := by
    rw [faceIncidentSum_eq_subtype_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact (D.corner_geometry hY hcI _ _).2.symm
  have hends := rhombusArea_endpoints c D.alpha hc hαI hα.2.2
  obtain ⟨hpos, hbound, hequality⟩ := one_vertex_area_reduction (rhombusArea (1 / c)) D.alpha
    (2 * D.triangleExcess) hα.1 hα.2.1
    (rhombusArea_strictConcave_equilateral_interval c D.alpha hcI hαI)
    hends.1 hends.2 (faceCornerCount D.tri v) θ hθclosed hsumθ
  have hcard : Fintype.card ↥(faceCornersAt D.quad v) = faceCornerCount D.quad v :=
    (faceCornerCount_eq_fintype_card D.quad v).symm
  rw [hcard, hsumA] at hbound
  change 0 < _ ∧ _
  refine ⟨hpos, ?_, ?_⟩
  · dsimp [localArea, beta]
    nlinarith
  · intro heq
    have heqA : (∑ p, rhombusArea (1 / c) (θ p)) =
        (Fintype.card ↥(faceCornersAt D.quad v) : ℝ) * (2 * D.triangleExcess) +
        (rhombusArea (1 / c) D.beta - 2 * D.triangleExcess) := by
      rw [hcard, hsumA]
      dsimp [localArea] at heq
      nlinarith
    obtain ⟨hcount, htri, hall⟩ := hequality hθ heqA
    refine ⟨by simpa [hcard] using hcount, htri, ?_⟩
    intro p hp
    exact hall ⟨p, hp⟩

theorem packing_and_euler (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : 0 < c) (hcupper : c ≤ aInf) : c = aInf ∧ D.triCount + 2 * D.quadCount = 12 := by
  have hlocal : ∀ v : Fin 8,
      ((faceCornerCount D.tri v : ℝ) + 2 * (faceCornerCount D.quad v : ℝ)) * (3 * D.alpha - Real.pi) +
        (2 * D.beta + 2 * D.gamma - 6 * D.alpha) ≤ D.localArea v := by
    intro v
    have h := (D.local_area_reduction hY hc hcupper v).2.1
    dsimp [triangleExcess, rhombusArea, gamma] at h ⊢
    linarith
  have htri : ∑ v, (faceCornerCount D.tri v : ℝ) = 3 * (D.triCount : ℝ) := by
    simpa using sum_faceCornerCount D.tri
  have hquad : ∑ v, (faceCornerCount D.quad v : ℝ) = 4 * (D.quadCount : ℝ) := by
    simpa using sum_faceCornerCount D.quad
  have hstrong := area_inequality_before_euler D.alpha D.beta D.gamma D.triangleTotal
    D.quadTotal D.triCount D.quadCount (faceCornerCount D.tri) (faceCornerCount D.quad)
    D.localArea hlocal D.sum_localArea htri hquad rfl D.total_excess_before_euler
  apply packing_euler_count_eq c (D.triCount + 2 * D.quadCount) hc hcupper D.euler_lower_bound
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, alpha, beta, gamma] using hstrong

/-- Exact Euler equality is a consequence, not an input, in the packing range. -/
theorem euler (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : 0 < c) (hcupper : c ≤ aInf) : D.triCount + 2 * D.quadCount = 12 :=
  (D.packing_and_euler hY hc hcupper).2

theorem total_excess (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : 0 < c) (hcupper : c ≤ aInf) : D.triangleTotal + D.quadTotal = 4 * Real.pi := by
  have heuler : (D.triCount : ℝ) + 2 * (D.quadCount : ℝ) = 12 := by
    exact_mod_cast D.euler hY hc hcupper
  rw [D.total_excess_before_euler, heuler]
  ring

theorem area_bound (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : 0 < c) (hcupper : c ≤ aInf) :
    6 * D.alpha + D.beta + D.gamma ≤ 4 * Real.pi ∧
      (6 * D.alpha + D.beta + D.gamma = 4 * Real.pi → ∀ v : Fin 8,
        D.localArea v = ((faceCornerCount D.tri v : ℝ) + 2 * (faceCornerCount D.quad v : ℝ)) * D.triangleExcess +
          (rhombusArea (1 / c) D.beta - 2 * D.triangleExcess)) := by
  have hlocal : ∀ v : Fin 8,
      ((faceCornerCount D.tri v : ℝ) + 2 * (faceCornerCount D.quad v : ℝ)) * (3 * D.alpha - Real.pi) +
        (2 * D.beta + 2 * D.gamma - 6 * D.alpha) ≤ D.localArea v := by
    intro v
    have h := (D.local_area_reduction hY hc hcupper v).2.1
    dsimp [triangleExcess, rhombusArea, gamma] at h ⊢
    linarith
  have htri : ∑ v, (faceCornerCount D.tri v : ℝ) = 3 * (D.triCount : ℝ) := by
    simpa using sum_faceCornerCount D.tri
  have hquad : ∑ v, (faceCornerCount D.quad v : ℝ) = 4 * (D.quadCount : ℝ) := by
    simpa using sum_faceCornerCount D.quad
  obtain ⟨hbound, heq⟩ := area_inequality_from_incidence D.alpha D.beta D.gamma D.triangleTotal
    D.quadTotal D.triCount D.quadCount (faceCornerCount D.tri) (faceCornerCount D.quad)
    D.localArea hlocal D.sum_localArea htri hquad rfl (D.total_excess hY hc hcupper) (D.euler hY hc hcupper)
  refine ⟨hbound, ?_⟩
  intro h v
  have hv := heq h v
  dsimp [triangleExcess, rhombusArea, gamma] at hv ⊢
  linarith

lemma beta_mem_Ioo (D : ContactTilingData Y c) (hc : 0 < c) (hcupper : c ≤ aInf) :
    D.beta ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hα := packing_equilateral_angle_range c hc hcupper
  dsimp [beta, alpha]
  constructor <;> linarith [hα.1, hα.2.1, Real.pi_pos]










theorem equality_incidence (D : ContactTilingData Y aInf) (hY : IsConfiguration Y) :
    ∀ v : Fin 8, faceCornerCount D.quad v = 1 ∧ faceCornerCount D.tri v = 3 ∧
      ∀ p ∈ faceCornersAt D.quad v, D.angle p.1 p.2 = D.beta := by
  have hα := packing_equilateral_angle_range aInf aInf_mem_Ioo.1 le_rfl
  have hβ := D.beta_mem_Ioo aInf_mem_Ioo.1 le_rfl
  have hγ := rhombusDelta_mem_Ioo (1 / aInf) D.beta (one_div_pos.mpr aInf_mem_Ioo.1) hβ
  have heq := (packing_angles_equality D.alpha D.beta D.gamma hα.2.2 rfl hβ hγ
    (rhombusDelta_tan_relation (1 / aInf) D.beta hβ)).2
  have hlocal := (D.area_bound hY aInf_mem_Ioo.1 le_rfl).2 heq
  intro v
  exact (D.local_area_reduction hY aInf_mem_Ioo.1 le_rfl v).2.2 (hlocal v)

theorem equality_face_counts (D : ContactTilingData Y aInf) (hY : IsConfiguration Y) :
    D.triCount = 8 ∧ D.quadCount = 2 := by
  have heq := D.equality_incidence hY
  have ht := sum_faceCornerCount D.tri
  have hq := sum_faceCornerCount D.quad
  have htsum : (∑ v, (faceCornerCount D.tri v : ℝ)) = 24 := by
    calc
      _ = ∑ _v : Fin 8, (3 : ℝ) := Finset.sum_congr rfl (fun v _ => by rw [(heq v).2.1]; norm_num)
      _ = 24 := by norm_num
  have hqsum : (∑ v, (faceCornerCount D.quad v : ℝ)) = 8 := by
    calc
      _ = ∑ _v : Fin 8, (1 : ℝ) := Finset.sum_congr rfl (fun v _ => by rw [(heq v).1]; norm_num)
      _ = 8 := by norm_num
  rw [htsum] at ht
  rw [hqsum] at hq
  norm_num only [Nat.cast_ofNat] at ht hq
  constructor
  · have h : (D.triCount : ℝ) = 8 := by linarith
    exact_mod_cast h
  · have h : (D.quadCount : ℝ) = 2 := by linarith
    exact_mod_cast h

lemma corner_mem (D : ContactTilingData Y c) (f : Fin D.quadCount) (j : Fin 4) :
    (f, j) ∈ faceCornersAt D.quad (D.quad f j) := by simp [faceCornersAt]

theorem equality_quad_angles (D : ContactTilingData Y aInf) (hY : IsConfiguration Y)
    (f : Fin D.quadCount) (j : Fin 4) : D.angle f j = D.beta := by
  have h := D.equality_incidence hY (D.quad f j)
  exact h.2.2 (f, j) (D.corner_mem f j)

theorem equality_quads_disjoint (D : ContactTilingData Y aInf) (hY : IsConfiguration Y)
    (f g : Fin D.quadCount) (i j : Fin 4) (heq : D.quad f i = D.quad g j) : f = g := by
  have hcard : (faceCornersAt D.quad (D.quad f i)).card = 1 :=
    (D.equality_incidence hY (D.quad f i)).1
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hf := D.corner_mem f i
  have hg : (g, j) ∈ faceCornersAt D.quad (D.quad f i) := by
    rw [heq]
    exact D.corner_mem g j
  rw [hp, Finset.mem_singleton] at hf hg
  exact congrArg Prod.fst (hf.trans hg.symm)

/-- The only boundary-adjacency consequence needed for rigidity. A
quadrilateral boundary edge either has an exterior contact triangle or
meets a second quadrilateral face. This is not an existence assertion. -/
def BoundaryAdjacency (D : ContactTilingData Y c) : Prop :=
  ∀ f : Fin D.quadCount, ∀ j : Fin 4,
    (∃ k : Fin 8, (∀ i : Fin 4, k ≠ D.quad f i) ∧
      inner ℝ (Y (D.quad f j)) (Y k) = c ∧
        inner ℝ (Y (D.quad f (j + 1))) (Y k) = c) ∨
    (∃ g : Fin D.quadCount, g ≠ f ∧ ∃ i : Fin 4, D.quad g i = D.quad f j)

end ContactTilingData
end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactTilingRigidity =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Complete equality reconstruction from explicit contact-face data.
The missing global geometric step is the construction of these data and
their boundary-adjacency property for an irreducible packing. -/
theorem contact_tiling_rigidity (Y : Fin 8 → ℝ³) (hY : IsConfiguration Y)
    (hpacking : PackingInnerBound aInf Y) (D : ContactTilingData Y aInf)
    (hboundary : D.BoundaryAdjacency) : Congruent Y P := by
  have hqcount := (D.equality_face_counts hY).2
  let f : Fin D.quadCount := ⟨0, by omega⟩
  have htriangle : ∀ j : Fin 4, ∃ k : Fin 8,
      (∀ i : Fin 4, k ≠ D.quad f i) ∧ inner ℝ (Y (D.quad f j)) (Y k) = aInf ∧
        inner ℝ (Y (D.quad f (j + 1))) (Y k) = aInf := by
    intro j
    rcases hboundary f j with ht | ⟨g, hgf, i, heq⟩
    · exact ht
    · exact False.elim (hgf (D.equality_quads_disjoint hY g f i j heq))
  have hangle : contactAngle aInf (Y (D.quad f 1)) (Y (D.quad f 3)) =
      contactAngle aInf (Y (D.quad f 0)) (Y (D.quad f 2)) := by
    have h0 := D.equality_quad_angles hY f 0
    have h1 := D.equality_quad_angles hY f 1
    change quadrilateralAngle aInf (fun k => Y (D.quad f k)) 0 = _ at h0
    change quadrilateralAngle aInf (fun k => Y (D.quad f k)) 1 = _ at h1
    rw [quadrilateralAngle_alternates] at h0 h1
    norm_num at h0 h1
    exact h0.trans h1.symm
  exact regular_square_triangle_witness_reconstruction Y (D.quad f) hY (D.quad_injective f)
    hpacking (D.quad_contacts f) hangle htriangle

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.HemisphereCoordinates =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def sphereNormalize (x : ℝ³) : ℝ³ := ‖x‖⁻¹ • x
def hemisphereChart (p x : ℝ³) : ℝ³ := (inner ℝ p x)⁻¹ • x

lemma inner_pos_ne_zero (p x : ℝ³) (h : 0 < inner ℝ p x) : x ≠ 0 := by
  intro hx
  rw [hx, inner_zero_right] at h
  exact lt_irrefl _ h

lemma sphereNormalize_unit (x : ℝ³) (hx : x ≠ 0) : ‖sphereNormalize x‖ = 1 := by
  simp [sphereNormalize, norm_smul, norm_ne_zero_iff.mpr hx]

lemma sphereNormalize_inner (p x : ℝ³) :
    inner ℝ p (sphereNormalize x) = ‖x‖⁻¹ * inner ℝ p x := by
  simp [sphereNormalize, inner_smul_right]

lemma sphereNormalize_inner_pos (p x : ℝ³) (h : 0 < inner ℝ p x) :
    0 < inner ℝ p (sphereNormalize x) := by
  rw [sphereNormalize_inner]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (inner_pos_ne_zero p x h))) h

lemma hemisphereChart_inner (p x : ℝ³) (h : inner ℝ p x ≠ 0) :
    inner ℝ p (hemisphereChart p x) = 1 := by
  simp [hemisphereChart, inner_smul_right, h]

lemma hemisphereChart_normalize (p x : ℝ³) (h : 0 < inner ℝ p x) :
    hemisphereChart p (sphereNormalize x) = hemisphereChart p x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (inner_pos_ne_zero p x h)
  unfold hemisphereChart sphereNormalize
  simp only [inner_smul_right, smul_smul]
  congr 1
  field_simp [hn, h.ne']

lemma normalize_hemisphereChart (p x : ℝ³) (hx : ‖x‖ = 1) (h : 0 < inner ℝ p x) :
    sphereNormalize (hemisphereChart p x) = x := by
  unfold hemisphereChart sphereNormalize
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), hx, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ h.ne', one_smul]

lemma hemisphereChart_inverse (p x : ℝ³) (h : inner ℝ p x = 1) :
    hemisphereChart p (sphereNormalize x) = x := by
  rw [hemisphereChart_normalize p x (by rw [h]; norm_num)]
  simp [hemisphereChart, h]






lemma sphereNormalize_continuousAt (x : ℝ³) (hx : x ≠ 0) : ContinuousAt sphereNormalize x := by
  unfold sphereNormalize
  fun_prop (disch := exact norm_ne_zero_iff.mpr hx)

lemma positive_segment_inner (p a b : ℝ³) (t : ℝ)
    (ha : 0 < inner ℝ p a) (hb : 0 < inner ℝ p b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < inner ℝ p ((1 - t) • a + t • b) := by
  simp only [inner_add_right, inner_smul_right]
  by_cases ht0 : t = 0
  · simpa [ht0] using ha
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) ha.le) (mul_pos htpos hb)











































abbrev openUnitHemisphere (p : ℝ³) := {x : ℝ³ // ‖x‖ = 1 ∧ 0 < inner ℝ p x}
abbrev hemisphereAffinePlane (p : ℝ³) := {x : ℝ³ // inner ℝ p x = 1}

def hemisphereHomeomorph (p : ℝ³) : openUnitHemisphere p ≃ₜ hemisphereAffinePlane p where
  toFun x := ⟨hemisphereChart p x.val, hemisphereChart_inner p x.val x.property.2.ne'⟩
  invFun x := ⟨sphereNormalize x.val,
    sphereNormalize_unit x.val (inner_pos_ne_zero p x.val (by rw [x.property]; norm_num)),
    sphereNormalize_inner_pos p x.val (by rw [x.property]; norm_num)⟩
  left_inv x := Subtype.ext (normalize_hemisphereChart p x.val x.property.1 x.property.2)
  right_inv x := Subtype.ext (hemisphereChart_inverse p x.val x.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hinner : Continuous (fun x : openUnitHemisphere p => inner ℝ p x.val) := by fun_prop
    exact (hinner.inv₀ (fun x => x.property.2.ne')).smul continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hnorm : Continuous (fun x : hemisphereAffinePlane p => ‖x.val‖) := by fun_prop
    have hn : ∀ x : hemisphereAffinePlane p, ‖x.val‖ ≠ 0 := by
      intro x
      exact norm_ne_zero_iff.mpr (inner_pos_ne_zero p x.val (by rw [x.property]; norm_num))
    exact (hnorm.inv₀ hn).smul continuous_subtype_val









end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ArcEmbedding =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma contact_arc_projection (p a : ℝ³) (c t : ℝ) (hp : ‖p‖ = 1) (hpa : inner ℝ p a = c) :
    let z := sphereNormalize ((1 - t) • p + t • a)
    z - inner ℝ p z • p =
      (‖(1 - t) • p + t • a‖⁻¹ * t) • (a - c • p) := by
  dsimp [sphereNormalize]
  simp only [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hp, hpa]
  module

lemma positive_smul_eq_of_equal_norm (u v : ℝ³) (a b : ℝ)
    (hu : 0 < ‖u‖) (hvn : ‖u‖ = ‖v‖) (ha : 0 < a) (hb : 0 < b)
    (heq : a • u = b • v) : u = v := by
  have hn := congrArg norm heq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, ← hvn] at hn
  have hab : a = b := by nlinarith
  rw [← hab] at heq
  have h := congrArg (fun w : ℝ³ => a⁻¹ • w) heq
  simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using h

theorem disjoint_contact_arcs_shared (p a b : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hpa : inner ℝ p a = c) (hpb : inner ℝ p b = c)
    (hab : a ≠ b) : Disjoint (OpenContactArc p a) (OpenContactArc p b) := by
  apply Set.disjoint_left.mpr
  intro z hza hzb
  obtain ⟨t, ht, ht1, hzt⟩ := hza
  obtain ⟨s, hs, hs1, hzs⟩ := hzb
  have hnt := norm_convex_contact_combination_lower p a c t hp ha hpa hc.2.le
  have hns := norm_convex_contact_combination_lower p b c s hp hb hpb hc.2.le
  have htpos : 0 < ‖(1 - t) • p + t • a‖ := by
    nlinarith [norm_nonneg ((1 - t) • p + t • a), hc.1]
  have hspos : 0 < ‖(1 - s) • p + s • b‖ := by
    nlinarith [norm_nonneg ((1 - s) • p + s • b), hc.1]
  have hqa := contact_arc_projection p a c t hp hpa
  have hqb := contact_arc_projection p b c s hp hpb
  change sphereNormalize ((1 - t) • p + t • a) -
    inner ℝ p (sphereNormalize ((1 - t) • p + t • a)) • p = _ at hqa
  change sphereNormalize ((1 - s) • p + s • b) -
    inner ℝ p (sphereNormalize ((1 - s) • p + s • b)) • p = _ at hqb
  change z = sphereNormalize ((1 - t) • p + t • a) at hzt
  change z = sphereNormalize ((1 - s) • p + s • b) at hzs
  rw [← hzt] at hqa
  rw [← hzs] at hqb
  have hna := (contact_tangent_norm_sq p a c hp ha hpa).2
  have hnb := (contact_tangent_norm_sq p b c hp hb hpb).2
  have hnpos : 0 < ‖a - c • p‖ := by
    have hd : 0 < 1 - c ^ 2 := by nlinarith [mul_pos hc.1 (sub_pos.mpr hc.2)]
    nlinarith [norm_nonneg (a - c • p)]
  have hnorms : ‖a - c • p‖ = ‖b - c • p‖ := by
    nlinarith [norm_nonneg (a - c • p), norm_nonneg (b - c • p)]
  have heq := positive_smul_eq_of_equal_norm (a - c • p) (b - c • p) _ _ hnpos hnorms
    (mul_pos (inv_pos.mpr htpos) ht) (mul_pos (inv_pos.mpr hspos) hs) (hqa.symm.trans hqb)
  apply hab
  have h := congrArg (fun w : ℝ³ => w + c • p) heq
  simpa only [sub_add_cancel] using h

lemma OpenContactArc_comm (a b : ℝ³) : OpenContactArc a b = OpenContactArc b a := by
  have hswap : ∀ a b : ℝ³, OpenContactArc a b ⊆ OpenContactArc b a := by
    intro a b z hz
    obtain ⟨t, ht, ht1, heq⟩ := hz
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    have hv : (1 - (1 - t)) • b + (1 - t) • a = (1 - t) • a + t • b := by module
    rw [hv]
    exact heq
  exact Set.Subset.antisymm (hswap a b) (hswap b a)

theorem contact_graph_arcs_disjoint (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hbound : PackingInnerBound c Y)
    (i j k l : Fin 8) (hij : i ≠ j) (hkl : k ≠ l)
    (hijc : inner ℝ (Y i) (Y j) = c) (hklc : inner ℝ (Y k) (Y l) = c)
    (hdistinct : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    Disjoint (OpenContactArc (Y i) (Y j)) (OpenContactArc (Y k) (Y l)) := by
  by_cases hik : i = k
  · subst k
    apply disjoint_contact_arcs_shared (Y i) (Y j) (Y l) c (hY.1 i) (hY.1 j) (hY.1 l) hc hijc hklc
    intro heq
    exact hdistinct (Or.inl ⟨rfl, hY.2 heq⟩)
  by_cases hil : i = l
  · subst l
    rw [OpenContactArc_comm (Y k) (Y i)]
    apply disjoint_contact_arcs_shared (Y i) (Y j) (Y k) c (hY.1 i) (hY.1 j) (hY.1 k) hc hijc
      ((real_inner_comm (Y k) (Y i)).trans hklc)
    intro heq
    exact hdistinct (Or.inr ⟨rfl, hY.2 heq⟩)
  by_cases hjk : j = k
  · subst k
    rw [OpenContactArc_comm (Y i) (Y j)]
    apply disjoint_contact_arcs_shared (Y j) (Y i) (Y l) c (hY.1 j) (hY.1 i) (hY.1 l) hc
      ((real_inner_comm (Y i) (Y j)).trans hijc) hklc
    intro heq
    exact hdistinct (Or.inr ⟨hY.2 heq, rfl⟩)
  by_cases hjl : j = l
  · subst l
    rw [OpenContactArc_comm (Y i) (Y j), OpenContactArc_comm (Y k) (Y j)]
    apply disjoint_contact_arcs_shared (Y j) (Y i) (Y k) c (hY.1 j) (hY.1 i) (hY.1 k) hc
      ((real_inner_comm (Y i) (Y j)).trans hijc) ((real_inner_comm (Y k) (Y j)).trans hklc)
    intro heq
    exact hdistinct (Or.inl ⟨hY.2 heq, rfl⟩)
  exact disjoint_contact_arcs (Y i) (Y j) (Y k) (Y l) c (hY.1 i) (hY.1 j) (hY.1 k) (hY.1 l)
    hc.1 hc.2 hijc hklc (hbound i k hik) (hbound i l hil) (hbound j k hjk) (hbound j l hjl)

lemma contact_arc_inner_left (a b z : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hab : inner ℝ a b = c) (hz : z ∈ OpenContactArc a b) : c < inner ℝ a z := by
  obtain ⟨t, ht, ht1, heq⟩ := hz
  let v := (1 - t) • a + t • b
  have hvlow := norm_convex_contact_combination_lower a b c t ha hb hab hc.2.le
  have hvpos : 0 < ‖v‖ := by nlinarith [norm_nonneg v, hc.1]
  have hvupper : ‖v‖ ≤ 1 := by
    have h := norm_add_le ((1 - t) • a) (t • b)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 - t), abs_of_pos ht, ha, hb] at h
    change ‖v‖ ≤ _ at h
    linarith
  have hinner : inner ℝ a z = ((1 - t) + t * c) / ‖v‖ := by
    rw [heq]
    simp only [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, ha, hab]
    dsimp [v]
    ring
  rw [hinner]
  apply (lt_div_iff₀ hvpos).mpr
  have hstrict : c < (1 - t) + t * c := by nlinarith [mul_pos (by linarith : 0 < 1 - t) (sub_pos.mpr hc.2)]
  have hmul := mul_le_mul_of_nonneg_left hvupper hc.1.le
  linarith

theorem contact_arc_avoids_vertices (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hbound : PackingInnerBound c Y)
    (i j : Fin 8) (hij : i ≠ j) (hcontact : inner ℝ (Y i) (Y j) = c) :
    ∀ k : Fin 8, Y k ∉ OpenContactArc (Y i) (Y j) := by
  intro k hk
  have hleft := contact_arc_inner_left (Y i) (Y j) (Y k) c (hY.1 i) (hY.1 j) hc hcontact hk
  by_cases hki : k = i
  · subst k
    rw [OpenContactArc_comm] at hk
    have hright := contact_arc_inner_left (Y j) (Y i) (Y i) c (hY.1 j) (hY.1 i) hc
      ((real_inner_comm (Y i) (Y j)).trans hcontact) hk
    exact (not_lt_of_ge (hbound j i hij.symm)) hright
  · exact (not_lt_of_ge (hbound i k (Ne.symm hki))) hleft

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.CirclePhase =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

/-- A phase in `(-π, π]` for a unit planar vector, with a fixed convention
at the negative horizontal axis. -/
def circlePhase (x y : ℝ) : ℝ := if 0 ≤ y then Real.arccos x else -Real.arccos x

lemma circle_coordinate_range (x y : ℝ) (hunit : x ^ 2 + y ^ 2 = 1) :
    x ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor <;> nlinarith [sq_nonneg y]

lemma circlePhase_cos (x y : ℝ) (hunit : x ^ 2 + y ^ 2 = 1) :
    Real.cos (circlePhase x y) = x := by
  have hx := circle_coordinate_range x y hunit
  unfold circlePhase
  split_ifs <;> simp [Real.cos_arccos hx.1 hx.2]

lemma circlePhase_sin (x y : ℝ) (hunit : x ^ 2 + y ^ 2 = 1) :
    Real.sin (circlePhase x y) = y := by
  have hx := circle_coordinate_range x y hunit
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  have htrig := Real.sin_sq_add_cos_sq (Real.arccos x)
  rw [hcos] at htrig
  have hs : 0 ≤ Real.sin (Real.arccos x) :=
    Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  unfold circlePhase
  split_ifs with hy
  · nlinarith
  · rw [Real.sin_neg]
    have hyneg : y < 0 := lt_of_not_ge hy
    nlinarith

theorem circlePhase_range (x y : ℝ) (hunit : x ^ 2 + y ^ 2 = 1) :
    circlePhase x y ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hx := circle_coordinate_range x y hunit
  unfold circlePhase
  split_ifs with hy
  · exact ⟨by linarith [Real.arccos_nonneg x, Real.pi_pos], Real.arccos_le_pi x⟩
  · have hyneg : y < 0 := lt_of_not_ge hy
    have hxgt : -1 < x := by nlinarith [sq_pos_of_neg hyneg]
    have hlt := Real.arccos_lt_pi.mpr hxgt
    exact ⟨by linarith, by linarith [Real.arccos_nonneg x, Real.pi_pos]⟩

theorem circlePhase_injective (x y u v : ℝ)
    (hxy : x ^ 2 + y ^ 2 = 1) (huv : u ^ 2 + v ^ 2 = 1)
    (hphase : circlePhase x y = circlePhase u v) : x = u ∧ y = v := by
  constructor
  · have h := congrArg Real.cos hphase
    simpa only [circlePhase_cos x y hxy, circlePhase_cos u v huv] using h
  · have h := congrArg Real.sin hphase
    simpa only [circlePhase_sin x y hxy, circlePhase_sin u v huv] using h

lemma circlePhase_inner (x y u v : ℝ)
    (hxy : x ^ 2 + y ^ 2 = 1) (huv : u ^ 2 + v ^ 2 = 1) :
    x * u + y * v = Real.cos (circlePhase x y - circlePhase u v) := by
  rw [Real.cos_sub, circlePhase_cos x y hxy, circlePhase_cos u v huv,
    circlePhase_sin x y hxy, circlePhase_sin u v huv]

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.CircleOrder =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

/-- Positive-angle gaps in an increasing enumeration of circle phases.
The last edge includes the wrap at the chosen phase cut. -/
def circleGap {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  θ (i + 1) - θ i + if i = Fin.last n then 2 * Real.pi else 0

lemma circleGap_sum {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    ∑ i, circleGap θ i = 2 * Real.pi := by
  classical
  have hshift : ∑ i : Fin (n + 1), θ (i + 1) = ∑ i, θ i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) θ
  simp only [circleGap, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hshift, sub_self, zero_add]
  simp

lemma circleGap_pos {n : ℕ} (θ : Fin (n + 1) → ℝ)
    (hmono : StrictMono θ) (hrange : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi)
    (i : Fin (n + 1)) : 0 < circleGap θ i := by
  by_cases hi : i = Fin.last n
  · subst i
    simp only [circleGap, Fin.last_add_one, ↓reduceIte]
    linarith [(hrange 0).1, (hrange (Fin.last n)).2]
  · have hlt : i < i + 1 := by
      apply Fin.lt_def.mpr
      rw [Fin.val_add_one, if_neg hi]
      omega
    simpa only [circleGap, if_neg hi, add_zero] using sub_pos.mpr (hmono hlt)

lemma circleGap_cos {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Real.cos (circleGap θ i) = Real.cos (θ i - θ (i + 1)) := by
  unfold circleGap
  split_ifs
  · rw [Real.cos_add_two_pi]
    simp only [Real.cos_sub]
    ring
  · rw [add_zero]
    simp only [Real.cos_sub]
    ring

lemma circleGap_sin {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Real.sin (circleGap θ i) = Real.sin (θ (i + 1) - θ i) := by
  unfold circleGap
  split_ifs
  · exact Real.sin_add_two_pi _
  · rw [add_zero]

/-- A gap at least a semicircle leaves all the listed phases in the
opposite closed semicircle. This includes the wraparound gap. -/
theorem large_circleGap_semicircle {n : ℕ} (θ : Fin (n + 1) → ℝ)
    (hmono : StrictMono θ) (hrange : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi)
    (i : Fin (n + 1)) (hgap : Real.pi ≤ circleGap θ i) :
    ∃ t : ℝ, ∀ j, Real.cos (t - θ j) ≤ 0 := by
  by_cases hi : i = Fin.last n
  · subst i
    simp only [circleGap, Fin.last_add_one, ↓reduceIte] at hgap
    refine ⟨(θ (Fin.last n) + θ 0 + 2 * Real.pi) / 2, ?_⟩
    intro j
    have hlo : θ 0 ≤ θ j := hmono.monotone (Fin.zero_le j)
    have hhi : θ j ≤ θ (Fin.last n) := hmono.monotone (Fin.le_last j)
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith
  · simp only [circleGap, if_neg hi, add_zero] at hgap
    refine ⟨(θ i + θ (i + 1)) / 2, ?_⟩
    intro j
    by_cases hji : j ≤ i
    · have hj := hmono.monotone hji
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · linarith
      · linarith [(hrange j).1, (hrange (i + 1)).2]
    · have hnext : i + 1 ≤ j := by
        apply Fin.le_def.mpr
        rw [Fin.val_add_one, if_neg hi]
        have hij : i < j := lt_of_not_ge hji
        exact Nat.succ_le_of_lt (Fin.lt_def.mp hij)
      have hj := hmono.monotone hnext
      rw [show Real.cos ((θ i + θ (i + 1)) / 2 - θ j) =
        Real.cos (θ j - (θ i + θ (i + 1)) / 2) by
          simp only [Real.cos_sub]; ring]
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · linarith
      · linarith [(hrange j).2, (hrange i).1]

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.CrossRotations =====================
section


set_option maxHeartbeats 1000000
open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Reflection in a nonzero axis is a half-turn, so it preserves the
oriented cross product in dimension three. -/
theorem lineReflection_cross (u x y : ℝ³) (hu : u ≠ 0) :
    crossVec (lineReflection u x) (lineReflection u y) = lineReflection u (crossVec x y) := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hncoord : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_coordinate_sum]
    simp [Fin.sum_univ_succ, pow_two, add_assoc]
  ext i
  fin_cases i <;>
    simp [lineReflection_apply, crossVec, inner_coordinate_sum, Fin.sum_univ_succ] <;>
    field_simp [hn] <;> rw [hncoord] <;> ring

end SquareAntiprismVerification
end
end
