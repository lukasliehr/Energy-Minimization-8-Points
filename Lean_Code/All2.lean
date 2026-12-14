import Lean_Code.All1
import Lean_Code.All
import MathPart
import AllS.Units.N_GI.N_contact_taylor.All

/-! Amalgamation (`tools/pilot/merge.py`) of 32 modules, in this order:
  Lean_Code.TangentCircle
  Lean_Code.ContactOrder
  Lean_Code.RotationSystem
  Lean_Code.FiniteCycles
  Lean_Code.ContactBoundary
  Lean_Code.SphericalPolygon
  Lean_Code.TangentAngles
  Lean_Code.TangentWedge
  Lean_Code.SphericalFan
  Lean_Code.PolygonExcess
  Lean_Code.CircleGapInterior
  Lean_Code.ContactSector
  Lean_Code.BoundaryPolygons
  Lean_Code.PermutationPartition
  Lean_Code.BoundaryPartition
  Lean_Code.SphericalCone
  Lean_Code.ContactFaceRegions
  Lean_Code.VoronoiRegions
  Lean_Code.ContactSectorCover
  Lean_Code.BoundaryCoverage
  Lean_Code.ScottInequality
  Lean_Code.PermutationFixedSpace
  Lean_Code.ContactRotationInvariants
  Lean_Code.ContactEulerBound
  Lean_Code.BoundaryReindex
  Lean_Code.BoundaryFaceArrays
  Lean_Code.SupportedTiling
  Lean_Code.BoundaryAdjacency
  Lean_Code.ContactChainConvexity
  Lean_Code.RhombusOrientation
  AllS.Units.N_GI.N_push.N_common_radius
  AllS.Units.N_GI.N_push.N_assemble
-/

-- ===================== Lean_Code.TangentCircle =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def circleNorth : ℝ³ := !₂[0, 0, 1]

lemma circleNorth_norm : ‖circleNorth‖ = 1 := by
  have h : ‖circleNorth‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_coordinate_sum]
    norm_num [circleNorth, Fin.sum_univ_succ]
  nlinarith [norm_nonneg circleNorth]

lemma circleNorth_inner (x : ℝ³) : inner ℝ circleNorth x = x 2 := by
  simp [circleNorth, inner_coordinate_sum, Fin.sum_univ_succ]

def circleEast : ℝ³ := !₂[1, 0, 0]

lemma circleEast_ne_zero : circleEast ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : ℝ³ => v 0) h
  norm_num [circleEast] at h0

/-- An orientation-preserving pole alignment. At the antipodal pole use
a genuine half-turn, avoiding the degenerate zero-axis reflection. -/
def tangentCircleAlign (p : ℝ³) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  if p + circleNorth = 0 then lineReflection circleEast else alignVector p circleNorth

lemma tangentCircleAlign_pole (p : ℝ³) (hp : ‖p‖ = 1) :
    tangentCircleAlign p p = circleNorth := by
  unfold tangentCircleAlign
  split_ifs with h
  · have hpneg : p = -circleNorth := eq_neg_of_add_eq_zero_left h
    rw [hpneg, lineReflection_orthogonal circleEast (-circleNorth)]
    · exact neg_neg circleNorth
    · norm_num [circleEast, circleNorth, inner_coordinate_sum, Fin.sum_univ_succ]
  · exact alignVector_maps p circleNorth (hp.trans circleNorth_norm.symm)

theorem tangentCircleAlign_cross (p v w : ℝ³) :
    crossVec (tangentCircleAlign p v) (tangentCircleAlign p w) =
      tangentCircleAlign p (crossVec v w) := by
  unfold tangentCircleAlign
  split_ifs with h
  · exact lineReflection_cross circleEast v w circleEast_ne_zero
  · have hnorth : circleNorth ≠ 0 := norm_ne_zero_iff.mp (by rw [circleNorth_norm]; norm_num)
    simp only [alignVector_apply]
    rw [lineReflection_cross circleNorth _ _ hnorth,
      lineReflection_cross (p + circleNorth) v w h]

lemma tangentCircleAlign_last (p v : ℝ³) (hp : ‖p‖ = 1)
    (htan : inner ℝ p v = 0) : tangentCircleAlign p v 2 = 0 := by
  rw [← circleNorth_inner, ← tangentCircleAlign_pole p hp,
    (tangentCircleAlign p).inner_map_map, htan]

lemma tangentCircleAlign_planar_unit (p v : ℝ³) (hp : ‖p‖ = 1)
    (hv : ‖v‖ = 1) (htan : inner ℝ p v = 0) :
    (tangentCircleAlign p v 0) ^ 2 + (tangentCircleAlign p v 1) ^ 2 = 1 := by
  have hnorm := (tangentCircleAlign p).norm_map v
  have hself := real_inner_self_eq_norm_sq (tangentCircleAlign p v)
  rw [hnorm, hv] at hself
  simp only [inner_coordinate_sum, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hself
  change (tangentCircleAlign p v 0) * (tangentCircleAlign p v 0) +
    ((tangentCircleAlign p v 1) * (tangentCircleAlign p v 1) +
      (tangentCircleAlign p v 2) * (tangentCircleAlign p v 2)) = 1 ^ 2 at hself
  rw [tangentCircleAlign_last p v hp htan] at hself
  nlinarith

/-- An angular coordinate on the unit tangent circle at a unit pole. -/
def tangentPhase (p v : ℝ³) : ℝ :=
  circlePhase (tangentCircleAlign p v 0) (tangentCircleAlign p v 1)

lemma tangentPhase_range (p v : ℝ³) (hp : ‖p‖ = 1)
    (hv : ‖v‖ = 1) (htan : inner ℝ p v = 0) :
    tangentPhase p v ∈ Set.Ioc (-Real.pi) Real.pi :=
  circlePhase_range _ _ (tangentCircleAlign_planar_unit p v hp hv htan)

theorem tangentPhase_injective (p v w : ℝ³) (hp : ‖p‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hpv : inner ℝ p v = 0) (hpw : inner ℝ p w = 0)
    (heq : tangentPhase p v = tangentPhase p w) : v = w := by
  obtain ⟨hx, hy⟩ := circlePhase_injective _ _ _ _
    (tangentCircleAlign_planar_unit p v hp hv hpv)
    (tangentCircleAlign_planar_unit p w hp hw hpw) heq
  apply (tangentCircleAlign p).injective
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact (tangentCircleAlign_last p v hp hpv).trans
      (tangentCircleAlign_last p w hp hpw).symm

theorem tangentPhase_inner (p v w : ℝ³) (hp : ‖p‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hpv : inner ℝ p v = 0) (hpw : inner ℝ p w = 0) :
    inner ℝ v w = Real.cos (tangentPhase p v - tangentPhase p w) := by
  have h := circlePhase_inner _ _ _ _
    (tangentCircleAlign_planar_unit p v hp hv hpv)
    (tangentCircleAlign_planar_unit p w hp hw hpw)
  rw [← (tangentCircleAlign p).inner_map_map v w, inner_coordinate_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change tangentCircleAlign p v 0 * tangentCircleAlign p w 0 +
    (tangentCircleAlign p v 1 * tangentCircleAlign p w 1 +
      tangentCircleAlign p v 2 * tangentCircleAlign p w 2) = _
  rw [tangentCircleAlign_last p v hp hpv, zero_mul, add_zero]
  exact h

theorem tangentPhase_triple (p v w : ℝ³) (hp : ‖p‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hpv : inner ℝ p v = 0) (hpw : inner ℝ p w = 0) :
    inner ℝ (crossVec v w) p = Real.sin (tangentPhase p w - tangentPhase p v) := by
  have huv := tangentCircleAlign_planar_unit p v hp hv hpv
  have huw := tangentCircleAlign_planar_unit p w hp hw hpw
  rw [← (tangentCircleAlign p).inner_map_map (crossVec v w) p,
    ← tangentCircleAlign_cross, tangentCircleAlign_pole p hp,
    real_inner_comm circleNorth, circleNorth_inner]
  simp [crossVec, Real.sin_sub, tangentPhase,
    circlePhase_cos _ _ huv, circlePhase_sin _ _ huv,
    circlePhase_cos _ _ huw, circlePhase_sin _ _ huw, mul_comm]

def tangentAtPhase (p : ℝ³) (θ : ℝ) : ℝ³ :=
  (tangentCircleAlign p).symm !₂[Real.cos θ, Real.sin θ, 0]

lemma tangentAtPhase_unit (p : ℝ³) (θ : ℝ) : ‖tangentAtPhase p θ‖ = 1 := by
  rw [tangentAtPhase, (tangentCircleAlign p).symm.norm_map]
  have h : ‖(!₂[Real.cos θ, Real.sin θ, 0] : ℝ³)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_coordinate_sum]
    simpa [inner_coordinate_sum, Fin.sum_univ_succ, pow_two, add_comm] using
      Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (!₂[Real.cos θ, Real.sin θ, 0] : ℝ³)]

lemma tangentAtPhase_perp (p : ℝ³) (θ : ℝ) (hp : ‖p‖ = 1) :
    inner ℝ p (tangentAtPhase p θ) = 0 := by
  rw [← (tangentCircleAlign p).inner_map_map p (tangentAtPhase p θ),
    tangentCircleAlign_pole p hp, tangentAtPhase,
    (tangentCircleAlign p).apply_symm_apply, circleNorth_inner]
  rfl

lemma tangentAtPhase_inner (p v : ℝ³) (θ : ℝ) (hp : ‖p‖ = 1)
    (hv : ‖v‖ = 1) (hpv : inner ℝ p v = 0) :
    inner ℝ (tangentAtPhase p θ) v = Real.cos (θ - tangentPhase p v) := by
  have hu := tangentCircleAlign_planar_unit p v hp hv hpv
  rw [← (tangentCircleAlign p).inner_map_map (tangentAtPhase p θ) v,
    tangentAtPhase, (tangentCircleAlign p).apply_symm_apply]
  simp [inner_coordinate_sum, Fin.sum_univ_succ, Real.cos_sub, tangentPhase,
    circlePhase_cos _ _ hu, circlePhase_sin _ _ hu]

lemma sphereTangent_perp (p q : ℝ³) (hp : ‖p‖ = 1) :
    inner ℝ p (sphereTangent p q) = 0 := by
  simp [sphereTangent, inner_smul_right, inner_sub_right, hp]

lemma contact_cross_norm_pos (p q : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontact : inner ℝ p q = c) : 0 < ‖crossVec p q‖ := by
  have h := crossVec_norm_sq p q
  rw [hp, hq, hcontact] at h
  nlinarith [norm_nonneg (crossVec p q), mul_pos hc.1 (sub_pos.mpr hc.2)]

lemma contact_sphereTangent_unit (p q : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontact : inner ℝ p q = c) : ‖sphereTangent p q‖ = 1 :=
  sphereTangent_unit p q hp hq
    (norm_pos_iff.mp (contact_cross_norm_pos p q c hp hq hc hcontact))

theorem contact_sphereTangent_injective (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c)
    (heq : sphereTangent p q = sphereTangent p r) : q = r := by
  have hnorm : ‖crossVec p q‖ = ‖crossVec p r‖ := by
    have hq' := crossVec_norm_sq p q
    have hr' := crossVec_norm_sq p r
    rw [hp, hq, hpq] at hq'
    rw [hp, hr, hpr] at hr'
    nlinarith [norm_nonneg (crossVec p q), norm_nonneg (crossVec p r)]
  have hpos := contact_cross_norm_pos p q c hp hq hc hpq
  have h := congrArg (fun v : ℝ³ => ‖crossVec p q‖ • v) heq
  simp only [sphereTangent, ← hnorm, hpq, hpr, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul] at h
  exact sub_left_injective h

lemma tangent_contact_inner (p q v : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hpq : inner ℝ p q = c) (hpv : inner ℝ p v = 0) :
    inner ℝ v q = ‖crossVec p q‖ * inner ℝ v (sphereTangent p q) := by
  have hpos := contact_cross_norm_pos p q c hp hq hc hpq
  have hvp : inner ℝ v p = 0 := (real_inner_comm p v).trans hpv
  simp only [sphereTangent, inner_smul_right, inner_sub_right, hvp, mul_zero, sub_zero]
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

def contactPhase (p q : ℝ³) : ℝ := tangentPhase p (sphereTangent p q)

lemma contactPhase_range (p q : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hpq : inner ℝ p q = c) : contactPhase p q ∈ Set.Ioc (-Real.pi) Real.pi :=
  tangentPhase_range p _ hp (contact_sphereTangent_unit p q c hp hq hc hpq)
    (sphereTangent_perp p q hp)

theorem contactPhase_injective (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c)
    (heq : contactPhase p q = contactPhase p r) : q = r := by
  apply contact_sphereTangent_injective p q r c hp hq hr hc hpq hpr
  exact tangentPhase_injective p _ _ hp
    (contact_sphereTangent_unit p q c hp hq hc hpq)
    (contact_sphereTangent_unit p r c hp hr hc hpr)
    (sphereTangent_perp p q hp) (sphereTangent_perp p r hp) heq

lemma contactPhase_angle (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c) :
    contactAngle c q r = Real.arccos (Real.cos (contactPhase p q - contactPhase p r)) := by
  rw [← sphereVertexAngle_eq_contactAngle p q r c hp hq hr hc hpq hpr]
  unfold sphereVertexAngle sphereAngle
  rw [tangentPhase_inner p _ _ hp
    (contact_sphereTangent_unit p q c hp hq hc hpq)
    (contact_sphereTangent_unit p r c hp hr hc hpr)
    (sphereTangent_perp p q hp) (sphereTangent_perp p r hp)]
  rfl

lemma cross_projection_triple (p q r : ℝ³) (a b : ℝ) :
    inner ℝ (crossVec (q - a • p) (r - b • p)) p = inner ℝ (crossVec q r) p := by
  simp [crossVec, inner_coordinate_sum, Fin.sum_univ_succ]
  ring

theorem contactPhase_triple (p q r : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c) :
    inner ℝ (crossVec q r) p = ‖crossVec p q‖ * ‖crossVec p r‖ *
      Real.sin (contactPhase p r - contactPhase p q) := by
  have hqpos := contact_cross_norm_pos p q c hp hq hc hpq
  have hrpos := contact_cross_norm_pos p r c hp hr hc hpr
  have ht := tangentPhase_triple p (sphereTangent p q) (sphereTangent p r) hp
    (contact_sphereTangent_unit p q c hp hq hc hpq)
    (contact_sphereTangent_unit p r c hp hr hc hpr)
    (sphereTangent_perp p q hp) (sphereTangent_perp p r hp)
  change inner ℝ (crossVec (sphereTangent p q) (sphereTangent p r)) p =
    Real.sin (contactPhase p r - contactPhase p q) at ht
  simp only [sphereTangent, crossVec_smul_left, crossVec_smul_right,
    inner_smul_left, starRingEnd_apply, star_trivial, cross_projection_triple] at ht
  calc
    inner ℝ (crossVec q r) p = ‖crossVec p q‖ * ‖crossVec p r‖ *
        (‖crossVec p r‖⁻¹ * (‖crossVec p q‖⁻¹ * inner ℝ (crossVec q r) p)) := by
      field_simp [hqpos.ne', hrpos.ne']
    _ = _ := congrArg (fun t : ℝ => ‖crossVec p q‖ * ‖crossVec p r‖ * t) ht

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactOrder =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The actual contact neighbors, enumerated in increasing tangent phase. -/
structure ContactOrderData (Y : Fin 8 → ℝ³) (c : ℝ) (i : Fin 8) where
  size : ℕ
  label : Fin (size + 1) → Fin 8
  contact : ∀ k, label k ≠ i ∧ inner ℝ (Y i) (Y (label k)) = c
  increasing : StrictMono (fun k => contactPhase (Y i) (Y (label k)))
  covers : ∀ j, j ≠ i → inner ℝ (Y i) (Y j) = c → ∃ k, label k = j

theorem contact_order_exists (Y : Fin 8 → ℝ³) (c : ℝ) (i : Fin 8)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) :
    Nonempty (ContactOrderData Y c i) := by
  classical
  let V := contactNeighborsWithin Y c Finset.univ i
  let phase := fun j => contactPhase (Y i) (Y j)
  let T := V.image phase
  have hTne : T.Nonempty := by
    obtain ⟨j, hji, hij⟩ := hne
    exact ⟨phase j, Finset.mem_image.mpr ⟨j, by simp [V, hji, hij], rfl⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hTne)
  let θ : Fin (n + 1) ↪o ℝ := T.orderEmbOfFin hn
  have hchoose : ∀ k, ∃ j, j ∈ V ∧ phase j = θ k := by
    intro k
    exact Finset.mem_image.mp (T.orderEmbOfFin_mem hn k)
  choose label hmem hphase using hchoose
  have hcontact : ∀ k, label k ≠ i ∧ inner ℝ (Y i) (Y (label k)) = c := by
    intro k
    exact ((mem_contactNeighborsWithin Y c Finset.univ i (label k)).mp (hmem k)).2
  refine ⟨⟨n, label, hcontact, ?_, ?_⟩⟩
  · change StrictMono (fun k => phase (label k))
    simpa only [hphase] using θ.strictMono
  · intro j hji hij
    have hjV : j ∈ V := by simp [V, hji, hij]
    have hjT : phase j ∈ T := Finset.mem_image.mpr ⟨j, hjV, rfl⟩
    have hjrange : phase j ∈ Set.range θ := by
      rw [show Set.range θ = (T : Set ℝ) from T.range_orderEmbOfFin hn]
      exact hjT
    obtain ⟨k, hk⟩ := hjrange
    refine ⟨k, hY.2 ?_⟩
    apply contactPhase_injective (Y i) (Y (label k)) (Y j) c
      (hY.1 i) (hY.1 (label k)) (hY.1 j) hc (hcontact k).2 hij
    exact (hphase k).trans hk

namespace ContactOrderData

variable {Y : Fin 8 → ℝ³} {c : ℝ} {i : Fin 8}

def phase (D : ContactOrderData Y c i) (k : Fin (D.size + 1)) : ℝ :=
  contactPhase (Y i) (Y (D.label k))

def gap (D : ContactOrderData Y c i) (k : Fin (D.size + 1)) : ℝ := circleGap D.phase k

lemma label_injective (D : ContactOrderData Y c i) : Function.Injective D.label := by
  intro j k hjk
  apply D.increasing.injective
  simp only [hjk]

lemma neighbor_card (D : ContactOrderData Y c i) :
    (contactNeighborsWithin Y c Finset.univ i).card = D.size + 1 := by
  classical
  have hrange : Finset.univ.image D.label = contactNeighborsWithin Y c Finset.univ i := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_contactNeighborsWithin]
    constructor
    · rintro ⟨k, rfl⟩
      exact D.contact k
    · rintro ⟨hji, hij⟩
      exact D.covers j hji hij
  rw [← hrange, Finset.card_image_of_injective _ D.label_injective,
    Finset.card_univ, Fintype.card_fin]

def labelEquiv (D : ContactOrderData Y c i) :
    Fin (D.size + 1) ≃ {j : Fin 8 // j ≠ i ∧ inner ℝ (Y i) (Y j) = c} :=
  Equiv.ofBijective (fun k => ⟨D.label k, D.contact k⟩) ⟨
    fun j k h => D.label_injective (congrArg Subtype.val h),
    fun j => by
      obtain ⟨k, hk⟩ := D.covers j j.property.1 j.property.2
      exact ⟨k, Subtype.ext hk⟩⟩

@[simp] lemma labelEquiv_val (D : ContactOrderData Y c i) (k : Fin (D.size + 1)) :
    (D.labelEquiv k).val = D.label k := rfl

def successor (D : ContactOrderData Y c i) :
    Equiv.Perm {j : Fin 8 // j ≠ i ∧ inner ℝ (Y i) (Y j) = c} :=
  (D.labelEquiv.symm.trans (Equiv.addRight 1)).trans D.labelEquiv

@[simp] lemma successor_label (D : ContactOrderData Y c i) (k : Fin (D.size + 1)) :
    D.successor (D.labelEquiv k) = D.labelEquiv (k + 1) := by
  simp [successor]

lemma phase_range (D : ContactOrderData Y c i) (hY : ∀ j, ‖Y j‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (k : Fin (D.size + 1)) :
    D.phase k ∈ Set.Ioc (-Real.pi) Real.pi :=
  contactPhase_range (Y i) (Y (D.label k)) c (hY i) (hY (D.label k)) hc (D.contact k).2

lemma gap_pos (D : ContactOrderData Y c i) (hY : ∀ j, ‖Y j‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (k : Fin (D.size + 1)) : 0 < D.gap k :=
  circleGap_pos D.phase D.increasing (D.phase_range hY hc) k

lemma gap_sum (D : ContactOrderData Y c i) : ∑ k, D.gap k = 2 * Real.pi :=
  circleGap_sum D.phase

theorem gap_lt_pi (D : ContactOrderData Y c i) (hY : ∀ j, ‖Y j‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hirr : PackingIrreducible c Y)
    (k : Fin (D.size + 1)) : D.gap k < Real.pi := by
  by_contra h
  obtain ⟨t, ht⟩ := large_circleGap_semicircle D.phase D.increasing
    (D.phase_range hY hc) k (le_of_not_gt h)
  apply hirr i ⟨D.label 0, D.contact 0⟩
  refine ⟨tangentAtPhase (Y i) t, tangentAtPhase_unit _ _, tangentAtPhase_perp _ _ (hY i), ?_⟩
  intro j hji hij
  obtain ⟨l, rfl⟩ := D.covers j hji hij
  rw [tangent_contact_inner (Y i) (Y (D.label l)) _ c (hY i) (hY (D.label l))
    hc hij (tangentAtPhase_perp _ _ (hY i))]
  apply mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
  rw [tangentAtPhase_inner (Y i) _ t (hY i)
    (contact_sphereTangent_unit _ _ c (hY i) (hY (D.label l)) hc hij)
    (sphereTangent_perp _ _ (hY i))]
  exact ht l

theorem gap_eq_contactAngle (D : ContactOrderData Y c i) (hY : ∀ j, ‖Y j‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hirr : PackingIrreducible c Y)
    (k : Fin (D.size + 1)) :
    D.gap k = contactAngle c (Y (D.label k)) (Y (D.label (k + 1))) := by
  rw [contactPhase_angle (Y i) _ _ c (hY i) (hY _) (hY _) hc
    (D.contact k).2 (D.contact (k + 1)).2]
  change circleGap D.phase k = Real.arccos (Real.cos (D.phase k - D.phase (k + 1)))
  rw [← circleGap_cos]
  exact (Real.arccos_cos (D.gap_pos hY hc k).le (D.gap_lt_pi hY hc hirr k).le).symm

theorem adjacent_triple_pos (D : ContactOrderData Y c i) (hY : ∀ j, ‖Y j‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hirr : PackingIrreducible c Y)
    (k : Fin (D.size + 1)) :
    0 < inner ℝ (crossVec (Y (D.label k)) (Y (D.label (k + 1)))) (Y i) := by
  rw [contactPhase_triple (Y i) _ _ c (hY i) (hY _) (hY _) hc
    (D.contact k).2 (D.contact (k + 1)).2]
  have hsin : Real.sin (D.phase (k + 1) - D.phase k) = Real.sin (D.gap k) :=
    (circleGap_sin D.phase k).symm
  change 0 < ‖crossVec (Y i) (Y (D.label k))‖ *
    ‖crossVec (Y i) (Y (D.label (k + 1)))‖ * Real.sin (D.phase (k + 1) - D.phase k)
  rw [hsin]
  exact mul_pos
    (mul_pos (contact_cross_norm_pos _ _ c (hY i) (hY _) hc (D.contact k).2)
      (contact_cross_norm_pos _ _ c (hY i) (hY _) hc (D.contact (k + 1)).2))
    (Real.sin_pos_of_pos_of_lt_pi (D.gap_pos hY hc k) (D.gap_lt_pi hY hc hirr k))

theorem successor_triple_pos (D : ContactOrderData Y c i) (hY : ∀ j, ‖Y j‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hirr : PackingIrreducible c Y)
    (j : {j : Fin 8 // j ≠ i ∧ inner ℝ (Y i) (Y j) = c}) :
    0 < inner ℝ (crossVec (Y j) (Y (D.successor j))) (Y i) := by
  obtain ⟨k, rfl⟩ := D.labelEquiv.surjective j
  simpa only [D.successor_label, D.labelEquiv_val] using D.adjacent_triple_pos hY hc hirr k

lemma adjacent_labels_ne (D : ContactOrderData Y c i) (hY : ∀ j, ‖Y j‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hirr : PackingIrreducible c Y)
    (k : Fin (D.size + 1)) : D.label k ≠ D.label (k + 1) := by
  intro heq
  have hphase : D.phase k = D.phase (k + 1) := by simp only [phase, heq]
  have hpos := D.gap_pos hY hc k
  have hlt := D.gap_lt_pi hY hc hirr k
  simp only [gap, circleGap, ← hphase, sub_self, zero_add] at hpos hlt
  split_ifs at hpos hlt <;> linarith [Real.pi_pos]

theorem gap_lower_bound (D : ContactOrderData Y c i) (hY : ∀ j, ‖Y j‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (k : Fin (D.size + 1)) :
    Real.arccos (c / (1 + c)) ≤ D.gap k := by
  rw [D.gap_eq_contactAngle hY hc hirr k]
  exact contact_angle_lower_bound (Y i) _ _ c (hY i) (hY _) (hY _) hc
    (D.contact k).2 (D.contact (k + 1)).2
    (hbound _ _ (D.adjacent_labels_ne hY hc hirr k))











end ContactOrderData
















end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.RotationSystem =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev ContactNeighbor (Y : Fin 8 → ℝ³) (c : ℝ) (i : Fin 8) :=
  {j : Fin 8 // j ≠ i ∧ inner ℝ (Y i) (Y j) = c}

/-- An oriented actual contact edge, with its base recorded first. -/
abbrev ContactDart (Y : Fin 8 → ℝ³) (c : ℝ) :=
  (i : Fin 8) × ContactNeighbor Y c i

def contactReverse (Y : Fin 8 → ℝ³) (c : ℝ) : Equiv.Perm (ContactDart Y c) where
  toFun d := ⟨d.2.val, ⟨d.1, d.2.property.1.symm,
    (real_inner_comm (Y d.1) (Y d.2.val)).trans d.2.property.2⟩⟩
  invFun d := ⟨d.2.val, ⟨d.1, d.2.property.1.symm,
    (real_inner_comm (Y d.1) (Y d.2.val)).trans d.2.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def contactRotateAt (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 8) :
    Equiv.Perm (ContactNeighbor Y c i) := by
  classical
  exact if hne : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c then
    (Classical.choice (contact_order_exists Y c i hY hc hne)).successor
  else Equiv.refl _

def contactRotate (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    Equiv.Perm (ContactDart Y c) where
  toFun d := ⟨d.1, contactRotateAt Y c hY hc d.1 d.2⟩
  invFun d := ⟨d.1, (contactRotateAt Y c hY hc d.1).symm d.2⟩
  left_inv d := by simp
  right_inv d := by simp

/-- Follow the edge, then take the immediately clockwise outgoing edge.
This is the boundary permutation for faces lying to the left of a walk. -/
def contactFaceNext (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    Equiv.Perm (ContactDart Y c) :=
  (contactReverse Y c).trans (contactRotate Y c hY hc).symm

@[simp] lemma contactFaceNext_base (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (d : ContactDart Y c) :
    (contactFaceNext Y c hY hc d).1 = d.2.val := rfl

theorem contactRotateAt_triple_pos (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (i : Fin 8) (j : ContactNeighbor Y c i) :
    0 < inner ℝ (crossVec (Y j) (Y (contactRotateAt Y c hY hc i j))) (Y i) := by
  classical
  have hne : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c := ⟨j, j.property⟩
  unfold contactRotateAt
  rw [dif_pos hne]
  exact (Classical.choice (contact_order_exists Y c i hY hc hne)).successor_triple_pos
    hY.1 hc hirr j

theorem contactRotateAt_angle_sum (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (i : Fin 8)
    (hne : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) :
    ∑ j : ContactNeighbor Y c i,
      contactAngle c (Y j) (Y (contactRotateAt Y c hY hc i j)) = 2 * Real.pi := by
  classical
  unfold contactRotateAt
  rw [dif_pos hne]
  let D := Classical.choice (contact_order_exists Y c i hY hc hne)
  change ∑ j : ContactNeighbor Y c i, contactAngle c (Y j) (Y (D.successor j)) = _
  rw [← Equiv.sum_comp D.labelEquiv]
  simpa only [D.successor_label, D.labelEquiv_val, ← D.gap_eq_contactAngle hY.1 hc hirr] using D.gap_sum

lemma contactFaceNext_ne_self (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (d : ContactDart Y c) : contactFaceNext Y c hY hc d ≠ d := by
  intro heq
  have hbase := congrArg Sigma.fst heq
  exact d.2.property.1 hbase

/-- Every corner of the boundary permutation has the strict, consistent
left-turn orientation required for a spherical face boundary. -/
theorem contactFaceNext_triple_pos (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (d : ContactDart Y c) :
    0 < inner ℝ (crossVec (Y d.1) (Y d.2.val)) (Y (contactFaceNext Y c hY hc d).2.val) := by
  let e := contactFaceNext Y c hY hc d
  have he : contactRotateAt Y c hY hc d.2.val e.2 = (contactReverse Y c d).2 := by
    change contactRotateAt Y c hY hc d.2.val
      ((contactRotateAt Y c hY hc d.2.val).symm (contactReverse Y c d).2) = _
    exact (contactRotateAt Y c hY hc d.2.val).apply_symm_apply _
  have h := contactRotateAt_triple_pos Y c hY hc hirr d.2.val e.2
  rw [he] at h
  change 0 < inner ℝ (crossVec (Y e.2.val) (Y d.1)) (Y d.2.val) at h
  rw [triple_cyclic] at h
  exact h

lemma contactFaceNext_no_backtrack (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (d : ContactDart Y c) :
    (contactFaceNext Y c hY hc d).2.val ≠ d.1 := by
  intro heq
  have h := contactFaceNext_triple_pos Y c hY hc hirr d
  rw [heq, crossVec_inner_left] at h
  exact (lt_irrefl 0) h

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.FiniteCycles =====================
section


noncomputable section
namespace SquareAntiprismVerification

lemma permutation_minimalPeriod_pos {α : Type*} [Finite α] (e : Equiv.Perm α) (x : α) :
    0 < Function.minimalPeriod e x := by
  apply Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos e)
  change (⇑e)^[orderOf e] x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- One full directed cycle of a finite permutation. Injectivity here is
of the permutation's elements, not of any projected graph vertices. -/
structure PermutationCycle {α : Type*} (e : Equiv.Perm α) where
  size : ℕ
  point : Fin (size + 1) → α
  injective : Function.Injective point
  step : ∀ i, e (point i) = point (i + 1)

theorem permutation_cycle_enumeration_exists {α : Type*} [Finite α] (e : Equiv.Perm α) (x : α) :
    ∃ C : PermutationCycle e, ∀ i, C.point i = (⇑e)^[i.val] x := by
  have hnpos := permutation_minimalPeriod_pos e x
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
  let point : Fin (n + 1) → α := fun i => (⇑e)^[i.val] x
  have hinj : Function.Injective point := by
    intro i j hij
    apply Fin.ext
    apply Function.iterate_injOn_Iio_minimalPeriod (f := e) (x := x)
    · simpa only [Set.mem_Iio, hn] using i.isLt
    · simpa only [Set.mem_Iio, hn] using j.isLt
    · exact hij
  have hstep (i : Fin (n + 1)) : e (point i) = point (i + 1) := by
    by_cases hi : i = Fin.last n
    · subst i
      have hp := Function.isPeriodicPt_minimalPeriod e x
      rw [hn] at hp
      rw [Fin.last_add_one]
      change e ((⇑e)^[n] x) = x
      change (⇑e)^[n + 1] x = x at hp
      simpa only [Function.iterate_succ_apply'] using hp
    · change e ((⇑e)^[i.val] x) = (⇑e)^[(i + 1).val] x
      rw [Fin.val_add_one, if_neg hi, Function.iterate_succ_apply']
  exact ⟨⟨n, point, hinj, hstep⟩, fun _ => rfl⟩

theorem permutation_cycle_exists {α : Type*} [Finite α] (e : Equiv.Perm α) (x : α) :
    ∃ C : PermutationCycle e, C.point 0 = x := by
  obtain ⟨C, hC⟩ := permutation_cycle_enumeration_exists e x
  exact ⟨C, hC 0⟩

namespace PermutationCycle

variable {α : Type*} {e : Equiv.Perm α}




end PermutationCycle

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactBoundary =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev ContactBoundaryCycle (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :=
  PermutationCycle (contactFaceNext Y c hY hc)

theorem contact_boundary_cycle_exists (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (d : ContactDart Y c) :
    ∃ C : ContactBoundaryCycle Y c hY hc, C.point 0 = d := by
  classical
  exact permutation_cycle_exists (contactFaceNext Y c hY hc) d

namespace ContactBoundaryCycle

variable {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}

def vertex (C : ContactBoundaryCycle Y c hY hc) (i : Fin (C.size + 1)) : Fin 8 := (C.point i).1

lemma vertex_next (C : ContactBoundaryCycle Y c hY hc) (i : Fin (C.size + 1)) :
    C.vertex (i + 1) = (C.point i).2.val :=
  (congrArg Sigma.fst (C.step i)).symm

lemma adjacent_ne (C : ContactBoundaryCycle Y c hY hc) (i : Fin (C.size + 1)) :
    C.vertex i ≠ C.vertex (i + 1) := by
  rw [C.vertex_next]
  exact (C.point i).2.property.1.symm

lemma contact (C : ContactBoundaryCycle Y c hY hc) (i : Fin (C.size + 1)) :
    inner ℝ (Y (C.vertex i)) (Y (C.vertex (i + 1))) = c := by
  rw [C.vertex_next]
  exact (C.point i).2.property.2

theorem strict_turn (C : ContactBoundaryCycle Y c hY hc) (hirr : PackingIrreducible c Y)
    (i : Fin (C.size + 1)) :
    0 < inner ℝ (crossVec (Y (C.vertex i)) (Y (C.vertex (i + 1))))
      (Y (C.vertex (i + 1 + 1))) := by
  have ht := contactFaceNext_triple_pos Y c hY hc hirr (C.point i)
  rw [C.step i] at ht
  rw [C.vertex_next (i + 1), C.vertex_next i]
  exact ht

lemma length_ge_three (C : ContactBoundaryCycle Y c hY hc) (hirr : PackingIrreducible c Y) :
    3 ≤ C.size + 1 := by
  by_contra h
  have hs : C.size ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with hzero | hone
  · have hi : (0 : Fin (C.size + 1)) + 1 = 0 := by
      apply Fin.ext
      simp [Fin.val_add_one, Fin.ext_iff, hzero]
    have hstep := C.step 0
    rw [hi] at hstep
    exact contactFaceNext_ne_self Y c hY hc (C.point 0) hstep
  · have hi : (0 : Fin (C.size + 1)) + 1 + 1 = 0 := by
      apply Fin.ext
      norm_num [Fin.val_add_one, Fin.ext_iff, hone]
    have hstep : contactFaceNext Y c hY hc (contactFaceNext Y c hY hc (C.point 0)) = C.point 0 := by
      rw [C.step, C.step, hi]
    have hbase := congrArg Sigma.fst hstep
    exact contactFaceNext_no_backtrack Y c hY hc hirr (C.point 0) hbase

end ContactBoundaryCycle

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalPolygon =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma cyclic_one_ne (n : ℕ) (i : Fin (n + 3)) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have hv := congrArg Fin.val h1
  norm_num at hv

lemma cyclic_two_ne (n : ℕ) (i : Fin (n + 3)) : i + 1 + 1 ≠ i := by
  intro h
  have hlast : (1 : Fin (n + 3)) ≠ Fin.last (n + 2) := by
    intro hlast
    have hval := congrArg Fin.val hlast
    norm_num at hval
  have hone : (1 : Fin (n + 3)) + 1 = 2 := by
    apply Fin.ext
    rw [Fin.val_add_one, if_neg hlast]
    norm_num [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
  have h2 : (2 : Fin (n + 3)) = 0 := by
    apply add_left_cancel (a := i)
    calc
      i + 2 = i + 1 + 1 := by rw [add_assoc, hone]
      _ = i := h
      _ = i + 0 := (add_zero i).symm
  have hv := congrArg Fin.val h2
  norm_num [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at hv

/-- A unit spherical polygon with every nonincident vertex strictly to
the left of each directed edge. This is a geometric condition, not an
assumption that arbitrary contact boundary cycles already satisfy it. -/
structure StrictSphericalPolygon (n : ℕ) where
  vertex : Fin (n + 3) → ℝ³
  unit : ∀ i, ‖vertex i‖ = 1
  support : ∀ i j, j ≠ i → j ≠ i + 1 →
    0 < inner ℝ (crossVec (vertex i) (vertex (i + 1))) (vertex j)

namespace StrictSphericalPolygon

variable {n : ℕ}

lemma turn_pos (Q : StrictSphericalPolygon n) (i : Fin (n + 3)) :
    0 < inner ℝ (crossVec (Q.vertex i) (Q.vertex (i + 1))) (Q.vertex (i + 1 + 1)) :=
  Q.support i (i + 1 + 1) (cyclic_two_ne n i) (cyclic_one_ne n (i + 1))

lemma edge_cross_ne_zero (Q : StrictSphericalPolygon n) (i : Fin (n + 3)) :
    crossVec (Q.vertex i) (Q.vertex (i + 1)) ≠ 0 := by
  intro h
  have hp := Q.turn_pos i
  rw [h, inner_zero_left] at hp
  exact (lt_irrefl 0) hp

def normal (Q : StrictSphericalPolygon n) (i : Fin (n + 3)) : ℝ³ :=
  sphereEdgeNormal (Q.vertex i) (Q.vertex (i + 1))

lemma normal_unit (Q : StrictSphericalPolygon n) (i : Fin (n + 3)) : ‖Q.normal i‖ = 1 :=
  sphereEdgeNormal_unit _ _ (Q.edge_cross_ne_zero i)

lemma normal_vertex_pos (Q : StrictSphericalPolygon n) (i j : Fin (n + 3))
    (hji : j ≠ i) (hjnext : j ≠ i + 1) : 0 < inner ℝ (Q.normal i) (Q.vertex j) := by
  simp only [normal, sphereEdgeNormal, inner_smul_left, starRingEnd_apply, star_trivial]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (Q.edge_cross_ne_zero i))) (Q.support i j hji hjnext)











def pole (Q : StrictSphericalPolygon n) : ℝ³ := ∑ i, Q.normal i






















def turnWeight (Q : StrictSphericalPolygon n) (i : Fin (n + 3)) : ℝ :=
  ‖crossVec (Q.vertex i) (Q.vertex (i + 1))‖⁻¹ *
    (‖crossVec (Q.vertex (i + 1)) (Q.vertex (i + 1 + 1))‖⁻¹ *
      inner ℝ (crossVec (Q.vertex i) (Q.vertex (i + 1))) (Q.vertex (i + 1 + 1)))

lemma turnWeight_pos (Q : StrictSphericalPolygon n) (i : Fin (n + 3)) : 0 < Q.turnWeight i :=
  mul_pos (inv_pos.mpr (norm_pos_iff.mpr (Q.edge_cross_ne_zero i)))
    (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (Q.edge_cross_ne_zero (i + 1)))) (Q.turn_pos i))

lemma cross_normals (Q : StrictSphericalPolygon n) (i : Fin (n + 3)) :
    crossVec (Q.normal i) (Q.normal (i + 1)) = Q.turnWeight i • Q.vertex (i + 1) := by
  simp only [normal, sphereEdgeNormal, crossVec_smul_left, crossVec_smul_right,
    cross_cross_cyclic, smul_smul, turnWeight]
  congr 1
  ring

/-- The polar is constructed from the directed unit edge normals. -/
def polar (Q : StrictSphericalPolygon n) : StrictSphericalPolygon n where
  vertex := Q.normal
  unit := Q.normal_unit
  support i j hji hjnext := by
    rw [Q.cross_normals]
    simp only [inner_smul_left, starRingEnd_apply, star_trivial]
    apply mul_pos (Q.turnWeight_pos i)
    rw [real_inner_comm (Q.normal j) (Q.vertex (i + 1))]
    exact Q.normal_vertex_pos j (i + 1) hjnext.symm
      (fun heq => hji (add_right_cancel heq).symm)

lemma polar_normal (Q : StrictSphericalPolygon n) (i : Fin (n + 3)) :
    Q.polar.normal i = Q.vertex (i + 1) := by
  change ‖crossVec (Q.normal i) (Q.normal (i + 1))‖⁻¹ •
    crossVec (Q.normal i) (Q.normal (i + 1)) = _
  rw [Q.cross_normals]
  simp [norm_smul, abs_of_pos (Q.turnWeight_pos i), Q.unit,
    smul_smul, (Q.turnWeight_pos i).ne']

def angle (Q : StrictSphericalPolygon n) (i : Fin (n + 3)) : ℝ :=
  sphereVertexAngle (Q.vertex i) (Q.vertex (i + 1)) (Q.vertex (i - 1))

def perimeter (Q : StrictSphericalPolygon n) : ℝ :=
  ∑ i, sphereAngle (Q.vertex i) (Q.vertex (i + 1))

theorem polar_angle (Q : StrictSphericalPolygon n) (i : Fin (n + 3)) :
    Q.polar.angle i = Real.pi - sphereAngle (Q.vertex i) (Q.vertex (i + 1)) := by
  have hprev : sphereEdgeNormal (Q.normal (i - 1)) (Q.normal i) = Q.vertex i := by
    simpa only [normal, polar, sub_add_cancel] using Q.polar_normal (i - 1)
  have hnext : sphereEdgeNormal (Q.normal i) (Q.normal (i + 1)) = Q.vertex (i + 1) :=
    Q.polar_normal i
  have h := vertex_angle_polar_identity (Q.normal i) (Q.normal (i + 1)) (Q.normal (i - 1))
    (Q.normal_unit i)
  rw [hprev, hnext] at h
  change sphereVertexAngle (Q.normal i) (Q.normal (i + 1)) (Q.normal (i - 1)) = _
  linarith

/-- The polar-excess calculation that yields the perimeter bound. The
positive-excess hypothesis still has to be supplied by triangulation. -/
theorem perimeter_lt_of_polar_excess (Q : StrictSphericalPolygon n)
    (hexcess : ((n : ℝ) + 1) * Real.pi < ∑ i, Q.polar.angle i) :
    Q.perimeter < 2 * Real.pi := by
  simp only [Q.polar_angle, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hexcess
  push_cast at hexcess
  change _ < _ - Q.perimeter at hexcess
  nlinarith

end StrictSphericalPolygon

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.TangentAngles =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma planar_rotation_unit (a b x y : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1) :
    (a * x + b * y) ^ 2 + (a * y - b * x) ^ 2 = 1 := by
  calc
    _ = (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = 1 := by rw [hab, hxy, one_mul]

lemma planar_rotation_dot (a b x y u v : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (a * x + b * y) * (a * u + b * v) +
      (a * y - b * x) * (a * v - b * u) = x * u + y * v := by
  linear_combination (x * u + y * v) * hab

lemma planar_rotation_det (a b x y u v : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (a * x + b * y) * (a * v - b * u) -
      (a * y - b * x) * (a * u + b * v) = x * v - y * u := by
  linear_combination (x * v - y * u) * hab

theorem upper_circle_angle_add (x y u v : ℝ)
    (hxy : x ^ 2 + y ^ 2 = 1) (huv : u ^ 2 + v ^ 2 = 1)
    (hy : 0 < y) (hv : 0 < v) (hdet : 0 < x * v - y * u) :
    Real.arccos x + Real.arccos (x * u + y * v) = Real.arccos u := by
  have hphase1 : circlePhase x y = Real.arccos x := by simp [circlePhase, hy.le]
  have hphase2 : circlePhase u v = Real.arccos u := by simp [circlePhase, hv.le]
  have hs1 := circlePhase_sin x y hxy
  have hc1 := circlePhase_cos x y hxy
  have hs2 := circlePhase_sin u v huv
  have hc2 := circlePhase_cos u v huv
  rw [hphase1] at hs1 hc1
  rw [hphase2] at hs2 hc2
  have hsin : 0 < Real.sin (Real.arccos u - Real.arccos x) := by
    rw [Real.sin_sub, hs2, hc1, hc2, hs1]
    nlinarith
  have hdelta : 0 < Real.arccos u - Real.arccos x := by
    by_contra hn
    have hs := Real.sin_nonneg_of_mem_Icc
      (show -(Real.arccos u - Real.arccos x) ∈ Set.Icc (0 : ℝ) Real.pi from
        ⟨by linarith, by linarith [Real.arccos_nonneg u, Real.arccos_le_pi x]⟩)
    rw [Real.sin_neg] at hs
    linarith
  have hle : Real.arccos u - Real.arccos x ≤ Real.pi := by
    linarith [Real.arccos_le_pi u, Real.arccos_nonneg x]
  have hcos : x * u + y * v = Real.cos (Real.arccos u - Real.arccos x) := by
    rw [Real.cos_sub, hc1, hc2, hs1, hs2]
    ring
  rw [hcos, Real.arccos_cos hdelta.le hle]
  ring

lemma tangent_inner_coordinates (p v w : ℝ³) (hp : ‖p‖ = 1)
    (hpv : inner ℝ p v = 0) (hpw : inner ℝ p w = 0) :
    inner ℝ v w = tangentCircleAlign p v 0 * tangentCircleAlign p w 0 +
      tangentCircleAlign p v 1 * tangentCircleAlign p w 1 := by
  rw [← (tangentCircleAlign p).inner_map_map v w, inner_coordinate_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change tangentCircleAlign p v 0 * tangentCircleAlign p w 0 +
    (tangentCircleAlign p v 1 * tangentCircleAlign p w 1 +
      tangentCircleAlign p v 2 * tangentCircleAlign p w 2) = _
  rw [tangentCircleAlign_last p v hp hpv, zero_mul, add_zero]

lemma tangent_triple_coordinates (p v w : ℝ³) (hp : ‖p‖ = 1) :
    inner ℝ (crossVec v w) p = tangentCircleAlign p v 0 * tangentCircleAlign p w 1 -
      tangentCircleAlign p v 1 * tangentCircleAlign p w 0 := by
  rw [← (tangentCircleAlign p).inner_map_map (crossVec v w) p,
    ← tangentCircleAlign_cross, tangentCircleAlign_pole p hp,
    real_inner_comm circleNorth, circleNorth_inner]
  rfl

/-- Exact additivity of the smaller angles when three unit tangent rays
occur in this order within one open semicircle. -/
theorem tangent_angle_add (p a b d : ℝ³) (hp : ‖p‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1)
    (hpa : inner ℝ p a = 0) (hpb : inner ℝ p b = 0) (hpd : inner ℝ p d = 0)
    (hab : 0 < inner ℝ (crossVec a b) p)
    (hbd : 0 < inner ℝ (crossVec b d) p)
    (had : 0 < inner ℝ (crossVec a d) p) :
    sphereAngle a b + sphereAngle b d = sphereAngle a d := by
  let A := tangentCircleAlign p a
  let B := tangentCircleAlign p b
  let D := tangentCircleAlign p d
  have hA : A 0 ^ 2 + A 1 ^ 2 = 1 := tangentCircleAlign_planar_unit p a hp ha hpa
  have hB : B 0 ^ 2 + B 1 ^ 2 = 1 := tangentCircleAlign_planar_unit p b hp hb hpb
  have hD : D 0 ^ 2 + D 1 ^ 2 = 1 := tangentCircleAlign_planar_unit p d hp hd hpd
  have hab' : 0 < A 0 * B 1 - A 1 * B 0 := by
    simpa only [tangent_triple_coordinates p a b hp] using hab
  have had' : 0 < A 0 * D 1 - A 1 * D 0 := by
    simpa only [tangent_triple_coordinates p a d hp] using had
  have hbd' : 0 < B 0 * D 1 - B 1 * D 0 := by
    simpa only [tangent_triple_coordinates p b d hp] using hbd
  have hrot := planar_rotation_det (A 0) (A 1) (B 0) (B 1) (D 0) (D 1) hA
  have hadd := upper_circle_angle_add
    (A 0 * B 0 + A 1 * B 1) (A 0 * B 1 - A 1 * B 0)
    (A 0 * D 0 + A 1 * D 1) (A 0 * D 1 - A 1 * D 0)
    (planar_rotation_unit _ _ _ _ hA hB) (planar_rotation_unit _ _ _ _ hA hD)
    hab' had' (by rw [hrot]; exact hbd')
  rw [planar_rotation_dot _ _ _ _ _ _ hA] at hadd
  simpa only [sphereAngle, tangent_inner_coordinates p a b hp hpa hpb,
    tangent_inner_coordinates p b d hp hpb hpd, tangent_inner_coordinates p a d hp hpa hpd] using hadd

lemma sphereTangent_triple (p q r : ℝ³) :
    inner ℝ (crossVec (sphereTangent p q) (sphereTangent p r)) p =
      ‖crossVec p r‖⁻¹ * (‖crossVec p q‖⁻¹ * inner ℝ (crossVec q r) p) := by
  simp only [sphereTangent, crossVec_smul_left, crossVec_smul_right,
    inner_smul_left, starRingEnd_apply, star_trivial, cross_projection_triple]

lemma sphereTangent_triple_pos (p q r : ℝ³)
    (htriple : 0 < inner ℝ (crossVec p q) r) :
    0 < inner ℝ (crossVec (sphereTangent p q) (sphereTangent p r)) p := by
  obtain ⟨hpq, _, hrp⟩ := triple_nonzero_cross p q r htriple.ne'
  have hpr : crossVec p r ≠ 0 := by
    intro h
    apply hrp
    rw [crossVec_swap, h, neg_zero]
  rw [sphereTangent_triple]
  apply mul_pos (inv_pos.mpr (norm_pos_iff.mpr hpr))
  apply mul_pos (inv_pos.mpr (norm_pos_iff.mpr hpq))
  rwa [← triple_cyclic]

/-- Splitting a spherical corner by a ray strictly between its two
boundary rays adds the actual, smaller vertex angles. -/
theorem sphereVertexAngle_add (p a b d : ℝ³)
    (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1)
    (hab : 0 < inner ℝ (crossVec p a) b)
    (hbd : 0 < inner ℝ (crossVec p b) d)
    (had : 0 < inner ℝ (crossVec p a) d) :
    sphereVertexAngle p a b + sphereVertexAngle p b d = sphereVertexAngle p a d := by
  have hpa := (triple_nonzero_cross p a b hab.ne').1
  have hpb := (triple_nonzero_cross p b d hbd.ne').1
  have hpd : crossVec p d ≠ 0 := by
    intro h
    have hdp := (triple_nonzero_cross p a d had.ne').2.2
    apply hdp
    rw [crossVec_swap, h, neg_zero]
  exact tangent_angle_add p _ _ _ hp
    (sphereTangent_unit p a hp ha hpa) (sphereTangent_unit p b hp hb hpb)
    (sphereTangent_unit p d hp hd hpd)
    (sphereTangent_perp p a hp) (sphereTangent_perp p b hp) (sphereTangent_perp p d hp)
    (sphereTangent_triple_pos p a b hab) (sphereTangent_triple_pos p b d hbd)
    (sphereTangent_triple_pos p a d had)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.TangentWedge =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma tangent_triple_circle (p a b : ℝ³) (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hpa : inner ℝ p a = 0) (hpb : inner ℝ p b = 0) :
    inner ℝ a b ^ 2 + inner ℝ (crossVec a b) p ^ 2 = 1 := by
  rw [tangent_inner_coordinates p a b hp hpa hpb, tangent_triple_coordinates p a b hp]
  exact planar_rotation_unit _ _ _ _
    (tangentCircleAlign_planar_unit p a hp ha hpa) (tangentCircleAlign_planar_unit p b hp hb hpb)









lemma tangent_angle_mem_Ioo (p a b : ℝ³) (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hpa : inner ℝ p a = 0) (hpb : inner ℝ p b = 0)
    (hab : 0 < inner ℝ (crossVec a b) p) : sphereAngle a b ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hcircle := tangent_triple_circle p a b hp ha hb hpa hpb
  have hsq := sq_pos_of_pos hab
  have hlow : -1 < inner ℝ a b := by nlinarith
  have hhigh : inner ℝ a b < 1 := by nlinarith
  exact ⟨Real.arccos_pos.mpr hhigh, Real.arccos_lt_pi.mpr hlow⟩


























lemma sphereVertexAngle_pos (p a b : ℝ³) (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : 0 < inner ℝ (crossVec p a) b) : 0 < sphereVertexAngle p a b := by
  obtain ⟨hpa, _, hbp⟩ := triple_nonzero_cross p a b hab.ne'
  have hpb : crossVec p b ≠ 0 := by
    intro h
    apply hbp
    rw [crossVec_swap, h, neg_zero]
  exact (tangent_angle_mem_Ioo p _ _ hp
    (sphereTangent_unit p a hp ha hpa) (sphereTangent_unit p b hp hb hpb)
    (sphereTangent_perp p a hp) (sphereTangent_perp p b hp)
    (sphereTangent_triple_pos p a b hab)).1




























end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalFan =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace StrictSphericalPolygon

variable {n : ℕ}

def fanAngle (Q : StrictSphericalPolygon n) (j : Fin (n + 2)) : ℝ :=
  sphereVertexAngle (Q.vertex 0) (Q.vertex 1) (Q.vertex j.succ)

lemma fanAngle_zero (Q : StrictSphericalPolygon n) : Q.fanAngle 0 = 0 := by
  have ht := sphereTangent_unit (Q.vertex 0) (Q.vertex 1) (Q.unit 0) (Q.unit 1)
    (Q.edge_cross_ne_zero 0)
  change Real.arccos (inner ℝ (sphereTangent (Q.vertex 0) (Q.vertex 1))
    (sphereTangent (Q.vertex 0) (Q.vertex 1))) = 0
  simp [ht]

lemma fan_support (Q : StrictSphericalPolygon n) (j : Fin (n + 2)) (hj : j ≠ 0) :
    0 < inner ℝ (crossVec (Q.vertex 0) (Q.vertex 1)) (Q.vertex j.succ) := by
  apply Q.support 0 j.succ (Fin.succ_ne_zero j)
  intro heq
  apply hj
  apply Fin.ext
  have hv := congrArg Fin.val heq
  norm_num at hv ⊢
  omega

lemma fan_successor_index (j : Fin (n + 1)) :
    j.castSucc.succ + 1 = j.succ.succ := by
  apply Fin.ext
  rw [Fin.val_add_one]
  split_ifs with h
  · have hv := congrArg Fin.val h
    simp at hv
    omega
  · simp






































end StrictSphericalPolygon

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PolygonExcess =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)




lemma fin_sum_successive_differences {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  have hleft := Fin.sum_univ_succ f
  have hright := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  linarith

namespace StrictSphericalPolygon

variable {n : ℕ}

def fanCornerA (Q : StrictSphericalPolygon n) (i : Fin (n + 1)) : ℝ :=
  sphereVertexAngle (Q.vertex 0) (Q.vertex i.castSucc.succ) (Q.vertex i.succ.succ)

def fanCornerB (Q : StrictSphericalPolygon n) (i : Fin (n + 1)) : ℝ :=
  sphereVertexAngle (Q.vertex i.castSucc.succ) (Q.vertex i.succ.succ) (Q.vertex 0)

def fanCornerC (Q : StrictSphericalPolygon n) (i : Fin (n + 1)) : ℝ :=
  sphereVertexAngle (Q.vertex i.succ.succ) (Q.vertex 0) (Q.vertex i.castSucc.succ)

lemma fan_triangle_positive (Q : StrictSphericalPolygon n) (i : Fin (n + 1)) :
    Real.pi < Q.fanCornerA i + Q.fanCornerB i + Q.fanCornerC i := by
  have htriple := Q.support i.castSucc.succ 0 (Fin.succ_ne_zero i.castSucc).symm
    (by rw [fan_successor_index]; exact (Fin.succ_ne_zero i.succ).symm)
  rw [fan_successor_index, triple_cyclic, triple_cyclic] at htriple
  exact spherical_triangle_excess_positive _ _ _ (Q.unit 0) (Q.unit _) (Q.unit _) htriple.ne'

lemma fanCornerA_difference (Q : StrictSphericalPolygon n) (i : Fin (n + 1)) :
    Q.fanCornerA i = Q.fanAngle i.succ - Q.fanAngle i.castSucc := by
  by_cases hi : i = 0
  · subst i
    change Q.fanAngle (Fin.succ 0) = Q.fanAngle (Fin.succ 0) - Q.fanAngle 0
    rw [Q.fanAngle_zero, sub_zero]
  · have hleft : i.castSucc ≠ 0 := by
      intro h
      apply hi
      apply Fin.ext
      exact congrArg (fun k : Fin (n + 2) => k.val) h
    have hside := Q.support i.castSucc.succ 0 (Fin.succ_ne_zero i.castSucc).symm
      (by rw [fan_successor_index]; exact (Fin.succ_ne_zero i.succ).symm)
    rw [fan_successor_index, triple_cyclic, triple_cyclic] at hside
    have hadd := sphereVertexAngle_add (Q.vertex 0) (Q.vertex 1)
      (Q.vertex i.castSucc.succ) (Q.vertex i.succ.succ)
      (Q.unit 0) (Q.unit 1) (Q.unit _) (Q.unit _)
      (Q.fan_support i.castSucc hleft) hside (Q.fan_support i.succ (Fin.succ_ne_zero i))
    change Q.fanAngle i.castSucc + Q.fanCornerA i = Q.fanAngle i.succ at hadd
    linarith

lemma sum_fanCornerA (Q : StrictSphericalPolygon n) : ∑ i, Q.fanCornerA i = Q.angle 0 := by
  simp only [Q.fanCornerA_difference]
  rw [fin_sum_successive_differences, Q.fanAngle_zero, sub_zero]
  have hlast : (0 : Fin (n + 3)) - 1 = Fin.last (n + 2) :=
    (eq_sub_iff_add_eq.mpr (Fin.last_add_one (n + 2))).symm
  simp only [fanAngle, angle, hlast]
  rfl

lemma fanCornerB_first (Q : StrictSphericalPolygon n) : Q.fanCornerB 0 = Q.angle 1 := by
  have hnext : (1 : Fin (n + 3)) + 1 = 2 := by
    exact fan_successor_index (0 : Fin (n + 1))
  simp only [fanCornerB, angle, hnext, sub_self]
  rfl

lemma fanCornerC_last (Q : StrictSphericalPolygon n) :
    Q.fanCornerC (Fin.last n) = Q.angle (Fin.last (n + 2)) := by
  have hprev : (Fin.last (n + 2) : Fin (n + 3)) - 1 = (Fin.last n).castSucc.succ := by
    apply (eq_sub_iff_add_eq.mpr ?_).symm
    exact fan_successor_index (Fin.last n)
  simp only [fanCornerC, angle, Fin.last_add_one, hprev]
  rfl

lemma fan_middle_corner (Q : StrictSphericalPolygon n) (i : Fin n) :
    Q.fanCornerB i.succ + Q.fanCornerC i.castSucc = Q.angle i.castSucc.succ.succ := by
  let a : Fin (n + 3) := i.castSucc.castSucc.succ
  let b : Fin (n + 3) := i.castSucc.succ.succ
  let d : Fin (n + 3) := i.succ.succ.succ
  have hab : a + 1 = b := fan_successor_index i.castSucc
  have hbd : b + 1 = d := fan_successor_index i.succ
  have ha0 : a ≠ 0 := Fin.succ_ne_zero _
  have hb0 : b ≠ 0 := Fin.succ_ne_zero _
  have hd0 : d ≠ 0 := Fin.succ_ne_zero _
  have habne : a ≠ b := by rw [← hab]; exact (cyclic_one_ne n a).symm
  have hadne : a ≠ d := by rw [← hbd, ← hab]; exact (cyclic_two_ne n a).symm
  have hba := Q.support a 0 ha0.symm (by rw [hab]; exact hb0.symm)
  rw [hab, triple_cyclic] at hba
  have hbd0 := Q.support b 0 hb0.symm (by rw [hbd]; exact hd0.symm)
  rw [hbd] at hbd0
  have hbda := Q.support b a habne (by rw [hbd]; exact hadne)
  rw [hbd] at hbda
  have hadd := sphereVertexAngle_add (Q.vertex b) (Q.vertex d) (Q.vertex 0) (Q.vertex a)
    (Q.unit b) (Q.unit d) (Q.unit 0) (Q.unit a) hbd0 hba hbda
  have hbprev : b - 1 = a := (eq_sub_iff_add_eq.mpr hab).symm
  change sphereVertexAngle (Q.vertex b) (Q.vertex d) (Q.vertex 0) +
    sphereVertexAngle (Q.vertex b) (Q.vertex 0) (Q.vertex a) = Q.angle b
  rw [angle, hbd, hbprev]
  exact hadd

theorem sum_fan_corners (Q : StrictSphericalPolygon n) :
    ∑ i, (Q.fanCornerA i + Q.fanCornerB i + Q.fanCornerC i) = ∑ i, Q.angle i := by
  have hA := Q.sum_fanCornerA
  have hB := Fin.sum_univ_succ Q.fanCornerB
  have hC := Fin.sum_univ_castSucc Q.fanCornerC
  rw [Q.fanCornerB_first] at hB
  rw [Q.fanCornerC_last] at hC
  have hmiddle : ∑ i : Fin n, (Q.fanCornerB i.succ + Q.fanCornerC i.castSucc) =
      ∑ i : Fin n, Q.angle i.castSucc.succ.succ := by
    apply Finset.sum_congr rfl
    intro i _
    exact Q.fan_middle_corner i
  rw [Finset.sum_add_distrib] at hmiddle
  have hP1 := Fin.sum_univ_succ Q.angle
  have hP2 := Fin.sum_univ_succ (fun i : Fin (n + 2) => Q.angle i.succ)
  have hP3 := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => Q.angle i.succ.succ)
  change ∑ i : Fin (n + 2), Q.angle i.succ = Q.angle 1 +
    ∑ i : Fin (n + 1), Q.angle i.succ.succ at hP2
  change ∑ i : Fin (n + 1), Q.angle i.succ.succ =
    (∑ i : Fin n, Q.angle i.castSucc.succ.succ) + Q.angle (Fin.last (n + 2)) at hP3
  simp only [Finset.sum_add_distrib]
  linarith

/-- Positive spherical excess, obtained by adding the actual angles of
the fan triangles. No spherical area measure is assumed here. -/
theorem positive_excess (Q : StrictSphericalPolygon n) :
    ((n : ℝ) + 1) * Real.pi < ∑ i, Q.angle i := by
  have h : (∑ _i : Fin (n + 1), Real.pi) <
      ∑ i, (Q.fanCornerA i + Q.fanCornerB i + Q.fanCornerC i) :=
    Finset.sum_lt_sum (fun i _ => (Q.fan_triangle_positive i).le)
      ⟨0, Finset.mem_univ _, Q.fan_triangle_positive 0⟩
  simpa only [Q.sum_fan_corners, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h

theorem perimeter_lt_two_pi (Q : StrictSphericalPolygon n) : Q.perimeter < 2 * Real.pi :=
  Q.perimeter_lt_of_polar_excess Q.polar.positive_excess

end StrictSphericalPolygon

lemma packing_edge_angle_gt (c : ℝ) (hc : 0 < c) (hcupper : c ≤ aInf) :
    2 * Real.pi / 5 < Real.arccos c := by
  have ha : aInf < 2 / 7 := by nlinarith [aInf_quadratic, aInf_mem_Ioo.1]
  have hs : (15 : ℝ) / 7 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg (5 : ℝ)]
  have hcos : 2 / 7 < Real.cos (2 * Real.pi / 5) := by
    rw [cos_two_pi_fifths]
    linarith
  have hc1 : c < 1 := hcupper.trans_lt aInf_mem_Ioo.2
  have hcosc := Real.cos_arccos (show -1 ≤ c by linarith) hc1.le
  by_contra h
  have hle : Real.arccos c ≤ 2 * Real.pi / 5 := le_of_not_gt h
  have hanti := Real.strictAntiOn_cos.antitoneOn
    (show Real.arccos c ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (show 2 * Real.pi / 5 ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) hle
  rw [hcosc] at hanti
  linarith

theorem contact_polygon_three_or_four {n : ℕ} (Q : StrictSphericalPolygon n) (c : ℝ)
    (hc : 0 < c) (hcupper : c ≤ aInf)
    (hcontact : ∀ i, inner ℝ (Q.vertex i) (Q.vertex (i + 1)) = c) :
    n + 3 = 3 ∨ n + 3 = 4 := by
  have hperim := Q.perimeter_lt_two_pi
  simp only [StrictSphericalPolygon.perimeter, sphereAngle, hcontact,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hperim
  have hangle := packing_edge_angle_gt c hc hcupper
  have hn : ((n + 3 : ℕ) : ℝ) < 5 := by
    have hapos : 0 < Real.arccos c := by linarith [Real.pi_pos]
    nlinarith
  have hn' : n + 3 < 5 := by exact_mod_cast hn
  omega

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.CircleGapInterior =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification

def positiveCircleDifference (a b : ℝ) : ℝ := b - a + if b < a then 2 * Real.pi else 0

lemma positiveCircleDifference_range (a b : ℝ)
    (ha : a ∈ Set.Ioc (-Real.pi) Real.pi) (hb : b ∈ Set.Ioc (-Real.pi) Real.pi) :
    positiveCircleDifference a b ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  unfold positiveCircleDifference
  split_ifs with h <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, Real.pi_pos]

lemma positiveCircleDifference_sin (a b : ℝ) :
    Real.sin (positiveCircleDifference a b) = Real.sin (b - a) := by
  unfold positiveCircleDifference
  split_ifs
  · exact Real.sin_add_two_pi _
  · rw [add_zero]

lemma positiveCircleDifference_cos (a b : ℝ) :
    Real.cos (positiveCircleDifference a b) = Real.cos (a - b) := by
  unfold positiveCircleDifference
  split_ifs
  · rw [Real.cos_add_two_pi]
    simp only [Real.cos_sub]
    ring
  · rw [add_zero]
    simp only [Real.cos_sub]
    ring

lemma arccos_positiveCircleDifference (a b : ℝ)
    (ha : a ∈ Set.Ioc (-Real.pi) Real.pi) (hb : b ∈ Set.Ioc (-Real.pi) Real.pi)
    (hsin : 0 < Real.sin (b - a)) :
    Real.arccos (Real.cos (a - b)) = positiveCircleDifference a b := by
  have hrange := positiveCircleDifference_range a b ha hb
  have hpos : 0 < Real.sin (positiveCircleDifference a b) := by
    rwa [positiveCircleDifference_sin]
  have hlt : positiveCircleDifference a b < Real.pi := by
    by_contra h
    have hnonneg := Real.sin_nonneg_of_mem_Icc
      (show positiveCircleDifference a b - Real.pi ∈ Set.Icc (0 : ℝ) Real.pi from
        ⟨by linarith, by linarith [hrange.2]⟩)
    rw [Real.sin_sub, Real.cos_pi, Real.sin_pi] at hnonneg
    nlinarith
  rw [← positiveCircleDifference_cos, Real.arccos_cos hrange.1 hlt.le]

theorem circleGap_le_positiveDifference {n : ℕ} (θ : Fin (n + 1) → ℝ)
    (hmono : StrictMono θ) (hrange : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi)
    (i j : Fin (n + 1)) (hji : j ≠ i) :
    circleGap θ i ≤ positiveCircleDifference (θ i) (θ j) := by
  by_cases hi : i = Fin.last n
  · subst i
    have hjlt : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) hji
    have hjθ : θ j < θ (Fin.last n) := hmono hjlt
    have hlo : θ 0 ≤ θ j := hmono.monotone (Fin.zero_le j)
    simp only [circleGap, Fin.last_add_one, ↓reduceIte, positiveCircleDifference, if_pos hjθ]
    linarith
  · simp only [circleGap, if_neg hi, add_zero]
    by_cases hji' : j < i
    · have hjθ := hmono hji'
      simp only [positiveCircleDifference, if_pos hjθ]
      linarith [(hrange j).1, (hrange (i + 1)).2]
    · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hji') (Ne.symm hji)
      have hnext : i + 1 ≤ j := by
        apply Fin.le_def.mpr
        rw [Fin.val_add_one, if_neg hi]
        exact Nat.succ_le_of_lt (Fin.lt_def.mp hij)
      have hle := hmono.monotone hnext
      have hjθ : ¬ θ j < θ i := not_lt_of_ge (hmono hij).le
      simp only [positiveCircleDifference, if_neg hjθ, add_zero]
      linarith

theorem circleGap_le_angle_of_positive_sin {n : ℕ} (θ : Fin (n + 1) → ℝ)
    (hmono : StrictMono θ) (hrange : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi)
    (i j : Fin (n + 1)) (hji : j ≠ i) (hsin : 0 < Real.sin (θ j - θ i)) :
    circleGap θ i ≤ Real.arccos (Real.cos (θ i - θ j)) := by
  rw [arccos_positiveCircleDifference (θ i) (θ j) (hrange i) (hrange j) hsin]
  exact circleGap_le_positiveDifference θ hmono hrange i j hji




































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactSector =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ContactOrderData

variable {Y : Fin 8 → ℝ³} {c : ℝ} {i : Fin 8}

theorem gap_le_angle (D : ContactOrderData Y c i) (hY : ∀ j, ‖Y j‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (u v : Fin (D.size + 1))
    (htriple : 0 < inner ℝ (crossVec (Y (D.label u)) (Y (D.label v))) (Y i)) :
    D.gap u ≤ contactAngle c (Y (D.label u)) (Y (D.label v)) := by
  have ht := contactPhase_triple (Y i) (Y (D.label u)) (Y (D.label v)) c
    (hY i) (hY _) (hY _) hc (D.contact u).2 (D.contact v).2
  have hsin : 0 < Real.sin (D.phase v - D.phase u) := by
    rw [ht] at htriple
    by_contra h
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (norm_nonneg (crossVec (Y i) (Y (D.label u))))
        (norm_nonneg (crossVec (Y i) (Y (D.label v))))) (le_of_not_gt h)
    exact (not_lt_of_ge hnonpos) htriple
  have hvu : v ≠ u := by
    intro h
    subst v
    simp at hsin
  rw [contactPhase_angle (Y i) _ _ c (hY i) (hY _) (hY _) hc (D.contact u).2 (D.contact v).2]
  exact circleGap_le_angle_of_positive_sin D.phase D.increasing (D.phase_range hY hc) u v hvu hsin

theorem successor_minimal_angle (D : ContactOrderData Y c i) (hY : ∀ j, ‖Y j‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hirr : PackingIrreducible c Y)
    (q k : ContactNeighbor Y c i)
    (htriple : 0 < inner ℝ (crossVec (Y q) (Y k)) (Y i)) :
    contactAngle c (Y q) (Y (D.successor q)) ≤ contactAngle c (Y q) (Y k) := by
  obtain ⟨u, rfl⟩ := D.labelEquiv.surjective q
  obtain ⟨v, rfl⟩ := D.labelEquiv.surjective k
  simp only [D.successor_label, D.labelEquiv_val]
  rw [← D.gap_eq_contactAngle hY hc hirr u]
  exact D.gap_le_angle hY hc u v htriple

end ContactOrderData

theorem contactRotateAt_minimal_angle (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (i : Fin 8) (q k : ContactNeighbor Y c i)
    (htriple : 0 < inner ℝ (crossVec (Y q) (Y k)) (Y i)) :
    contactAngle c (Y q) (Y (contactRotateAt Y c hY hc i q)) ≤ contactAngle c (Y q) (Y k) := by
  classical
  have hne : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c := ⟨q, q.property⟩
  unfold contactRotateAt
  rw [dif_pos hne]
  exact (Classical.choice (contact_order_exists Y c i hY hc hne)).successor_minimal_angle
    hY.1 hc hirr q k htriple

/-- A boundary corner cannot skip an actual contact ray in its interior. -/
theorem contactFaceNext_no_interior_contact (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (d : ContactDart Y c) (k : ContactNeighbor Y c d.2.val)
    (htriple : 0 < inner ℝ (crossVec (Y (contactFaceNext Y c hY hc d).2.val) (Y k)) (Y d.2.val)) :
    ¬ contactAngle c (Y (contactFaceNext Y c hY hc d).2.val) (Y k) <
      contactAngle c (Y (contactFaceNext Y c hY hc d).2.val) (Y d.1) := by
  let e := contactFaceNext Y c hY hc d
  have he : contactRotateAt Y c hY hc d.2.val e.2 = (contactReverse Y c d).2 := by
    change contactRotateAt Y c hY hc d.2.val
      ((contactRotateAt Y c hY hc d.2.val).symm (contactReverse Y c d).2) = _
    exact (contactRotateAt Y c hY hc d.2.val).apply_symm_apply _
  have h := contactRotateAt_minimal_angle Y c hY hc hirr d.2.val e.2 k htriple
  rw [he] at h
  exact not_lt_of_ge h

theorem contact_corner_interior_strict (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (d : ContactDart Y c) (k : Fin 8)
    (hleft : 0 < inner ℝ (crossVec (Y d.2.val) (Y (contactFaceNext Y c hY hc d).2.val)) (Y k))
    (hright : 0 < inner ℝ (crossVec (Y d.2.val) (Y k)) (Y d.1)) :
    inner ℝ (Y d.2.val) (Y k) < c := by
  let e := contactFaceNext Y c hY hc d
  have hkp : k ≠ d.2.val := by
    intro heq
    rw [heq, crossVec_inner_left] at hleft
    exact (lt_irrefl 0) hleft
  have hle := hbound d.2.val k hkp.symm
  by_contra hnot
  have hpk : inner ℝ (Y d.2.val) (Y k) = c := le_antisymm hle (le_of_not_gt hnot)
  have hpq : inner ℝ (Y d.2.val) (Y e.2.val) = c := e.2.property.2
  have hpr : inner ℝ (Y d.2.val) (Y d.1) = c :=
    (real_inner_comm (Y d.1) (Y d.2.val)).trans d.2.property.2
  have hfull := contactFaceNext_triple_pos Y c hY hc hirr d
  rw [triple_cyclic] at hfull
  have hadd := sphereVertexAngle_add (Y d.2.val) (Y e.2.val) (Y k) (Y d.1)
    (hY.1 _) (hY.1 _) (hY.1 _) (hY.1 _) hleft hright hfull
  have hpositive := sphereVertexAngle_pos (Y d.2.val) (Y k) (Y d.1)
    (hY.1 _) (hY.1 _) (hY.1 _) hright
  rw [sphereVertexAngle_eq_contactAngle _ _ _ c (hY.1 _) (hY.1 _) (hY.1 _) hc hpq hpk,
    sphereVertexAngle_eq_contactAngle _ _ _ c (hY.1 _) (hY.1 _) (hY.1 _) hc hpk hpr,
    sphereVertexAngle_eq_contactAngle _ _ _ c (hY.1 _) (hY.1 _) (hY.1 _) hc hpq hpr] at hadd
  rw [sphereVertexAngle_eq_contactAngle _ _ _ c (hY.1 _) (hY.1 _) (hY.1 _) hc hpk hpr] at hpositive
  have hangle : contactAngle c (Y e.2.val) (Y k) < contactAngle c (Y e.2.val) (Y d.1) := by
    linarith
  have htriple : 0 < inner ℝ (crossVec (Y e.2.val) (Y k)) (Y d.2.val) := by
    rwa [← triple_cyclic]
  exact contactFaceNext_no_interior_contact Y c hY hc hirr d ⟨k, hkp, hpk⟩ htriple hangle

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.BoundaryPolygons =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ContactBoundaryCycle

variable {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}

/-- The strict geometric support condition still to be proved for actual
boundary cycles. In particular, this definition is not an existence claim. -/
def StrictSupport (C : ContactBoundaryCycle Y c hY hc) : Prop :=
  ∀ i j, j ≠ i → j ≠ i + 1 →
    0 < inner ℝ (crossVec (Y (C.vertex i)) (Y (C.vertex (i + 1)))) (Y (C.vertex j))

theorem vertex_injective_of_support (C : ContactBoundaryCycle Y c hY hc)
    (hsupport : C.StrictSupport) : Function.Injective C.vertex := by
  intro i j heq
  by_contra hij
  by_cases hjnext : j = i + 1
  · subst j
    exact C.adjacent_ne i heq
  · have h := hsupport i j (Ne.symm hij) hjnext
    rw [← heq, crossVec_inner_left] at h
    exact (lt_irrefl 0) h





theorem three_or_four_of_support (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hcupper : c ≤ aInf) (hsupport : C.StrictSupport) :
    C.size + 1 = 3 ∨ C.size + 1 = 4 := by
  have hlength := C.length_ge_three hirr
  rcases C with ⟨m, point, hinj, hstep⟩
  change 3 ≤ m + 1 at hlength
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ n =>
      let C : ContactBoundaryCycle Y c hY hc := ⟨n + 2, point, hinj, hstep⟩
      let Q : StrictSphericalPolygon n := {
        vertex := fun j => Y (C.vertex j)
        unit := fun j => hY.1 (C.vertex j)
        support := hsupport }
      exact contact_polygon_three_or_four Q c hc.1 hcupper C.contact

theorem nonadjacent_inner_lt (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hsupport : C.StrictSupport) (i j : Fin (C.size + 1))
    (hji : j ≠ i) (hjnext : j ≠ i + 1) (hjprev : j ≠ i - 1) :
    inner ℝ (Y (C.vertex i)) (Y (C.vertex j)) < c := by
  have hstep : contactFaceNext Y c hY hc (C.point (i - 1)) = C.point i := by
    simpa only [sub_add_cancel] using C.step (i - 1)
  have htip : (C.point (i - 1)).2.val = C.vertex i := by
    simpa only [sub_add_cancel] using (C.vertex_next (i - 1)).symm
  have hleft : 0 < inner ℝ
      (crossVec (Y (C.point (i - 1)).2.val)
        (Y (contactFaceNext Y c hY hc (C.point (i - 1))).2.val)) (Y (C.vertex j)) := by
    rw [htip, hstep, ← C.vertex_next i]
    exact hsupport i j hji hjnext
  have hright : 0 < inner ℝ (crossVec (Y (C.point (i - 1)).2.val) (Y (C.vertex j)))
      (Y (C.point (i - 1)).1) := by
    rw [htip]
    have h := hsupport (i - 1) j hjprev (by simpa only [sub_add_cancel] using hji)
    rw [sub_add_cancel, triple_cyclic] at h
    exact h
  have h := contact_corner_interior_strict Y c hY hc hirr hbound (C.point (i - 1))
    (C.vertex j) hleft hright
  rwa [htip] at h

end ContactBoundaryCycle

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PermutationPartition =====================
section


noncomputable section
namespace SquareAntiprismVerification

def permutationOrbitSetoid {α : Type*} (e : Equiv.Perm α) : Setoid α where
  r := e.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl e, fun h => h.symm, fun h g => h.trans g⟩

abbrev PermutationOrbit {α : Type*} (e : Equiv.Perm α) := Quotient (permutationOrbitSetoid e)

instance permutationOrbitFintype {α : Type*} [Finite α] (e : Equiv.Perm α) :
    Fintype (PermutationOrbit e) := Fintype.ofFinite _

def canonicalPermutationCycle {α : Type*} [Finite α] (e : Equiv.Perm α) (x : α) : PermutationCycle e :=
  Classical.choose (permutation_cycle_enumeration_exists e x)

lemma canonicalPermutationCycle_trace {α : Type*} [Finite α] (e : Equiv.Perm α) (x : α)
    (i : Fin ((canonicalPermutationCycle e x).size + 1)) :
    (canonicalPermutationCycle e x).point i = (⇑e)^[i.val] x :=
  Classical.choose_spec (permutation_cycle_enumeration_exists e x) i

lemma sameCycle_iterate {α : Type*} (e : Equiv.Perm α) (x : α) (n : ℕ) :
    e.SameCycle x ((⇑e)^[n] x) := by
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl e x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.symm.apply_left.symm

lemma canonicalCycle_contains_iterate {α : Type*} [Finite α] (e : Equiv.Perm α) (x : α) (n : ℕ) :
    ∃ i, (canonicalPermutationCycle e x).point i = (⇑e)^[n] x := by
  induction n with
  | zero => exact ⟨0, canonicalPermutationCycle_trace e x 0⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨i + 1, ?_⟩
    rw [← (canonicalPermutationCycle e x).step, hi, Function.iterate_succ_apply']

theorem canonicalCycle_range_iff {α : Type*} [Fintype α] (e : Equiv.Perm α) (x y : α) :
    (∃ i, (canonicalPermutationCycle e x).point i = y) ↔ e.SameCycle x y := by
  classical
  constructor
  · rintro ⟨i, rfl⟩
    rw [canonicalPermutationCycle_trace]
    exact sameCycle_iterate e x i.val
  · intro h
    obtain ⟨n, _, _, hn⟩ := Equiv.Perm.SameCycle.exists_pow_eq e h
    rw [Equiv.Perm.coe_pow] at hn
    obtain ⟨i, hi⟩ := canonicalCycle_contains_iterate e x n
    exact ⟨i, hi.trans hn⟩

abbrev orbitPermutationCycle {α : Type*} [Finite α] (e : Equiv.Perm α) (q : PermutationOrbit e) :
    PermutationCycle e := canonicalPermutationCycle e q.out

lemma orbitPermutationCycle_class {α : Type*} [Finite α] (e : Equiv.Perm α) (q : PermutationOrbit e)
    (i : Fin ((orbitPermutationCycle e q).size + 1)) :
    (Quotient.mk (permutationOrbitSetoid e) ((orbitPermutationCycle e q).point i) : PermutationOrbit e) = q := by
  have h : e.SameCycle q.out ((orbitPermutationCycle e q).point i) := by
    change e.SameCycle q.out ((canonicalPermutationCycle e q.out).point i)
    rw [canonicalPermutationCycle_trace]
    exact sameCycle_iterate e q.out i.val
  exact (Quotient.sound h).symm.trans q.out_eq

def cyclePartitionMap {α : Type*} [Finite α] (e : Equiv.Perm α)
    (p : (q : PermutationOrbit e) × Fin ((orbitPermutationCycle e q).size + 1)) : α :=
  (orbitPermutationCycle e p.1).point p.2

theorem cyclePartitionMap_bijective {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    Function.Bijective (cyclePartitionMap e) := by
  constructor
  · rintro ⟨q, i⟩ ⟨r, j⟩ heq
    have hq : q = r := by
      calc
        q = Quotient.mk (permutationOrbitSetoid e) ((orbitPermutationCycle e q).point i) :=
          (orbitPermutationCycle_class e q i).symm
        _ = Quotient.mk (permutationOrbitSetoid e) ((orbitPermutationCycle e r).point j) :=
          congrArg (Quotient.mk (permutationOrbitSetoid e)) heq
        _ = r := orbitPermutationCycle_class e r j
    subst r
    have hij : i = j := (orbitPermutationCycle e q).injective heq
    subst j
    rfl
  · intro y
    let q : PermutationOrbit e := Quotient.mk (permutationOrbitSetoid e) y
    have hsame : e.SameCycle q.out y := Quotient.exact q.out_eq
    obtain ⟨i, hi⟩ := (canonicalCycle_range_iff e q.out y).mpr hsame
    exact ⟨⟨q, i⟩, hi⟩

/-- The canonical cycles partition every element exactly once. -/
def cyclePartitionEquiv {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    ((q : PermutationOrbit e) × Fin ((orbitPermutationCycle e q).size + 1)) ≃ α :=
  Equiv.ofBijective (cyclePartitionMap e) (cyclePartitionMap_bijective e)

theorem sum_over_permutation_cycles {α M : Type*} [Fintype α] [AddCommMonoid M]
    (e : Equiv.Perm α) (f : α → M) :
    ∑ q : PermutationOrbit e, ∑ i, f ((orbitPermutationCycle e q).point i) = ∑ x, f x := by
  classical
  have h := Equiv.sum_comp (cyclePartitionEquiv e) f
  change (∑ p : (q : PermutationOrbit e) × Fin ((orbitPermutationCycle e q).size + 1),
    f ((orbitPermutationCycle e p.1).point p.2)) = ∑ x, f x at h
  simpa only [Fintype.sum_sigma] using h

theorem sum_permutation_cycle_lengths {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    ∑ q : PermutationOrbit e, ((orbitPermutationCycle e q).size + 1) = Fintype.card α := by
  have h := sum_over_permutation_cycles e (fun _ => (1 : ℕ))
  simpa using h

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.BoundaryPartition =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The orbits of the actual directed-edge boundary permutation. Geometric
face support and global coverage are separate obligations. -/
abbrev ContactBoundaryOrbit (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :=
  PermutationOrbit (contactFaceNext Y c hY hc)

abbrev boundaryOrbitCycle (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (f : ContactBoundaryOrbit Y c hY hc) : ContactBoundaryCycle Y c hY hc :=
  orbitPermutationCycle (contactFaceNext Y c hY hc) f

def dartCorner (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (d : ContactDart Y c) : ℝ :=
  contactAngle c (Y d.2.val) (Y (contactRotateAt Y c hY hc d.1 d.2).val)

theorem boundaryCycle_dartCorner {Y : Fin 8 → ℝ³} {c : ℝ}
    {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}
    (C : ContactBoundaryCycle Y c hY hc) (i : Fin (C.size + 1)) :
    dartCorner Y c hY hc (C.point i) =
      contactAngle c (Y (C.vertex (i + 1))) (Y (C.vertex (i - 1))) := by
  have hstep : contactFaceNext Y c hY hc (C.point (i - 1)) = C.point i := by
    simpa only [sub_add_cancel] using C.step (i - 1)
  have hrot : contactRotate Y c hY hc (C.point i) = contactReverse Y c (C.point (i - 1)) := by
    rw [← hstep]
    exact (contactRotate Y c hY hc).apply_symm_apply _
  have htip := congrArg (fun d : ContactDart Y c => d.2.val) hrot
  change (contactRotateAt Y c hY hc (C.point i).1 (C.point i).2).val = (C.point (i - 1)).1 at htip
  rw [dartCorner, htip, ← C.vertex_next i]
  rfl

theorem boundary_cycles_count_darts (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ f : ContactBoundaryOrbit Y c hY hc, ((boundaryOrbitCycle Y c hY hc f).size + 1) =
      Fintype.card (ContactDart Y c) := by
  classical
  exact sum_permutation_cycle_lengths (contactFaceNext Y c hY hc)

theorem boundary_corner_sum_reindex (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (w : Fin 8 → ℝ) :
    (∑ f : ContactBoundaryOrbit Y c hY hc, ∑ i,
      w ((boundaryOrbitCycle Y c hY hc f).vertex i) *
        contactAngle c (Y ((boundaryOrbitCycle Y c hY hc f).vertex (i + 1)))
          (Y ((boundaryOrbitCycle Y c hY hc f).vertex (i - 1)))) =
      ∑ d : ContactDart Y c, w d.1 * dartCorner Y c hY hc d := by
  classical
  have h := sum_over_permutation_cycles (contactFaceNext Y c hY hc)
    (fun d => w d.1 * dartCorner Y c hY hc d)
  convert h using 1
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro i _
  rw [boundaryCycle_dartCorner]
  rfl

theorem dart_corner_sum_at_vertex (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (v : Fin 8)
    (hne : ∃ j, j ≠ v ∧ inner ℝ (Y v) (Y j) = c) :
    (∑ d : ContactDart Y c, (if d.1 = v then (1 : ℝ) else 0) * dartCorner Y c hY hc d) =
      2 * Real.pi := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single v]
  · simpa only [↓reduceIte, one_mul, dartCorner] using contactRotateAt_angle_sum Y c hY hc hirr v hne
  · intro i _ hiv
    simp [hiv]
  · simp

theorem boundary_corner_sum_at_vertex (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (v : Fin 8)
    (hne : ∃ j, j ≠ v ∧ inner ℝ (Y v) (Y j) = c) :
    (∑ f : ContactBoundaryOrbit Y c hY hc, ∑ i,
      (if (boundaryOrbitCycle Y c hY hc f).vertex i = v then (1 : ℝ) else 0) *
        contactAngle c (Y ((boundaryOrbitCycle Y c hY hc f).vertex (i + 1)))
          (Y ((boundaryOrbitCycle Y c hY hc f).vertex (i - 1)))) = 2 * Real.pi := by
  classical
  rw [boundary_corner_sum_reindex Y c hY hc (fun i => if i = v then 1 else 0)]
  exact dart_corner_sum_at_vertex Y c hY hc hirr v hne

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalCone =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Cramer's rule in vector form, with the orientation made explicit. -/
lemma triple_cramer (a b d z : ℝ³) :
    inner ℝ (crossVec a b) d • z =
      inner ℝ (crossVec b d) z • a +
        inner ℝ (crossVec d a) z • b + inner ℝ (crossVec a b) z • d := by
  ext i
  fin_cases i <;> simp [crossVec, inner_coordinate_sum, Fin.sum_univ_succ] <;> ring

/-- Three oriented edge halfspaces give nonnegative cone coordinates. -/
theorem spherical_triangle_cone (a b d z : ℝ³)
    (horient : 0 < inner ℝ (crossVec a b) d)
    (hab : 0 ≤ inner ℝ (crossVec a b) z)
    (hbd : 0 ≤ inner ℝ (crossVec b d) z)
    (hda : 0 ≤ inner ℝ (crossVec d a) z) :
    ∃ l μ ν : ℝ, 0 ≤ l ∧ 0 ≤ μ ∧ 0 ≤ ν ∧ z = l • a + μ • b + ν • d := by
  let t := inner ℝ (crossVec a b) d
  refine ⟨inner ℝ (crossVec b d) z / t, inner ℝ (crossVec d a) z / t,
    inner ℝ (crossVec a b) z / t, div_nonneg hbd horient.le,
    div_nonneg hda horient.le, div_nonneg hab horient.le, ?_⟩
  have h := congrArg (fun v : ℝ³ => t⁻¹ • v) (triple_cramer a b d z)
  simpa [t, smul_add, smul_smul, horient.ne', div_eq_mul_inv, mul_comm] using h

lemma contact_triangle_cone_covering (a b d z : ℝ³) (c l μ ν : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) (hz : ‖z‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hab : inner ℝ a b = c) (had : inner ℝ a d = c) (hbd : inner ℝ b d = c)
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hrep : z = l • a + μ • b + ν • d) :
    c < inner ℝ z a ∨ c < inner ℝ z b ∨ c < inner ℝ z d := by
  have hba : inner ℝ b a = c := (real_inner_comm a b).trans hab
  have hda : inner ℝ d a = c := (real_inner_comm a d).trans had
  have hdb : inner ℝ d b = c := (real_inner_comm b d).trans hbd
  have hsq : 1 = c * (l + μ + ν) ^ 2 + (1 - c) * (l ^ 2 + μ ^ 2 + ν ^ 2) := by
    have hs : inner ℝ z z = 1 := by simp [hz]
    rw [hrep] at hs
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
      ha, hb, hd, hab, had, hbd, hba, hda, hdb, one_pow] at hs
    nlinarith [hs]
  have hweight : l * inner ℝ z a + μ * inner ℝ z b + ν * inner ℝ z d = 1 := by
    calc
      _ = inner ℝ z (l • a + μ • b + ν • d) := by simp [inner_add_right, inner_smul_right]
      _ = 1 := by rw [← hrep]; simp [hz]
  by_contra hnot
  push_neg at hnot
  obtain ⟨hza, hzb, hzd⟩ := hnot
  have hw : 1 ≤ c * (l + μ + ν) := by
    nlinarith [mul_le_mul_of_nonneg_left hza hl, mul_le_mul_of_nonneg_left hzb hμ,
      mul_le_mul_of_nonneg_left hzd hν]
  have hs : c * (l + μ + ν) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.2.le)
      (show 0 ≤ l ^ 2 + μ ^ 2 + ν ^ 2 by positivity)]
  have ht : l + μ + ν ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ l + μ + ν by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ht hc.1.le, hc.2]

/-- The covering estimate now applies directly to the closed geometric
triangle, represented by its three edge halfspaces. -/
theorem contact_triangle_halfspace_covering (a b d z : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) (hz : ‖z‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hab : inner ℝ a b = c) (had : inner ℝ a d = c) (hbd : inner ℝ b d = c)
    (horient : 0 < inner ℝ (crossVec a b) d)
    (hleftab : 0 ≤ inner ℝ (crossVec a b) z)
    (hleftbd : 0 ≤ inner ℝ (crossVec b d) z)
    (hleftda : 0 ≤ inner ℝ (crossVec d a) z) :
    c < inner ℝ z a ∨ c < inner ℝ z b ∨ c < inner ℝ z d := by
  obtain ⟨l, μ, ν, hl, hμ, hν, hrep⟩ := spherical_triangle_cone a b d z horient
    hleftab hleftbd hleftda
  exact contact_triangle_cone_covering a b d z c l μ ν ha hb hd hz hc hab had hbd hl hμ hν hrep

lemma contact_diagonal_short (a b d : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1)
    (hab : inner ℝ a b = c) (hbd : inner ℝ b d = c)
    (horient : inner ℝ (crossVec a b) d ≠ 0) :
    2 * c ^ 2 - 1 < inner ℝ a d := by
  have hs := sphereAngle_cos_add_strict a b d ha hb hd horient
  have hc : -1 ≤ c ∧ c ≤ 1 := by
    have h := abs_real_inner_le_norm a b
    rw [ha, hb, hab, one_mul] at h
    exact abs_le.mp h
  have hsin := Real.sin_sq_add_cos_sq (Real.arccos c)
  rw [Real.cos_arccos hc.1 hc.2] at hsin
  simp only [sphereAngle, hab, hbd, Real.cos_add, Real.cos_arccos hc.1 hc.2,
    ← pow_two] at hs
  nlinarith [hsin]

lemma contact_rhombus_cone_covering (a b d z : ℝ³) (c l μ ν : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) (hz : ‖z‖ = 1)
    (hc : 0 < c) (hab : inner ℝ a b = c) (hdb : inner ℝ d b = c)
    (hdiag : 2 * c ^ 2 - 1 < inner ℝ a d)
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hrep : z = l • a + μ • b + ν • d) (hne : z ≠ b) :
    c < inner ℝ z a ∨ c < inner ℝ z d := by
  have hbase : 0 < l + ν := by
    by_contra hn
    have hl0 : l = 0 := by linarith
    have hν0 : ν = 0 := by linarith
    have hrep' : z = μ • b := by simpa [hl0, hν0] using hrep
    have hμ1 : μ = 1 := by
      have hn := congrArg norm hrep'
      simpa [hz, hb, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ] using hn.symm
    exact hne (by simpa [hμ1] using hrep')
  have h := contact_rhombus_triangle_covering a b d c l μ ν ha hb hd hc hab hdb hdiag
    hl hμ hν hbase
  have hrep' : l • a + ν • d + μ • b = z := by rw [hrep]; module
  simpa only [hrep', hz, inv_one, one_smul] using h

/-- Split the closed rhombus along its diagonal, using only determinant
signs. Away from the two apices, one diagonal endpoint is strictly closer
than the contact distance. -/
theorem contact_rhombus_halfspace_covering (a b d e z : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) (he : ‖e‖ = 1) (hz : ‖z‖ = 1)
    (hc : 0 < c)
    (hab : inner ℝ a b = c) (hbd : inner ℝ b d = c)
    (hde : inner ℝ d e = c) (hea : inner ℝ e a = c)
    (horient₁ : 0 < inner ℝ (crossVec a b) d)
    (horient₂ : 0 < inner ℝ (crossVec a d) e)
    (hleftab : 0 ≤ inner ℝ (crossVec a b) z)
    (hleftbd : 0 ≤ inner ℝ (crossVec b d) z)
    (hleftde : 0 ≤ inner ℝ (crossVec d e) z)
    (hleftea : 0 ≤ inner ℝ (crossVec e a) z)
    (hneb : z ≠ b) (hnee : z ≠ e) :
    c < inner ℝ z a ∨ c < inner ℝ z d := by
  have hdiag := contact_diagonal_short a b d c ha hb hd hab hbd horient₁.ne'
  by_cases hside : 0 ≤ inner ℝ (crossVec a d) z
  · obtain ⟨l, μ, ν, hl, hμ, hν, hrep⟩ := spherical_triangle_cone a d e z horient₂
      hside hleftde hleftea
    have hrep' : z = l • a + ν • e + μ • d := by rw [hrep]; module
    exact contact_rhombus_cone_covering a e d z c l ν μ ha he hd hz hc
      ((real_inner_comm e a).trans hea) hde hdiag hl hν hμ hrep' hnee
  · have hleftda : 0 ≤ inner ℝ (crossVec d a) z := by
      have hswap : crossVec d a = -crossVec a d := by
        ext i
        fin_cases i <;> simp [crossVec] <;> ring
      rw [hswap, inner_neg_left]
      linarith
    obtain ⟨l, μ, ν, hl, hμ, hν, hrep⟩ := spherical_triangle_cone a b d z horient₁
      hleftab hleftbd hleftda
    exact contact_rhombus_cone_covering a b d z c l μ ν ha hb hd hz hc hab
      ((real_inner_comm b d).trans hbd) hdiag hl hμ hν hrep hneb

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactFaceRegions =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace StrictSphericalPolygon

/-- The closed spherical region cut out by the oriented edge planes. -/
def closedRegion {n : ℕ} (Q : StrictSphericalPolygon n) : Set ℝ³ :=
  {z | ‖z‖ = 1 ∧ ∀ i, 0 ≤ inner ℝ (crossVec (Q.vertex i) (Q.vertex (i + 1))) z}

theorem triangle_region_covering (Q : StrictSphericalPolygon 0) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontact : ∀ i, inner ℝ (Q.vertex i) (Q.vertex (i + 1)) = c)
    (z : ℝ³) (hz : z ∈ Q.closedRegion) :
    ∃ i, c < inner ℝ z (Q.vertex i) := by
  have hab : inner ℝ (Q.vertex 0) (Q.vertex 1) = c := hcontact 0
  have hbd : inner ℝ (Q.vertex 1) (Q.vertex 2) = c := hcontact 1
  have hda : inner ℝ (Q.vertex 2) (Q.vertex 0) = c := hcontact 2
  have ht : 0 < inner ℝ (crossVec (Q.vertex 0) (Q.vertex 1)) (Q.vertex 2) := Q.turn_pos 0
  rcases contact_triangle_halfspace_covering (Q.vertex 0) (Q.vertex 1) (Q.vertex 2) z c
    (Q.unit 0) (Q.unit 1) (Q.unit 2) hz.1 hc hab
    ((real_inner_comm (Q.vertex 2) (Q.vertex 0)).trans hda) hbd ht
    (hz.2 0) (hz.2 1) (hz.2 2) with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

theorem quadrilateral_region_covering (Q : StrictSphericalPolygon 1) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontact : ∀ i, inner ℝ (Q.vertex i) (Q.vertex (i + 1)) = c)
    (z : ℝ³) (hz : z ∈ Q.closedRegion) :
    ∃ i, c < inner ℝ z (Q.vertex i) := by
  by_cases hb : z = Q.vertex 1
  · exact ⟨1, by rw [hb]; simpa [Q.unit 1] using hc.2⟩
  by_cases he : z = Q.vertex 3
  · exact ⟨3, by rw [he]; simpa [Q.unit 3] using hc.2⟩
  have h012 : 0 < inner ℝ (crossVec (Q.vertex 0) (Q.vertex 1)) (Q.vertex 2) := Q.turn_pos 0
  have h023 : 0 < inner ℝ (crossVec (Q.vertex 0) (Q.vertex 2)) (Q.vertex 3) := by
    rw [triple_cyclic]
    exact Q.support 2 0 (by decide) (by decide)
  rcases contact_rhombus_halfspace_covering (Q.vertex 0) (Q.vertex 1) (Q.vertex 2)
    (Q.vertex 3) z c (Q.unit 0) (Q.unit 1) (Q.unit 2) (Q.unit 3) hz.1 hc.1
    (hcontact 0) (hcontact 1) (hcontact 2) (hcontact 3) h012 h023
    (hz.2 0) (hz.2 1) (hz.2 2) (hz.2 3) hb he with h | h
  · exact ⟨0, h⟩
  · exact ⟨2, h⟩

/-- Every point of a short contact polygon is strictly within contact
distance of one of its vertices. This includes its boundary. -/
theorem contact_region_covering {n : ℕ} (Q : StrictSphericalPolygon n) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf)
    (hcontact : ∀ i, inner ℝ (Q.vertex i) (Q.vertex (i + 1)) = c)
    (z : ℝ³) (hz : z ∈ Q.closedRegion) :
    ∃ i, c < inner ℝ z (Q.vertex i) := by
  have hn := contact_polygon_three_or_four Q c hc.1 hcupper hcontact
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · exact Q.triangle_region_covering c hc hcontact z hz
  · exact Q.quadrilateral_region_covering c hc hcontact z hz

end StrictSphericalPolygon

namespace ContactBoundaryCycle

variable {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}

def closedRegion (C : ContactBoundaryCycle Y c hY hc) : Set ℝ³ :=
  {z | ‖z‖ = 1 ∧ ∀ i,
    0 ≤ inner ℝ (crossVec (Y (C.vertex i)) (Y (C.vertex (i + 1)))) z}

theorem region_covering (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hcupper : c ≤ aInf) (hsupport : C.StrictSupport)
    (z : ℝ³) (hz : z ∈ C.closedRegion) :
    ∃ i, c < inner ℝ z (Y (C.vertex i)) := by
  have hlength := C.length_ge_three hirr
  rcases C with ⟨m, point, hinj, hstep⟩
  change 3 ≤ m + 1 at hlength
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ n =>
      let C : ContactBoundaryCycle Y c hY hc := ⟨n + 2, point, hinj, hstep⟩
      let Q : StrictSphericalPolygon n := {
        vertex := fun j => Y (C.vertex j)
        unit := fun j => hY.1 (C.vertex j)
        support := hsupport }
      exact Q.contact_region_covering c hc hcupper C.contact z hz

/-- No additional packing vertex can lie in the closed region of a
supported contact boundary. Global coverage is still a separate obligation. -/
theorem region_configuration_vertex (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hcupper : c ≤ aInf) (hbound : PackingInnerBound c Y)
    (hsupport : C.StrictSupport) (k : Fin 8) (hk : Y k ∈ C.closedRegion) :
    ∃ i, C.vertex i = k := by
  obtain ⟨i, hi⟩ := C.region_covering hirr hcupper hsupport (Y k) hk
  refine ⟨i, ?_⟩
  by_contra hne
  exact (not_lt_of_ge (hbound k (C.vertex i) (Ne.symm hne))) hi

end ContactBoundaryCycle

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.VoronoiRegions =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- At a nearest vertex of a contact triangle, the corner sector cannot
extend beyond the opposite side. -/
lemma triangle_maximal_corner_cone (a b d z : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : c < 1)
    (hab : inner ℝ a b = c) (had : inner ℝ a d = c) (hbd : inner ℝ b d = c)
    (ht : 0 < inner ℝ (crossVec a b) d)
    (hleft : 0 ≤ inner ℝ (crossVec a b) z)
    (hright : 0 ≤ inner ℝ (crossVec d a) z)
    (hmax : inner ℝ b z ≤ inner ℝ a z) :
    ∃ l μ ν : ℝ, 0 ≤ l ∧ 0 ≤ μ ∧ 0 ≤ ν ∧ z = l • a + μ • b + ν • d := by
  have hba : inner ℝ b a = c := (real_inner_comm a b).trans hab
  have h := congrArg (fun w : ℝ³ => inner ℝ (a - b) w) (triple_cramer a b d z)
  simp only [inner_smul_right, inner_add_right, inner_sub_left,
    real_inner_self_eq_norm_sq, ha, hb, hab, hba, had, hbd, one_pow] at h
  have hbase : 0 ≤ inner ℝ (crossVec b d) z := by
    have hp := mul_nonneg ht.le (sub_nonneg.mpr hmax)
    have hq := mul_nonneg hright (sub_nonneg.mpr hc.le)
    nlinarith
  exact spherical_triangle_cone a b d z ht hleft hbase hright

/-- In a rhombus, the opposite vertex separates the nearest-vertex sector
from the other half of the rhombus. The two side vertices are equidistant
from the opposite vertices, so the Cramer coefficient has a fixed sign. -/
lemma rhombus_maximal_corner_cone (a b d e z : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (had : inner ℝ a d < 1)
    (hab : inner ℝ a b = c) (hdb : inner ℝ d b = c)
    (hae : inner ℝ a e = c) (hde : inner ℝ d e = c)
    (ht : 0 < inner ℝ (crossVec a b) e)
    (hleft : 0 ≤ inner ℝ (crossVec a b) z)
    (hright : 0 ≤ inner ℝ (crossVec e a) z)
    (hmax : inner ℝ d z ≤ inner ℝ a z) :
    ∃ l μ ν : ℝ, 0 ≤ l ∧ 0 ≤ μ ∧ 0 ≤ ν ∧ z = l • a + μ • b + ν • e := by
  have hda : inner ℝ d a = inner ℝ a d := real_inner_comm a d
  have h := congrArg (fun w : ℝ³ => inner ℝ (a - d) w) (triple_cramer a b e z)
  simp only [inner_smul_right, inner_add_right, inner_sub_left,
    real_inner_self_eq_norm_sq, ha, hda, hab, hdb, hae, hde, one_pow] at h
  have hbase : 0 ≤ inner ℝ (crossVec b e) z := by
    have hp := mul_nonneg ht.le (sub_nonneg.mpr hmax)
    nlinarith
  exact spherical_triangle_cone a b e z ht hleft hbase hright

namespace StrictSphericalPolygon

lemma cone_mem_closedRegion {n : ℕ} (Q : StrictSphericalPolygon n)
    (i j k : Fin (n + 3)) (z : ℝ³) (hz : ‖z‖ = 1) (l μ ν : ℝ)
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hrep : z = l • Q.vertex i + μ • Q.vertex j + ν • Q.vertex k) : z ∈ Q.closedRegion := by
  refine ⟨hz, fun m => ?_⟩
  have hnonneg (r : Fin (n + 3)) :
      0 ≤ inner ℝ (crossVec (Q.vertex m) (Q.vertex (m + 1))) (Q.vertex r) := by
    by_cases hr : r = m
    · subst r; simp [crossVec_inner_left]
    by_cases hr' : r = m + 1
    · subst r; simp [crossVec_inner_right]
    exact (Q.support m r hr hr').le
  rw [hrep, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
  exact add_nonneg (add_nonneg (mul_nonneg hl (hnonneg i)) (mul_nonneg hμ (hnonneg j)))
    (mul_nonneg hν (hnonneg k))

theorem maximal_corner_mem_region {n : ℕ} (Q : StrictSphericalPolygon n) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf)
    (hcontact : ∀ i, inner ℝ (Q.vertex i) (Q.vertex (i + 1)) = c)
    (z : ℝ³) (hz : ‖z‖ = 1)
    (hmax : ∀ j, inner ℝ (Q.vertex j) z ≤ inner ℝ (Q.vertex 0) z)
    (hleft : 0 ≤ inner ℝ (crossVec (Q.vertex 0) (Q.vertex 1)) z)
    (hright : 0 ≤ inner ℝ (crossVec (Q.vertex (0 - 1)) (Q.vertex 0)) z) :
    z ∈ Q.closedRegion := by
  have hn := contact_polygon_three_or_four Q c hc.1 hcupper hcontact
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · have h02 : inner ℝ (Q.vertex 0) (Q.vertex 2) = c :=
      (real_inner_comm (Q.vertex 2) (Q.vertex 0)).trans (hcontact 2)
    obtain ⟨l, μ, ν, hl, hμ, hν, hrep⟩ := triangle_maximal_corner_cone
      (Q.vertex 0) (Q.vertex 1) (Q.vertex 2) z c (Q.unit 0) (Q.unit 1) hc.2
      (hcontact 0) h02 (hcontact 1) (Q.turn_pos 0) hleft hright (hmax 1)
    exact Q.cone_mem_closedRegion 0 1 2 z hz l μ ν hl hμ hν hrep
  · have h02 : Q.vertex 0 ≠ Q.vertex 2 := by
      intro heq
      have ht := Q.turn_pos 0
      change 0 < inner ℝ (crossVec (Q.vertex 0) (Q.vertex 1)) (Q.vertex 2) at ht
      rw [← heq, crossVec_inner_left] at ht
      exact lt_irrefl 0 ht
    have h03 : inner ℝ (Q.vertex 0) (Q.vertex 3) = c :=
      (real_inner_comm (Q.vertex 3) (Q.vertex 0)).trans (hcontact 3)
    have h21 : inner ℝ (Q.vertex 2) (Q.vertex 1) = c :=
      (real_inner_comm (Q.vertex 1) (Q.vertex 2)).trans (hcontact 1)
    obtain ⟨l, μ, ν, hl, hμ, hν, hrep⟩ := rhombus_maximal_corner_cone
      (Q.vertex 0) (Q.vertex 1) (Q.vertex 2) (Q.vertex 3) z c (Q.unit 0)
      (unit_inner_lt_one _ _ (Q.unit 0) (Q.unit 2) h02) (hcontact 0) h21 h03 (hcontact 2)
      (Q.support 0 3 (by decide) (by decide)) hleft hright (hmax 2)
    exact Q.cone_mem_closedRegion 0 1 3 z hz l μ ν hl hμ hν hrep

end StrictSphericalPolygon

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactSectorCover =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma cyclic_sign_transition {n : ℕ} (f : Fin (n + 1) → ℝ)
    (hpos : ∃ i, 0 < f i) (hneg : ∃ j, f j < 0) :
    ∃ k, 0 ≤ f k ∧ f (k + 1) ≤ 0 := by
  classical
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  let g : Fin (n + 1) → ℝ := fun k => f (j + k)
  let V : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => 0 < g k)
  have hV : V.Nonempty := by
    refine ⟨i - j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [g, add_sub_cancel_left] using hi
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image V (fun k => k.val) hV
  have hkpos : 0 < g k := (Finset.mem_filter.mp hk).2
  have hnext : g (k + 1) ≤ 0 := by
    by_cases hlast : k = Fin.last n
    · subst k
      simpa [g] using hj.le
    · by_contra hn
      have hmem : k + 1 ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hn⟩
      have hm := hmax (k + 1) hmem
      rw [Fin.val_add_one, if_neg hlast] at hm
      omega
  exact ⟨j + k, hkpos.le, by simpa only [g, add_assoc] using hnext⟩

lemma irreducible_tangent_positive (Y : Fin 8 → ℝ³) (c : ℝ)
    (hirr : PackingIrreducible c Y) (i : Fin 8)
    (hne : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c)
    (v : ℝ³) (hv : v ≠ 0) (horth : inner ℝ (Y i) v = 0) :
    ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c ∧ 0 < inner ℝ v (Y j) := by
  by_contra hn
  apply hirr i hne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · simp [norm_smul, hv]
  · simp [inner_smul_right, horth]
  · intro j hji hij
    have hle : inner ℝ v (Y j) ≤ 0 := by
      by_contra h
      exact hn ⟨j, hji, hij, lt_of_not_ge h⟩
    simp only [inner_smul_left, starRingEnd_apply, star_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg v)) hle

lemma triple_swap_last (p q z : ℝ³) :
    inner ℝ (crossVec p q) z = -inner ℝ (crossVec p z) q := by
  rw [triple_cyclic, triple_cyclic, crossVec_swap, inner_neg_left]

namespace ContactOrderData

variable {Y : Fin 8 → ℝ³} {c : ℝ} {i : Fin 8}

/-- The actual consecutive contact sectors cover every direction about a
nonisolated irreducible vertex. Zero tangent projection is included. -/
theorem sectors_cover (D : ContactOrderData Y c i) (hirr : PackingIrreducible c Y) (z : ℝ³) :
    ∃ k, 0 ≤ inner ℝ (crossVec (Y i) (Y (D.label k))) z ∧
      0 ≤ inner ℝ (crossVec (Y (D.label (k + 1))) (Y i)) z := by
  let v := crossVec (Y i) z
  have horth : inner ℝ (Y i) v = 0 := by rw [real_inner_comm]; exact crossVec_inner_left _ _
  have hphase (k : Fin (D.size + 1)) :
      inner ℝ (crossVec (Y i) (Y (D.label k))) z = -inner ℝ v (Y (D.label k)) :=
    triple_swap_last _ _ _
  by_cases hv : v = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [hphase, hv, inner_zero_left]; norm_num
    · rw [crossVec_swap, inner_neg_left, hphase, hv, inner_zero_left]; norm_num
  · have hne : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c := ⟨D.label 0, D.contact 0⟩
    obtain ⟨a, hai, hac, ha⟩ := irreducible_tangent_positive Y c hirr i hne v hv horth
    obtain ⟨b, hbi, hbc, hb⟩ := irreducible_tangent_positive Y c hirr i hne (-v)
      (neg_ne_zero.mpr hv) (by simp [horth])
    obtain ⟨ka, rfl⟩ := D.covers a hai hac
    obtain ⟨kb, rfl⟩ := D.covers b hbi hbc
    simp only [inner_neg_left] at hb
    obtain ⟨k, hk, hnext⟩ := cyclic_sign_transition
      (fun k => inner ℝ (crossVec (Y i) (Y (D.label k))) z)
      ⟨kb, by rw [hphase]; exact hb⟩ ⟨ka, by rw [hphase]; linarith⟩
    refine ⟨k, hk, ?_⟩
    rw [crossVec_swap, inner_neg_left]
    linarith

end ContactOrderData

theorem contactRotateAt_sectors_cover (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (i : Fin 8)
    (hne : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) (z : ℝ³) :
    ∃ j : ContactNeighbor Y c i,
      0 ≤ inner ℝ (crossVec (Y i) (Y j)) z ∧
      0 ≤ inner ℝ (crossVec (Y (contactRotateAt Y c hY hc i j)) (Y i)) z := by
  classical
  unfold contactRotateAt
  rw [dif_pos hne]
  let D := Classical.choice (contact_order_exists Y c i hY hc hne)
  obtain ⟨k, hleft, hright⟩ := D.sectors_cover hirr z
  refine ⟨D.labelEquiv k, ?_, ?_⟩
  · exact hleft
  · change 0 ≤ inner ℝ (crossVec (Y (D.successor (D.labelEquiv k))) (Y i)) z
    simpa only [D.successor_label, D.labelEquiv_val] using hright

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.BoundaryCoverage =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ContactBoundaryCycle

variable {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}

lemma previous_vertex (C : ContactBoundaryCycle Y c hY hc) (i : Fin (C.size + 1)) :
    C.vertex (i - 1) = (contactRotate Y c hY hc (C.point i)).2.val := by
  have hstep : contactFaceNext Y c hY hc (C.point (i - 1)) = C.point i := by
    simpa only [sub_add_cancel] using C.step (i - 1)
  have hrot : contactRotate Y c hY hc (C.point i) = contactReverse Y c (C.point (i - 1)) := by
    rw [← hstep]
    exact (contactRotate Y c hY hc).apply_symm_apply _
  exact (congrArg (fun d : ContactDart Y c => d.2.val) hrot).symm

lemma vertex_nonisolated (C : ContactBoundaryCycle Y c hY hc) (i : Fin (C.size + 1)) :
    ∃ j, j ≠ C.vertex i ∧ inner ℝ (Y (C.vertex i)) (Y j) = c :=
  ⟨C.vertex (i + 1), (C.adjacent_ne i).symm, C.contact i⟩

theorem maximal_corner_mem_region (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hcupper : c ≤ aInf) (hsupport : C.StrictSupport)
    (z : ℝ³) (hz : ‖z‖ = 1)
    (hmax : ∀ j, inner ℝ (Y (C.vertex j)) z ≤ inner ℝ (Y (C.vertex 0)) z)
    (hleft : 0 ≤ inner ℝ (crossVec (Y (C.vertex 0)) (Y (C.vertex 1))) z)
    (hright : 0 ≤ inner ℝ (crossVec (Y (C.vertex (0 - 1))) (Y (C.vertex 0))) z) :
    z ∈ C.closedRegion := by
  have hlength := C.length_ge_three hirr
  rcases C with ⟨m, point, hinj, hstep⟩
  change 3 ≤ m + 1 at hlength
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ n =>
      let C : ContactBoundaryCycle Y c hY hc := ⟨n + 2, point, hinj, hstep⟩
      let Q : StrictSphericalPolygon n := {
        vertex := fun j => Y (C.vertex j)
        unit := fun j => hY.1 (C.vertex j)
        support := hsupport }
      exact Q.maximal_corner_mem_region c hc hcupper C.contact z hz hmax hleft hright

end ContactBoundaryCycle

/-- The closed regions of supported actual boundary cycles cover the
sphere. The proof chooses a nearest nonisolated vertex and a consecutive
contact sector; it does not assume global coverage or an Euler formula. -/
theorem supported_boundary_regions_cover (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf)
    (hirr : PackingIrreducible c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (z : ℝ³) (hz : ‖z‖ = 1) :
    ∃ C : ContactBoundaryCycle Y c hY hc, z ∈ C.closedRegion := by
  classical
  let V : Finset (Fin 8) := Finset.univ.filter
    (fun i => ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c)
  have hV : V.Nonempty := by
    obtain ⟨⟨i, j⟩, hij⟩ := hne
    have hh := (mem_packingContacts c Y (i, j)).mp hij
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hh.1.symm, hh.2⟩⟩
  obtain ⟨p, hpV, hmax⟩ := Finset.exists_max_image V (fun i => inner ℝ (Y i) z) hV
  have hpne : ∃ j, j ≠ p ∧ inner ℝ (Y p) (Y j) = c := (Finset.mem_filter.mp hpV).2
  obtain ⟨j, hleft, hright⟩ := contactRotateAt_sectors_cover Y c hY hc hirr p hpne z
  let d : ContactDart Y c := ⟨p, j⟩
  obtain ⟨C, hC⟩ := contact_boundary_cycle_exists Y c hY hc d
  have hzero : C.vertex 0 = p := congrArg Sigma.fst hC
  have hone : C.vertex 1 = j.val := by
    have h : C.vertex 1 = (C.point 0).2.val := by simpa only [zero_add] using C.vertex_next 0
    exact h.trans (congrArg (fun e : ContactDart Y c => e.2.val) hC)
  have hprev : C.vertex (0 - 1) = (contactRotateAt Y c hY hc p j).val := by
    rw [C.previous_vertex, hC]
    rfl
  refine ⟨C, C.maximal_corner_mem_region hirr hcupper (hsupport C) z hz ?_ ?_ ?_⟩
  · intro k
    rw [hzero]
    exact hmax (C.vertex k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.vertex_nonisolated k⟩)
  · simpa only [hzero, hone] using hleft
  · simpa only [hzero, hprev] using hright

/-- Covering excludes every isolated packing vertex, once strict support
of the actual boundary cycles is supplied. -/
theorem no_isolated_vertices_of_boundary_support (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    ∀ k, ∃ j, j ≠ k ∧ inner ℝ (Y k) (Y j) = c := by
  intro k
  obtain ⟨C, hk⟩ := supported_boundary_regions_cover Y c hY hc hcupper hirr hne hsupport
    (Y k) (hY.1 k)
  obtain ⟨i, hi⟩ := C.region_configuration_vertex hirr hcupper hbound (hsupport C) k hk
  simpa only [hi] using C.vertex_nonisolated i

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ScottInequality =====================
section


noncomputable section
namespace SquareAntiprismVerification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The elementary fixed-space argument behind the Euler upper bound for
two permutations. No surface classification is used. -/
lemma three_fixed_sum_zero (A B : V ≃ₗᵢ[ℝ] V) (x y z : V)
    (hx : A x = x) (hy : B y = y) (hz : A (B z) = z)
    (hsum : x + y + z = 0) : A y = y ∧ B x = x := by
  have hzx : inner ℝ (B z) x = inner ℝ z x := by
    calc
      _ = inner ℝ (A (B z)) (A x) := (A.inner_map_map _ _).symm
      _ = _ := by rw [hz, hx]
  have hzy : inner ℝ (B z) y = inner ℝ z y := by
    calc
      _ = inner ℝ (B z) (B y) := by rw [hy]
      _ = _ := B.inner_map_map _ _
  have hinner : inner ℝ (B z) z = inner ℝ z z := by
    have h : inner ℝ (B z) (x + y) = inner ℝ z (x + y) := by
      rw [inner_add_right, inner_add_right, hzx, hzy]
    rw [eq_neg_of_add_eq_zero_left hsum, inner_neg_right, inner_neg_right] at h
    exact neg_injective h
  have hBz : B z = z := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right]
    rw [B.inner_map_map, hinner, real_inner_comm (B z) z, hinner]
    ring
  have hAz : A z = z := by simpa only [hBz] using hz
  constructor
  · have h := congrArg A hsum
    simp only [map_add, map_zero, hx, hAz] at h
    apply add_left_cancel (a := x)
    apply add_right_cancel (b := z)
    exact h.trans hsum.symm
  · have h := congrArg B hsum
    simp only [map_add, map_zero, hy, hBz] at h
    apply add_right_cancel (b := y + z)
    simpa only [add_assoc] using h.trans hsum.symm

def isometryFixed (A : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V where
  carrier := {x | A x = x}
  zero_mem' := map_zero A
  add_mem' {x y} hx hy := by
    change A x = x at hx
    change A y = y at hy
    change A (x + y) = x + y
    rw [map_add, hx, hy]
  smul_mem' t x hx := by
    change A x = x at hx
    change A (t • x) = t • x
    rw [map_smul, hx]

def fixedSpaceSum (A B : V ≃ₗᵢ[ℝ] V) :
    (isometryFixed A × isometryFixed B × isometryFixed (B.trans A)) →ₗ[ℝ] V where
  toFun p := p.1.val + p.2.1.val + p.2.2.val
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
  map_smul' t p := by simp [smul_add]

lemma fixedSpaceSum_kernel_common (A B : V ≃ₗᵢ[ℝ] V) (p : (fixedSpaceSum A B).ker) :
    p.val.1.val ∈ isometryFixed A ⊓ isometryFixed B ∧
      p.val.2.1.val ∈ isometryFixed A ⊓ isometryFixed B := by
  have hsum : p.val.1.val + p.val.2.1.val + p.val.2.2.val = 0 := p.property
  have h := three_fixed_sum_zero A B p.val.1.val p.val.2.1.val p.val.2.2.val
    p.val.1.property p.val.2.1.property p.val.2.2.property hsum
  exact ⟨⟨p.val.1.property, h.2⟩, ⟨h.1, p.val.2.1.property⟩⟩

def fixedSpaceKernelMap (A B : V ≃ₗᵢ[ℝ] V) :
    (fixedSpaceSum A B).ker →ₗ[ℝ]
      ↥(isometryFixed A ⊓ isometryFixed B) × ↥(isometryFixed A ⊓ isometryFixed B) where
  toFun p := ⟨⟨p.val.1.val, (fixedSpaceSum_kernel_common A B p).1⟩,
    ⟨p.val.2.1.val, (fixedSpaceSum_kernel_common A B p).2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fixedSpaceKernelMap_injective (A B : V ≃ₗᵢ[ℝ] V) :
    Function.Injective (fixedSpaceKernelMap A B) := by
  intro p q heq
  have hx : p.val.1.val = q.val.1.val := congrArg (fun r => r.1.val) heq
  have hy : p.val.2.1.val = q.val.2.1.val := congrArg (fun r => r.2.val) heq
  have hp : p.val.1.val + p.val.2.1.val + p.val.2.2.val = 0 := p.property
  have hq : q.val.1.val + q.val.2.1.val + q.val.2.2.val = 0 := q.property
  have hz : p.val.2.2.val = q.val.2.2.val := by
    rw [hx, hy] at hp
    exact add_left_cancel (hp.trans hq.symm)
  apply Subtype.ext
  exact Prod.ext (Subtype.ext hx) (Prod.ext (Subtype.ext hy) (Subtype.ext hz))

/-- Scott's dimension inequality for two orthogonal transformations. For
permutations the fixed-space dimensions count their cycles, yielding the
Euler upper bound after joint connectedness is supplied. -/
theorem isometry_fixed_dimension_inequality [FiniteDimensional ℝ V] (A B : V ≃ₗᵢ[ℝ] V) :
    Module.finrank ℝ (isometryFixed A) + Module.finrank ℝ (isometryFixed B) +
      Module.finrank ℝ (isometryFixed (B.trans A)) ≤
        Module.finrank ℝ V + 2 * Module.finrank ℝ ↥(isometryFixed A ⊓ isometryFixed B) := by
  have hk := LinearMap.finrank_le_finrank_of_injective (fixedSpaceKernelMap_injective A B)
  rw [Module.finrank_prod] at hk
  have hr := (fixedSpaceSum A B).range.finrank_le
  have hdim := (fixedSpaceSum A B).finrank_range_add_finrank_ker
  simp only [Module.finrank_prod] at hdim
  omega

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PermutationFixedSpace =====================
section


noncomputable section
namespace SquareAntiprismVerification

variable {α : Type*} [Fintype α]

def permutationLinearMap (e : Equiv.Perm α) : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ α where
  toFun v := WithLp.toLp 2 (fun i => v (e i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma permutationLinearMap_inner (e : Equiv.Perm α) (v w : EuclideanSpace ℝ α) :
    inner ℝ (permutationLinearMap e v) (permutationLinearMap e w) = inner ℝ v w := by
  classical
  simp only [PiLp.inner_apply]
  exact Equiv.sum_comp e (fun i => inner ℝ (v i) (w i))

def permutationIsometry (e : Equiv.Perm α) : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ α :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := permutationLinearMap e
      norm_map' v := by
        have h := permutationLinearMap_inner e v v
        simp only [real_inner_self_eq_norm_sq] at h
        nlinarith [norm_nonneg (permutationLinearMap e v), norm_nonneg v] }
    (fun v => ⟨permutationLinearMap e.symm v, by
      ext i
      change v (e.symm (e i)) = v i
      rw [e.symm_apply_apply]⟩)

@[simp] lemma permutationIsometry_apply (e : Equiv.Perm α) (v : EuclideanSpace ℝ α) (i : α) :
    permutationIsometry e v i = v (e i) := rfl

theorem permutationIsometry_trans (e f : Equiv.Perm α) :
    (permutationIsometry f).trans (permutationIsometry e) = permutationIsometry (e.trans f) := by
  ext v i
  rfl

lemma permutation_fixed_sameCycle (e : Equiv.Perm α) (v : EuclideanSpace ℝ α)
    (hv : permutationIsometry e v = v) (x y : α) (hxy : e.SameCycle x y) : v x = v y := by
  classical
  have hstep (a : α) : v (e a) = v a := congrArg (fun w : EuclideanSpace ℝ α => w a) hv
  have hiter (n : ℕ) : v ((⇑e)^[n] x) = v x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hstep, ih]
  obtain ⟨n, _, _, hn⟩ := Equiv.Perm.SameCycle.exists_pow_eq e hxy
  rw [Equiv.Perm.coe_pow] at hn
  exact (hiter n).symm.trans (congrArg v hn)

/-- Fixed vectors of a permutation are exactly functions on its cycles. -/
def permutationFixedEquiv (e : Equiv.Perm α) :
    (PermutationOrbit e → ℝ) ≃ₗ[ℝ] isometryFixed (permutationIsometry e) where
  toFun f := ⟨WithLp.toLp 2 (fun i => f (Quotient.mk (permutationOrbitSetoid e) i)), by
    change permutationIsometry e _ = _
    ext i
    change f (Quotient.mk (permutationOrbitSetoid e) (e i)) =
      f (Quotient.mk (permutationOrbitSetoid e) i)
    apply congrArg f
    exact Quotient.sound (Equiv.Perm.SameCycle.refl e i).apply_left⟩
  invFun v q := v.val q.out
  left_inv f := by
    funext q
    change f (Quotient.mk (permutationOrbitSetoid e) q.out) = f q
    rw [Quotient.out_eq]
  right_inv v := by
    apply Subtype.ext
    ext i
    change v.val (Quotient.mk (permutationOrbitSetoid e) i).out = v.val i
    have hq := (Quotient.mk (permutationOrbitSetoid e) i).out_eq
    have hxy : e.SameCycle (Quotient.mk (permutationOrbitSetoid e) i).out i := Quotient.exact hq
    exact permutation_fixed_sameCycle e v.val v.property _ i hxy
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permutation_fixed_finrank (e : Equiv.Perm α) :
    Module.finrank ℝ (isometryFixed (permutationIsometry e)) = Fintype.card (PermutationOrbit e) := by
  rw [← (permutationFixedEquiv e).finrank_eq]
  simp

/-- A cycle-count upper bound before specializing joint invariants to
constants on a connected contact graph. -/
theorem permutation_cycle_dimension_bound (e f : Equiv.Perm α) :
    Fintype.card (PermutationOrbit e) + Fintype.card (PermutationOrbit f) +
      Fintype.card (PermutationOrbit (e.trans f)) ≤ Fintype.card α +
        2 * Module.finrank ℝ ↥(isometryFixed (permutationIsometry e) ⊓
          isometryFixed (permutationIsometry f)) := by
  have h := isometry_fixed_dimension_inequality (permutationIsometry e) (permutationIsometry f)
  rw [permutationIsometry_trans, permutation_fixed_finrank, permutation_fixed_finrank,
    permutation_fixed_finrank] at h
  simpa using h

/-- Jointly invariant vectors are constant for a connected permutation
system. Evaluation at one element then bounds their dimension by one. -/
theorem permutation_common_fixed_finrank_le_one (e f : Equiv.Perm α) (a : α)
    (hconnected : ∀ v : EuclideanSpace ℝ α,
      (∀ i, v (e i) = v i) → (∀ i, v (f i) = v i) → ∀ i j, v i = v j) :
    Module.finrank ℝ ↥(isometryFixed (permutationIsometry e) ⊓
      isometryFixed (permutationIsometry f)) ≤ 1 := by
  let K := isometryFixed (permutationIsometry e) ⊓ isometryFixed (permutationIsometry f)
  let ev : K →ₗ[ℝ] ℝ := {
    toFun v := v.val a
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hconst (v : K) (i j : α) : v.val i = v.val j := by
    apply hconnected v.val
    · intro k
      exact congrArg (fun w : EuclideanSpace ℝ α => w k) v.property.1
    · intro k
      exact congrArg (fun w : EuclideanSpace ℝ α => w k) v.property.2
  have hinj : Function.Injective ev := by
    intro v w heq
    apply Subtype.ext
    ext i
    exact (hconst v i a).trans (heq.trans (hconst w i a).symm)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

theorem connected_permutation_cycle_bound (e f : Equiv.Perm α) (a : α)
    (hconnected : ∀ v : EuclideanSpace ℝ α,
      (∀ i, v (e i) = v i) → (∀ i, v (f i) = v i) → ∀ i j, v i = v j) :
    Fintype.card (PermutationOrbit e) + Fintype.card (PermutationOrbit f) +
      Fintype.card (PermutationOrbit (e.trans f)) ≤ Fintype.card α + 2 := by
  have h := permutation_cycle_dimension_bound e f
  have hk := permutation_common_fixed_finrank_le_one e f a hconnected
  omega

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactRotationInvariants =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma fin_successor_invariant_constant {n : ℕ} {β : Type*} (f : Fin (n + 1) → β)
    (h : ∀ k, f (k + 1) = f k) (i j : Fin (n + 1)) : f i = f j := by
  have hzero (k : Fin (n + 1)) : f k = f 0 := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have hn : k.castSucc ≠ Fin.last n := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      have heq : k.castSucc + 1 = k.succ := by
        apply Fin.ext
        rw [Fin.val_add_one, if_neg hn]
        rfl
      have hs : f k.succ = f k.castSucc := by simpa only [heq] using h k.castSucc
      exact hs.trans ih
  exact (hzero i).trans (hzero j).symm

theorem ContactOrderData.successor_invariant_constant
    {Y : Fin 8 → ℝ³} {c : ℝ} {i : Fin 8} (D : ContactOrderData Y c i)
    {β : Type*} (f : ContactNeighbor Y c i → β) (hf : ∀ j, f (D.successor j) = f j)
    (j k : ContactNeighbor Y c i) : f j = f k := by
  obtain ⟨a, rfl⟩ := D.labelEquiv.surjective j
  obtain ⟨b, rfl⟩ := D.labelEquiv.surjective k
  apply fin_successor_invariant_constant (fun l => f (D.labelEquiv l)) _ a b
  intro l
  simpa only [D.successor_label] using hf (D.labelEquiv l)

theorem contactRotate_invariant_at_base (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {β : Type*} (v : ContactDart Y c → β)
    (hv : ∀ d, v (contactRotate Y c hY hc d) = v d)
    (i : Fin 8) (j k : ContactNeighbor Y c i) : v ⟨i, j⟩ = v ⟨i, k⟩ := by
  classical
  have hne : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c := ⟨j, j.property⟩
  let D := Classical.choice (contact_order_exists Y c i hY hc hne)
  apply D.successor_invariant_constant (fun j => v ⟨i, j⟩) _ j k
  intro l
  have h := hv ⟨i, l⟩
  change v ⟨i, contactRotateAt Y c hY hc i l⟩ = v ⟨i, l⟩ at h
  simpa only [contactRotateAt, dif_pos hne] using h

def contactBaseDart (Y : Fin 8 → ℝ³) (c : ℝ)
    (hne : ∀ i, ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) (i : Fin 8) : ContactDart Y c :=
  ⟨i, ⟨Classical.choose (hne i), Classical.choose_spec (hne i)⟩⟩

/-- Functions fixed by rotation are precisely functions on the eight
vertices, once isolated vertices have been excluded. -/
def contactRotationFixedEquiv (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∀ i, ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) :
    (Fin 8 → ℝ) ≃ₗ[ℝ] isometryFixed (permutationIsometry (contactRotate Y c hY hc)) where
  toFun f := ⟨WithLp.toLp 2 (fun d : ContactDart Y c => f d.1), by
    change permutationIsometry (contactRotate Y c hY hc) _ = _
    ext d
    rfl⟩
  invFun v i := v.val (contactBaseDart Y c hne i)
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    ext d
    change v.val (contactBaseDart Y c hne d.1) = v.val d
    exact contactRotate_invariant_at_base Y c hY hc v.val
      (fun d => congrArg (fun w : EuclideanSpace ℝ (ContactDart Y c) => w d) v.property)
      d.1 (contactBaseDart Y c hne d.1).2 d.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem contact_rotation_orbit_count (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∀ i, ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) :
    Fintype.card (PermutationOrbit (contactRotate Y c hY hc)) = 8 := by
  rw [← permutation_fixed_finrank, ← (contactRotationFixedEquiv Y c hY hc hne).finrank_eq]
  simp

lemma permutation_isometry_fixed_symm {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    isometryFixed (permutationIsometry e.symm) = isometryFixed (permutationIsometry e) := by
  ext v
  constructor
  · intro hv
    change permutationIsometry e v = v
    ext i
    change v (e i) = v i
    have h := congrArg (fun w : EuclideanSpace ℝ α => w (e i)) hv
    change v (e.symm (e i)) = v (e i) at h
    simpa only [e.symm_apply_apply] using h.symm
  · intro hv
    change permutationIsometry e.symm v = v
    ext i
    change v (e.symm i) = v i
    have h := congrArg (fun w : EuclideanSpace ℝ α => w (e.symm i)) hv
    change v (e (e.symm i)) = v (e.symm i) at h
    simpa only [e.apply_symm_apply] using h.symm

lemma permutation_orbit_symm_card {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    Fintype.card (PermutationOrbit e.symm) = Fintype.card (PermutationOrbit e) := by
  rw [← permutation_fixed_finrank, permutation_isometry_fixed_symm, permutation_fixed_finrank]

theorem contact_joint_invariants_constant (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf)
    (hirr : PackingIrreducible c Y)
    (hne : ∀ i, ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c)
    (v : EuclideanSpace ℝ (ContactDart Y c))
    (hrev : ∀ d, v (contactReverse Y c d) = v d)
    (hrot : ∀ d, v ((contactRotate Y c hY hc).symm d) = v d) :
    ∀ d e, v d = v e := by
  have hrot' (d : ContactDart Y c) : v (contactRotate Y c hY hc d) = v d := by
    simpa only [Equiv.symm_apply_apply] using (hrot (contactRotate Y c hY hc d)).symm
  let g : Fin 8 → ℝ := fun i => v (contactBaseDart Y c hne i)
  have hbase (d : ContactDart Y c) : v d = g d.1 :=
    contactRotate_invariant_at_base Y c hY hc v hrot' d.1 d.2 (contactBaseDart Y c hne d.1).2
  have hadj (i j : Fin 8) (hij : ContactAdj Y c i j) : g i = g j := by
    let d : ContactDart Y c := ⟨i, ⟨j, hij.1.symm, hij.2⟩⟩
    exact (hbase d).symm.trans ((hrev d).symm.trans (hbase (contactReverse Y c d)))
  have hne' (i : Fin 8) : ∃ j, ContactAdj Y c i j := by
    obtain ⟨j, hj, hc⟩ := hne i
    exact ⟨j, hj.symm, hc⟩
  have hpath (i j : Fin 8) : ContactReachable Y c i j := by
    apply (mem_contactComponent Y c i j).mp
    rw [unique_nontrivial_contact_component Y c hY.1 hc.1 hcupper hirr i j (hne' i) (hne' j)]
    exact contactComponent_root Y c j
  have hg (i j : Fin 8) : g i = g j := by
    have hp := hpath i j
    induction hp with
    | refl => rfl
    | tail hpath hstep ih => exact ih.trans (hadj _ _ hstep)
  intro d e
  exact (hbase d).trans ((hg d.1 e.1).trans (hbase e).symm)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactEulerBound =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma involution_cycle_length {α : Type*} (e : Equiv.Perm α)
    (hinv : Function.Involutive e) (hne : ∀ x, e x ≠ x) (C : PermutationCycle e) :
    C.size + 1 = 2 := by
  have hn : 1 < C.size + 1 := by
    by_contra hn
    have hs : C.size = 0 := by omega
    have heq : (0 : Fin (C.size + 1)) + 1 = 0 := by apply Fin.ext; simp [hs]
    have h := C.step 0
    rw [heq] at h
    exact hne (C.point 0) h
  have hcycle : C.point ((0 + 1) + 1) = C.point 0 := by
    rw [← C.step, ← C.step]
    exact hinv (C.point 0)
  have hfin := C.injective hcycle
  have hval := congrArg Fin.val hfin
  have hmod : 2 % (C.size + 1) = 0 := by
    simpa [Fin.val_add, Nat.mod_eq_of_lt hn] using hval
  have hle := Nat.le_of_dvd (by decide : 0 < 2) (Nat.dvd_of_mod_eq_zero hmod)
  omega

theorem contact_reverse_dart_count (Y : Fin 8 → ℝ³) (c : ℝ) :
    Fintype.card (ContactDart Y c) = 2 * Fintype.card (PermutationOrbit (contactReverse Y c)) := by
  classical
  have hinv : Function.Involutive (contactReverse Y c) := fun _ => rfl
  have hne (d : ContactDart Y c) : contactReverse Y c d ≠ d := by
    intro h
    exact d.2.property.1 (congrArg Sigma.fst h)
  have hsum := sum_permutation_cycle_lengths (contactReverse Y c)
  simp only [involution_cycle_length (contactReverse Y c) hinv hne] at hsum
  simpa [mul_comm] using hsum.symm

/-- The Euler upper bound for the actual connected rotation system. This
is sufficient for the packing argument: its area inequality forces equality
in the relevant packing range. -/
theorem contact_euler_upper_bound (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf)
    (hirr : PackingIrreducible c Y)
    (hne : ∀ i, ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) :
    2 * Fintype.card (ContactBoundaryOrbit Y c hY hc) + 12 ≤ Fintype.card (ContactDart Y c) := by
  have h := connected_permutation_cycle_bound (contactReverse Y c) (contactRotate Y c hY hc).symm
    (contactBaseDart Y c hne 0) (contact_joint_invariants_constant Y c hY hc hcupper hirr hne)
  rw [permutation_orbit_symm_card, contact_rotation_orbit_count Y c hY hc hne] at h
  change Fintype.card (PermutationOrbit (contactReverse Y c)) + 8 +
    Fintype.card (ContactBoundaryOrbit Y c hY hc) ≤ Fintype.card (ContactDart Y c) + 2 at h
  have hD := contact_reverse_dart_count Y c
  omega

theorem contact_euler_upper_bound_of_support (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    2 * Fintype.card (ContactBoundaryOrbit Y c hY hc) + 12 ≤ Fintype.card (ContactDart Y c) := by
  exact contact_euler_upper_bound Y c hY hc hcupper hirr
    (no_isolated_vertices_of_boundary_support Y c hY hc hcupper hirr hbound hne hsupport)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.BoundaryReindex =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def finIndexEquiv {m n : ℕ} (h : m = n) : Fin m ≃ Fin n where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := by subst n; rfl
  right_inv _ := by subst n; rfl

lemma fin_cast_add_one {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) (i : Fin m) :
    Fin.cast h (i + 1) = Fin.cast h i + 1 := by subst n; rfl

lemma fin_cast_sub_one {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) (i : Fin m) :
    Fin.cast h (i - 1) = Fin.cast h i - 1 := by subst n; rfl

namespace ContactBoundaryCycle

variable {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}

def reindex (C : ContactBoundaryCycle Y c hY hc) {n : ℕ} (hlen : C.size + 1 = n) : Fin n → Fin 8 :=
  fun j => C.vertex (Fin.cast hlen.symm j)

theorem reindex_injective (C : ContactBoundaryCycle Y c hY hc) {n : ℕ}
    (hlen : C.size + 1 = n) (hsupport : C.StrictSupport) : Function.Injective (C.reindex hlen) := by
  intro i j heq
  have h := C.vertex_injective_of_support hsupport heq
  exact Fin.ext (congrArg (fun k : Fin (C.size + 1) => k.val) h)

theorem reindex_side (C : ContactBoundaryCycle Y c hY hc) {n : ℕ} [NeZero n]
    (hlen : C.size + 1 = n) (j : Fin n) :
    inner ℝ (Y (C.reindex hlen j)) (Y (C.reindex hlen (j + 1))) = c := by
  unfold reindex
  rw [fin_cast_add_one]
  exact C.contact _

theorem reindex_triangle_contacts (C : ContactBoundaryCycle Y c hY hc)
    (hlen : C.size + 1 = 3) (i j : Fin 3) (hij : i ≠ j) :
    inner ℝ (Y (C.reindex hlen i)) (Y (C.reindex hlen j)) = c := by
  have h01 := C.reindex_side hlen 0
  have h12 := C.reindex_side hlen 1
  have h20 := C.reindex_side hlen 2
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact h01
    | exact h12
    | exact h20
    | exact (real_inner_comm _ _).trans h01
    | exact (real_inner_comm _ _).trans h12
    | exact (real_inner_comm _ _).trans h20

theorem reindex_diagonal (C : ContactBoundaryCycle Y c hY hc)
    (hlen : C.size + 1 = 4) (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hsupport : C.StrictSupport) (i j : Fin 4)
    (hji : j ≠ i) (hjnext : j ≠ i + 1) (hjprev : j ≠ i - 1) :
    inner ℝ (Y (C.reindex hlen i)) (Y (C.reindex hlen j)) < c := by
  apply C.nonadjacent_inner_lt hirr hbound hsupport
  · intro heq
    exact hji (Fin.ext (congrArg (fun k : Fin (C.size + 1) => k.val) heq))
  · rw [← fin_cast_add_one]
    intro heq
    exact hjnext (Fin.ext (congrArg (fun k : Fin (C.size + 1) => k.val) heq))
  · rw [← fin_cast_sub_one]
    intro heq
    exact hjprev (Fin.ext (congrArg (fun k : Fin (C.size + 1) => k.val) heq))

theorem reindex_triangle_angle (C : ContactBoundaryCycle Y c hY hc)
    (hlen : C.size + 1 = 3) (j : Fin 3) :
    contactAngle c (Y (C.reindex hlen (j + 1))) (Y (C.reindex hlen (j - 1))) =
      Real.arccos (c / (1 + c)) := by
  apply equilateral_contact_angle _ _ c hc
  apply C.reindex_triangle_contacts hlen
  fin_cases j <;> decide

theorem reindex_quadrilateral_angle (C : ContactBoundaryCycle Y c hY hc)
    (hlen : C.size + 1 = 4) (j : Fin 4) :
    contactAngle c (Y (C.reindex hlen (j + 1))) (Y (C.reindex hlen (j - 1))) =
      quadrilateralAngle c (fun k => Y (C.reindex hlen k)) j := by
  rw [quadrilateralAngle, contactAngle_comm]
  have hj : j + 3 = j - 1 := by fin_cases j <;> decide
  rw [hj]

theorem reindex_corner_sum (C : ContactBoundaryCycle Y c hY hc) {n : ℕ} [NeZero n]
    (hlen : C.size + 1 = n) (v : Fin 8) :
    (∑ j : Fin n, (if C.reindex hlen j = v then (1 : ℝ) else 0) *
      contactAngle c (Y (C.reindex hlen (j + 1))) (Y (C.reindex hlen (j - 1)))) =
      ∑ i, (if C.vertex i = v then (1 : ℝ) else 0) *
        contactAngle c (Y (C.vertex (i + 1))) (Y (C.vertex (i - 1))) := by
  classical
  simp only [reindex, fin_cast_add_one, fin_cast_sub_one]
  exact Equiv.sum_comp (finIndexEquiv hlen.symm) (fun i =>
    (if C.vertex i = v then (1 : ℝ) else 0) *
      contactAngle c (Y (C.vertex (i + 1))) (Y (C.vertex (i - 1))))

end ContactBoundaryCycle

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.BoundaryFaceArrays =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev BoundaryOfLength (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :=
  {f : ContactBoundaryOrbit Y c hY hc // (boundaryOrbitCycle Y c hY hc f).size + 1 = n}

def boundaryArray (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    Fin (Fintype.card (BoundaryOfLength Y c hY hc n)) → Fin n → Fin 8 :=
  fun f => (boundaryOrbitCycle Y c hY hc ((Fintype.equivFin (BoundaryOfLength Y c hY hc n)).symm f).val).reindex
    ((Fintype.equivFin (BoundaryOfLength Y c hY hc n)).symm f).property

def boundaryCornerSum {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0 : ℝ) 1} (C : ContactBoundaryCycle Y c hY hc) (v : Fin 8) : ℝ :=
  ∑ i, (if C.vertex i = v then (1 : ℝ) else 0) *
    contactAngle c (Y (C.vertex (i + 1))) (Y (C.vertex (i - 1)))

theorem boundaryArray_corner_sum (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) [NeZero n] (v : Fin 8) :
    (∑ f, ∑ j, (if boundaryArray Y c hY hc n f j = v then (1 : ℝ) else 0) *
      contactAngle c (Y (boundaryArray Y c hY hc n f (j + 1)))
        (Y (boundaryArray Y c hY hc n f (j - 1)))) =
      ∑ f : BoundaryOfLength Y c hY hc n, boundaryCornerSum (boundaryOrbitCycle Y c hY hc f.val) v := by
  classical
  let e := (Fintype.equivFin (BoundaryOfLength Y c hY hc n)).symm
  calc
    _ = ∑ f, boundaryCornerSum (boundaryOrbitCycle Y c hY hc (e f).val) v := by
      apply Finset.sum_congr rfl
      intro f _
      exact (boundaryOrbitCycle Y c hY hc (e f).val).reindex_corner_sum (e f).property v
    _ = _ := Equiv.sum_comp e (fun f => boundaryCornerSum (boundaryOrbitCycle Y c hY hc f.val) v)

theorem boundary_sum_by_length (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    {M : Type*} [AddCommMonoid M] (w : ContactBoundaryOrbit Y c hY hc → M) :
    (∑ f : BoundaryOfLength Y c hY hc 3, w f.val) +
      (∑ f : BoundaryOfLength Y c hY hc 4, w f.val) = ∑ f, w f := by
  classical
  let p := fun f : ContactBoundaryOrbit Y c hY hc => (boundaryOrbitCycle Y c hY hc f).size + 1 = 3
  have hiff (f : ContactBoundaryOrbit Y c hY hc) :
      ¬ p f ↔ (boundaryOrbitCycle Y c hY hc f).size + 1 = 4 := by
    have h := (boundaryOrbitCycle Y c hY hc f).three_or_four_of_support hirr hcupper
      (hsupport (boundaryOrbitCycle Y c hY hc f))
    dsimp [p]
    omega
  let e := Equiv.subtypeEquivRight hiff
  have heq : (∑ f : {f // ¬ p f}, w f.val) = ∑ f : BoundaryOfLength Y c hY hc 4, w f.val :=
    Equiv.sum_comp e (fun f => w f.val)
  have h := Fintype.sum_subtype_add_sum_subtype p w
  rw [heq] at h
  exact h

theorem boundary_length_counts (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    Fintype.card (BoundaryOfLength Y c hY hc 3) + Fintype.card (BoundaryOfLength Y c hY hc 4) =
      Fintype.card (ContactBoundaryOrbit Y c hY hc) ∧
    3 * Fintype.card (BoundaryOfLength Y c hY hc 3) + 4 * Fintype.card (BoundaryOfLength Y c hY hc 4) =
      Fintype.card (ContactDart Y c) := by
  classical
  constructor
  · simpa using boundary_sum_by_length Y c hY hc hcupper hirr hsupport (fun _ => (1 : ℕ))
  · have h := boundary_sum_by_length Y c hY hc hcupper hirr hsupport
      (fun f => (boundaryOrbitCycle Y c hY hc f).size + 1)
    have h3 : ∀ f : BoundaryOfLength Y c hY hc 3, (boundaryOrbitCycle Y c hY hc f.val).size + 1 = 3 :=
      fun f => f.property
    have h4 : ∀ f : BoundaryOfLength Y c hY hc 4, (boundaryOrbitCycle Y c hY hc f.val).size + 1 = 4 :=
      fun f => f.property
    simp only [h3, h4, Finset.sum_const, Finset.card_univ, smul_eq_mul, boundary_cycles_count_darts] at h
    simpa [mul_comm] using h

theorem boundary_array_euler_bound (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    12 ≤ Fintype.card (BoundaryOfLength Y c hY hc 3) + 2 * Fintype.card (BoundaryOfLength Y c hY hc 4) := by
  have hEuler := contact_euler_upper_bound_of_support Y c hY hc hcupper hirr hbound hne hsupport
  have hcounts := boundary_length_counts Y c hY hc hcupper hirr hsupport
  omega

lemma faceIncidentSum_eq_indicator {g m : ℕ} (V : Fin g → Fin m → Fin 8)
    (f : Fin g → Fin m → ℝ) (v : Fin 8) :
    faceIncidentSum V f v = ∑ i, ∑ j, (if V i j = v then (1 : ℝ) else 0) * f i j := by
  classical
  simp [faceIncidentSum, faceCornersAt, Finset.sum_filter, Fintype.sum_prod_type, ite_mul]

theorem boundary_array_angle_sum (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (v : Fin 8) :
    (faceCornerCount (boundaryArray Y c hY hc 3) v : ℝ) * Real.arccos (c / (1 + c)) +
      faceIncidentSum (boundaryArray Y c hY hc 4)
        (fun f j => quadrilateralAngle c (fun k => Y (boundaryArray Y c hY hc 4 f k)) j) v =
      2 * Real.pi := by
  classical
  have htri (f) (j : Fin 3) :
      contactAngle c (Y (boundaryArray Y c hY hc 3 f (j + 1)))
        (Y (boundaryArray Y c hY hc 3 f (j - 1))) = Real.arccos (c / (1 + c)) := by
    unfold boundaryArray
    apply ContactBoundaryCycle.reindex_triangle_angle
  have hquad (f) (j : Fin 4) :
      contactAngle c (Y (boundaryArray Y c hY hc 4 f (j + 1)))
        (Y (boundaryArray Y c hY hc 4 f (j - 1))) =
      quadrilateralAngle c (fun k => Y (boundaryArray Y c hY hc 4 f k)) j := by
    unfold boundaryArray
    apply ContactBoundaryCycle.reindex_quadrilateral_angle
  have h3 := boundaryArray_corner_sum Y c hY hc 3 v
  have h4 := boundaryArray_corner_sum Y c hY hc 4 v
  simp_rw [htri] at h3
  simp_rw [hquad] at h4
  rw [← faceIncidentSum_eq_indicator, faceIncidentSum_const] at h3
  rw [← faceIncidentSum_eq_indicator] at h4
  rw [h3, h4, boundary_sum_by_length Y c hY hc hcupper hirr hsupport
    (fun f => boundaryCornerSum (boundaryOrbitCycle Y c hY hc f) v)]
  exact boundary_corner_sum_at_vertex Y c hY hc hirr v
    (no_isolated_vertices_of_boundary_support Y c hY hc hcupper hirr hbound hne hsupport v)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SupportedTiling =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- All face arrays, their actual angle sums, and the Euler bound are
constructed from the boundary orbits. The only geometric hypothesis left
here is strict support of the actual boundary cycles. -/
def supportedContactTilingData (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c ≤ aInf) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) : ContactTilingData Y c where
  triCount := Fintype.card (BoundaryOfLength Y c hY hc 3)
  quadCount := Fintype.card (BoundaryOfLength Y c hY hc 4)
  tri := boundaryArray Y c hY hc 3
  quad := boundaryArray Y c hY hc 4
  tri_injective f := by
    unfold boundaryArray
    apply ContactBoundaryCycle.reindex_injective
    exact hsupport _
  quad_injective f := by
    unfold boundaryArray
    apply ContactBoundaryCycle.reindex_injective
    exact hsupport _
  tri_contacts f i j hij := by
    unfold boundaryArray
    exact ContactBoundaryCycle.reindex_triangle_contacts _ _ i j hij
  quad_contacts f j := by
    unfold boundaryArray
    exact ContactBoundaryCycle.reindex_side _ _ j
  quad_diagonal02 f := by
    unfold boundaryArray
    apply ContactBoundaryCycle.reindex_diagonal _ _ hirr hbound (hsupport _) <;> decide
  quad_diagonal13 f := by
    unfold boundaryArray
    apply ContactBoundaryCycle.reindex_diagonal _ _ hirr hbound (hsupport _) <;> decide
  angle_sum v := boundary_array_angle_sum Y c hY hc hcupper hirr hbound hne hsupport v
  euler_lower_bound := boundary_array_euler_bound Y c hY hc hcupper hirr hbound hne hsupport








end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.BoundaryAdjacency =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ContactBoundaryCycle

variable {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}

lemma edge_vertex_nonneg (C : ContactBoundaryCycle Y c hY hc) (hsupport : C.StrictSupport)
    (i k : Fin (C.size + 1)) :
    0 ≤ inner ℝ (crossVec (Y (C.vertex i)) (Y (C.vertex (i + 1)))) (Y (C.vertex k)) := by
  by_cases hk : k = i
  · subst k; simp [crossVec_inner_left]
  by_cases hk' : k = i + 1
  · subst k; simp [crossVec_inner_right]
  exact (hsupport i k hk hk').le

theorem reverse_not_in_cycle (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hsupport : C.StrictSupport)
    (i j : Fin (C.size + 1)) : C.point j ≠ contactReverse Y c (C.point i) := by
  intro heq
  have hvertex : C.vertex j = C.vertex (i + 1) := by
    rw [C.vertex_next]
    exact congrArg Sigma.fst heq
  have hji : j = i + 1 := C.vertex_injective_of_support hsupport hvertex
  have hback : C.vertex (i + 1 + 1) = C.vertex i := by
    rw [← hji, C.vertex_next]
    exact congrArg (fun d : ContactDart Y c => d.2.val) heq
  have h := C.strict_turn hirr i
  rw [hback, crossVec_inner_left] at h
  exact lt_irrefl 0 h

theorem triangle_contacts (C : ContactBoundaryCycle Y c hY hc) (hlen : C.size + 1 = 3)
    (i j : Fin (C.size + 1)) (hij : i ≠ j) : inner ℝ (Y (C.vertex i)) (Y (C.vertex j)) = c := by
  have hcast : Fin.cast hlen i ≠ Fin.cast hlen j := by
    intro heq
    exact hij (Fin.ext (congrArg (fun k : Fin 3 => k.val) heq))
  exact C.reindex_triangle_contacts hlen (Fin.cast hlen i) (Fin.cast hlen j) hcast

end ContactBoundaryCycle

theorem opposite_boundary_orbit (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (f : ContactBoundaryOrbit Y c hY hc) (i : Fin ((boundaryOrbitCycle Y c hY hc f).size + 1)) :
    ∃ (g : ContactBoundaryOrbit Y c hY hc) (j : Fin ((boundaryOrbitCycle Y c hY hc g).size + 1)),
      g ≠ f ∧ (boundaryOrbitCycle Y c hY hc g).point j =
        contactReverse Y c ((boundaryOrbitCycle Y c hY hc f).point i) := by
  obtain ⟨⟨g, j⟩, heq⟩ := (cyclePartitionMap_bijective (contactFaceNext Y c hY hc)).2
    (contactReverse Y c ((boundaryOrbitCycle Y c hY hc f).point i))
  refine ⟨g, j, ?_, heq⟩
  intro h
  subst g
  exact (boundaryOrbitCycle Y c hY hc f).reverse_not_in_cycle hirr (hsupport _) i j heq

lemma boundaryArray_ofLength (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (f : BoundaryOfLength Y c hY hc n) (j : Fin n) :
    boundaryArray Y c hY hc n ((Fintype.equivFin (BoundaryOfLength Y c hY hc n)) f) j =
      (boundaryOrbitCycle Y c hY hc f.val).reindex f.property j := by
  unfold boundaryArray
  simp only [Equiv.symm_apply_apply]



































































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactChainConvexity =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

















































































































































lemma contactDart_ext {Y : Fin 8 → ℝ³} {c : ℝ} {d e : ContactDart Y c}
    (hbase : d.1 = e.1) (htip : d.2.val = e.2.val) : d = e := by
  rcases d with ⟨i, j, hj⟩
  rcases e with ⟨k, l, hl⟩
  dsimp at hbase htip
  subst k
  subst l
  rfl

namespace ContactBoundaryCycle

variable {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}
























































end ContactBoundaryCycle

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.RhombusOrientation =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)



















































/-- The two diagonal midpoints of a spherical contact quadrilateral lie
on the same ray. The identity is obtained from its rank-three Gram matrix. -/
theorem contact_rhombus_sum_relation (a b d e : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) (he : ‖e‖ = 1)
    (had : a ≠ d) (hbe : b ≠ e)
    (hab : inner ℝ a b = c) (hbd : inner ℝ b d = c)
    (hde : inner ℝ d e = c) (hea : inner ℝ e a = c) :
    (1 + inner ℝ a d) • (b + e) = (2 * c) • (a + d) := by
  let Q : Fin 4 → ℝ³ := ![a, b, d, e]
  have hQ : ∀ i, ‖Q i‖ = 1 := by
    intro i
    fin_cases i <;> simp [Q, ha, hb, hd, he]
  have hrel := rhombus_diagonal_identity Q c hQ had hbe hab hbd hde hea
  change (1 + inner ℝ a d) * (1 + inner ℝ b e) = 4 * c ^ 2 at hrel
  have hba : inner ℝ b a = c := (real_inner_comm a b).trans hab
  have hdb : inner ℝ d b = c := (real_inner_comm b d).trans hbd
  have hed : inner ℝ e d = c := (real_inner_comm d e).trans hde
  have hae : inner ℝ a e = c := (real_inner_comm e a).trans hea
  have hda : inner ℝ d a = inner ℝ a d := real_inner_comm a d
  have heb : inner ℝ e b = inner ℝ b e := real_inner_comm b e
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq, ha, hb, hd, he, one_pow,
    hab, hbd, hde, hea, hba, hdb, hed, hae, hda, heb]
  nlinarith [congrArg (fun t : ℝ => (1 + inner ℝ a d) * t) hrel]






































end SquareAntiprismVerification
end
end

-- ===================== AllS.Units.N_GI.N_push.N_common_radius =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem push_common_radius (Y : Fin 8 → Point) (i : Fin 8) (c : ℝ)
    (hY : ∀ j, ‖Y j‖ = 1) (hc : 0 < c) (hbound : PackingInnerBound c Y)
    (hneighbors : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c)
    (v : Point) (hv : ‖v‖ = 1) (horth : inner ℝ (Y i) v = 0)
    (hcontact : ∀ j, j ≠ i → inner ℝ (Y i) (Y j) = c → inner ℝ v (Y j) ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Fin 8 → Point, (∀ j, ‖Z j‖ = 1) ∧ PackingInnerBound c Z ∧
      dist Z Y < ε ∧ packingContacts c Z ⊂ packingContacts c Y :=
  pushing_configuration Y i c hY hc hbound hneighbors v hv horth hcontact ε hε

#print axioms push_common_radius

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_push.N_assemble =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem push_assemble (Y : Fin 8 → Point) (i : Fin 8) (c : ℝ)
    (hY : ∀ j, ‖Y j‖ = 1) (hc : 0 < c) (hbound : PackingInnerBound c Y)
    (hneighbors : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c)
    (v : Point) (hv : ‖v‖ = 1) (horth : inner ℝ (Y i) v = 0)
    (hcontact : ∀ j, j ≠ i → inner ℝ (Y i) (Y j) = c → inner ℝ v (Y j) ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Fin 8 → Point, (∀ j, ‖Z j‖ = 1) ∧ PackingInnerBound c Z ∧
      dist Z Y < ε ∧ packingContacts c Z ⊂ packingContacts c Y :=
  push_common_radius Y i c hY hc hbound hneighbors v hv horth hcontact ε hε

#print axioms push_assemble
end Blueprint.Thomson.Tail.Implementation
end
end
