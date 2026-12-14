import Lean_Code.All2
import Lean_Code.All1
import Lean_Code.PackingConstants
import Lean_Code.All
import AllS.Units.N_GI.N_contact_taylor.All

/-! Amalgamation (`tools/pilot/merge.py`) of 52 modules, in this order:
  Lean_Code.WeakBoundarySupport
  Lean_Code.SphericalArcSupport
  Lean_Code.GreatCircleShortening
  Lean_Code.SphericalArcStability
  Lean_Code.SphericalLocalConnectivity
  Lean_Code.FinitePatchChains
  Lean_Code.PatchChainMinimization
  Lean_Code.CompactArcPatches
  Lean_Code.FiniteArcPatchCover
  Lean_Code.SphericalConvexPatches
  Lean_Code.LocalSphericalModels
  Lean_Code.AngularArcParametrization
  Lean_Code.PatchChainSplicing
  Lean_Code.GreatCircleCorners
  Lean_Code.ShortestChainCorners
  Lean_Code.ReducedPatchChains
  Lean_Code.GreatCircleFrames
  Lean_Code.ShortestChainGreatCircle
  Lean_Code.GreatCircleTrace
  Lean_Code.TracePatchSubdivision
  Lean_Code.ShortArcPatchChains
  Lean_Code.InteriorChainShortening
  Lean_Code.SphericalRegionInterior
  Lean_Code.GreatCircleInteriorPropagation
  Lean_Code.LocalToGlobalArcConvexity
  Lean_Code.SphericalComplementRegions
  Lean_Code.ContactGraphTrace
  Lean_Code.ContactArcLocalGeometry
  Lean_Code.SolidAngleAlgebra
  Lean_Code.SolidAngleDerivative
  Lean_Code.SolidAngleDomain
  Lean_Code.CycleSeparationValue
  Lean_Code.CycleEdgeSeparation
  Lean_Code.ContactSimpleCycles
  Lean_Code.ContactCycleEmbedding
  Lean_Code.ContactEndpointGeometry
  Lean_Code.SphericalCapPaths
  Lean_Code.SphericalWedgePaths
  Lean_Code.CycleVertexSeparation
  Lean_Code.ContactLocalStars
  Lean_Code.ContactSectorNeighborhoods
  Lean_Code.ComponentWedgeModel
  Lean_Code.ContactVertexFaceModel
  Lean_Code.ContactEdgeFaceModel
  Lean_Code.PuncturedSphericalCaps
  Lean_Code.ContactFaceLocalModels
  Lean_Code.FaceEdgePropagation
  Lean_Code.FaceDartPropagation
  Lean_Code.EnergyBounds
  AllS.Units.N_GI.N_rank_positive.N_positive_max
  AllS.Units.N_GI.N_rank_positive.N_assemble
  Lean_Code.StationarityAlgebra
-/

-- ===================== Lean_Code.WeakBoundarySupport =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- On a supporting great circle, the outgoing contact ray is unique once
the side containing a strictly positive witness is specified. -/
lemma supporting_contact_ray_unique (p a d b : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hpa : inner ℝ p a = c) (hpb : inner ℝ p b = c)
    (ht : 0 < inner ℝ (crossVec p a) d)
    (hplane : inner ℝ (crossVec p a) b = 0)
    (hside : 0 ≤ inner ℝ (crossVec p b) d) : b = a := by
  let t := inner ℝ (crossVec p a) d
  let A := inner ℝ (crossVec a d) b / t
  let B := inner ℝ (crossVec d p) b / t
  have ht0 : t ≠ 0 := ht.ne'
  have hrep : b = A • p + B • a := by
    have h := congrArg (fun v : ℝ³ => t⁻¹ • v) (triple_cramer p a d b)
    simpa [t, A, B, hplane, smul_add, smul_smul, ht.ne',
      div_eq_mul_inv, mul_comm] using h
  have hB : 0 ≤ B := by
    have heq : inner ℝ (crossVec p b) d = B * t := by
      rw [hrep]
      simp [crossVec, inner_coordinate_sum, Fin.sum_univ_succ, t]
      <;> ring
    rw [heq] at hside
    exact nonneg_of_mul_nonneg_left hside ht
  have hlin : A + B * c = c := by
    rw [hrep] at hpb
    simpa [inner_add_right, inner_smul_right, hp, hpa] using hpb
  have hsq : A ^ 2 + B ^ 2 + 2 * A * B * c = 1 := by
    have h := real_inner_self_eq_norm_sq b
    rw [hb, hrep] at h
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hp, ha,
      hpa, show inner ℝ a p = c from (real_inner_comm p a).trans hpa] at h
    nlinarith [h]
  have hfac : (1 - c ^ 2) * (B ^ 2 - 1) = 0 := by
    have hA : A = c - B * c := by linarith
    rw [hA] at hsq
    nlinarith [hsq]
  have hcpos : 0 < 1 - c ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 - c by linarith [hc.2])
      (show 0 < 1 + c by linarith [hc.1])]
  have hBsq : B ^ 2 = 1 := by
    have h := (mul_eq_zero.mp hfac).resolve_left hcpos.ne'
    linarith
  have hB1 : B = 1 := by nlinarith
  have hA0 : A = 0 := by rw [hB1] at hlin; linarith
  simpa [hA0, hB1] using hrep

/-- Weak support at an edge and the two neighboring edges is strict at a
separated unit point which is not an endpoint. This is the algebraic version
of excluding an extension through a strictly convex polygon corner. -/
lemma contact_edge_strict_of_weak_neighbors (p a b d z : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hab : inner ℝ a b = c)
    (hprev : 0 < inner ℝ (crossVec p a) b)
    (hnext : 0 < inner ℝ (crossVec a b) d)
    (hpz : 0 ≤ inner ℝ (crossVec p a) z)
    (haz : 0 ≤ inner ℝ (crossVec a b) z)
    (hbz : 0 ≤ inner ℝ (crossVec b d) z)
    (hsepA : inner ℝ a z ≤ c) (hsepB : inner ℝ b z ≤ c) :
    0 < inner ℝ (crossVec a b) z := by
  by_contra hnot
  have hzero : inner ℝ (crossVec a b) z = 0 := le_antisymm (le_of_not_gt hnot) haz
  let t := inner ℝ (crossVec a b) d
  let A := inner ℝ (crossVec b d) z / t
  let B := inner ℝ (crossVec d a) z / t
  have hA : 0 ≤ A := div_nonneg hbz hnext.le
  have hrep : z = A • a + B • b := by
    have h := congrArg (fun v : ℝ³ => t⁻¹ • v) (triple_cramer a b d z)
    simpa [t, A, B, hzero, smul_add, smul_smul, hnext.ne',
      div_eq_mul_inv, mul_comm] using h
  have hB : 0 ≤ B := by
    rw [hrep] at hpz
    simp only [inner_add_right, inner_smul_right, crossVec_inner_right,
      mul_zero, zero_add] at hpz
    exact nonneg_of_mul_nonneg_left hpz hprev
  have hnorm : 1 ≤ A + B := by
    have h := norm_add_le (A • a) (B • b)
    rw [← hrep, hz, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hA, abs_of_nonneg hB, ha, hb] at h
    simpa using h
  have hsum : (1 + c) * (A + B) ≤ 2 * c := by
    rw [hrep] at hsepA hsepB
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      ha, hb, hab, show inner ℝ b a = c from (real_inner_comm a b).trans hab] at hsepA hsepB
    nlinarith [hsepA, hsepB]
  nlinarith [mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 1 + c by linarith [hc.1]), hc.2]

namespace ContactBoundaryCycle

variable {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y}
  {hc : c ∈ Set.Ioo (0 : ℝ) 1}

/-- All boundary vertices are in the closed left halfspace of every edge. -/
def WeakSupport (C : ContactBoundaryCycle Y c hY hc) : Prop :=
  ∀ i j, 0 ≤ inner ℝ (crossVec (Y (C.vertex i))
    (Y (C.vertex (i + 1)))) (Y (C.vertex j))

theorem vertex_injective_of_weak_support (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hs : C.WeakSupport) :
    Function.Injective C.vertex := by
  intro i j hij
  have hpq : inner ℝ (crossVec (Y (C.vertex i)) (Y (C.vertex (i + 1))))
      (Y (C.vertex (j + 1))) = 0 := by
    have h1 := hs i (j + 1)
    have h2 := hs j (i + 1)
    rw [← hij, triple_cyclic, crossVec_swap, inner_neg_left,
      ← triple_cyclic] at h2
    linarith
  have htip : Y (C.vertex (j + 1)) = Y (C.vertex (i + 1)) := by
    apply supporting_contact_ray_unique (Y (C.vertex i)) (Y (C.vertex (i + 1)))
      (Y (C.vertex (i + 1 + 1))) (Y (C.vertex (j + 1))) c
      (hY.1 _) (hY.1 _) (hY.1 _) hc (C.contact i)
    · simpa [hij] using C.contact j
    · exact C.strict_turn hirr i
    · exact hpq
    · simpa [hij] using hs j (i + 1 + 1)
  apply C.injective
  apply contactDart_ext
  · exact hij
  · simpa only [← C.vertex_next] using (hY.2 htip).symm

/-- Thus the shortest-path argument only has to establish closed-halfspace
support. Strict support and simplicity follow from checked contact geometry. -/
theorem strict_support_of_weak_support (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hs : C.WeakSupport) : C.StrictSupport := by
  have hinj := C.vertex_injective_of_weak_support hirr hs
  intro i j hji hjnext
  apply contact_edge_strict_of_weak_neighbors
    (Y (C.vertex (i - 1))) (Y (C.vertex i)) (Y (C.vertex (i + 1)))
    (Y (C.vertex (i + 1 + 1))) (Y (C.vertex j)) c
    (hY.1 _) (hY.1 _) (hY.1 _) hc (C.contact i)
  · simpa only [sub_add_cancel] using C.strict_turn hirr (i - 1)
  · exact C.strict_turn hirr i
  · simpa only [sub_add_cancel] using hs (i - 1) j
  · exact hs i j
  · exact hs (i + 1) j
  · exact hbound _ _ (fun h => hji (hinj h).symm)
  · exact hbound _ _ (fun h => hjnext (hinj h).symm)

end ContactBoundaryCycle
end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalArcSupport =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The normalized affine parametrization of a shorter spherical arc.
The antipodal case is excluded in the theorems that use it. -/
def shortSphereArc (a b : ℝ³) (t : ℝ) : ℝ³ :=
  sphereNormalize ((1 - t) • a + t • b)

lemma shortSphereArc_zero (a b : ℝ³) (ha : ‖a‖ = 1) : shortSphereArc a b 0 = a := by
  simp [shortSphereArc, sphereNormalize, ha]

lemma shortSphereArc_one (a b : ℝ³) (hb : ‖b‖ = 1) : shortSphereArc a b 1 = b := by
  simp [shortSphereArc, sphereNormalize, hb]

lemma unit_pair_sum_support (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hanti : a ≠ -b) : 0 < inner ℝ (a + b) a ∧ 0 < inner ℝ (a + b) b := by
  have hsum : a + b ≠ 0 := by
    intro h
    exact hanti (eq_neg_of_add_eq_zero_left h)
  have hn := norm_pos_iff.mpr hsum
  have hsq := real_inner_self_eq_norm_sq (a + b)
  simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    ha, hb, real_inner_comm b a] at hsq
  constructor <;>
    simp only [inner_add_left, real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a] <;>
    nlinarith [sq_pos_of_pos hn]

lemma shortSphereArc_combination_ne_zero (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hanti : a ≠ -b) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • a + t • b ≠ 0 := by
  obtain ⟨ha', hb'⟩ := unit_pair_sum_support a b ha hb hanti
  exact inner_pos_ne_zero (a + b) _ (positive_segment_inner (a + b) a b t ha' hb' ht)

lemma shortSphereArc_unit (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hanti : a ≠ -b) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖shortSphereArc a b t‖ = 1 :=
  sphereNormalize_unit _ (shortSphereArc_combination_ne_zero a b ha hb hanti t ht)

lemma shortSphereArc_continuousAt (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hanti : a ≠ -b) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (shortSphereArc a b) t := by
  have hcomb : ContinuousAt (fun s : ℝ => (1 - s) • a + s • b) t := by fun_prop
  exact ContinuousAt.comp (f := fun s : ℝ => (1 - s) • a + s • b)
    (sphereNormalize_continuousAt _
      (shortSphereArc_combination_ne_zero a b ha hb hanti t ht)) hcomb

/-- Convexity with respect to every nonantipodal shorter arc. It deliberately
does not require hemisphere containment or assume that no antipodal pair exists. -/
def ShortArcClosed (D : Set ℝ³) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ -b →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, shortSphereArc a b t ∈ D

/-- The shortest-path argument supplies `ShortArcClosed`. Once that is known,
local support at a single boundary point is global support of the whole set.
The proof handles potential antipodal points explicitly. -/
theorem global_halfspace_of_local_support (D : Set ℝ³)
    (hunit : ∀ x ∈ D, ‖x‖ = 1) (hconv : ShortArcClosed D)
    (z n : ℝ³) (hz : z ∈ D) (hplane : inner ℝ n z = 0)
    (hlocal : ∃ ε > 0, ∀ x ∈ D, dist x z < ε → 0 ≤ inner ℝ n x) :
    ∀ x ∈ D, 0 ≤ inner ℝ n x := by
  intro x hx
  by_contra hnot
  have hneg : inner ℝ n x < 0 := lt_of_not_ge hnot
  have hanti : z ≠ -x := by
    intro h
    rw [h, inner_neg_right] at hplane
    linarith
  obtain ⟨ε, hε, hs⟩ := hlocal
  have hcont := shortSphereArc_continuousAt z x (hunit z hz) (hunit x hx) hanti 0
    (by norm_num)
  obtain ⟨δ, hδ, hnear⟩ := (Metric.continuousAt_iff.mp hcont) ε hε
  let t : ℝ := min δ 1 / 2
  have ht : 0 < t := half_pos (lt_min hδ zero_lt_one)
  have htδ : t < δ := by dsimp [t]; have := min_le_left δ 1; linarith
  have ht1 : t < 1 := by dsimp [t]; have := min_le_right δ 1; linarith
  have hdist : dist (shortSphereArc z x t) z < ε := by
    have hdt : dist t 0 < δ := by simpa [Real.dist_eq, abs_of_pos ht] using htδ
    simpa only [shortSphereArc_zero z x (hunit z hz)] using hnear hdt
  have hnonneg := hs _ (hconv z hz x hx hanti t ⟨ht.le, ht1.le⟩) hdist
  have hnpos : 0 < ‖(1 - t) • z + t • x‖ := norm_pos_iff.mpr
    (shortSphereArc_combination_ne_zero z x (hunit z hz) (hunit x hx) hanti t ⟨ht.le, ht1.le⟩)
  have hstrict : inner ℝ n (shortSphereArc z x t) < 0 := by
    unfold shortSphereArc
    rw [sphereNormalize_inner]
    simp only [inner_add_right, inner_smul_right, hplane, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hnpos) (mul_neg_of_pos_of_neg ht hneg)
  exact (not_lt_of_ge hnonneg) hstrict

namespace ContactBoundaryCycle

variable {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y}
  {hc : c ∈ Set.Ioo (0 : ℝ) 1}



















end ContactBoundaryCycle
end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.GreatCircleShortening =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Unit-speed great-circle coordinates relative to an orthonormal pair. -/
def greatCirclePoint (m t : ℝ³) (a : ℝ) : ℝ³ :=
  Real.cos a • m + Real.sin a • t

lemma greatCirclePoint_unit (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) (a : ℝ) : ‖greatCirclePoint m t a‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (greatCirclePoint m t a)
  have hrev : inner ℝ t m = 0 := (real_inner_comm m t).trans horth
  simp only [greatCirclePoint, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
    hm, ht, horth, hrev] at h
  change ‖Real.cos a • m + Real.sin a • t‖ = 1
  nlinarith [Real.sin_sq_add_cos_sq a, norm_nonneg (Real.cos a • m + Real.sin a • t)]

lemma greatCirclePoint_inner (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) (a b : ℝ) :
    inner ℝ (greatCirclePoint m t a) (greatCirclePoint m t b) = Real.cos (a - b) := by
  have hrev : inner ℝ t m = 0 := (real_inner_comm m t).trans horth
  simp only [greatCirclePoint, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
    hm, ht, horth, hrev, Real.cos_sub]
  ring

lemma greatCirclePoint_transverse_inner (m t n : ℝ³) (hm : ‖m‖ = 1)
    (hmt : inner ℝ m t = 0) (hmn : inner ℝ m n = 0)
    (htn : inner ℝ t n = 0) (a ε : ℝ) :
    inner ℝ (greatCirclePoint m t a) (greatCirclePoint m n ε) =
      Real.cos a * Real.cos ε := by
  have htm : inner ℝ t m = 0 := (real_inner_comm m t).trans hmt
  simp [greatCirclePoint, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, hm, htm, hmn, htn, mul_comm]

lemma sphereAngle_lt_of_cos_lt_inner (x y : ℝ³) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) Real.pi)
    (hcos : Real.cos a < inner ℝ x y) : sphereAngle x y < a := by
  by_contra hnot
  have h := Real.strictAntiOn_cos.antitoneOn ha (sphereAngle_range x y) (le_of_not_gt hnot)
  rw [cos_sphereAngle x y hx hy] at h
  exact (not_lt_of_ge h) hcos

/-- The decisive shortening inequality: for a great-circle subarc of length
`2*a > π`, moving its midpoint transversely makes the sum of the two shorter
endpoint-to-midpoint arcs strictly smaller. No polygon convexity or hemisphere
containment is assumed here. -/
theorem great_circle_transverse_shortening (m t n : ℝ³)
    (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (hmt : inner ℝ m t = 0) (hmn : inner ℝ m n = 0) (htn : inner ℝ t n = 0)
    (a ε : ℝ) (ha : a ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (hε : ε ∈ Set.Ioo (0 : ℝ) Real.pi) :
    sphereAngle (greatCirclePoint m t (-a)) (greatCirclePoint m n ε) +
      sphereAngle (greatCirclePoint m n ε) (greatCirclePoint m t a) < 2 * a := by
  have hpi := Real.pi_pos
  have haI : a ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [ha.1], ha.2.le⟩
  have hcosa : Real.cos a < 0 := by
    have h := Real.strictAntiOn_cos (show Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi by
      constructor <;> linarith) haI ha.1
    simpa only [Real.cos_pi_div_two] using h
  have hcosε : Real.cos ε < 1 := by
    have h := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi by
      exact ⟨le_rfl, hpi.le⟩) ⟨hε.1.le, hε.2.le⟩ hε.1
    simpa only [Real.cos_zero] using h
  have hproduct : Real.cos a < Real.cos a * Real.cos ε := by
    nlinarith [mul_pos (neg_pos.mpr hcosa) (sub_pos.mpr hcosε)]
  have hleft : sphereAngle (greatCirclePoint m t (-a)) (greatCirclePoint m n ε) < a := by
    apply sphereAngle_lt_of_cos_lt_inner _ _
      (greatCirclePoint_unit m t hm ht hmt (-a)) (greatCirclePoint_unit m n hm hn hmn ε) a haI
    rw [greatCirclePoint_transverse_inner m t n hm hmt hmn htn, Real.cos_neg]
    exact hproduct
  have hright : sphereAngle (greatCirclePoint m n ε) (greatCirclePoint m t a) < a := by
    rw [sphereAngle_comm]
    apply sphereAngle_lt_of_cos_lt_inner _ _
      (greatCirclePoint_unit m t hm ht hmt a) (greatCirclePoint_unit m n hm hn hmn ε) a haI
    rw [greatCirclePoint_transverse_inner m t n hm hmt hmn htn]
    exact hproduct
  linarith

lemma greatCirclePoint_continuous (m t : ℝ³) : Continuous (greatCirclePoint m t) := by
  unfold greatCirclePoint
  fun_prop

lemma greatCirclePoint_zero (m t : ℝ³) : greatCirclePoint m t 0 = m := by
  simp [greatCirclePoint]

/-- The shortening perturbation can be made arbitrarily small. The separate
region-stability step will ensure that its two arcs remain inside the face. -/
theorem arbitrarily_small_great_circle_shortening (m t n : ℝ³)
    (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (hmt : inner ℝ m t = 0) (hmn : inner ℝ m n = 0) (htn : inner ℝ t n = 0)
    (a : ℝ) (ha : a ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (U : Set ℝ³) (hU : U ∈ nhds m) :
    ∃ z ∈ U, ‖z‖ = 1 ∧
      sphereAngle (greatCirclePoint m t (-a)) z +
        sphereAngle z (greatCirclePoint m t a) < 2 * a := by
  have hcont := (greatCirclePoint_continuous m n).continuousAt (x := (0 : ℝ))
  have hU' : U ∈ nhds (greatCirclePoint m n 0) := by
    simpa only [greatCirclePoint_zero] using hU
  have hevent : ∀ᶠ ε in nhds (0 : ℝ), greatCirclePoint m n ε ∈ U := hcont hU'
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hevent
  let ε : ℝ := min δ Real.pi / 2
  have hε0 : 0 < ε := half_pos (lt_min hδ Real.pi_pos)
  have hεδ : ε < δ := by dsimp [ε]; have := min_le_left δ Real.pi; linarith
  have hεπ : ε < Real.pi := by
    dsimp [ε]
    have := min_le_right δ Real.pi
    linarith [Real.pi_pos]
  refine ⟨greatCirclePoint m n ε, hball ?_, greatCirclePoint_unit m n hm hn hmn ε,
    great_circle_transverse_shortening m t n hm ht hn hmt hmn htn a ε ha ⟨hε0, hεπ⟩⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using hεδ

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalArcStability =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A compact parameter set gives one neighborhood working for all parameters.
This is the elementary finite-subcover form of the tube argument. -/
lemma compact_parameter_neighborhood {X T Z : Type*}
    [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace Z]
    (f : X × T → Z) (a : X) (K : Set T) (hK : IsCompact K)
    (U : Set Z) (hU : IsOpen U)
    (hcont : ∀ t ∈ K, ContinuousAt f (a, t))
    (hmem : ∀ t ∈ K, f (a, t) ∈ U) :
    ∃ V ∈ nhds a, ∀ b ∈ V, ∀ t ∈ K, f (b, t) ∈ U := by
  classical
  have hrect : ∀ t : K, ∃ V W, V ∈ nhds a ∧ IsOpen W ∧ t.val ∈ W ∧
      ∀ b ∈ V, ∀ s ∈ W, f (b, s) ∈ U := by
    intro t
    have h := hcont t.val t.property (hU.mem_nhds (hmem t.val t.property))
    rw [nhds_prod_eq] at h
    obtain ⟨V, hV, W, hW, hsub⟩ := Filter.mem_prod_iff.mp h
    obtain ⟨W', hW'W, hW'o, htW'⟩ := mem_nhds_iff.mp hW
    refine ⟨V, W', hV, hW'o, htW', ?_⟩
    intro b hb s hs
    exact hsub ⟨hb, hW'W hs⟩
  choose V W hV hWo htW hrect using hrect
  have hcover : K ⊆ ⋃ t : K, W t := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htW ⟨t, ht⟩⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover W hWo hcover
  have hevent : ∀ᶠ b in nhds a, ∀ t ∈ I, b ∈ V t := by
    clear hI
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      filter_upwards [hV i, ih] with b hb hrest
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hb
      · exact hrest t ht
  refine ⟨{b | ∀ t ∈ I, b ∈ V t}, hevent, ?_⟩
  intro b hb t ht
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI ht)
  obtain ⟨hiI, hti⟩ := Set.mem_iUnion.mp hi
  exact hrect i b (hb i hiI) t hti

lemma shortSphereArc_joint_continuousAt (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hanti : a ≠ -b) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (fun q : ℝ³ × ℝ => shortSphereArc a q.1 q.2) (b, t) := by
  let f : ℝ³ × ℝ → ℝ³ := fun q => (1 - q.2) • a + q.2 • q.1
  have hf : ContinuousAt f (b, t) := by dsimp [f]; fun_prop
  exact ContinuousAt.comp (f := f) (sphereNormalize_continuousAt _
    (shortSphereArc_combination_ne_zero a b ha hb hanti t ht)) hf

/-- Every point of a nonantipodal shorter arc stays in an open region when
one endpoint is moved sufficiently little. This proves the required uniform
containment, not merely continuity at its midpoint. -/
theorem shortSphereArc_stable_in_open (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hanti : a ≠ -b) (U : Set ℝ³) (hU : IsOpen U)
    (hinside : ∀ t ∈ Set.Icc (0 : ℝ) 1, shortSphereArc a b t ∈ U) :
    ∃ V ∈ nhds b, ∀ z ∈ V, ∀ t ∈ Set.Icc (0 : ℝ) 1, shortSphereArc a z t ∈ U := by
  exact compact_parameter_neighborhood (fun q : ℝ³ × ℝ => shortSphereArc a q.1 q.2)
    b (Set.Icc 0 1) isCompact_Icc U hU
    (shortSphereArc_joint_continuousAt a b ha hb hanti) hinside

lemma greatCirclePoint_ne_neg_center (m t : ℝ³) (hm : ‖m‖ = 1)
    (horth : inner ℝ m t = 0) (a : ℝ) (ha : a ∈ Set.Ioo (-Real.pi) Real.pi) :
    greatCirclePoint m t a ≠ -m := by
  intro heq
  have hinner : inner ℝ m (greatCirclePoint m t a) = Real.cos a := by
    simp [greatCirclePoint, inner_add_right, inner_smul_right, hm, horth]
  rw [heq, inner_neg_right, real_inner_self_eq_norm_sq, hm] at hinner
  have hcos : -1 < Real.cos a := by
    have haabs : |a| < Real.pi := abs_lt.mpr ha
    have h := Real.strictAntiOn_cos
      (show |a| ∈ Set.Icc (0 : ℝ) Real.pi from ⟨abs_nonneg a, haabs.le⟩)
      (show Real.pi ∈ Set.Icc (0 : ℝ) Real.pi from ⟨Real.pi_pos.le, le_rfl⟩) haabs
    simpa only [Real.cos_pi, Real.cos_abs] using h
  linarith

/-- The complete perturbation step used to rule out an interior minimizing
great-circle subarc longer than pi: both replacement arcs remain in the given
open region and their total angular length is strictly smaller. -/
theorem great_circle_shortening_inside_open (m t n : ℝ³)
    (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (hmt : inner ℝ m t = 0) (hmn : inner ℝ m n = 0) (htn : inner ℝ t n = 0)
    (a : ℝ) (ha : a ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (U : Set ℝ³) (hU : IsOpen U)
    (hleft : ∀ s ∈ Set.Icc (0 : ℝ) 1, shortSphereArc (greatCirclePoint m t (-a)) m s ∈ U)
    (hright : ∀ s ∈ Set.Icc (0 : ℝ) 1, shortSphereArc (greatCirclePoint m t a) m s ∈ U) :
    ∃ z, ‖z‖ = 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, shortSphereArc (greatCirclePoint m t (-a)) z s ∈ U) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, shortSphereArc (greatCirclePoint m t a) z s ∈ U) ∧
      sphereAngle (greatCirclePoint m t (-a)) z +
        sphereAngle z (greatCirclePoint m t a) < 2 * a := by
  have hna : -a ∈ Set.Ioo (-Real.pi) Real.pi := by
    constructor <;> linarith [ha.1, ha.2, Real.pi_pos]
  have hpa : a ∈ Set.Ioo (-Real.pi) Real.pi := by
    exact ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
  obtain ⟨V, hV, hVinside⟩ := shortSphereArc_stable_in_open
    (greatCirclePoint m t (-a)) m (greatCirclePoint_unit m t hm ht hmt (-a)) hm
    (greatCirclePoint_ne_neg_center m t hm hmt (-a) hna) U hU hleft
  obtain ⟨W, hW, hWinside⟩ := shortSphereArc_stable_in_open
    (greatCirclePoint m t a) m (greatCirclePoint_unit m t hm ht hmt a) hm
    (greatCirclePoint_ne_neg_center m t hm hmt a hpa) U hU hright
  obtain ⟨z, hz, hzu, hshort⟩ := arbitrarily_small_great_circle_shortening m t n
    hm ht hn hmt hmn htn a ha (V ∩ W) (Filter.inter_mem hV hW)
  exact ⟨z, hzu, hVinside z hz.1, hWinside z hz.2, hshort⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalLocalConnectivity =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma shortSphereArc_reverse (a b : ℝ³) (t : ℝ) :
    shortSphereArc a b t = shortSphereArc b a (1 - t) := by
  unfold shortSphereArc
  congr 1
  module

/-- The elementary clopen argument giving finite-chain connectivity from a
locally available symmetric relation on a connected space. -/
theorem reflTransGen_of_local_relation {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (r : X → X → Prop)
    (hsymm : ∀ x y, r x y → r y x)
    (hlocal : ∀ x, ∀ᶠ y in nhds x, r x y) (a b : X) :
    Relation.ReflTransGen r a b := by
  let R : Set X := {x | Relation.ReflTransGen r a x}
  have hRo : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [hlocal x] with y hxy
    exact hx.tail hxy
  have hRco : IsOpen Rᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [hlocal x] with y hxy
    intro hy
    exact hx (hy.tail (hsymm x y hxy))
  by_contra hb
  have h := isPreconnected_univ R Rᶜ hRo hRco
    (by intro x hx; exact Classical.em (x ∈ R))
    ⟨a, Set.mem_univ _, Relation.ReflTransGen.refl⟩
    ⟨b, Set.mem_univ _, hb⟩
  simpa using h

/-- A link is an actual nonantipodal shorter arc inside the specified region. -/
def RegionArcLink (D : Set ℝ³) (a b : ℝ³) : Prop :=
  a ≠ -b ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, shortSphereArc a b t ∈ D










/-- Local shorter-arc access is taken in the subspace topology of the actual
closed region. This is weaker than, and supplied by, its local convex models. -/
def LocallyArcConnectedRegion (D : Set ℝ³) : Prop :=
  ∀ x : D, ∀ᶠ y : D in nhds x, RegionArcLink D x.val y.val








/-- A finite sequence of genuine shorter-arc links. No shortest-path existence
is encoded in this type. Its length is the actual sum of angular link lengths. -/
inductive RegionArcChain (D : Set ℝ³) : ℝ³ → ℝ³ → Type
  | point (a : ℝ³) (ha : a ∈ D) : RegionArcChain D a a
  | tail {a b : ℝ³} (p : RegionArcChain D a b) (z : ℝ³) (hz : z ∈ D)
      (hlink : RegionArcLink D b z) : RegionArcChain D a z

def RegionArcChain.length {D : Set ℝ³} {a b : ℝ³} : RegionArcChain D a b → ℝ
  | .point _ _ => 0
  | .tail (b := y) p z _ _ => p.length + sphereAngle y z

















end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.FinitePatchChains =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
universe u

/-- A finite chain whose links have both endpoints in a named patch. Later,
the patches will be compact local convex neighborhoods in the face. -/
inductive PatchArcChain {ι : Type u} (patch : ι → Set ℝ³) (a : ℝ³) : ℝ³ → Type u
  | point (ha : ‖a‖ = 1) : PatchArcChain patch a a
  | tail {b : ℝ³} (p : PatchArcChain patch a b) (i : ι) (z : ℝ³)
      (hb : b ∈ patch i) (hz : z ∈ patch i) : PatchArcChain patch a z

namespace PatchArcChain

variable {ι : Type*} {patch : ι → Set ℝ³} {a b : ℝ³}

def labels : {b : ℝ³} → PatchArcChain patch a b → List ι
  | _, .point _ => []
  | _, .tail p i _ _ _ => i :: p.labels

def length : {b : ℝ³} → PatchArcChain patch a b → ℝ
  | _, .point _ => 0
  | _, .tail (b := y) p _ z _ _ => p.length + sphereAngle y z

lemma endpoint_unit (hpatch : ∀ i x, x ∈ patch i → ‖x‖ = 1)
    (p : PatchArcChain patch a b) : ‖b‖ = 1 := by
  cases p with
  | point ha => exact ha
  | tail => apply hpatch; assumption






/-- Truncating at a previous visit to a patch never increases the angular
distance estimate to an arbitrary final unit point. -/
lemma truncate_at_label (hpatch : ∀ i x, x ∈ patch i → ‖x‖ = 1)
    (p : PatchArcChain patch a b) (hnodup : p.labels.Nodup)
    (i : ι) (hi : i ∈ p.labels) (z : ℝ³) (hz : ‖z‖ = 1) :
    ∃ u, ∃ q : PatchArcChain patch a u, q.labels.Nodup ∧ i ∉ q.labels ∧ u ∈ patch i ∧
      q.length + sphereAngle u z ≤ p.length + sphereAngle b z := by
  induction p with
  | point ha => simp [labels] at hi
  | @tail b p j y hb hy ih =>
    have hnodup' : j ∉ p.labels ∧ p.labels.Nodup := List.nodup_cons.mp hnodup
    by_cases hij : i = j
    · subst j
      refine ⟨b, p, hnodup'.2, hnodup'.1, hb, ?_⟩
      have htri := sphereAngle_triangle b y z (p.endpoint_unit hpatch) (hpatch i y hy) hz
      change p.length + sphereAngle b z ≤ p.length + sphereAngle b y + sphereAngle y z
      linarith
    · have hip : i ∈ p.labels := (List.mem_cons.mp hi).resolve_left hij
      obtain ⟨u, q, hq, hiq, hui, hlen⟩ := ih hnodup'.2 hip
      refine ⟨u, q, hq, hiq, hui, ?_⟩
      have htri := sphereAngle_triangle b y z (p.endpoint_unit hpatch) (hpatch j y hy) hz
      change q.length + sphereAngle u z ≤ p.length + sphereAngle b y + sphereAngle y z
      linarith

/-- Remove repeated patch visits by shortcuts. This provides a uniform finite
bound on the number of links before the compact minimization step. -/
theorem compress (hpatch : ∀ i x, x ∈ patch i → ‖x‖ = 1)
    (p : PatchArcChain patch a b) :
    ∃ q : PatchArcChain patch a b, q.labels.Nodup ∧ q.length ≤ p.length := by
  classical
  induction p with
  | point ha => exact ⟨.point ha, by simp [labels], le_rfl⟩
  | @tail b p i z hb hz ih =>
    obtain ⟨q, hq, hlen⟩ := ih
    by_cases hi : i ∈ q.labels
    · obtain ⟨u, r, hr, hir, hui, hshort⟩ :=
        q.truncate_at_label hpatch hq i hi z (hpatch i z hz)
      refine ⟨.tail r i z hui hz, List.nodup_cons.mpr ⟨hir, hr⟩, ?_⟩
      change r.length + sphereAngle u z ≤ p.length + sphereAngle b z
      linarith
    · refine ⟨.tail q i z hb hz, List.nodup_cons.mpr ⟨hi, hq⟩, ?_⟩
      change q.length + sphereAngle b z ≤ p.length + sphereAngle b z
      linarith

theorem compressed_link_bound [Fintype ι] (hpatch : ∀ i x, x ∈ patch i → ‖x‖ = 1)
    (p : PatchArcChain patch a b) :
    ∃ q : PatchArcChain patch a b,
      q.labels.length ≤ Fintype.card ι ∧ q.length ≤ p.length := by
  classical
  obtain ⟨q, hq, hlen⟩ := p.compress hpatch
  refine ⟨q, ?_, hlen⟩
  have hcard := Finset.card_le_univ q.labels.toFinset
  simpa only [List.toFinset_card_of_nodup hq] using hcard

end PatchArcChain
end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PatchChainMinimization =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def patchChainAdvance (q : (ℝ³ × ℝ) × ℝ³) : ℝ³ × ℝ :=
  (q.2, q.1.2 + sphereAngle q.1.1 q.2)

lemma patchChainAdvance_continuous : Continuous patchChainAdvance := by
  unfold patchChainAdvance sphereAngle
  fun_prop

/-- Endpoints and exact lengths of chains with a prescribed number of links.
The recursive image construction makes the compactness argument finite. -/
def patchChainStates {ι : Type*} (patch : ι → Set ℝ³) (a : ℝ³) : ℕ → Set (ℝ³ × ℝ)
  | 0 => {(a, 0)}
  | n + 1 => ⋃ i, patchChainAdvance ''
      ((patchChainStates patch a n ∩ Prod.fst ⁻¹' patch i) ×ˢ patch i)

theorem patchChainStates_compact {ι : Type*} [Finite ι]
    (patch : ι → Set ℝ³) (hcompact : ∀ i, IsCompact (patch i)) (a : ℝ³) (n : ℕ) :
    IsCompact (patchChainStates patch a n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih =>
    apply isCompact_iUnion
    intro i
    exact ((ih.inter_right ((hcompact i).isClosed.preimage continuous_fst)).prod
      (hcompact i)).image patchChainAdvance_continuous

theorem mem_patchChainStates_iff {ι : Type*} (patch : ι → Set ℝ³)
    (a : ℝ³) (ha : ‖a‖ = 1) (n : ℕ) (b : ℝ³) (L : ℝ) :
    (b, L) ∈ patchChainStates patch a n ↔
      ∃ p : PatchArcChain patch a b, p.labels.length = n ∧ p.length = L := by
  induction n generalizing b L with
  | zero =>
    constructor
    · intro h
      have heq : (b, L) = (a, 0) := h
      have hb := congrArg Prod.fst heq
      have hL := congrArg Prod.snd heq
      dsimp at hb hL
      subst b
      subst L
      exact ⟨.point ha, rfl, rfl⟩
    · rintro ⟨p, hn, hL⟩
      cases p with
      | point ha => simpa [patchChainStates, PatchArcChain.length] using hL.symm
      | tail p i hb hz => simp [PatchArcChain.labels] at hn
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨i, h⟩ := Set.mem_iUnion.mp h
      obtain ⟨⟨⟨y, M⟩, z⟩, ⟨⟨hstate, hy⟩, hz⟩, heq⟩ := h
      change (z, M + sphereAngle y z) = (b, L) at heq
      cases heq
      obtain ⟨p, hn, hL⟩ := (ih y M).mp hstate
      exact ⟨.tail p i b hy hz, by simp [PatchArcChain.labels, hn],
        by simp [PatchArcChain.length, hL]⟩
    · rintro ⟨p, hn, hL⟩
      cases p with
      | point ha => simp [PatchArcChain.labels] at hn
      | @tail y p i z hy hb =>
        have hn' : p.labels.length = n := by simpa [PatchArcChain.labels] using hn
        apply Set.mem_iUnion.mpr
        refine ⟨i, ⟨((y, p.length), b), ⟨⟨?_, hy⟩, hb⟩, ?_⟩⟩
        · exact (ih y p.length).mpr ⟨p, hn', rfl⟩
        · exact Prod.ext rfl hL

def boundedPatchChainStates {ι : Type*} (patch : ι → Set ℝ³) (a : ℝ³) (N : ℕ) :
    Set (ℝ³ × ℝ) := ⋃ n : Fin (N + 1), patchChainStates patch a n.val

theorem boundedPatchChainStates_compact {ι : Type*} [Finite ι]
    (patch : ι → Set ℝ³) (hcompact : ∀ i, IsCompact (patch i)) (a : ℝ³) (N : ℕ) :
    IsCompact (boundedPatchChainStates patch a N) :=
  isCompact_iUnion (fun n => patchChainStates_compact patch hcompact a n.val)

/-- Compact local patches admit a globally shortest patch chain whenever any
chain exists. The bound needed for compactness is proved by eliminating
repeated patch labels; shortest-chain existence is not an assumption. -/
theorem shortest_patch_chain_exists {ι : Type*} [Fintype ι]
    (patch : ι → Set ℝ³) (hcompact : ∀ i, IsCompact (patch i))
    (hunit : ∀ i x, x ∈ patch i → ‖x‖ = 1)
    (a b : ℝ³) (ha : ‖a‖ = 1) (p₀ : PatchArcChain patch a b) :
    ∃ p : PatchArcChain patch a b, ∀ q : PatchArcChain patch a b, p.length ≤ q.length := by
  let N := Fintype.card ι
  let S : Set (ℝ³ × ℝ) := boundedPatchChainStates patch a N ∩ {q | q.1 = b}
  have hS : IsCompact S := (boundedPatchChainStates_compact patch hcompact a N).inter_right
    (isClosed_eq continuous_fst continuous_const)
  have hbounded : ∀ q : PatchArcChain patch a b, q.labels.length ≤ N → (b, q.length) ∈ S := by
    intro q hq
    refine ⟨Set.mem_iUnion.mpr ⟨⟨q.labels.length, by omega⟩, ?_⟩, rfl⟩
    exact (mem_patchChainStates_iff patch a ha q.labels.length b q.length).mpr ⟨q, rfl, rfl⟩
  have hSne : S.Nonempty := by
    obtain ⟨q, hq, _⟩ := p₀.compressed_link_bound hunit
    exact ⟨(b, q.length), hbounded q hq⟩
  obtain ⟨⟨x, L⟩, hxS, hmin⟩ := hS.exists_isMinOn hSne continuous_snd.continuousOn
  have hxb : x = b := hxS.2
  subst x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxS.1
  obtain ⟨p, hpcount, hplen⟩ := (mem_patchChainStates_iff patch a ha n.val b L).mp hn
  refine ⟨p, ?_⟩
  intro q
  obtain ⟨r, hr, hrlen⟩ := q.compressed_link_bound hunit
  have hmin' : L ≤ r.length := hmin (hbounded r hr)
  rw [hplen]
  exact hmin'.trans hrlen

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.CompactArcPatches =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Finite compact local convex patches, with interiors covering the region
in its subspace topology. Constructing these patches for the actual face is
a separate obligation; this structure contains no global convexity claim. -/
structure CompactArcPatchCover (D : Set ℝ³) where
  count : ℕ
  patch : Fin count → Set ℝ³
  compact : ∀ i, IsCompact (patch i)
  subset : ∀ i, patch i ⊆ D
  nonantipodal : ∀ i, ∀ a ∈ patch i, ∀ b ∈ patch i, a ≠ -b
  arcClosed : ∀ i, ShortArcClosed (patch i)
  localCover : ∀ x : D, ∃ i, {y : D | y.val ∈ patch i} ∈ nhds x

namespace CompactArcPatchCover

variable {D : Set ℝ³}

lemma patch_unit (P : CompactArcPatchCover D) (hunit : ∀ x ∈ D, ‖x‖ = 1)
    (i : Fin P.count) (x : ℝ³) (hx : x ∈ P.patch i) : ‖x‖ = 1 :=
  hunit x (P.subset i hx)






lemma local_relation (P : CompactArcPatchCover D) (x : D) :
    ∀ᶠ y : D in nhds x, ∃ i, x.val ∈ P.patch i ∧ y.val ∈ P.patch i := by
  obtain ⟨i, hi⟩ := P.localCover x
  have hx : x ∈ {y : D | y.val ∈ P.patch i} := mem_of_mem_nhds hi
  filter_upwards [hi] with y hy
  exact ⟨i, hx, hy⟩

theorem chain_exists (P : CompactArcPatchCover D) [PreconnectedSpace D]
    (hunit : ∀ x ∈ D, ‖x‖ = 1) (a b : D) :
    Nonempty (PatchArcChain P.patch a.val b.val) := by
  have h := reflTransGen_of_local_relation
    (fun x y : D => ∃ i, x.val ∈ P.patch i ∧ y.val ∈ P.patch i)
    (by intro x y h; obtain ⟨i, hx, hy⟩ := h; exact ⟨i, hy, hx⟩)
    P.local_relation a b
  induction h with
  | refl => exact ⟨.point (hunit a.val a.property)⟩
  | @tail y z hpath hstep ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨i, hy, hz⟩ := hstep
    exact ⟨.tail p i z.val hy hz⟩

theorem shortest_chain_exists (P : CompactArcPatchCover D) [PreconnectedSpace D]
    (hunit : ∀ x ∈ D, ‖x‖ = 1) (a b : D) :
    ∃ p : PatchArcChain P.patch a.val b.val,
      ∀ q : PatchArcChain P.patch a.val b.val, p.length ≤ q.length := by
  obtain ⟨p₀⟩ := P.chain_exists hunit a b
  exact shortest_patch_chain_exists P.patch P.compact (P.patch_unit hunit)
    a.val b.val (hunit a.val a.property) p₀

lemma link_in_region (P : CompactArcPatchCover D) (i : Fin P.count)
    (a b : ℝ³) (ha : a ∈ P.patch i) (hb : b ∈ P.patch i) : RegionArcLink D a b := by
  refine ⟨P.nonantipodal i a ha b hb, ?_⟩
  intro t ht
  exact P.subset i (P.arcClosed i a ha b hb (P.nonantipodal i a ha b hb) t ht)

/-- The minimizing objects really are chains of arcs in `D`, not merely
finite sequences whose endpoints happen to lie in the region. -/
def toRegionChain (P : CompactArcPatchCover D) {a b : ℝ³} (ha : a ∈ D)
    (p : PatchArcChain P.patch a b) : RegionArcChain D a b := by
  induction p with
  | point => exact .point a ha
  | @tail y p i z hy hz ih =>
    exact .tail ih z (P.subset i hz) (P.link_in_region i y z hy hz)









end CompactArcPatchCover
end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.FiniteArcPatchCover =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Local compact convex models, before extracting a finite cover. This is
the precise condition to be verified at face interior points, edge points,
and vertices separately. -/
def HasCompactArcNeighborhoods (D : Set ℝ³) : Prop :=
  ∀ x : D, ∃ K : Set ℝ³, IsCompact K ∧ K ⊆ D ∧
    (∀ a ∈ K, ∀ b ∈ K, a ≠ -b) ∧ ShortArcClosed K ∧
    {y : D | y.val ∈ K} ∈ nhds x

/-- Compactness turns the local models into the finite compact-patch cover
needed by the checked shortest-chain construction. -/
theorem compact_arc_patch_cover_exists (D : Set ℝ³) (hD : IsCompact D)
    (hlocal : HasCompactArcNeighborhoods D) : Nonempty (CompactArcPatchCover D) := by
  classical
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  choose K hKc hKD hKa hKs hKn using hlocal
  have hopen : ∀ x : D, ∃ U : Set D, U ⊆ {y : D | y.val ∈ K x} ∧ IsOpen U ∧ x ∈ U := by
    intro x
    exact mem_nhds_iff.mp (hKn x)
  choose U hUK hUo hxU using hopen
  have hcover : (Set.univ : Set D) ⊆ ⋃ x : D, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U hUo hcover
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let Q : Fin (Fintype.card I) → Set ℝ³ := fun i => K (e.symm i).val
  refine ⟨{ count := Fintype.card I
            patch := Q
            compact := fun i => hKc (e.symm i).val
            subset := fun i => hKD (e.symm i).val
            nonantipodal := fun i => hKa (e.symm i).val
            arcClosed := fun i => hKs (e.symm i).val
            localCover := ?_ }⟩
  intro x
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hI (Set.mem_univ x))
  obtain ⟨hyI, hxy⟩ := Set.mem_iUnion.mp hy
  let i : Fin (Fintype.card I) := e ⟨y, hyI⟩
  refine ⟨i, ?_⟩
  have hQ : Q i = K y := by simp [Q, i]
  change {z : D | z.val ∈ Q i} ∈ nhds x
  rw [hQ]
  exact Filter.mem_of_superset ((hUo y).mem_nhds hxy) (hUK y)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalConvexPatches =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A small closed spherical cap intersected with closed great-circle
halfspaces. These are the local interior, edge, and strict-corner models. -/
def sphericalHalfspacePatch {ι : Type*} (normal : ι → ℝ³) (p : ℝ³) (δ : ℝ) : Set ℝ³ :=
  {x | ‖x‖ = 1 ∧ δ ≤ inner ℝ p x ∧ ∀ i, 0 ≤ inner ℝ (normal i) x}

theorem sphericalHalfspacePatch_isClosed {ι : Type*} (normal : ι → ℝ³) (p : ℝ³) (δ : ℝ) :
    IsClosed (sphericalHalfspacePatch normal p δ) := by
  have hnorm : IsClosed {x : ℝ³ | ‖x‖ = 1} := isClosed_eq continuous_norm continuous_const
  have hcap : IsClosed {x : ℝ³ | δ ≤ inner ℝ p x} := isClosed_le continuous_const (by fun_prop)
  have hhalf : IsClosed {x : ℝ³ | ∀ i, 0 ≤ inner ℝ (normal i) x} := by
    rw [show {x : ℝ³ | ∀ i, 0 ≤ inner ℝ (normal i) x} =
      ⋂ i, {x : ℝ³ | 0 ≤ inner ℝ (normal i) x} by ext x; simp]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (by fun_prop))
  exact hnorm.inter (hcap.inter hhalf)

theorem sphericalHalfspacePatch_isCompact {ι : Type*} (normal : ι → ℝ³) (p : ℝ³) (δ : ℝ) :
    IsCompact (sphericalHalfspacePatch normal p δ) := by
  apply spherePoint_isCompact.of_isClosed_subset (sphericalHalfspacePatch_isClosed normal p δ)
  intro x hx
  exact hx.1

lemma sphericalHalfspacePatch_nonantipodal {ι : Type*} (normal : ι → ℝ³) (p : ℝ³)
    (δ : ℝ) (hδ : 0 < δ) (a b : ℝ³)
    (ha : a ∈ sphericalHalfspacePatch normal p δ) (hb : b ∈ sphericalHalfspacePatch normal p δ) :
    a ≠ -b := by
  intro heq
  have ha' := ha.2.1
  have hb' := hb.2.1
  rw [heq, inner_neg_right] at ha'
  linarith

lemma unit_affine_combination_norm_le_one (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖(1 - t) • a + t • b‖ ≤ 1 := by
  have h := norm_add_le ((1 - t) • a) (t • b)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1, ha, hb] at h
  linarith

theorem sphericalHalfspacePatch_arcClosed {ι : Type*} (normal : ι → ℝ³) (p : ℝ³)
    (δ : ℝ) (hδ : 0 < δ) : ShortArcClosed (sphericalHalfspacePatch normal p δ) := by
  intro a ha b hb hanti t ht
  have hnpos : 0 < ‖(1 - t) • a + t • b‖ := norm_pos_iff.mpr
    (shortSphereArc_combination_ne_zero a b ha.1 hb.1 hanti t ht)
  have hnle := unit_affine_combination_norm_le_one a b ha.1 hb.1 t ht
  refine ⟨shortSphereArc_unit a b ha.1 hb.1 hanti t ht, ?_, ?_⟩
  · have hlin : δ ≤ inner ℝ p ((1 - t) • a + t • b) := by
      simp only [inner_add_right, inner_smul_right]
      nlinarith [mul_le_mul_of_nonneg_left ha.2.1 (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hb.2.1 ht.1]
    change δ ≤ inner ℝ p (sphereNormalize ((1 - t) • a + t • b))
    rw [sphereNormalize_inner, mul_comm, ← div_eq_mul_inv]
    apply (le_div_iff₀ hnpos).mpr
    exact (mul_le_mul_of_nonneg_left hnle hδ.le).trans (by simpa using hlin)
  · intro i
    change 0 ≤ inner ℝ (normal i) (sphereNormalize ((1 - t) • a + t • b))
    rw [sphereNormalize_inner]
    apply mul_nonneg (inv_nonneg.mpr hnpos.le)
    simp only [inner_add_right, inner_smul_right]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (ha.2.2 i))
      (mul_nonneg ht.1 (hb.2.2 i))

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.LocalSphericalModels =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- In a neighborhood of each point, the region is exactly the unit sphere
intersected with finitely many oriented closed great-circle halfspaces.
For an actual face these are zero, one, or two halfspaces. -/
def LocallySphericalPolyhedral (D : Set ℝ³) : Prop :=
  ∀ x ∈ D, ∃ U : Set ℝ³, IsOpen U ∧ x ∈ U ∧
    ∃ n : ℕ, ∃ normal : Fin n → ℝ³,
      ∀ y ∈ U, y ∈ D ↔ ‖y‖ = 1 ∧ ∀ i, 0 ≤ inner ℝ (normal i) y

lemma LocallySphericalPolyhedral.unit {D : Set ℝ³} (hD : LocallySphericalPolyhedral D)
    (x : ℝ³) (hx : x ∈ D) : ‖x‖ = 1 := by
  obtain ⟨U, hUo, hxU, n, normal, hmodel⟩ := hD x hx
  exact ((hmodel x hxU).mp hx).1

/-- The local models give compact shorter-arc-convex neighborhoods without
assuming global convexity or a hemisphere containing the whole region. -/
theorem compact_arc_neighborhoods_of_local_models {D : Set ℝ³}
    (hD : LocallySphericalPolyhedral D) : HasCompactArcNeighborhoods D := by
  intro x
  obtain ⟨U, hUo, hxU, n, normal, hmodel⟩ := hD x.val x.property
  have hxunit : ‖x.val‖ = 1 := hD.unit x.val x.property
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hxU)
  let ρ : ℝ := min ε 1 / 2
  have hρ : 0 < ρ := half_pos (lt_min hε zero_lt_one)
  have hρε : ρ < ε := by dsimp [ρ]; have := min_le_left ε 1; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; have := min_le_right ε 1; linarith
  let δ : ℝ := 1 - ρ ^ 2 / 2
  have hδ0 : 0 < δ := by dsimp [δ]; nlinarith
  have hδ1 : δ < 1 := by dsimp [δ]; nlinarith [sq_pos_of_pos hρ]
  let K := sphericalHalfspacePatch normal x.val δ
  have hKU : K ⊆ U := by
    intro y hy
    have hynorm : ‖y‖ = 1 := hy.1
    have hycap : δ ≤ inner ℝ x.val y := hy.2.1
    have hsq : dist y x.val ^ 2 = 2 - 2 * inner ℝ x.val y := by
      rw [dist_eq_norm, norm_sub_sq_real, hynorm, hxunit, real_inner_comm x.val y]
      ring
    have hdist : dist y x.val < ε := by
      dsimp [δ] at hycap
      nlinarith [dist_nonneg (x := y) (y := x.val),
        mul_pos (sub_pos.mpr hρε) (show 0 < ε + ρ by linarith)]
    exact hball hdist
  refine ⟨K, sphericalHalfspacePatch_isCompact normal x.val δ, ?_,
    (fun a ha b hb => sphericalHalfspacePatch_nonantipodal normal x.val δ hδ0 a b ha hb),
    sphericalHalfspacePatch_arcClosed normal x.val δ hδ0, ?_⟩
  · intro y hy
    exact (hmodel y (hKU hy)).mpr ⟨hy.1, hy.2.2⟩
  · have hval : Filter.Tendsto (fun y : D => y.val) (nhds x) (nhds x.val) :=
      continuous_subtype_val.continuousAt
    have hUevent : ∀ᶠ y : D in nhds x, y.val ∈ U := hval (hUo.mem_nhds hxU)
    have hcapo : IsOpen {y : D | δ < inner ℝ x.val y.val} :=
      isOpen_lt continuous_const (by fun_prop)
    have hcapx : x ∈ {y : D | δ < inner ℝ x.val y.val} := by
      change δ < inner ℝ x.val x.val
      simpa [real_inner_self_eq_norm_sq, hxunit] using hδ1
    filter_upwards [hUevent, hcapo.mem_nhds hcapx] with y hyU hycap
    obtain ⟨hyunit, hynormal⟩ := (hmodel y.val hyU).mp y.property
    exact ⟨hyunit, hycap.le, hynormal⟩

theorem compact_arc_cover_of_local_models {D : Set ℝ³} (hcompact : IsCompact D)
    (hmodel : LocallySphericalPolyhedral D) : Nonempty (CompactArcPatchCover D) :=
  compact_arc_patch_cover_exists D hcompact (compact_arc_neighborhoods_of_local_models hmodel)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.AngularArcParametrization =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma sphereAngle_pos_of_ne (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ b) :
    0 < sphereAngle a b := by
  have hr := sphereAngle_range a b
  by_contra hnot
  have hz : sphereAngle a b = 0 := by linarith [hr.1]
  have hi : inner ℝ a b = 1 := by simpa [hz] using (cos_sphereAngle a b ha hb).symm
  have hs : ‖a - b‖ ^ 2 = 0 := by norm_num [norm_sub_sq_real, ha, hb, hi]
  have hn : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp hn))

lemma sphereAngle_lt_pi_of_nonantipodal (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hanti : a ≠ -b) : sphereAngle a b < Real.pi := by
  have hr := sphereAngle_range a b
  by_contra hnot
  have hz : sphereAngle a b = Real.pi := by linarith [hr.2]
  have hi : inner ℝ a b = -1 := by simpa [hz] using (cos_sphereAngle a b ha hb).symm
  have hs : ‖a + b‖ ^ 2 = 0 := by
    norm_num [norm_add_sq_real, ha, hb, hi]
  have hn : ‖a + b‖ = 0 := by nlinarith [norm_nonneg (a + b)]
  exact hanti (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hn))

/-- An explicit orthonormal great-circle frame for two distinct,
nonantipodal unit endpoints. -/
theorem short_arc_frame_exists (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hne : a ≠ b) (hanti : a ≠ -b) :
    ∃ t : ℝ³, ‖t‖ = 1 ∧ inner ℝ a t = 0 ∧
      greatCirclePoint a t (sphereAngle a b) = b := by
  let θ := sphereAngle a b
  have hθ0 : 0 < θ := sphereAngle_pos_of_ne a b ha hb hne
  have hθpi : θ < Real.pi := sphereAngle_lt_pi_of_nonantipodal a b ha hb hanti
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  let t := (Real.sin θ)⁻¹ • (b - inner ℝ b a • a)
  have hnorm : ‖b - inner ℝ b a • a‖ = Real.sin θ := by
    simpa only [sphereAngle_comm b a] using unit_projection_norm b a hb ha
  have htunit : ‖t‖ = 1 := by
    simp [t, norm_smul, Real.norm_eq_abs, abs_of_pos hsin, hnorm, hsin.ne']
  have horth : inner ℝ a t = 0 := by
    simp [t, inner_smul_right, inner_sub_right, ha, real_inner_comm b a]
  refine ⟨t, htunit, horth, ?_⟩
  unfold greatCirclePoint
  change Real.cos θ • a + Real.sin θ • t = b
  rw [show Real.cos θ = inner ℝ a b from cos_sphereAngle a b ha hb]
  dsimp [t]
  rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul, real_inner_comm b a]
  module

lemma greatCirclePoint_angle (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) (a b : ℝ) (hab : |a - b| ≤ Real.pi) :
    sphereAngle (greatCirclePoint m t a) (greatCirclePoint m t b) = |a - b| := by
  unfold sphereAngle
  rw [greatCirclePoint_inner m t hm ht horth]
  rw [← Real.cos_abs (a - b), Real.arccos_cos (abs_nonneg _) hab]

lemma sphereNormalize_pos_smul_unit (z : ℝ³) (hz : ‖z‖ = 1) (r : ℝ) (hr : 0 < r) :
    sphereNormalize (r • z) = z := by
  simp [sphereNormalize, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz,
    smul_smul, hr.ne']

lemma ShortArcClosed.positive_combination {K : Set ℝ³} (hK : ShortArcClosed K)
    (a b : ℝ³) (ha : a ∈ K) (hb : b ∈ K) (hanti : a ≠ -b)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    (hunit : ‖A • a + B • b‖ = 1) : A • a + B • b ∈ K := by
  let u := B / (A + B)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hB hAB.le, (div_le_one hAB).mpr (by linarith)⟩
  have hcomb : (1 - u) • a + u • b = (A + B)⁻¹ • (A • a + B • b) := by
    rw [smul_add, smul_smul, smul_smul]
    have h1 : 1 - u = (A + B)⁻¹ * A := by dsimp [u]; field_simp; ring
    have h2 : u = (A + B)⁻¹ * B := by dsimp [u]; ring
    rw [h1, h2]
  have hmem := hK a ha b hb hanti u hu
  unfold shortSphereArc at hmem
  rw [hcomb, sphereNormalize_pos_smul_unit _ hunit _ (inv_pos.mpr hAB)] at hmem
  exact hmem

lemma greatCirclePoint_sine_combination (m t : ℝ³) (θ u : ℝ) (hθ : Real.sin θ ≠ 0) :
    greatCirclePoint m t u =
      (Real.sin (θ - u) / Real.sin θ) • m +
        (Real.sin u / Real.sin θ) • greatCirclePoint m t θ := by
  unfold greatCirclePoint
  rw [smul_add, smul_smul, smul_smul]
  have h1 : Real.cos u = Real.sin (θ - u) / Real.sin θ +
      (Real.sin u / Real.sin θ) * Real.cos θ := by
    rw [Real.sin_sub]
    field_simp
    ring
  have h2 : (Real.sin u / Real.sin θ) * Real.sin θ = Real.sin u := by
    field_simp
  rw [h2, h1]
  module

/-- Angular parametrization of a shorter arc stays in every short-arc-closed
patch containing its endpoints. This permits length-preserving subdivision. -/
theorem greatCirclePoint_mem_shortArcClosed {K : Set ℝ³} (hK : ShortArcClosed K)
    (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ m t = 0)
    (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hmK : m ∈ K) (hbK : greatCirclePoint m t θ ∈ K)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) θ) : greatCirclePoint m t u ∈ K := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  let A := Real.sin (θ - u) / Real.sin θ
  let B := Real.sin u / Real.sin θ
  have hA : 0 ≤ A := div_nonneg (Real.sin_nonneg_of_mem_Icc
    ⟨by linarith [hu.2], by linarith [hu.1, hθ.2]⟩) hsin.le
  have hB : 0 ≤ B := div_nonneg (Real.sin_nonneg_of_mem_Icc
    ⟨hu.1, hu.2.trans hθ.2.le⟩) hsin.le
  have hrep : greatCirclePoint m t u = A • m + B • greatCirclePoint m t θ :=
    greatCirclePoint_sine_combination m t θ u hsin.ne'
  have hunit : ‖A • m + B • greatCirclePoint m t θ‖ = 1 := by
    rw [← hrep]
    exact greatCirclePoint_unit m t hm ht horth u
  have hAB : 0 < A + B := by
    by_contra hnot
    have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    simp [hA0, hB0] at hunit
  have hanti : m ≠ -greatCirclePoint m t θ := by
    intro heq
    have hne := greatCirclePoint_ne_neg_center m t hm horth θ
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact hne (neg_eq_iff_eq_neg.mp heq.symm)
  rw [hrep]
  exact hK.positive_combination m _ hmK hbK hanti A B hA hB hAB hunit

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PatchChainSplicing =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace PatchArcChain

variable {ι : Type*} {patch : ι → Set ℝ³} {a b c : ℝ³}

def trans (p : PatchArcChain patch a b) (q : PatchArcChain patch b c) :
    PatchArcChain patch a c := by
  induction q with
  | point => exact p
  | @tail y q i z hy hz ih => exact .tail ih i z hy hz

lemma trans_length (p : PatchArcChain patch a b) (q : PatchArcChain patch b c) :
    (p.trans q).length = p.length + q.length := by
  induction q with
  | point => simp [trans, length]
  | tail q i z hy hz ih =>
    change (p.trans q).length + _ = p.length + (q.length + _)
    rw [ih, add_assoc]

def IsShortest (p : PatchArcChain patch a b) : Prop :=
  ∀ q : PatchArcChain patch a b, p.length ≤ q.length















lemma shortest_of_same_length (p q : PatchArcChain patch a b)
    (hp : p.IsShortest) (heq : q.length = p.length) : q.IsShortest := by
  intro r
  rw [heq]
  exact hp r










end PatchArcChain
end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.GreatCircleCorners =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Two different outgoing tangent rays form a strictly shortcuttable corner,
unless they are exactly opposite. -/
theorem great_circle_corner_shortening (m t u : ℝ³)
    (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (hu : ‖u‖ = 1)
    (hmt : inner ℝ m t = 0) (hmu : inner ℝ m u = 0) (hne : t ≠ -u)
    (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    sphereAngle (greatCirclePoint m t δ) (greatCirclePoint m u δ) < 2 * δ := by
  have htm : inner ℝ t m = 0 := (real_inner_comm m t).trans hmt
  have hinner : inner ℝ (greatCirclePoint m t δ) (greatCirclePoint m u δ) =
      Real.cos δ ^ 2 + Real.sin δ ^ 2 * inner ℝ t u := by
    simp only [greatCirclePoint, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hm, htm, hmu]
    ring
  have htu : 0 < 1 + inner ℝ t u := by
    have h := (unit_pair_sum_support t u ht hu hne).2
    simpa [inner_add_left, hu, add_comm] using h
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ.1
    (by linarith [hδ.2, Real.pi_pos])
  apply sphereAngle_lt_of_cos_lt_inner _ _ (greatCirclePoint_unit m t hm ht hmt δ)
    (greatCirclePoint_unit m u hm hu hmu δ) (2 * δ)
    ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  rw [hinner, show 2 * δ = δ + δ by ring, Real.cos_add]
  nlinarith [mul_pos (sq_pos_of_pos hsin) htu]

lemma exists_small_positive_in_neighborhood (V : Set ℝ) (hV : V ∈ nhds (0 : ℝ))
    (r : ℝ) (hr : 0 < r) : ∃ δ ∈ V, 0 < δ ∧ δ < r := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let δ : ℝ := min ε r / 2
  have hδ : 0 < δ := half_pos (lt_min hε hr)
  have hδε : δ < ε := by dsimp [δ]; have := min_le_left ε r; linarith
  have hδr : δ < r := by dsimp [δ]; have := min_le_right ε r; linarith
  refine ⟨δ, hball ?_, hδ, hδr⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ] using hδε

/-- Corner shortening is available arbitrarily close to the corner, allowing
both cut points to lie in one of the finite local convex patches. -/
theorem great_circle_corner_shortening_near (m t u : ℝ³)
    (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (hu : ‖u‖ = 1)
    (hmt : inner ℝ m t = 0) (hmu : inner ℝ m u = 0) (hne : t ≠ -u)
    (U : Set ℝ³) (hU : U ∈ nhds m) (r : ℝ) (hr : 0 < r) :
    ∃ δ, 0 < δ ∧ δ < r ∧
      greatCirclePoint m t δ ∈ U ∧ greatCirclePoint m u δ ∈ U ∧
      sphereAngle (greatCirclePoint m t δ) (greatCirclePoint m u δ) < 2 * δ := by
  have htU : U ∈ nhds (greatCirclePoint m t 0) := by simpa [greatCirclePoint_zero] using hU
  have huU : U ∈ nhds (greatCirclePoint m u 0) := by simpa [greatCirclePoint_zero] using hU
  have hte : ∀ᶠ δ in nhds (0 : ℝ), greatCirclePoint m t δ ∈ U :=
    (greatCirclePoint_continuous m t).continuousAt htU
  have hue : ∀ᶠ δ in nhds (0 : ℝ), greatCirclePoint m u δ ∈ U :=
    (greatCirclePoint_continuous m u).continuousAt huU
  have hV : {δ | greatCirclePoint m t δ ∈ U ∧ greatCirclePoint m u δ ∈ U} ∈ nhds (0 : ℝ) :=
    Filter.inter_mem hte hue
  obtain ⟨δ, hδU, hδ0, hδsmall⟩ := exists_small_positive_in_neighborhood _ hV
    (min r (Real.pi / 2)) (lt_min hr (by linarith [Real.pi_pos]))
  have hδr : δ < r := hδsmall.trans_le (min_le_left _ _)
  have hδpi : δ < Real.pi / 2 := hδsmall.trans_le (min_le_right _ _)
  exact ⟨δ, hδ0, hδr, hδU.1, hδU.2,
    great_circle_corner_shortening m t u hm ht hu hmt hmu hne δ ⟨hδ0, hδpi⟩⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ShortestChainCorners =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma CompactArcPatchCover.local_cover_ambient {D : Set ℝ³} (P : CompactArcPatchCover D)
    (b : ℝ³) (hb : b ∈ D) :
    ∃ i, ∃ U ∈ nhds b, ∀ x ∈ D, x ∈ U → x ∈ P.patch i := by
  obtain ⟨i, hi⟩ := P.localCover ⟨b, hb⟩
  rw [nhds_subtype_eq_comap] at hi
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hi
  refine ⟨i, U, hU, ?_⟩
  intro x hx hxU
  exact @hsub ⟨x, hx⟩ hxU

lemma greatCirclePoint_endpoint_cut (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) (θ δ : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (hδ : δ ∈ Set.Icc (0 : ℝ) θ) :
    sphereAngle (greatCirclePoint m t θ) (greatCirclePoint m t δ) = θ - δ := by
  have habs : |θ - δ| = θ - δ := abs_of_nonneg (sub_nonneg.mpr hδ.2)
  rw [greatCirclePoint_angle m t hm ht horth θ δ (by rw [habs]; linarith [hθ.2, hδ.1]), habs]

/-- A shortest two-link chain must have opposite outgoing unit tangents at
its joining point. The competing three-link chain is explicitly constructed
from two endpoint cuts and a shortcut in one local convex patch. -/
theorem shortest_two_link_tangents_opposite {D : Set ℝ³} (P : CompactArcPatchCover D)
    (a b z t u : ℝ³) (hm : ‖b‖ = 1) (ht : ‖t‖ = 1) (hu : ‖u‖ = 1)
    (hmt : inner ℝ b t = 0) (hmu : inner ℝ b u = 0)
    (α β : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hframeA : greatCirclePoint b t α = a) (hframeZ : greatCirclePoint b u β = z)
    (i j : Fin P.count) (haI : a ∈ P.patch i) (hbI : b ∈ P.patch i)
    (hbJ : b ∈ P.patch j) (hzJ : z ∈ P.patch j)
    (hminimal : ∀ q : PatchArcChain P.patch a z, α + β ≤ q.length) : t = -u := by
  by_contra hne
  obtain ⟨k, U, hU, hUk⟩ := P.local_cover_ambient b (P.subset i hbI)
  obtain ⟨δ, hδ0, hδr, hxU, hyU, hshort⟩ := great_circle_corner_shortening_near b t u
    hm ht hu hmt hmu hne U hU (min α β) (lt_min hα.1 hβ.1)
  have hδα : δ < α := hδr.trans_le (min_le_left α β)
  have hδβ : δ < β := hδr.trans_le (min_le_right α β)
  let x := greatCirclePoint b t δ
  let y := greatCirclePoint b u δ
  have hxI : x ∈ P.patch i := greatCirclePoint_mem_shortArcClosed (P.arcClosed i) b t hm ht hmt
    α hα hbI (by simpa only [hframeA] using haI) δ ⟨hδ0.le, hδα.le⟩
  have hyJ : y ∈ P.patch j := greatCirclePoint_mem_shortArcClosed (P.arcClosed j) b u hm hu hmu
    β hβ hbJ (by simpa only [hframeZ] using hzJ) δ ⟨hδ0.le, hδβ.le⟩
  have hxK : x ∈ P.patch k := hUk x (P.subset i hxI) hxU
  have hyK : y ∈ P.patch k := hUk y (P.subset j hyJ) hyU
  have haunit : ‖a‖ = 1 := by rw [← hframeA]; exact greatCirclePoint_unit b t hm ht hmt α
  let q : PatchArcChain P.patch a z :=
    .tail (.tail (.tail (.point haunit) i x haI hxI) k y hxK hyK) j z hyJ hzJ
  have hax : sphereAngle a x = α - δ := by
    rw [← hframeA]
    exact greatCirclePoint_endpoint_cut b t hm ht hmt α δ ⟨hα.1.le, hα.2.le⟩ ⟨hδ0.le, hδα.le⟩
  have hyz : sphereAngle y z = β - δ := by
    rw [sphereAngle_comm, ← hframeZ]
    exact greatCirclePoint_endpoint_cut b u hm hu hmu β δ ⟨hβ.1.le, hβ.2.le⟩ ⟨hδ0.le, hδβ.le⟩
  have hq : q.length = (α - δ) + sphereAngle x y + (β - δ) := by
    change 0 + sphereAngle a x + sphereAngle x y + sphereAngle y z = _
    rw [hax, hyz, zero_add]
  have hmin := hminimal q
  rw [hq] at hmin
  change sphereAngle x y < 2 * δ at hshort
  linarith







































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ReducedPatchChains =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma sphereAngle_self_unit (a : ℝ³) (ha : ‖a‖ = 1) : sphereAngle a a = 0 := by
  simp [sphereAngle, ha]

namespace PatchArcChain

variable {ι : Type*} {patch : ι → Set ℝ³} {a b : ℝ³}

def NoZeroLinks : {b : ℝ³} → PatchArcChain patch a b → Prop
  | _, .point _ => True
  | _, .tail (b := y) p _ z _ _ => p.NoZeroLinks ∧ y ≠ z

lemma start_unit (p : PatchArcChain patch a b) : ‖a‖ = 1 := by
  induction p with
  | point ha => exact ha
  | tail p i z hy hz ih => exact ih

/-- Repeated consecutive endpoints can be removed without changing angular
length. This eliminates degenerate links before propagating tangent data. -/
theorem remove_zero_links (hunit : ∀ i x, x ∈ patch i → ‖x‖ = 1)
    (p : PatchArcChain patch a b) :
    ∃ q : PatchArcChain patch a b, q.NoZeroLinks ∧ q.length = p.length := by
  classical
  induction p with
  | point ha => exact ⟨.point ha, trivial, rfl⟩
  | @tail b p i z hb hz ih =>
    obtain ⟨q, hq, hlen⟩ := ih
    by_cases hbz : b = z
    · subst z
      refine ⟨q, hq, ?_⟩
      change q.length = p.length + sphereAngle b b
      rw [sphereAngle_self_unit b (hunit i b hb), add_zero, hlen]
    · refine ⟨.tail q i z hb hz, ⟨hq, hbz⟩, ?_⟩
      change q.length + sphereAngle b z = p.length + sphereAngle b z
      rw [hlen]

lemma shortest_of_tail (p : PatchArcChain patch a b) (i : ι) (z : ℝ³)
    (hb : b ∈ patch i) (hz : z ∈ patch i) (hmin : (p.tail i z hb hz).IsShortest) :
    p.IsShortest := by
  intro q
  have h := hmin (q.tail i z hb hz)
  change p.length + sphereAngle b z ≤ q.length + sphereAngle b z at h
  linarith

end PatchArcChain

theorem reduced_shortest_patch_chain_exists {D : Set ℝ³} (P : CompactArcPatchCover D)
    [PreconnectedSpace D] (hunit : ∀ x ∈ D, ‖x‖ = 1) (a b : D) :
    ∃ p : PatchArcChain P.patch a.val b.val, p.NoZeroLinks ∧ p.IsShortest := by
  obtain ⟨p, hp⟩ := P.shortest_chain_exists hunit a b
  obtain ⟨q, hq, hlen⟩ := p.remove_zero_links (P.patch_unit hunit)
  exact ⟨q, hq, p.shortest_of_same_length q hp hlen⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.GreatCircleFrames =====================
section


noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def greatCircleTangent (m t : ℝ³) (s : ℝ) : ℝ³ :=
  -Real.sin s • m + Real.cos s • t

lemma greatCircleTangent_unit (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) (s : ℝ) : ‖greatCircleTangent m t s‖ = 1 := by
  have hrev : inner ℝ t m = 0 := (real_inner_comm m t).trans horth
  have h := real_inner_self_eq_norm_sq (greatCircleTangent m t s)
  simp only [greatCircleTangent, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
    hm, ht, horth, hrev] at h
  change ‖-Real.sin s • m + Real.cos s • t‖ = 1
  nlinarith [Real.sin_sq_add_cos_sq s, norm_nonneg (-Real.sin s • m + Real.cos s • t)]

lemma greatCircleTangent_orthogonal (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) (s : ℝ) :
    inner ℝ (greatCirclePoint m t s) (greatCircleTangent m t s) = 0 := by
  have hrev : inner ℝ t m = 0 := (real_inner_comm m t).trans horth
  simp only [greatCirclePoint, greatCircleTangent, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq, hm, ht, horth, hrev]
  ring

lemma greatCirclePoint_add (m t : ℝ³) (s r : ℝ) :
    greatCirclePoint (greatCirclePoint m t s) (greatCircleTangent m t s) r =
      greatCirclePoint m t (s + r) := by
  simp only [greatCirclePoint, greatCircleTangent, smul_add, smul_smul,
    Real.cos_add, Real.sin_add]
  module

lemma greatCirclePoint_backwards (m t : ℝ³) (s r : ℝ) :
    greatCirclePoint (greatCirclePoint m t s) (-greatCircleTangent m t s) r =
      greatCirclePoint m t (s - r) := by
  simp only [greatCirclePoint, greatCircleTangent, smul_add, smul_neg, smul_smul,
    neg_add_rev, Real.cos_sub, Real.sin_sub]
  module

namespace PatchArcChain

variable {ι : Type*} {patch : ι → Set ℝ³} {a b : ℝ³}

/-- Every vertex occurs at its cumulative angular length on one oriented
great circle. This is stronger than mere coplanarity of consecutive triples. -/
def FollowsCircle (m t : ℝ³) (s : ℝ) : {b : ℝ³} → PatchArcChain patch a b → Prop
  | _, .point _ => greatCirclePoint m t s = a
  | _, .tail (b := y) p _ z _ _ =>
      p.FollowsCircle m t s ∧ greatCirclePoint m t (s + p.length + sphereAngle y z) = z

lemma FollowsCircle.endpoint (p : PatchArcChain patch a b) (m t : ℝ³) (s : ℝ)
    (h : p.FollowsCircle m t s) : greatCirclePoint m t (s + p.length) = b := by
  cases p with
  | point => simpa [length, FollowsCircle] using h
  | tail => simpa only [length, ← add_assoc] using h.2

end PatchArcChain
end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ShortestChainGreatCircle =====================
section


set_option maxHeartbeats 2000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Local straightness propagates through a reduced shortest chain: all its
vertices occur in order on one great circle at their cumulative arc lengths. -/
theorem reduced_shortest_follows_great_circle {D : Set ℝ³} (P : CompactArcPatchCover D)
    (hunit : ∀ x ∈ D, ‖x‖ = 1) {a b : ℝ³} (p : PatchArcChain P.patch a b)
    (hzero : p.NoZeroLinks) (hmin : p.IsShortest) :
    p.labels = [] ∨ ∃ t : ℝ³, ‖t‖ = 1 ∧ inner ℝ a t = 0 ∧ p.FollowsCircle a t 0 := by
  induction p with
  | point => exact Or.inl rfl
  | @tail b p i z hb hz ih =>
    have hpre := p.shortest_of_tail i z hb hz hmin
    have hprezero : p.NoZeroLinks := hzero.1
    have hbz : b ≠ z := hzero.2
    have hfirst : ∀ (ha : ‖a‖ = 1) (haI : a ∈ P.patch i) (haz : a ≠ z),
        ∃ t : ℝ³, ‖t‖ = 1 ∧ inner ℝ a t = 0 ∧
          (PatchArcChain.tail (.point ha) i z haI hz).FollowsCircle a t 0 := by
      intro ha haI haz
      obtain ⟨t, ht, hat, hframe⟩ := short_arc_frame_exists a z ha (P.patch_unit hunit i z hz)
        haz (P.nonantipodal i a haI z hz)
      refine ⟨t, ht, hat, ?_⟩
      change greatCirclePoint a t 0 = a ∧ greatCirclePoint a t (0 + 0 + sphereAngle a z) = z
      exact ⟨greatCirclePoint_zero a t, by simpa only [zero_add] using hframe⟩
    rcases ih hprezero hpre with hnil | ⟨t, ht, hat, hfollow⟩
    · cases p with
      | point ha => exact Or.inr (hfirst ha hb hbz)
      | tail => simp [PatchArcChain.labels] at hnil
    · cases p with
      | point ha => exact Or.inr (hfirst ha hb hbz)
      | @tail y q j b' hy hbJ =>
        let L : ℝ := q.length + sphereAngle y b
        have ha : ‖a‖ = 1 := q.start_unit
        have hbunit : ‖b‖ = 1 := P.patch_unit hunit i b hb
        have hyunit : ‖y‖ = 1 := P.patch_unit hunit j y hy
        have hzunit : ‖z‖ = 1 := P.patch_unit hunit i z hz
        have hyb : y ≠ b := hprezero.2
        have hFy : greatCirclePoint a t q.length = y := by
          simpa only [zero_add] using PatchArcChain.FollowsCircle.endpoint q a t 0 hfollow.1
        have hFb : greatCirclePoint a t L = b := by
          simpa only [zero_add] using hfollow.2
        let w := greatCircleTangent a t L
        have hw : ‖w‖ = 1 := greatCircleTangent_unit a t ha ht hat L
        have hbw : inner ℝ b w = 0 := by
          simpa only [hFb] using greatCircleTangent_orthogonal a t ha ht hat L
        have hα : sphereAngle b y ∈ Set.Ioo (0 : ℝ) Real.pi :=
          ⟨sphereAngle_pos_of_ne b y hbunit hyunit hyb.symm,
            sphereAngle_lt_pi_of_nonantipodal b y hbunit hyunit (P.nonantipodal j b hbJ y hy)⟩
        have hβ : sphereAngle b z ∈ Set.Ioo (0 : ℝ) Real.pi :=
          ⟨sphereAngle_pos_of_ne b z hbunit hzunit hbz,
            sphereAngle_lt_pi_of_nonantipodal b z hbunit hzunit (P.nonantipodal i b hb z hz)⟩
        have hback : greatCirclePoint b (-w) (sphereAngle b y) = y := by
          calc
            greatCirclePoint b (-w) (sphereAngle b y) =
                greatCirclePoint (greatCirclePoint a t L) (-greatCircleTangent a t L)
                  (sphereAngle b y) := by rw [hFb]
            _ = greatCirclePoint a t (L - sphereAngle b y) := greatCirclePoint_backwards _ _ _ _
            _ = y := by
              have hL : L - sphereAngle b y = q.length := by
                dsimp [L]
                rw [sphereAngle_comm y b]
                ring
              rw [hL]
              exact hFy
        obtain ⟨u, hu, hbu, hfront⟩ := short_arc_frame_exists b z hbunit hzunit hbz
          (P.nonantipodal i b hb z hz)
        have hopp : -w = -u := shortest_two_link_tangents_opposite P y b z (-w) u hbunit
          (by simpa using hw) hu (by simpa using hbw) hbu
          (sphereAngle b y) (sphereAngle b z) hα hβ hback hfront j i hy hbJ hb hz (by
            intro r
            have h := hmin (q.trans r)
            change q.length + sphereAngle y b + sphereAngle b z ≤ (q.trans r).length at h
            rw [PatchArcChain.trans_length, sphereAngle_comm y b] at h
            linarith)
        have hwu : w = u := neg_injective hopp
        have hnew : greatCirclePoint a t (L + sphereAngle b z) = z := by
          calc
            greatCirclePoint a t (L + sphereAngle b z) =
                greatCirclePoint (greatCirclePoint a t L) (greatCircleTangent a t L)
                  (sphereAngle b z) := (greatCirclePoint_add _ _ _ _).symm
            _ = greatCirclePoint b u (sphereAngle b z) := by rw [hFb]; change greatCirclePoint b w _ = _; rw [hwu]
            _ = z := hfront
        right
        refine ⟨t, ht, hat, hfollow, ?_⟩
        simpa only [zero_add, PatchArcChain.length] using hnew

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.GreatCircleTrace =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace PatchArcChain

lemma endpoints_eq_of_labels_empty {ι : Type*} {patch : ι → Set ℝ³} {a b : ℝ³}
    (p : PatchArcChain patch a b) (h : p.labels = []) : a = b := by
  cases p with
  | point => rfl
  | tail => simp [labels] at h

lemma angle_le_length {ι : Type*} {patch : ι → Set ℝ³}
    (hunit : ∀ i x, x ∈ patch i → ‖x‖ = 1) {a b : ℝ³} (p : PatchArcChain patch a b) :
    sphereAngle a b ≤ p.length := by
  induction p with
  | point ha => simp [length, sphereAngle_self_unit a ha]
  | @tail b p i z hb hz ih =>
    have htri := sphereAngle_triangle a b z p.start_unit (hunit i b hb) (hunit i z hz)
    change sphereAngle a z ≤ p.length + sphereAngle b z
    linarith

/-- The cumulative-angle description represents the entire chain inside the
region, not just its vertices. Every portion is contained in its actual patch. -/
theorem followsCircle_trace {D : Set ℝ³} (P : CompactArcPatchCover D)
    (hunit : ∀ x ∈ D, ‖x‖ = 1) {a b : ℝ³} (p : PatchArcChain P.patch a b)
    (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ m t = 0)
    (s : ℝ) (haD : a ∈ D) (hfollow : p.FollowsCircle m t s) :
    ∀ u ∈ Set.Icc (0 : ℝ) p.length, greatCirclePoint m t (s + u) ∈ D := by
  induction p with
  | point ha =>
    intro u hu
    have hu0 : u = 0 := by change 0 ≤ u ∧ u ≤ 0 at hu; linarith [hu.1, hu.2]
    change greatCirclePoint m t s = a at hfollow
    simpa only [hu0, add_zero, hfollow] using haD
  | @tail y p i z hy hz ih =>
    intro u hu
    have huend : u ≤ p.length + sphereAngle y z := hu.2
    by_cases hup : u ≤ p.length
    · exact ih hfollow.1 u ⟨hu.1, hup⟩
    have hpu : p.length < u := lt_of_not_ge hup
    let θ := sphereAngle y z
    have hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ⟨by dsimp [θ]; linarith,
        sphereAngle_lt_pi_of_nonantipodal y z (P.patch_unit hunit i y hy)
          (P.patch_unit hunit i z hz) (P.nonantipodal i y hy z hz)⟩
    have hcenter := PatchArcChain.FollowsCircle.endpoint p m t s hfollow.1
    let v := greatCircleTangent m t (s + p.length)
    have hv : ‖v‖ = 1 := greatCircleTangent_unit m t hm ht horth _
    have hyv : inner ℝ y v = 0 := by
      simpa only [hcenter] using greatCircleTangent_orthogonal m t hm ht horth (s + p.length)
    have hlast : greatCirclePoint y v θ = z := by
      calc
        greatCirclePoint y v θ =
            greatCirclePoint (greatCirclePoint m t (s + p.length))
              (greatCircleTangent m t (s + p.length)) θ := by rw [hcenter]
        _ = greatCirclePoint m t (s + p.length + θ) := greatCirclePoint_add _ _ _ _
        _ = z := hfollow.2
    have hcut : u - p.length ∈ Set.Icc (0 : ℝ) θ := ⟨by linarith, by dsimp [θ]; linarith⟩
    have hin := greatCirclePoint_mem_shortArcClosed (P.arcClosed i) y v
      (P.patch_unit hunit i y hy) hv hyv θ hθ hy (by simpa only [hlast] using hz) (u - p.length) hcut
    have hparam : greatCirclePoint y v (u - p.length) = greatCirclePoint m t (s + u) := by
      calc
        greatCirclePoint y v (u - p.length) =
            greatCirclePoint (greatCirclePoint m t (s + p.length))
              (greatCircleTangent m t (s + p.length)) (u - p.length) := by rw [hcenter]
        _ = greatCirclePoint m t ((s + p.length) + (u - p.length)) := greatCirclePoint_add _ _ _ _
        _ = greatCirclePoint m t (s + u) := by congr 1; ring
    rw [hparam] at hin
    exact P.subset i hin

end PatchArcChain

/-- The compact local construction now yields an actual oriented great-circle
trace in the region whose length minimizes all patch chains between its ends.
The remaining global step is to show that this length cannot exceed pi. -/
theorem minimizing_great_circle_trace_exists {D : Set ℝ³} (P : CompactArcPatchCover D)
    [PreconnectedSpace D] (hunit : ∀ x ∈ D, ‖x‖ = 1) (a b : D) (hne : a ≠ b) :
    ∃ p : PatchArcChain P.patch a.val b.val, ∃ t : ℝ³,
      ‖t‖ = 1 ∧ inner ℝ a.val t = 0 ∧ p.IsShortest ∧ 0 < p.length ∧
      greatCirclePoint a.val t p.length = b.val ∧
      ∀ u ∈ Set.Icc (0 : ℝ) p.length, greatCirclePoint a.val t u ∈ D := by
  obtain ⟨p, hzero, hmin⟩ := reduced_shortest_patch_chain_exists P hunit a b
  rcases reduced_shortest_follows_great_circle P hunit p hzero hmin with hnil | ⟨t, ht, hat, hf⟩
  · exact (hne (Subtype.ext (p.endpoints_eq_of_labels_empty hnil))).elim
  · have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
    have hpos := (sphereAngle_pos_of_ne a.val b.val (hunit _ a.property) (hunit _ b.property) hne').trans_le
      (p.angle_le_length (P.patch_unit hunit))
    refine ⟨p, t, ht, hat, hmin, hpos, ?_, ?_⟩
    · simpa only [zero_add] using PatchArcChain.FollowsCircle.endpoint p a.val t 0 hf
    · simpa only [zero_add] using p.followsCircle_trace P hunit a.val t
        (hunit _ a.property) ht hat 0 a.property hf

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.TracePatchSubdivision =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def PatchArcChain.reendpoint {ι : Type*} {patch : ι → Set ℝ³} {a b a' b' : ℝ³}
    (p : PatchArcChain patch a b) (ha : a = a') (hb : b = b') : PatchArcChain patch a' b' :=
  ha ▸ hb ▸ p

lemma PatchArcChain.reendpoint_length {ι : Type*} {patch : ι → Set ℝ³} {a b a' b' : ℝ³}
    (p : PatchArcChain patch a b) (ha : a = a') (hb : b = b') :
    (p.reendpoint ha hb).length = p.length := by
  cases ha
  cases hb
  rfl

/-- A continuous trace with an angular length bound can be replaced by an
actual finite patch chain without increasing that bound. The supremum
argument supplies a finite subdivision without choosing a uniform mesh. -/
theorem patch_chain_of_trace {D : Set ℝ³} (P : CompactArcPatchCover D)
    (f : ℝ → ℝ³) (hf : Continuous f) (L : ℝ) (hL : 0 ≤ L)
    (hunit : ‖f 0‖ = 1) (hinside : ∀ u ∈ Set.Icc (0 : ℝ) L, f u ∈ D)
    (hangle : ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ v ∈ Set.Icc (0 : ℝ) L,
      u ≤ v → sphereAngle (f u) (f v) ≤ v - u) :
    ∃ q : PatchArcChain P.patch (f 0) (f L), q.length ≤ L := by
  classical
  let S : Set ℝ := {u | u ∈ Set.Icc (0 : ℝ) L ∧
    ∃ q : PatchArcChain P.patch (f 0) (f u), q.length ≤ u}
  have hzero : 0 ∈ S := ⟨⟨le_rfl, hL⟩, .point hunit, le_rfl⟩
  have hne : S.Nonempty := ⟨0, hzero⟩
  have hbounded : BddAbove S := ⟨L, fun u hu => hu.1.2⟩
  let b := sSup S
  have hb0 : 0 ≤ b := le_csSup hbounded hzero
  have hbL : b ≤ L := csSup_le hne (fun u hu => hu.1.2)
  have hbI : b ∈ Set.Icc (0 : ℝ) L := ⟨hb0, hbL⟩
  obtain ⟨i, U, hU, hpatch⟩ := P.local_cover_ambient (f b) (hinside b hbI)
  have hevent : ∀ᶠ u in nhds b, f u ∈ U := hf.continuousAt hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hevent
  have hbpatch : f b ∈ P.patch i := hpatch (f b) (hinside b hbI) (mem_of_mem_nhds hU)
  have hnear : ∃ u ∈ S, b - δ < u := by
    by_contra hn
    push_neg at hn
    have hh : b ≤ b - δ := csSup_le hne hn
    linarith
  obtain ⟨u, huS, hnear⟩ := hnear
  have hub : u ≤ b := le_csSup hbounded huS
  have huU : f u ∈ U := hball (by
    change dist u b < δ
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hub)]
    linarith)
  have hupatch : f u ∈ P.patch i := hpatch (f u) (hinside u huS.1) huU
  obtain ⟨q, hq⟩ := huS.2
  let qb : PatchArcChain P.patch (f 0) (f b) := .tail q i (f b) hupatch hbpatch
  have hqb : qb.length ≤ b := by
    have hh := hangle u huS.1 b hbI hub
    change q.length + sphereAngle (f u) (f b) ≤ b
    linarith
  have hbS : b ∈ S := ⟨hbI, qb, hqb⟩
  have hbEq : b = L := by
    by_contra hn
    have hlt : b < L := lt_of_le_of_ne hbL hn
    let ε := min δ (L - b) / 2
    have hε : 0 < ε := half_pos (lt_min hδ (sub_pos.mpr hlt))
    have hεδ : ε < δ := by
      dsimp [ε]
      have := min_le_left δ (L - b)
      linarith
    have hεL : ε < L - b := by
      dsimp [ε]
      have := min_le_right δ (L - b)
      linarith
    have hcI : b + ε ∈ Set.Icc (0 : ℝ) L := ⟨by linarith, by linarith⟩
    have hcU : f (b + ε) ∈ U := hball (by
      change dist (b + ε) b < δ
      simpa [Real.dist_eq, abs_of_pos hε] using hεδ)
    have hcpatch := hpatch (f (b + ε)) (hinside _ hcI) hcU
    let qc : PatchArcChain P.patch (f 0) (f (b + ε)) :=
      .tail qb i (f (b + ε)) hbpatch hcpatch
    have hqc : qc.length ≤ b + ε := by
      have hh := hangle b hbI (b + ε) hcI (by linarith)
      change qb.length + sphereAngle (f b) (f (b + ε)) ≤ b + ε
      linarith
    have hcS : b + ε ∈ S := ⟨hcI, qc, hqc⟩
    have hh : b + ε ≤ b := le_csSup hbounded hcS
    linarith
  exact hbEq ▸ (show ∃ q : PatchArcChain P.patch (f 0) (f b), q.length ≤ b from hbS.2)

lemma greatCirclePoint_angle_le_abs (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) (u v : ℝ) :
    sphereAngle (greatCirclePoint m t u) (greatCirclePoint m t v) ≤ |u - v| := by
  by_cases h : |u - v| ≤ Real.pi
  · exact (greatCirclePoint_angle m t hm ht horth u v h).le
  · exact (sphereAngle_range _ _).2.trans (le_of_not_ge h)

/-- Every great-circle interval contained in the region has a competing
finite patch chain of at most its parameter length, including long arcs. -/
theorem great_circle_patch_chain {D : Set ℝ³} (P : CompactArcPatchCover D)
    (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ m t = 0)
    (s L : ℝ) (hL : 0 ≤ L)
    (hinside : ∀ u ∈ Set.Icc (0 : ℝ) L, greatCirclePoint m t (s + u) ∈ D) :
    ∃ q : PatchArcChain P.patch (greatCirclePoint m t s) (greatCirclePoint m t (s + L)),
      q.length ≤ L := by
  have hf : Continuous (fun u : ℝ => greatCirclePoint m t (s + u)) :=
    (greatCirclePoint_continuous m t).comp (continuous_const.add continuous_id)
  have h := patch_chain_of_trace P (fun u => greatCirclePoint m t (s + u)) hf L hL
    (greatCirclePoint_unit m t hm ht horth _) hinside (by
      intro u hu v hv huv
      have hh := greatCirclePoint_angle_le_abs m t hm ht horth (s + u) (s + v)
      have heq : |s + u - (s + v)| = v - u := by
        rw [show s + u - (s + v) = u - v by ring, abs_of_nonpos (sub_nonpos.mpr huv)]
        ring
      simpa only [heq] using hh)
  obtain ⟨q, hq⟩ := h
  exact ⟨q.reendpoint (by rw [add_zero]) rfl, by simpa only [PatchArcChain.reendpoint_length] using hq⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ShortArcPatchChains =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def shortArcParameter (θ u : ℝ) : ℝ :=
  (Real.sin u / Real.sin θ) /
    (Real.sin (θ - u) / Real.sin θ + Real.sin u / Real.sin θ)

lemma shortArcParameter_den_pos (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) θ) :
    0 < Real.sin (θ - u) / Real.sin θ + Real.sin u / Real.sin θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  by_cases hu0 : u = 0
  · subst u
    simp [hsin.ne']
  have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hA : 0 ≤ Real.sin (θ - u) / Real.sin θ := div_nonneg (Real.sin_nonneg_of_mem_Icc
    ⟨by linarith [hu.2], by linarith [hu.1, hθ.2]⟩) hsin.le
  exact add_pos_of_nonneg_of_pos hA
    (div_pos (Real.sin_pos_of_pos_of_lt_pi hupos (hu.2.trans_lt hθ.2)) hsin)

lemma greatCirclePoint_shortArc_parameter (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) θ) :
    shortArcParameter θ u ∈ Set.Icc (0 : ℝ) 1 ∧
      shortSphereArc m (greatCirclePoint m t θ) (shortArcParameter θ u) = greatCirclePoint m t u := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  let A := Real.sin (θ - u) / Real.sin θ
  let B := Real.sin u / Real.sin θ
  have hA : 0 ≤ A := div_nonneg (Real.sin_nonneg_of_mem_Icc
    ⟨by linarith [hu.2], by linarith [hu.1, hθ.2]⟩) hsin.le
  have hB : 0 ≤ B := div_nonneg (Real.sin_nonneg_of_mem_Icc
    ⟨hu.1, hu.2.trans hθ.2.le⟩) hsin.le
  have hrep : greatCirclePoint m t u = A • m + B • greatCirclePoint m t θ :=
    greatCirclePoint_sine_combination m t θ u hsin.ne'
  have hsum : 0 < A + B := shortArcParameter_den_pos θ hθ u hu
  let r := B / (A + B)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hB hsum.le, (div_le_one hsum).mpr (by linarith)⟩
  have h1 : 1 - r = (A + B)⁻¹ * A := by dsimp [r]; field_simp; ring
  have h2 : r = (A + B)⁻¹ * B := by dsimp [r]; ring
  have hcomb : (1 - r) • m + r • greatCirclePoint m t θ =
      (A + B)⁻¹ • greatCirclePoint m t u := by
    rw [hrep, smul_add, smul_smul, smul_smul, h1, h2]
  change r ∈ Set.Icc (0 : ℝ) 1 ∧ shortSphereArc m (greatCirclePoint m t θ) r = _
  refine ⟨hr, ?_⟩
  unfold shortSphereArc
  rw [hcomb]
  exact sphereNormalize_pos_smul_unit _ (greatCirclePoint_unit m t hm ht horth u)
    _ (inv_pos.mpr hsum)

/-- A shorter arc contained in the region gives a finite admissible chain
with no more than its actual angular length. -/
theorem short_arc_patch_chain {D : Set ℝ³} (P : CompactArcPatchCover D)
    (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hanti : a ≠ -b)
    (hinside : ∀ r ∈ Set.Icc (0 : ℝ) 1, shortSphereArc a b r ∈ D) :
    ∃ q : PatchArcChain P.patch a b, q.length ≤ sphereAngle a b := by
  by_cases heq : a = b
  · subst b
    exact ⟨.point ha, (sphereAngle_range a a).1⟩
  obtain ⟨t, ht, hat, hframe⟩ := short_arc_frame_exists a b ha hb heq hanti
  have hθ : sphereAngle a b ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨sphereAngle_pos_of_ne a b ha hb heq, sphereAngle_lt_pi_of_nonantipodal a b ha hb hanti⟩
  obtain ⟨q, hq⟩ := great_circle_patch_chain P a t ha ht hat 0 (sphereAngle a b) hθ.1.le (by
    intro u hu
    obtain ⟨hr, heq⟩ := greatCirclePoint_shortArc_parameter a t ha ht hat (sphereAngle a b) hθ u hu
    have hin := hinside _ hr
    rw [hframe] at heq
    rw [heq] at hin
    simpa only [zero_add] using hin)
  refine ⟨q.reendpoint (greatCirclePoint_zero a t) ?_, ?_⟩
  · simpa only [zero_add] using hframe
  · simpa only [PatchArcChain.reendpoint_length] using hq

lemma shortSphereArc_nonantipodal_of_ne_zero (a b : ℝ³)
    (h : shortSphereArc a b (1 / 2) ≠ 0) : a ≠ -b := by
  intro heq
  have hcomb : (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b = 0 := by
    rw [heq]
    module
  apply h
  unfold shortSphereArc
  rw [hcomb]
  simp [sphereNormalize]

/-- The affine and angular descriptions cover exactly the same shorter arc. -/
theorem shortSphereArc_greatCircle_parameter (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ u ∈ Set.Icc (0 : ℝ) θ,
      shortSphereArc m (greatCirclePoint m t θ) r = greatCirclePoint m t u := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hcont : ContinuousOn (shortArcParameter θ) (Set.Icc (0 : ℝ) θ) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro u hu
      exact (shortArcParameter_den_pos θ hθ u hu).ne'
  have hzero : shortArcParameter θ 0 = 0 := by simp [shortArcParameter]
  have hone : shortArcParameter θ θ = 1 := by simp [shortArcParameter, hsin]
  have hr' : r ∈ Set.Icc (shortArcParameter θ 0) (shortArcParameter θ θ) := by
    simpa only [hzero, hone] using hr
  obtain ⟨u, hu, hur⟩ := intermediate_value_Icc hθ.1.le hcont hr'
  refine ⟨u, hu, ?_⟩
  have heq := (greatCirclePoint_shortArc_parameter m t hm ht horth θ hθ u hu).2
  simpa only [hur] using heq

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.InteriorChainShortening =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma shortSphereArc_on_greatCircle (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) (u v : ℝ) (huv : u < v) (hpi : v - u < Real.pi)
    (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w ∈ Set.Icc u v,
      shortSphereArc (greatCirclePoint m t u) (greatCirclePoint m t v) r =
        greatCirclePoint m t w := by
  have hframe : greatCirclePoint (greatCirclePoint m t u) (greatCircleTangent m t u) (v - u) =
      greatCirclePoint m t v := by
    rw [greatCirclePoint_add]
    congr 1
    ring
  obtain ⟨w, hw, heq⟩ := shortSphereArc_greatCircle_parameter
    (greatCirclePoint m t u) (greatCircleTangent m t u)
    (greatCirclePoint_unit m t hm ht horth u) (greatCircleTangent_unit m t hm ht horth u)
    (greatCircleTangent_orthogonal m t hm ht horth u) (v - u)
    ⟨sub_pos.mpr huv, hpi⟩ r hr
  refine ⟨u + w, ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_⟩
  rw [hframe, greatCirclePoint_add] at heq
  exact heq

/-- The transverse shortcut is a genuine finite patch-chain competitor,
not just an informal comparison of continuous path lengths. -/
theorem great_circle_shorter_patch_chain {D : Set ℝ³} (P : CompactArcPatchCover D)
    (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ m t = 0)
    (a : ℝ) (ha : a ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (U : Set ℝ³) (hU : IsOpen U) (hUD : ∀ x ∈ U, ‖x‖ = 1 → x ∈ D)
    (htrace : ∀ u ∈ Set.Icc (-a) a, greatCirclePoint m t u ∈ U) :
    ∃ q : PatchArcChain P.patch (greatCirclePoint m t (-a)) (greatCirclePoint m t a),
      q.length < 2 * a := by
  have ha0 : 0 < a := by linarith [ha.1, Real.pi_pos]
  let V : Set ℝ³ := U ∩ {x | x ≠ 0}
  have hV : IsOpen V := hU.inter (isOpen_ne_fun continuous_id continuous_const)
  have hleft : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      shortSphereArc (greatCirclePoint m t (-a)) m r ∈ V := by
    intro r hr
    obtain ⟨w, hw, heq⟩ := shortSphereArc_on_greatCircle m t hm ht horth (-a) 0
      (by linarith) (by linarith [ha.2]) r hr
    rw [greatCirclePoint_zero] at heq
    rw [heq]
    refine ⟨htrace w ⟨hw.1, by linarith [hw.2]⟩, ?_⟩
    exact norm_ne_zero_iff.mp (by rw [greatCirclePoint_unit m t hm ht horth]; norm_num)
  have hright : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      shortSphereArc (greatCirclePoint m t a) m r ∈ V := by
    intro r hr
    rw [shortSphereArc_reverse]
    obtain ⟨w, hw, heq⟩ := shortSphereArc_on_greatCircle m t hm ht horth 0 a
      ha0 (by simpa using ha.2) (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [greatCirclePoint_zero] at heq
    rw [heq]
    refine ⟨htrace w ⟨by linarith [hw.1], hw.2⟩, ?_⟩
    exact norm_ne_zero_iff.mp (by rw [greatCirclePoint_unit m t hm ht horth]; norm_num)
  let n := crossVec m t
  have hn : ‖n‖ = 1 := by
    have hh := crossVec_norm_sq m t
    rw [hm, ht, horth] at hh
    change ‖crossVec m t‖ = 1
    nlinarith [norm_nonneg (crossVec m t)]
  have hmn : inner ℝ m n = 0 := by rw [real_inner_comm]; exact crossVec_inner_left m t
  have htn : inner ℝ t n = 0 := by rw [real_inner_comm]; exact crossVec_inner_right m t
  obtain ⟨z, hz, hl, hr, hshort⟩ := great_circle_shortening_inside_open m t n hm ht hn
    horth hmn htn a ha V hV hleft hright
  have hlanti := shortSphereArc_nonantipodal_of_ne_zero (greatCirclePoint m t (-a)) z
    (hl (1 / 2) (by norm_num)).2
  have hranti := shortSphereArc_nonantipodal_of_ne_zero (greatCirclePoint m t a) z
    (hr (1 / 2) (by norm_num)).2
  have hleftD : ∀ r ∈ Set.Icc (0 : ℝ) 1, shortSphereArc (greatCirclePoint m t (-a)) z r ∈ D := by
    intro r hrr
    exact hUD _ (hl r hrr).1 (shortSphereArc_unit _ _
      (greatCirclePoint_unit m t hm ht horth (-a)) hz hlanti r hrr)
  have hrightD : ∀ r ∈ Set.Icc (0 : ℝ) 1, shortSphereArc z (greatCirclePoint m t a) r ∈ D := by
    intro r hrr
    rw [shortSphereArc_reverse]
    have hrr' : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hrr.2], by linarith [hrr.1]⟩
    exact hUD _ (hr _ hrr').1 (shortSphereArc_unit _ _
      (greatCirclePoint_unit m t hm ht horth a) hz hranti _ hrr')
  obtain ⟨ql, hql⟩ := short_arc_patch_chain P _ z
    (greatCirclePoint_unit m t hm ht horth (-a)) hz hlanti hleftD
  have hranti' : z ≠ -greatCirclePoint m t a := by
    intro hh
    exact hranti (by rw [hh, neg_neg])
  obtain ⟨qr, hqr⟩ := short_arc_patch_chain P z _ hz
    (greatCirclePoint_unit m t hm ht horth a) hranti' hrightD
  refine ⟨ql.trans qr, ?_⟩
  rw [PatchArcChain.trans_length]
  linarith

/-- A minimizing trace whose interior lies in the relative interior of the
region cannot be longer than a semicircle. Prefix, shortcut, and suffix are
all explicit admissible patch chains. -/
theorem shortest_great_circle_length_le_pi_of_interior {D : Set ℝ³} (P : CompactArcPatchCover D)
    {m b : ℝ³} (p : PatchArcChain P.patch m b) (hmin : p.IsShortest)
    (t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ m t = 0)
    (hend : greatCirclePoint m t p.length = b)
    (htrace : ∀ u ∈ Set.Icc (0 : ℝ) p.length, greatCirclePoint m t u ∈ D)
    (U : Set ℝ³) (hU : IsOpen U) (hUD : ∀ x ∈ U, ‖x‖ = 1 → x ∈ D)
    (hinterior : ∀ u ∈ Set.Ioo (0 : ℝ) p.length, greatCirclePoint m t u ∈ U) :
    p.length ≤ Real.pi := by
  by_contra hn
  have hlong : Real.pi < p.length := lt_of_not_ge hn
  let a := (Real.pi / 2 + min Real.pi (p.length / 2)) / 2
  have hminpos : Real.pi / 2 < min Real.pi (p.length / 2) :=
    lt_min (by linarith [Real.pi_pos]) (by linarith)
  have ha0 : Real.pi / 2 < a := by dsimp [a]; linarith
  have ham : a < min Real.pi (p.length / 2) := by dsimp [a]; linarith
  have hapi : a < Real.pi := ham.trans_le (min_le_left _ _)
  have haL : a < p.length / 2 := ham.trans_le (min_le_right _ _)
  have hapos : 0 < a := by linarith [Real.pi_pos]
  let s := p.length / 2
  let M := greatCirclePoint m t s
  let T := greatCircleTangent m t s
  have hM : ‖M‖ = 1 := greatCirclePoint_unit m t hm ht horth s
  have hT : ‖T‖ = 1 := greatCircleTangent_unit m t hm ht horth s
  have hMT : inner ℝ M T = 0 := greatCircleTangent_orthogonal m t hm ht horth s
  obtain ⟨qmid, hmid⟩ := great_circle_shorter_patch_chain P M T hM hT hMT a
    ⟨ha0, hapi⟩ U hU hUD (by
      intro u hu
      change greatCirclePoint (greatCirclePoint m t s) (greatCircleTangent m t s) u ∈ U
      rw [greatCirclePoint_add]
      apply hinterior
      dsimp [s]
      constructor <;> linarith [hu.1, hu.2])
  have hleft0 : 0 ≤ s - a := by dsimp [s]; linarith
  obtain ⟨ql, hql⟩ := great_circle_patch_chain P m t hm ht horth 0 (s - a) hleft0 (by
    intro u hu
    rw [zero_add]
    exact htrace u ⟨hu.1, by dsimp [s] at hu; linarith [hu.2]⟩)
  have hright0 : 0 ≤ p.length - (s + a) := by dsimp [s]; linarith
  obtain ⟨qr, hqr⟩ := great_circle_patch_chain P m t hm ht horth (s + a)
    (p.length - (s + a)) hright0 (by
      intro u hu
      apply htrace
      dsimp [s] at *
      constructor <;> linarith [hu.1, hu.2])
  have hmidleft : greatCirclePoint M T (-a) = greatCirclePoint m t (0 + (s - a)) := by
    change greatCirclePoint (greatCirclePoint m t s) (greatCircleTangent m t s) (-a) = _
    rw [greatCirclePoint_add]
    congr 1
    ring
  have hmidright : greatCirclePoint M T a = greatCirclePoint m t (s + a) :=
    greatCirclePoint_add m t s a
  let mid := qmid.reendpoint hmidleft hmidright
  let q := (ql.trans mid).trans qr
  have hqstart : greatCirclePoint m t 0 = m := greatCirclePoint_zero m t
  have hqend : greatCirclePoint m t (s + a + (p.length - (s + a))) = b := by
    convert hend using 1 <;> congr 1 <;> ring
  have hshort : q.length < p.length := by
    change ((ql.trans mid).trans qr).length < p.length
    simp only [PatchArcChain.trans_length, mid, PatchArcChain.reendpoint_length]
    dsimp [s] at hql hqr
    linarith
  have h := hmin (q.reendpoint hqstart hqend)
  rw [PatchArcChain.reendpoint_length] at h
  linarith

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalRegionInterior =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- An ambient open set whose unit points are exactly the relative interior
points of the spherical region. Off-sphere points are harmless here. -/
def sphericalInteriorAmbient (D : Set ℝ³) : Set ℝ³ :=
  interior (D ∪ {x | ‖x‖ ≠ 1})

lemma sphericalInteriorAmbient_isOpen (D : Set ℝ³) : IsOpen (sphericalInteriorAmbient D) :=
  isOpen_interior

lemma sphericalInteriorAmbient_unit_mem {D : Set ℝ³} {x : ℝ³}
    (hx : x ∈ sphericalInteriorAmbient D) (hu : ‖x‖ = 1) : x ∈ D := by
  rcases interior_subset hx with h | h
  · exact h
  · exact (h hu).elim

lemma mem_sphericalInteriorAmbient_of_open {D U : Set ℝ³} (hU : IsOpen U)
    (hUD : ∀ x ∈ U, ‖x‖ = 1 → x ∈ D) {x : ℝ³} (hx : x ∈ U) :
    x ∈ sphericalInteriorAmbient D := by
  apply (interior_maximal ?_ hU) hx
  intro y hy
  by_cases hu : ‖y‖ = 1
  · exact Or.inl (hUD y hy hu)
  · exact Or.inr hu

/-- A genuine supporting plane through a unit point rules out relative
interiority. A small normalized tangent perturbation crosses that plane. -/
theorem not_sphericalInterior_of_local_support {D : Set ℝ³} (x n : ℝ³)
    (hx : ‖x‖ = 1) (hn : n ≠ 0) (hplane : inner ℝ n x = 0)
    (U : Set ℝ³) (hU : U ∈ nhds x)
    (hsupport : ∀ y ∈ D, y ∈ U → 0 ≤ inner ℝ n y) :
    x ∉ sphericalInteriorAmbient D := by
  intro hxin
  let t := -sphereNormalize n
  have ht : ‖t‖ = 1 := by simpa [t] using sphereNormalize_unit n hn
  have hxt : inner ℝ x t = 0 := by
    simp only [t, inner_neg_right, sphereNormalize_inner, real_inner_comm n x, hplane, mul_zero, neg_zero]
  have hnt : inner ℝ n t = -‖n‖ := by
    simp only [t, inner_neg_right, sphereNormalize_inner, real_inner_self_eq_norm_sq]
    field_simp
  let W := sphericalInteriorAmbient D ∩ U
  have hW : W ∈ nhds x := Filter.inter_mem
    ((sphericalInteriorAmbient_isOpen D).mem_nhds hxin) hU
  have hW0 : W ∈ nhds (greatCirclePoint x t 0) := by
    simpa only [greatCirclePoint_zero] using hW
  have hevent : {s | greatCirclePoint x t s ∈ W} ∈ nhds (0 : ℝ) :=
    (greatCirclePoint_continuous x t).continuousAt hW0
  obtain ⟨s, hsW, hs0, hspi⟩ := exists_small_positive_in_neighborhood _ hevent Real.pi Real.pi_pos
  have hunit := greatCirclePoint_unit x t hx ht hxt s
  have hD := sphericalInteriorAmbient_unit_mem hsW.1 hunit
  have hge := hsupport _ hD hsW.2
  have hneg : inner ℝ n (greatCirclePoint x t s) < 0 := by
    simp only [greatCirclePoint, inner_add_right, inner_smul_right, hplane, hnt, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi hs0 hspi)
      (neg_neg_of_pos (norm_pos_iff.mpr hn))
  exact (not_lt_of_ge hge) hneg

lemma sphericalInterior_of_strict_local_model {D U : Set ℝ³} {k : ℕ}
    (normal : Fin k → ℝ³) (hU : IsOpen U)
    (hmodel : ∀ y ∈ U, y ∈ D ↔ ‖y‖ = 1 ∧ ∀ i, 0 ≤ inner ℝ (normal i) y)
    (x : ℝ³) (hxU : x ∈ U) (hstrict : ∀ i, normal i = 0 ∨ 0 < inner ℝ (normal i) x) :
    x ∈ sphericalInteriorAmbient D := by
  let V : Set ℝ³ := ⋂ i, {y | normal i = 0 ∨ 0 < inner ℝ (normal i) y}
  have hV : IsOpen V := by
    apply isOpen_iInter_of_finite
    intro i
    by_cases hi : normal i = 0
    · simp [hi]
    · simp only [hi, false_or]
      exact isOpen_lt continuous_const (by fun_prop)
  apply mem_sphericalInteriorAmbient_of_open (hU.inter hV) ?_ ⟨hxU, ?_⟩
  · intro y hy hyunit
    apply (hmodel y hy.1).mpr
    refine ⟨hyunit, ?_⟩
    intro i
    have hi := Set.mem_iInter.mp hy.2 i
    rcases hi with hi | hi
    · simp [hi]
    · exact hi.le
  · exact Set.mem_iInter.mpr hstrict

/-- A noninterior point of an exact local halfspace model lies on at least
one of its nonzero supporting planes. -/
lemma active_normal_of_not_sphericalInterior {D U : Set ℝ³} {k : ℕ}
    (normal : Fin k → ℝ³) (hU : IsOpen U)
    (hmodel : ∀ y ∈ U, y ∈ D ↔ ‖y‖ = 1 ∧ ∀ i, 0 ≤ inner ℝ (normal i) y)
    (x : ℝ³) (hxU : x ∈ U) (hxD : x ∈ D) (hx : x ∉ sphericalInteriorAmbient D) :
    ∃ i, normal i ≠ 0 ∧ inner ℝ (normal i) x = 0 := by
  by_contra hn
  push_neg at hn
  apply hx
  apply sphericalInterior_of_strict_local_model normal hU hmodel x hxU
  intro i
  by_cases hi : normal i = 0
  · exact Or.inl hi
  · exact Or.inr (lt_of_le_of_ne (((hmodel x hxU).mp hxD).2 i) (Ne.symm (hn i hi)))

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.GreatCircleInteriorPropagation =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- If a great circle touches a supporting plane while lying locally on one
side, it lies in that plane everywhere. -/
lemma great_circle_plane_of_local_nonnegative (m t n : ℝ³) (r : ℝ)
    (hzero : inner ℝ n (greatCirclePoint m t r) = 0)
    (hlocal : ∀ᶠ s in nhds r, 0 ≤ inner ℝ n (greatCirclePoint m t s)) :
    ∀ s, inner ℝ n (greatCirclePoint m t s) = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  let δ := min ε Real.pi / 2
  have hδ : 0 < δ := half_pos (lt_min hε Real.pi_pos)
  have hδε : δ < ε := by dsimp [δ]; have := min_le_left ε Real.pi; linarith
  have hδpi : δ < Real.pi := by dsimp [δ]; have := min_le_right ε Real.pi; linarith [Real.pi_pos]
  have hp := hball (show r + δ ∈ Metric.ball r ε by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ] using hδε)
  have hn := hball (show r - δ ∈ Metric.ball r ε by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ] using hδε)
  change 0 ≤ inner ℝ n (greatCirclePoint m t (r + δ)) at hp
  change 0 ≤ inner ℝ n (greatCirclePoint m t (r - δ)) at hn
  have hp' : 0 ≤ Real.sin δ * inner ℝ n (greatCircleTangent m t r) := by
    rw [← greatCirclePoint_add] at hp
    rw [greatCirclePoint, inner_add_right, inner_smul_right, inner_smul_right, hzero] at hp
    simpa only [mul_zero, zero_add] using hp
  have hn' : Real.sin δ * inner ℝ n (greatCircleTangent m t r) ≤ 0 := by
    have heq : r - δ = r + (-δ) := sub_eq_add_neg r δ
    rw [heq, ← greatCirclePoint_add] at hn
    rw [greatCirclePoint, inner_add_right, inner_smul_right, inner_smul_right, hzero] at hn
    simp only [mul_zero, zero_add, Real.sin_neg, neg_mul] at hn
    linarith
  have hprod : Real.sin δ * inner ℝ n (greatCircleTangent m t r) = 0 := by linarith
  have htan : inner ℝ n (greatCircleTangent m t r) = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (Real.sin_pos_of_pos_of_lt_pi hδ hδpi).ne'
  intro s
  have hs : s = r + (s - r) := by ring
  rw [hs, ← greatCirclePoint_add]
  rw [greatCirclePoint, inner_add_right, inner_smul_right, inner_smul_right, hzero, htan]
  simp

/-- At any internal time of a trace in a locally polyhedral region,
noninteriority persists for all sufficiently nearby times. This is the
boundary-contact propagation needed by the shortening argument. -/
theorem great_circle_noninterior_local {D : Set ℝ³} (hmodel : LocallySphericalPolyhedral D)
    (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ m t = 0)
    (L r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) L)
    (htrace : ∀ s ∈ Set.Icc (0 : ℝ) L, greatCirclePoint m t s ∈ D)
    (hrnot : greatCirclePoint m t r ∉ sphericalInteriorAmbient D) :
    ∀ᶠ s in nhds r, greatCirclePoint m t s ∉ sphericalInteriorAmbient D := by
  have hrD := htrace r ⟨hr.1.le, hr.2.le⟩
  obtain ⟨U, hU, hrU, k, normal, hUmodel⟩ := hmodel _ hrD
  obtain ⟨i, hi, hplane⟩ := active_normal_of_not_sphericalInterior normal hU hUmodel
    _ hrU hrD hrnot
  have heU : ∀ᶠ s in nhds r, greatCirclePoint m t s ∈ U :=
    (greatCirclePoint_continuous m t).continuousAt (hU.mem_nhds hrU)
  have heI : Set.Ioo (0 : ℝ) L ∈ nhds r := isOpen_Ioo.mem_nhds hr
  have hlocal : ∀ᶠ s in nhds r, 0 ≤ inner ℝ (normal i) (greatCirclePoint m t s) := by
    filter_upwards [heU, heI] with s hsU hsI
    exact ((hUmodel _ hsU).mp (htrace s ⟨hsI.1.le, hsI.2.le⟩)).2 i
  have hglobal := great_circle_plane_of_local_nonnegative m t (normal i) r hplane hlocal
  filter_upwards [heU] with s hsU
  exact not_sphericalInterior_of_local_support _ (normal i)
    (greatCirclePoint_unit m t hm ht horth s) hi (hglobal s) U (hU.mem_nhds hsU)
    (fun y hy hyU => ((hUmodel y hyU).mp hy).2 i)

/-- If one endpoint is a relative interior point, every internal point of
the great-circle trace is interior. Interior times and noninterior times
would otherwise disconnect the parameter interval. -/
theorem great_circle_interior_of_start {D : Set ℝ³} (hmodel : LocallySphericalPolyhedral D)
    (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ m t = 0)
    (L : ℝ) (htrace : ∀ s ∈ Set.Icc (0 : ℝ) L, greatCirclePoint m t s ∈ D)
    (hstart : m ∈ sphericalInteriorAmbient D) :
    ∀ r ∈ Set.Ioo (0 : ℝ) L, greatCirclePoint m t r ∈ sphericalInteriorAmbient D := by
  let R := (greatCirclePoint m t) ⁻¹' sphericalInteriorAmbient D
  have hR : IsOpen R := (sphericalInteriorAmbient_isOpen D).preimage (greatCirclePoint_continuous m t)
  have hzero : 0 ∈ R := by
    change greatCirclePoint m t 0 ∈ sphericalInteriorAmbient D
    simpa only [greatCirclePoint_zero] using hstart
  intro r hr
  by_contra hn
  have hcover : Set.Ioo (0 : ℝ) L ⊆ R ∪ interior Rᶜ := by
    intro s hs
    by_cases hin : s ∈ R
    · exact Or.inl hin
    · apply Or.inr
      exact mem_interior_iff_mem_nhds.mpr
        (great_circle_noninterior_local hmodel m t hm ht horth L s hs htrace hin)
  have hrnot : r ∈ interior Rᶜ := mem_interior_iff_mem_nhds.mpr
    (great_circle_noninterior_local hmodel m t hm ht horth L r hr htrace hn)
  obtain ⟨s, hsR, hs0, hsL⟩ := exists_small_positive_in_neighborhood R
    (hR.mem_nhds hzero) L (hr.1.trans hr.2)
  obtain ⟨v, hvI, hvR, hvnot⟩ := isPreconnected_Ioo R (interior Rᶜ) hR isOpen_interior
    hcover ⟨s, ⟨hs0, hsL⟩, hsR⟩ ⟨r, hr, hrnot⟩
  exact (interior_subset hvnot) hvR

/-- The length bound now follows from an interior start point and the exact
local models, rather than an assumed interiority of the entire trace. -/
theorem shortest_great_circle_length_le_pi_of_interior_start {D : Set ℝ³}
    (P : CompactArcPatchCover D) (hmodel : LocallySphericalPolyhedral D)
    {m b : ℝ³} (p : PatchArcChain P.patch m b) (hmin : p.IsShortest)
    (t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ m t = 0)
    (hend : greatCirclePoint m t p.length = b)
    (htrace : ∀ u ∈ Set.Icc (0 : ℝ) p.length, greatCirclePoint m t u ∈ D)
    (hstart : m ∈ sphericalInteriorAmbient D) : p.length ≤ Real.pi :=
  shortest_great_circle_length_le_pi_of_interior P p hmin t hm ht horth hend htrace
    (sphericalInteriorAmbient D) (sphericalInteriorAmbient_isOpen D)
    (fun x hx hu => sphericalInteriorAmbient_unit_mem hx hu)
    (great_circle_interior_of_start hmodel m t hm ht horth p.length htrace hstart)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.LocalToGlobalArcConvexity =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma shortSphereArc_self_unit (a : ℝ³) (ha : ‖a‖ = 1) (r : ℝ) : shortSphereArc a a r = a := by
  have hc : (1 - r) • a + r • a = a := by module
  unfold shortSphereArc
  rw [hc]
  simp [sphereNormalize, ha]

/-- An interior point and any nonantipodal point of a compact, connected,
locally polyhedral spherical region are joined by their shorter arc in the
region. No global convexity or hemispherical assumption is made. -/
theorem short_arc_from_interior {D : Set ℝ³} [PreconnectedSpace D]
    (P : CompactArcPatchCover D) (hmodel : LocallySphericalPolyhedral D)
    (a b : ℝ³) (haD : a ∈ D) (hbD : b ∈ D)
    (haI : a ∈ sphericalInteriorAmbient D) (hanti : a ≠ -b) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, shortSphereArc a b r ∈ D := by
  have ha := hmodel.unit a haD
  have hb := hmodel.unit b hbD
  by_cases hab : a = b
  · subst b
    intro r hr
    simpa only [shortSphereArc_self_unit a ha r] using haD
  have hne : (⟨a, haD⟩ : D) ≠ ⟨b, hbD⟩ := fun h => hab (congrArg Subtype.val h)
  obtain ⟨p, t, ht, hat, hmin, hpos, hend, htrace⟩ :=
    minimizing_great_circle_trace_exists P hmodel.unit ⟨a, haD⟩ ⟨b, hbD⟩ hne
  have hle := shortest_great_circle_length_le_pi_of_interior_start P hmodel p hmin
    t ha ht hat hend htrace haI
  have hlt : p.length < Real.pi := by
    by_contra hn
    have heq : p.length = Real.pi := le_antisymm hle (le_of_not_gt hn)
    have hbneg : -a = b := by simpa [heq, greatCirclePoint] using hend
    exact hanti (by rw [← hbneg, neg_neg])
  intro r hr
  obtain ⟨u, hu, heq⟩ := shortSphereArc_greatCircle_parameter a t ha ht hat
    p.length ⟨hpos, hlt⟩ r hr
  rw [hend] at heq
  rw [heq]
  exact htrace u hu

lemma shortSphereArc_left_continuousAt (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hanti : a ≠ -b) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (fun x => shortSphereArc x b r) a := by
  have hcomb : ContinuousAt (fun x : ℝ³ => (1 - r) • x + r • b) a := by fun_prop
  exact ContinuousAt.comp (f := fun x : ℝ³ => (1 - r) • x + r • b)
    (sphereNormalize_continuousAt _ (shortSphereArc_combination_ne_zero a b ha hb hanti r hr)) hcomb

/-- Closedness extends shorter-arc containment from interior start points
to all start points when the relative interior is dense in the region. -/
theorem shortArcClosed_of_dense_interior {D : Set ℝ³} [PreconnectedSpace D]
    (P : CompactArcPatchCover D) (hmodel : LocallySphericalPolyhedral D) (hclosed : IsClosed D)
    (hdense : D ⊆ closure (D ∩ sphericalInteriorAmbient D)) : ShortArcClosed D := by
  intro a haD b hbD hanti r hr
  by_contra hnot
  have hcont := shortSphereArc_left_continuousAt a b (hmodel.unit a haD) (hmodel.unit b hbD) hanti r hr
  have hbad : ∀ᶠ x in nhds a, shortSphereArc x b r ∉ D :=
    hcont (hclosed.isOpen_compl.mem_nhds hnot)
  have hantiE : ∀ᶠ x in nhds a, x ≠ -b :=
    (isOpen_ne_fun continuous_id continuous_const).mem_nhds hanti
  have hevent : {x | shortSphereArc x b r ∉ D ∧ x ≠ -b} ∈ nhds a :=
    Filter.inter_mem hbad hantiE
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hevent
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp (hdense haD) ε hε
  have hxball : x ∈ Metric.ball a ε := by
    simpa only [Metric.mem_ball, dist_comm] using hdist
  obtain ⟨hxbad, hxanti⟩ := hball hxball
  exact hxbad (short_arc_from_interior P hmodel x b hx.1 hbD hx.2 hxanti r hr)

/-- The compact local models and density hypotheses suffice for global
shorter-arc convexity. The finite patch cover is constructed, not assumed. -/
theorem shortArcClosed_of_compact_local_models {D : Set ℝ³} [PreconnectedSpace D]
    (hcompact : IsCompact D) (hmodel : LocallySphericalPolyhedral D)
    (hdense : D ⊆ closure (D ∩ sphericalInteriorAmbient D)) : ShortArcClosed D := by
  obtain ⟨P⟩ := compact_arc_cover_of_local_models hcompact hmodel
  exact shortArcClosed_of_dense_interior P hmodel hcompact.isClosed hdense

namespace ContactBoundaryCycle

variable {Y : Fin 8 → ℝ³} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}

















end ContactBoundaryCycle
end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalComplementRegions =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def shortSpherePath (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hanti : a ≠ -b) : Path a b where
  toFun r := shortSphereArc a b r.val
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (shortSphereArc_continuousAt a b ha hb hanti r.val r.property).comp
      continuous_subtype_val.continuousAt
  source' := shortSphereArc_zero a b ha
  target' := shortSphereArc_one a b hb

lemma joinedIn_of_short_arc {D : Set ℝ³} (a b : ℝ³)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hanti : a ≠ -b)
    (hinside : ∀ r ∈ Set.Icc (0 : ℝ) 1, shortSphereArc a b r ∈ D) : JoinedIn D a b :=
  ⟨shortSpherePath a b ha hb hanti, fun r => hinside r.val r.property⟩

def openSphericalRegion (U : Set ℝ³) : Set ℝ³ := {x | ‖x‖ = 1 ∧ x ∈ U}

/-- Faces are defined as actual path components of the spherical complement,
and their closed regions are actual closures. No convexity is built into
these definitions. -/
def closedSphericalComponent (U : Set ℝ³) (a : ℝ³) : Set ℝ³ :=
  closure (pathComponentIn (openSphericalRegion U) a)

lemma open_spherical_component_local (U : Set ℝ³) (hU : IsOpen U)
    (a x : ℝ³) (hx : x ∈ pathComponentIn (openSphericalRegion U) a) :
    ∃ W : Set ℝ³, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, ‖y‖ = 1 → y ∈ pathComponentIn (openSphericalRegion U) a := by
  have hxA : x ∈ openSphericalRegion U := pathComponentIn_subset hx
  have hxunit := hxA.1
  have hanti : x ≠ -x := by
    intro heq
    have hh := congrArg (fun y => inner ℝ x y) heq
    simp [inner_neg_right, real_inner_self_eq_norm_sq, hxunit] at hh
    norm_num at hh
  obtain ⟨V, hV, hinside⟩ := shortSphereArc_stable_in_open x x hxunit hxunit hanti U hU (by
    intro r hr
    simpa only [shortSphereArc_self_unit x hxunit r] using hxA.2)
  have hne : {y : ℝ³ | x ≠ -y} ∈ nhds x :=
    (isOpen_ne_fun continuous_const (continuous_neg)).mem_nhds hanti
  obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp (Filter.inter_mem hV hne)
  refine ⟨W, hWopen, hxW, ?_⟩
  intro y hy hyunit
  have hyV := hWsub hy
  have hxy : JoinedIn (openSphericalRegion U) x y :=
    joinedIn_of_short_arc x y hxunit hyunit hyV.2 (by
      intro r hr
      exact ⟨shortSphereArc_unit x y hxunit hyunit hyV.2 r hr, hinside y hyV.1 r hr⟩)
  exact hx.trans hxy

lemma closed_spherical_component_unit (U : Set ℝ³) (a : ℝ³) :
    ∀ x ∈ closedSphericalComponent U a, ‖x‖ = 1 := by
  have hclosed : IsClosed {x : ℝ³ | ‖x‖ = 1} := isClosed_eq continuous_norm continuous_const
  apply closure_minimal _ hclosed
  intro x hx
  exact (pathComponentIn_subset hx).1

lemma closed_spherical_component_preconnected (U : Set ℝ³) (a : ℝ³)
    (ha : a ∈ openSphericalRegion U) : IsPreconnected (closedSphericalComponent U a) :=
  (isPathConnected_pathComponentIn ha).isConnected.isPreconnected.closure

lemma closed_spherical_component_compact (U : Set ℝ³) (a : ℝ³) :
    IsCompact (closedSphericalComponent U a) :=
  spherePoint_isCompact.of_isClosed_subset isClosed_closure
    (closed_spherical_component_unit U a)

/-- Relative interior density of a face closure is proved from local access
in the open spherical complement, independently of boundary simplicity. -/
lemma closed_spherical_component_dense_interior (U : Set ℝ³) (hU : IsOpen U) (a : ℝ³) :
    closedSphericalComponent U a ⊆
      closure (closedSphericalComponent U a ∩ sphericalInteriorAmbient (closedSphericalComponent U a)) := by
  apply closure_mono
  intro x hx
  refine ⟨subset_closure hx, ?_⟩
  obtain ⟨W, hW, hxW, hWcomp⟩ := open_spherical_component_local U hU a x hx
  exact mem_sphericalInteriorAmbient_of_open hW
    (fun y hy hu => subset_closure (hWcomp y hy hu)) hxW

/-- Taking the closure adds no new points away from the excluded graph:
path components are relatively open and relatively closed in the open
spherical region. -/
lemma closed_spherical_component_mem_of_open (U : Set ℝ³) (hU : IsOpen U)
    (a x : ℝ³) (hx : x ∈ closedSphericalComponent U a) (hxU : x ∈ U) :
    x ∈ pathComponentIn (openSphericalRegion U) a := by
  have hxunit := closed_spherical_component_unit U a x hx
  have hxA : x ∈ openSphericalRegion U := ⟨hxunit, hxU⟩
  obtain ⟨W, hW, hxW, hWcomp⟩ := open_spherical_component_local U hU x x
    (mem_pathComponentIn_self hxA)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hxW)
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
  have hyW : y ∈ W := hball (by simpa only [Metric.mem_ball, dist_comm] using hdist)
  have hyunit := (pathComponentIn_subset hy).1
  have hxy : JoinedIn (openSphericalRegion U) x y := hWcomp y hyW hyunit
  exact hy.trans hxy.symm

/-- Off the graph, the actual closed face has the zero-halfspace local
model: a full neighborhood on the unit sphere. -/
theorem closed_spherical_component_model_off_graph (U : Set ℝ³) (hU : IsOpen U)
    (a x : ℝ³) (hx : x ∈ closedSphericalComponent U a) (hxU : x ∈ U) :
    ∃ W : Set ℝ³, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, y ∈ closedSphericalComponent U a ↔ ‖y‖ = 1 := by
  have hxcomp := closed_spherical_component_mem_of_open U hU a x hx hxU
  obtain ⟨W, hW, hxW, hWcomp⟩ := open_spherical_component_local U hU a x hxcomp
  exact ⟨W, hW, hxW, fun y hy =>
    ⟨closed_spherical_component_unit U a y, fun hu => subset_closure (hWcomp y hy hu)⟩⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactGraphTrace =====================
section


set_option maxHeartbeats 1000000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def closedShortSphereArc (a b : ℝ³) : Set ℝ³ :=
  shortSphereArc a b '' Set.Icc (0 : ℝ) 1

lemma closedShortSphereArc_compact (a b : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hanti : a ≠ -b) : IsCompact (closedShortSphereArc a b) := by
  apply isCompact_Icc.image_of_continuousOn
  intro r hr
  exact (shortSphereArc_continuousAt a b ha hb hanti r hr).continuousWithinAt

lemma contact_endpoints_nonantipodal (a b : ℝ³) (hb : ‖b‖ = 1) (c : ℝ)
    (hc : 0 < c) (hab : inner ℝ a b = c) : a ≠ -b := by
  intro heq
  rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hb] at hab
  norm_num at hab
  linarith

/-- The embedded graph itself: vertices together with the closed shorter
arcs of all actual contacts. Orienting an edge twice does not change this set. -/
def contactGraphTrace (Y : Fin 8 → ℝ³) (c : ℝ) : Set ℝ³ :=
  Set.range Y ∪ ⋃ d : ContactDart Y c, closedShortSphereArc (Y d.1) (Y d.2.val)

theorem contactGraphTrace_compact (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : 0 < c) : IsCompact (contactGraphTrace Y c) := by
  classical
  apply Set.Finite.isCompact (Set.finite_range Y) |>.union
  apply isCompact_iUnion
  intro d
  exact closedShortSphereArc_compact _ _ (hY.1 d.1) (hY.1 d.2.val)
    (contact_endpoints_nonantipodal _ _ (hY.1 d.2.val) c hc d.2.property.2)

lemma contactGraphTrace_vertex (Y : Fin 8 → ℝ³) (c : ℝ) (i : Fin 8) :
    Y i ∈ contactGraphTrace Y c := Or.inl ⟨i, rfl⟩

lemma contactGraphTrace_arc (Y : Fin 8 → ℝ³) (c : ℝ) (d : ContactDart Y c)
    (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    shortSphereArc (Y d.1) (Y d.2.val) r ∈ contactGraphTrace Y c :=
  Or.inr (Set.mem_iUnion.mpr ⟨d, r, hr, rfl⟩)

def contactFaceRegion (Y : Fin 8 → ℝ³) (c : ℝ) (a : ℝ³) : Set ℝ³ :=
  closedSphericalComponent (contactGraphTrace Y c)ᶜ a

theorem contactFaceRegion_compact (Y : Fin 8 → ℝ³) (c : ℝ) (a : ℝ³) :
    IsCompact (contactFaceRegion Y c a) := closed_spherical_component_compact _ _

theorem contactFaceRegion_preconnected (Y : Fin 8 → ℝ³) (c : ℝ) (a : ℝ³)
    (ha : ‖a‖ = 1) (haoff : a ∉ contactGraphTrace Y c) :
    IsPreconnected (contactFaceRegion Y c a) := closed_spherical_component_preconnected _ _ ⟨ha, haoff⟩

theorem contactFaceRegion_dense_interior (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : 0 < c) (a : ℝ³) :
    contactFaceRegion Y c a ⊆ closure (contactFaceRegion Y c a ∩
      sphericalInteriorAmbient (contactFaceRegion Y c a)) :=
  closed_spherical_component_dense_interior _ (contactGraphTrace_compact Y c hY hc).isClosed.isOpen_compl a









end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactArcLocalGeometry =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma crossVec_cross_right (x y z : ℝ³) :
    crossVec x (crossVec y z) = inner ℝ x z • y - inner ℝ x y • z := by
  ext i
  fin_cases i <;> simp [crossVec, inner_coordinate_sum, Fin.sum_univ_succ] <;> ring

lemma crossVec_cross_left (x y z : ℝ³) :
    crossVec (crossVec x y) z = inner ℝ x z • y - inner ℝ y z • x := by
  ext i
  fin_cases i <;> simp [crossVec, inner_coordinate_sum, Fin.sum_univ_succ] <;> ring

def contactEdgeCoordinateA (a b : ℝ³) (c : ℝ) (x : ℝ³) : ℝ :=
  (inner ℝ a x - c * inner ℝ b x) / (1 - c ^ 2)

def contactEdgeCoordinateB (a b : ℝ³) (c : ℝ) (x : ℝ³) : ℝ :=
  (inner ℝ b x - c * inner ℝ a x) / (1 - c ^ 2)

lemma contact_coplanar_representation (a b x : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hab : inner ℝ a b = c) (hx : inner ℝ (crossVec a b) x = 0) :
    x = contactEdgeCoordinateA a b c x • a + contactEdgeCoordinateB a b c x • b := by
  have hden : 1 - c ^ 2 ≠ 0 := by nlinarith [hc.1, hc.2]
  have hba : inner ℝ b a = c := (real_inner_comm a b).trans hab
  have hh := triple_cramer a b (crossVec a b) x
  have hnn : inner ℝ (crossVec a b) (crossVec a b) = 1 - c ^ 2 := by
    rw [cross_inner_cross, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb, hab, hba]
    ring
  have hbny : inner ℝ (crossVec b (crossVec a b)) x = inner ℝ a x - c * inner ℝ b x := by
    rw [crossVec_cross_right]
    simp [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hb, hba]
  have hnay : inner ℝ (crossVec (crossVec a b) a) x = inner ℝ b x - c * inner ℝ a x := by
    rw [crossVec_cross_left]
    simp [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, ha, hba]
  rw [hnn, hbny, hnay, hx, zero_smul, add_zero] at hh
  have hh' := congrArg (fun y : ℝ³ => (1 - c ^ 2)⁻¹ • y) hh
  simpa [contactEdgeCoordinateA, contactEdgeCoordinateB, smul_add, smul_smul,
    hden, div_eq_mul_inv, mul_comm] using hh'

lemma closedShortSphereArc_mem_of_positive_combination (a b x : ℝ³)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hsum : 0 < A + B)
    (hx : ‖x‖ = 1) (hrep : x = A • a + B • b) : x ∈ closedShortSphereArc a b := by
  let r := B / (A + B)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hB hsum.le, (div_le_one hsum).mpr (by linarith)⟩
  have h1 : 1 - r = (A + B)⁻¹ * A := by dsimp [r]; field_simp; ring
  have h2 : r = (A + B)⁻¹ * B := by dsimp [r]; ring
  have hcomb : (1 - r) • a + r • b = (A + B)⁻¹ • x := by
    rw [hrep, smul_add, smul_smul, smul_smul, h1, h2]
  refine ⟨r, hr, ?_⟩
  unfold shortSphereArc
  rw [hcomb]
  exact sphereNormalize_pos_smul_unit x hx _ (inv_pos.mpr hsum)

lemma contact_edge_coordinates_positive (a b x : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hab : inner ℝ a b = c) (hx : x ∈ OpenContactArc a b) :
    0 < contactEdgeCoordinateA a b c x ∧ 0 < contactEdgeCoordinateB a b c x := by
  obtain ⟨r, hr0, hr1, hrep⟩ := hx
  let v := (1 - r) • a + r • b
  have hden : 1 - c ^ 2 ≠ 0 := by nlinarith [hc.1, hc.2]
  have hanti := contact_endpoints_nonantipodal a b hb c hc.1 hab
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (shortSphereArc_combination_ne_zero a b ha hb hanti r ⟨hr0.le, hr1.le⟩)
  have hba : inner ℝ b a = c := (real_inner_comm a b).trans hab
  have hia : inner ℝ a x = ‖v‖⁻¹ * ((1 - r) + r * c) := by
    rw [hrep]
    simp only [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, ha, hab, one_pow, mul_one]
    rfl
  have hib : inner ℝ b x = ‖v‖⁻¹ * ((1 - r) * c + r) := by
    rw [hrep]
    simp only [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hb, hba, one_pow, mul_one]
    rfl
  have hA : contactEdgeCoordinateA a b c x = ‖v‖⁻¹ * (1 - r) := by
    unfold contactEdgeCoordinateA
    rw [hia, hib]
    field_simp
    ring
  have hB : contactEdgeCoordinateB a b c x = ‖v‖⁻¹ * r := by
    unfold contactEdgeCoordinateB
    rw [hia, hib]
    field_simp
    ring
  rw [hA, hB]
  exact ⟨mul_pos (inv_pos.mpr hv) (sub_pos.mpr hr1), mul_pos (inv_pos.mpr hv) hr0⟩

/-- At an interior point, a contact arc is locally exactly its supporting
great circle on the unit sphere. Endpoint exclusion is encoded by strict
positivity of the two continuous edge coordinates. -/
theorem contact_arc_local_plane (a b x : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hab : inner ℝ a b = c) (hx : x ∈ OpenContactArc a b) :
    ∃ U : Set ℝ³, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∈ closedShortSphereArc a b ↔
        ‖y‖ = 1 ∧ inner ℝ (crossVec a b) y = 0 := by
  let U : Set ℝ³ := {y | 0 < contactEdgeCoordinateA a b c y ∧ 0 < contactEdgeCoordinateB a b c y}
  have hAo : IsOpen {y | 0 < contactEdgeCoordinateA a b c y} :=
    isOpen_lt continuous_const (by unfold contactEdgeCoordinateA; fun_prop)
  have hBo : IsOpen {y | 0 < contactEdgeCoordinateB a b c y} :=
    isOpen_lt continuous_const (by unfold contactEdgeCoordinateB; fun_prop)
  have hU : IsOpen U := hAo.inter hBo
  refine ⟨U, hU, contact_edge_coordinates_positive a b x c ha hb hc hab hx, ?_⟩
  intro y hy
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨shortSphereArc_unit a b ha hb (contact_endpoints_nonantipodal a b hb c hc.1 hab) r hr, ?_⟩
    simp only [shortSphereArc, sphereNormalize_inner, inner_add_right, inner_smul_right,
      crossVec_inner_left, crossVec_inner_right, mul_zero, add_zero]
  · intro hyplane
    exact closedShortSphereArc_mem_of_positive_combination a b y _ _ hy.1.le hy.2.le
      (add_pos hy.1 hy.2) hyplane.1 (contact_coplanar_representation a b y c ha hb hc hab hyplane.2)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SolidAngleAlgebra =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Denominator and oriented numerator of the half-solid-angle formula.
They will provide a finite angle-sum separation function for graph cycles. -/
def solidAngleDenom (p a b : ℝ³) : ℝ :=
  1 + inner ℝ a b + inner ℝ p a + inner ℝ p b

def solidAngleNumer (p a b : ℝ³) : ℝ := inner ℝ (crossVec a b) p

lemma solidAngle_norm_identity (p a b : ℝ³) (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    solidAngleDenom p a b ^ 2 + solidAngleNumer p a b ^ 2 =
      2 * (1 + inner ℝ a b) * (1 + inner ℝ p a) * (1 + inner ℝ p b) := by
  have h := unit_triple_gram_identity a b p ha hb hp
  rw [real_inner_comm p a, real_inner_comm p b] at h
  unfold solidAngleDenom solidAngleNumer
  rw [h]
  ring

/-- The differential of one edge's solid angle is a difference of endpoint
terms. Summing along a closed cycle will therefore telescope. This identity
is purely algebraic and also covers coplanar and zero-numerator cases. -/
lemma solidAngle_tangent_numerator (p a b h : ℝ³)
    (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hph : inner ℝ p h = 0) :
    solidAngleDenom p a b * inner ℝ (crossVec a b) h -
      solidAngleNumer p a b * (inner ℝ a h + inner ℝ b h) =
    (1 + inner ℝ a b) *
      ((1 + inner ℝ p a) * inner ℝ (crossVec p b) h -
        (1 + inner ℝ p b) * inner ℝ (crossVec p a) h) := by
  have hr := triple_cramer p a b h
  rw [triple_cyclic p a b] at hr
  have h0 := congrArg (fun x : ℝ³ => inner ℝ p x) hr
  have h1 := congrArg (fun x : ℝ³ => inner ℝ (a + b) x) hr
  have hbpc : inner ℝ (crossVec b p) h = -inner ℝ (crossVec p b) h := by
    rw [crossVec_swap p b, inner_neg_left]
  simp only [inner_smul_right, inner_add_right, inner_add_left,
    real_inner_self_eq_norm_sq, hp, ha, hb, hph, one_pow, mul_one, mul_zero,
    real_inner_comm p a, real_inner_comm p b, real_inner_comm a b, hbpc] at h0 h1
  unfold solidAngleDenom solidAngleNumer
  linear_combination -h1 - (1 + inner ℝ a b) * h0

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SolidAngleDerivative =====================
section


set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma hasDerivAt_arg_curve {f : ℝ → ℂ} {f' : ℂ} {r : ℝ}
    (hf : HasDerivAt f f' r) (hslit : f r ∈ Complex.slitPlane) :
    HasDerivAt (fun s => (f s).arg) (f' / f r).im r := by
  have hlog := (Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ
  have hcomp := hlog.comp_hasDerivAt r hf
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hcomp
  simpa [Function.comp_def, Complex.log_im, div_eq_mul_inv, mul_comm] using him

def solidAngleComplex (p a b : ℝ³) : ℂ :=
  ⟨solidAngleDenom p a b, solidAngleNumer p a b⟩

def solidAnglePhase (p a b : ℝ³) : ℝ := 2 * (solidAngleComplex p a b).arg

lemma solidAngleComplex_curve_derivative {f : ℝ → ℝ³} {h : ℝ³} {r : ℝ}
    (hf : HasDerivAt f h r) (a b : ℝ³) :
    HasDerivAt (fun s => solidAngleComplex (f s) a b)
      (⟨inner ℝ a h + inner ℝ b h, inner ℝ (crossVec a b) h⟩ : ℂ) r := by
  have hD := ((hasDerivAt_const r (1 + inner ℝ a b)).add
    ((hasDerivAt_const r a).inner ℝ hf)).add ((hasDerivAt_const r b).inner ℝ hf)
  have hN := (hasDerivAt_const r (crossVec a b)).inner ℝ hf
  have hD' : HasDerivAt (fun s => solidAngleDenom (f s) a b)
      (inner ℝ a h + inner ℝ b h) r := by
    have hca : (fun s => inner ℝ a (f s)) = (fun s => inner ℝ (f s) a) :=
      funext (fun s => real_inner_comm (f s) a)
    have hcb : (fun s => inner ℝ b (f s)) = (fun s => inner ℝ (f s) b) :=
      funext (fun s => real_inner_comm (f s) b)
    rw [hca, hcb] at hD
    convert hD using 1 <;> first
      | rfl
      | simp only [solidAngleDenom, inner_zero_left, add_zero, zero_add, Pi.add_apply]
  have hN' : HasDerivAt (fun s => solidAngleNumer (f s) a b)
      (inner ℝ (crossVec a b) h) r := by simpa [solidAngleNumer] using hN
  have hDc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hD'
  have hNc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hN'
  have hh := hDc.add (hNc.mul_const Complex.I)
  have hmk (u v : ℝ) : (⟨u, v⟩ : ℂ) = (u : ℂ) + (v : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  convert hh using 1 <;> first
    | rfl
    | (funext s; apply Complex.ext <;> simp [solidAngleComplex, Function.comp_def])
    | (apply Complex.ext <;> simp)

lemma solidAnglePhase_curve_derivative {f : ℝ → ℝ³} {h : ℝ³} {r : ℝ}
    (hf : HasDerivAt f h r) (a b : ℝ³)
    (hp : ‖f r‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hph : inner ℝ (f r) h = 0)
    (hslit : solidAngleComplex (f r) a b ∈ Complex.slitPlane) :
    HasDerivAt (fun s => solidAnglePhase (f s) a b)
      (inner ℝ (crossVec (f r) b) h / (1 + inner ℝ (f r) b) -
        inner ℝ (crossVec (f r) a) h / (1 + inner ℝ (f r) a)) r := by
  have hder := (hasDerivAt_arg_curve (solidAngleComplex_curve_derivative hf a b) hslit).const_mul 2
  have hnorm : solidAngleDenom (f r) a b ^ 2 + solidAngleNumer (f r) a b ^ 2 ≠ 0 := by
    rcases Complex.mem_slitPlane_iff.mp hslit with hD | hN
    · change 0 < solidAngleDenom (f r) a b at hD
      nlinarith [sq_pos_of_pos hD, sq_nonneg (solidAngleNumer (f r) a b)]
    · change solidAngleNumer (f r) a b ≠ 0 at hN
      nlinarith [sq_pos_of_ne_zero hN, sq_nonneg (solidAngleDenom (f r) a b)]
  have hidentity := solidAngle_norm_identity (f r) a b hp ha hb
  have hproduct : 2 * (1 + inner ℝ a b) * (1 + inner ℝ (f r) a) * (1 + inner ℝ (f r) b) ≠ 0 := by
    rw [← hidentity]
    exact hnorm
  have hC : 1 + inner ℝ a b ≠ 0 := by intro he; simp [he] at hproduct
  have hA : 1 + inner ℝ (f r) a ≠ 0 := by intro he; simp [he] at hproduct
  have hB : 1 + inner ℝ (f r) b ≠ 0 := by intro he; simp [he] at hproduct
  have htangent := solidAngle_tangent_numerator (f r) a b h hp ha hb hph
  have hvalue : 2 * ((⟨inner ℝ a h + inner ℝ b h, inner ℝ (crossVec a b) h⟩ : ℂ) /
      solidAngleComplex (f r) a b).im =
      inner ℝ (crossVec (f r) b) h / (1 + inner ℝ (f r) b) -
        inner ℝ (crossVec (f r) a) h / (1 + inner ℝ (f r) a) := by
    rw [Complex.div_im, Complex.normSq_apply]
    change 2 * (inner ℝ (crossVec a b) h * solidAngleDenom (f r) a b /
      (solidAngleDenom (f r) a b * solidAngleDenom (f r) a b + solidAngleNumer (f r) a b * solidAngleNumer (f r) a b) -
      (inner ℝ a h + inner ℝ b h) * solidAngleNumer (f r) a b /
      (solidAngleDenom (f r) a b * solidAngleDenom (f r) a b + solidAngleNumer (f r) a b * solidAngleNumer (f r) a b)) = _
    rw [show solidAngleDenom (f r) a b * solidAngleDenom (f r) a b +
        solidAngleNumer (f r) a b * solidAngleNumer (f r) a b =
        solidAngleDenom (f r) a b ^ 2 + solidAngleNumer (f r) a b ^ 2 by ring]
    rw [← sub_div]
    rw [show inner ℝ (crossVec a b) h * solidAngleDenom (f r) a b -
        (inner ℝ a h + inner ℝ b h) * solidAngleNumer (f r) a b =
        solidAngleDenom (f r) a b * inner ℝ (crossVec a b) h -
          solidAngleNumer (f r) a b * (inner ℝ a h + inner ℝ b h) by ring]
    rw [htangent, hidentity]
    field_simp
  rw [hvalue] at hder
  exact hder

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SolidAngleDomain =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- At a unit point outside a contact arc, the corresponding complex angle
term avoids its branch cut. The proof explicitly characterizes that cut by
nonnegative contact-edge coordinates. -/
theorem solidAngleComplex_slit_of_off_arc (a b x : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hx : ‖x‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hab : inner ℝ a b = c) (hoff : x ∉ closedShortSphereArc a b) :
    solidAngleComplex (-x) a b ∈ Complex.slitPlane := by
  by_contra hn
  rw [Complex.mem_slitPlane_iff] at hn
  change ¬(0 < solidAngleDenom (-x) a b ∨ solidAngleNumer (-x) a b ≠ 0) at hn
  push_neg at hn
  have hplane : inner ℝ (crossVec a b) x = 0 := by
    simpa only [solidAngleNumer, inner_neg_right, neg_eq_zero] using hn.2
  let A := contactEdgeCoordinateA a b c x
  let B := contactEdgeCoordinateB a b c x
  have hrep : x = A • a + B • b := contact_coplanar_representation a b x c ha hb hc hab hplane
  have hba : inner ℝ b a = c := (real_inner_comm a b).trans hab
  have hsuminner : inner ℝ x a + inner ℝ x b = (1 + c) * (A + B) := by
    rw [hrep]
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, ha, hb, hab, hba]
    ring
  have hD : 1 + c ≤ inner ℝ x a + inner ℝ x b := by
    have h := hn.1
    simp only [solidAngleDenom, inner_neg_left, hab] at h
    linarith
  have hsum : 1 ≤ A + B := by
    rw [hsuminner] at hD
    nlinarith [hc.1]
  have hnorm : A ^ 2 + B ^ 2 + 2 * c * A * B = 1 := by
    have hh : inner ℝ x x = 1 := by simp [real_inner_self_eq_norm_sq, hx]
    rw [hrep] at hh
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, ha, hb, hab, hba] at hh
    nlinarith
  have hAB : 0 ≤ A * B := by
    by_contra hnAB
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hc.2) (lt_of_not_ge hnAB)
    nlinarith [sq_nonneg (A + B - 1)]
  have hA : 0 ≤ A := by
    by_contra hnA
    have hAneg : A < 0 := lt_of_not_ge hnA
    have hBpos : 0 < B := by linarith
    exact (not_lt_of_ge hAB) (mul_neg_of_neg_of_pos hAneg hBpos)
  have hB : 0 ≤ B := by
    by_contra hnB
    have hBneg : B < 0 := lt_of_not_ge hnB
    have hApos : 0 < A := by linarith
    exact (not_lt_of_ge hAB) (mul_neg_of_pos_of_neg hApos hBneg)
  exact hoff (closedShortSphereArc_mem_of_positive_combination a b x A B hA hB
    (by linarith) hx hrep)

lemma solidAngleDenom_negative_on_open_arc (a b x : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hab : inner ℝ a b = c) (hx : x ∈ OpenContactArc a b) :
    solidAngleDenom (-x) a b < 0 ∧ solidAngleNumer (-x) a b = 0 := by
  obtain ⟨r, hr0, hr1, hrep⟩ := hx
  let v := (1 - r) • a + r • b
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (shortSphereArc_combination_ne_zero a b ha hb
    (contact_endpoints_nonantipodal a b hb c hc.1 hab) r ⟨hr0.le, hr1.le⟩)
  have hv1 : ‖v‖ < 1 := by
    have hh := norm_convex_contact_combination_sq a b c r ha hb hab
    have hpos := mul_pos (mul_pos hr0 (sub_pos.mpr hr1)) (sub_pos.mpr hc.2)
    change ‖v‖ ^ 2 = _ at hh
    nlinarith [norm_nonneg v]
  have hba : inner ℝ b a = c := (real_inner_comm a b).trans hab
  have hs : inner ℝ x a + inner ℝ x b = (1 + c) / ‖v‖ := by
    rw [hrep]
    simp only [inner_smul_left, inner_add_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, ha, hb, hab, hba]
    dsimp [v]
    ring
  constructor
  · have hh : 1 + c < (1 + c) / ‖v‖ := (lt_div_iff₀ hv0).mpr (by
      nlinarith [mul_pos (show 0 < 1 + c by linarith [hc.1]) (sub_pos.mpr hv1)])
    simp only [solidAngleDenom, hab, inner_neg_left]
    rw [← hs] at hh
    linarith
  · rw [hrep]
    simp only [solidAngleNumer, inner_neg_right, inner_smul_right, inner_add_right,
      crossVec_inner_left, crossVec_inner_right, mul_zero, add_zero, neg_zero]

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.CycleSeparationValue =====================
section


set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def cycleArcTrace {ι : Type*} (σ : Equiv.Perm ι) (v : ι → ℝ³) : Set ℝ³ :=
  ⋃ i, closedShortSphereArc (v i) (v (σ i))

def cycleSeparationValue {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (v : ι → ℝ³) (x : ℝ³) : ℝ :=
  ∑ i, solidAnglePhase (-x) (v i) (v (σ i))

theorem cycleArcTrace_compact {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (v : ι → ℝ³)
    (c : ℝ) (hv : ∀ i, ‖v i‖ = 1) (hc : 0 < c) (hcontact : ∀ i, inner ℝ (v i) (v (σ i)) = c) :
    IsCompact (cycleArcTrace σ v) := by
  apply isCompact_iUnion
  intro i
  exact closedShortSphereArc_compact _ _ (hv i) (hv (σ i))
    (contact_endpoints_nonantipodal _ _ (hv (σ i)) c hc (hcontact i))

/-- The endpoint terms cancel exactly around any finite permutation cycle. -/
theorem cycleSeparationValue_curve_derivative {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (v : ι → ℝ³) (c : ℝ)
    (hv : ∀ i, ‖v i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontact : ∀ i, inner ℝ (v i) (v (σ i)) = c)
    {f : ℝ → ℝ³} {h : ℝ³} {r : ℝ} (hf : HasDerivAt f h r)
    (hu : ‖f r‖ = 1) (horth : inner ℝ (f r) h = 0) (hoff : f r ∉ cycleArcTrace σ v) :
    HasDerivAt (fun s => cycleSeparationValue σ v (f s)) 0 r := by
  classical
  let g : ι → ℝ := fun i => inner ℝ (crossVec (-(f r)) (v i)) (-h) / (1 + inner ℝ (-(f r)) (v i))
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s => solidAnglePhase (-(f s)) (v i) (v (σ i))) (g (σ i) - g i) r := by
    intro i hi
    apply solidAnglePhase_curve_derivative hf.neg _ _ (by simpa using hu) (hv i) (hv (σ i))
      (by simpa using horth)
    apply solidAngleComplex_slit_of_off_arc _ _ _ c (hv i) (hv (σ i)) hu hc (hcontact i)
    intro hin
    exact hoff (Set.mem_iUnion.mpr ⟨i, hin⟩)
  have hsum := HasDerivAt.sum hterm
  have hcancel : (∑ i, (g (σ i) - g i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ]
    exact sub_self _
  rw [hcancel] at hsum
  convert! hsum using 1
  funext s
  simp only [cycleSeparationValue, Finset.sum_apply]

lemma greatCirclePoint_hasDerivAt (m t : ℝ³) (s : ℝ) :
    HasDerivAt (greatCirclePoint m t) (greatCircleTangent m t s) s := by
  have h := ((Real.hasDerivAt_cos s).smul_const m).add ((Real.hasDerivAt_sin s).smul_const t)
  exact h

lemma eq_endpoints_of_hasDerivAt_zero (f : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hder : ∀ r ∈ Set.Icc (0 : ℝ) L, HasDerivAt f 0 r) : f 0 = f L := by
  apply (convex_Icc (0 : ℝ) L).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
  · intro r hr
    exact (hder r hr).differentiableAt.differentiableWithinAt
  · intro r hr
    have hd : HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) r := by simpa using (hder r hr).hasFDerivAt
    exact hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hL r hr)
  · exact ⟨le_rfl, hL.le⟩
  · exact ⟨hL.le, le_rfl⟩

/-- Constancy on a great-circle interval that does not meet the cycle. -/
theorem cycleSeparationValue_great_circle_constant {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (v : ι → ℝ³) (c : ℝ)
    (hv : ∀ i, ‖v i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontact : ∀ i, inner ℝ (v i) (v (σ i)) = c)
    (m t : ℝ³) (hm : ‖m‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ m t = 0)
    (L : ℝ) (hL : 0 < L)
    (hoff : ∀ r ∈ Set.Icc (0 : ℝ) L, greatCirclePoint m t r ∉ cycleArcTrace σ v) :
    cycleSeparationValue σ v m = cycleSeparationValue σ v (greatCirclePoint m t L) := by
  have h := eq_endpoints_of_hasDerivAt_zero (fun r => cycleSeparationValue σ v (greatCirclePoint m t r))
    L hL (by
      intro r hr
      exact cycleSeparationValue_curve_derivative σ v c hv hc hcontact (greatCirclePoint_hasDerivAt m t r)
        (greatCirclePoint_unit m t hm ht horth r) (greatCircleTangent_orthogonal m t hm ht horth r) (hoff r hr))
  simpa only [greatCirclePoint_zero] using h

/-- The angle sum is locally constant on the spherical complement of the
cycle. The neighborhood is constructed by uniform stability of short arcs. -/
theorem cycleSeparationValue_locally_constant {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (v : ι → ℝ³) (c : ℝ)
    (hv : ∀ i, ‖v i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontact : ∀ i, inner ℝ (v i) (v (σ i)) = c)
    (x : ℝ³) (hx : ‖x‖ = 1) (hxoff : x ∉ cycleArcTrace σ v) :
    ∃ W : Set ℝ³, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, ‖y‖ = 1 →
      cycleSeparationValue σ v y = cycleSeparationValue σ v x := by
  have hU := (cycleArcTrace_compact σ v c hv hc.1 hcontact).isClosed.isOpen_compl
  have hanti : x ≠ -x := by
    intro heq
    have hh := congrArg (fun y => inner ℝ x y) heq
    simp [inner_neg_right, hx] at hh
    norm_num at hh
  obtain ⟨V, hV, hinside⟩ := shortSphereArc_stable_in_open x x hx hx hanti
    (cycleArcTrace σ v)ᶜ hU (by
      intro r hr
      change shortSphereArc x x r ∉ cycleArcTrace σ v
      rw [shortSphereArc_self_unit x hx r]
      exact hxoff)
  have hne : {y : ℝ³ | x ≠ -y} ∈ nhds x :=
    (isOpen_ne_fun continuous_const continuous_neg).mem_nhds hanti
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp (Filter.inter_mem hV hne)
  refine ⟨W, hW, hxW, ?_⟩
  intro y hy hyunit
  by_cases hxy : x = y
  · rw [hxy]
  have hyV := hWsub hy
  obtain ⟨t, ht, hxt, hframe⟩ := short_arc_frame_exists x y hx hyunit hxy hyV.2
  have hθ : sphereAngle x y ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨sphereAngle_pos_of_ne x y hx hyunit hxy,
      sphereAngle_lt_pi_of_nonantipodal x y hx hyunit hyV.2⟩
  have htrace : ∀ u ∈ Set.Icc (0 : ℝ) (sphereAngle x y),
      greatCirclePoint x t u ∉ cycleArcTrace σ v := by
    intro u hu
    obtain ⟨hr, heq⟩ := greatCirclePoint_shortArc_parameter x t hx ht hxt (sphereAngle x y) hθ u hu
    rw [hframe] at heq
    rw [← heq]
    exact hinside y hyV.1 _ hr
  have hh := cycleSeparationValue_great_circle_constant σ v c hv hc hcontact
    x t hx ht hxt (sphereAngle x y) hθ.1 htrace
  rw [hframe] at hh
  exact hh.symm

/-- The separation value is constant along every genuine continuous path
avoiding the cycle, not just along the auxiliary geodesic patch chains. -/
theorem cycleSeparationValue_joinedIn {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (v : ι → ℝ³) (c : ℝ)
    (hv : ∀ i, ‖v i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontact : ∀ i, inner ℝ (v i) (v (σ i)) = c)
    {D : Set ℝ³} (hunit : ∀ x ∈ D, ‖x‖ = 1)
    (hoff : ∀ x ∈ D, x ∉ cycleArcTrace σ v) {a b : ℝ³} (hab : JoinedIn D a b) :
    cycleSeparationValue σ v a = cycleSeparationValue σ v b := by
  obtain ⟨γ, hγ⟩ := hab
  let R : unitInterval → ℝ := fun r => cycleSeparationValue σ v (γ r)
  have hlocal : ∀ r : unitInterval, ∀ᶠ s in nhds r, R r = R s := by
    intro r
    obtain ⟨W, hW, hrW, hvalue⟩ := cycleSeparationValue_locally_constant σ v c hv hc hcontact
      (γ r) (hunit _ (hγ r)) (hoff _ (hγ r))
    have hevent : ∀ᶠ s in nhds r, γ s ∈ W := γ.continuous.continuousAt (hW.mem_nhds hrW)
    filter_upwards [hevent] with s hs
    exact (hvalue (γ s) hs (hunit _ (hγ s))).symm
  have hchain := reflTransGen_of_local_relation (fun r s : unitInterval => R r = R s)
    (fun r s h => h.symm) hlocal 0 1
  have hrel : ∀ r s, Relation.ReflTransGen (fun u w : unitInterval => R u = R w) r s → R r = R s := by
    intro r s hs
    induction hs with
    | refl => rfl
    | tail hpath hstep ih => exact ih.trans hstep
  have heq : R 0 = R 1 := hrel 0 1 hchain
  simpa only [R, γ.source, γ.target] using heq

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.CycleEdgeSeparation =====================
section


set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma solidAngleComplex_continuous (a b : ℝ³) : Continuous (fun p => solidAngleComplex p a b) := by
  have heq (p : ℝ³) : solidAngleComplex p a b =
      (solidAngleDenom p a b : ℂ) + (solidAngleNumer p a b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [solidAngleComplex]
  simp_rw [heq]
  unfold solidAngleDenom solidAngleNumer
  fun_prop

lemma solidAnglePhase_continuousAt (p a b : ℝ³)
    (hslit : solidAngleComplex p a b ∈ Complex.slitPlane) :
    ContinuousAt (fun q => solidAnglePhase q a b) p :=
  continuousAt_const.mul (ContinuousAt.comp (f := fun q => solidAngleComplex q a b)
    (Complex.continuousAt_arg hslit) (solidAngleComplex_continuous a b).continuousAt)

lemma continuousAt_real_finset_sum {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (x : X)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : X => (0 : ℝ)) x)
  | @insert i s hi ih =>
    have hh := (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    convert! hh using 1
    funext y
    simp only [Finset.sum_insert hi, Pi.add_apply]

lemma complex_arg_negative_side (z : ℂ) (hr : z.re < 0) (hi : z.im < 0) :
    z.arg = Real.arcsin (-z.im / ‖z‖) - Real.pi := by
  rw [Complex.arg, if_neg (not_le_of_gt hr), if_neg (not_le_of_gt hi), Complex.neg_im]

lemma complex_arg_positive_side (z : ℂ) (hr : z.re < 0) (hi : 0 ≤ z.im) :
    z.arg = Real.arcsin (-z.im / ‖z‖) + Real.pi := by
  rw [Complex.arg, if_neg (not_le_of_gt hr), if_pos hi, Complex.neg_im]

/-- At an edge belonging to the cycle only once, nearby points on opposite
sides have different separation values. The other terms form a continuous
remainder; the one edge term changes by four pi across its branch cut. -/
theorem cycleSeparationValue_edge_separation {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (v : ι → ℝ³) (c : ℝ)
    (hv : ∀ i, ‖v i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontact : ∀ i, inner ℝ (v i) (v (σ i)) = c)
    (i : ι) (p : ℝ³) (hp : ‖p‖ = 1) (hpedge : p ∈ OpenContactArc (v i) (v (σ i)))
    (hother : ∀ j, j ≠ i → p ∉ closedShortSphereArc (v j) (v (σ j))) :
    ∃ U : Set ℝ³, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U,
      0 < inner ℝ (crossVec (v i) (v (σ i))) x →
      inner ℝ (crossVec (v i) (v (σ i))) y < 0 →
      cycleSeparationValue σ v x ≠ cycleSeparationValue σ v y := by
  classical
  let Z : ℝ³ → ℂ := fun x => solidAngleComplex (-x) (v i) (v (σ i))
  let R : ℝ³ → ℝ := fun x => ∑ j ∈ Finset.univ.erase i, solidAnglePhase (-x) (v j) (v (σ j))
  let B : ℝ³ → ℝ := fun x => R x + 2 * Real.arcsin (-(Z x).im / ‖Z x‖)
  have hZcont : Continuous Z := (solidAngleComplex_continuous _ _).comp continuous_neg
  have hcut := solidAngleDenom_negative_on_open_arc _ _ p c (hv i) (hv (σ i)) hc (hcontact i) hpedge
  have hZre : (Z p).re < 0 := hcut.1
  have hZne : Z p ≠ 0 := by
    intro heq
    rw [heq] at hZre
    exact lt_irrefl _ hZre
  have hRcont : ContinuousAt R p := by
    apply continuousAt_real_finset_sum
    intro j hj
    have hjne := (Finset.mem_erase.mp hj).1
    have hslit := solidAngleComplex_slit_of_off_arc _ _ p c (hv j) (hv (σ j)) hp hc
      (hcontact j) (hother j hjne)
    exact (solidAnglePhase_continuousAt (-p) _ _ hslit).comp continuous_neg.continuousAt
  have hBcont : ContinuousAt B p := by
    dsimp [B]
    fun_prop (disch := exact norm_ne_zero_iff.mpr hZne)
  have hnear : ∀ᶠ x in nhds p, |B x - B p| < Real.pi := by
    have hh := hBcont (Metric.ball_mem_nhds (B p) Real.pi_pos)
    change ∀ᶠ x in nhds p, dist (B x) (B p) < Real.pi at hh
    simpa only [Real.dist_eq] using hh
  have hnegative : ∀ᶠ x in nhds p, (Z x).re < 0 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hZre
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp (Filter.inter_mem hnear hnegative)
  have hdecomp (x : ℝ³) : cycleSeparationValue σ v x = R x + 2 * (Z x).arg := by
    exact (Finset.sum_erase_add Finset.univ
      (fun j => solidAnglePhase (-x) (v j) (v (σ j))) (Finset.mem_univ i)).symm
  refine ⟨U, hU, hpU, ?_⟩
  intro x hx y hy hxside hyside heq
  have hxU := hUsub hx
  have hyU := hUsub hy
  change |B x - B p| < Real.pi ∧ (Z x).re < 0 at hxU
  change |B y - B p| < Real.pi ∧ (Z y).re < 0 at hyU
  have hxIm : (Z x).im < 0 := by
    change inner ℝ (crossVec (v i) (v (σ i))) (-x) < 0
    rw [inner_neg_right]
    linarith
  have hyIm : 0 ≤ (Z y).im := by
    change 0 ≤ inner ℝ (crossVec (v i) (v (σ i))) (-y)
    rw [inner_neg_right]
    linarith
  have hxvalue : cycleSeparationValue σ v x = B x - 2 * Real.pi := by
    rw [hdecomp, complex_arg_negative_side (Z x) hxU.2 hxIm]
    dsimp [B]
    ring
  have hyvalue : cycleSeparationValue σ v y = B y + 2 * Real.pi := by
    rw [hdecomp, complex_arg_positive_side (Z y) hyU.2 hyIm]
    dsimp [B]
    ring
  rw [hxvalue, hyvalue] at heq
  have hxb := (abs_lt.mp hxU.1).2
  have hyb := (abs_lt.mp hyU.1).1
  linarith [Real.pi_pos]

/-- The edge jump and constancy along paths together give a genuine
separation statement in the complement of the cycle. -/
theorem cycle_edge_sides_not_joined {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (v : ι → ℝ³) (c : ℝ)
    (hv : ∀ i, ‖v i‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontact : ∀ i, inner ℝ (v i) (v (σ i)) = c)
    (i : ι) (p : ℝ³) (hp : ‖p‖ = 1) (hpedge : p ∈ OpenContactArc (v i) (v (σ i)))
    (hother : ∀ j, j ≠ i → p ∉ closedShortSphereArc (v j) (v (σ j))) :
    ∃ U : Set ℝ³, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U,
      0 < inner ℝ (crossVec (v i) (v (σ i))) x →
      inner ℝ (crossVec (v i) (v (σ i))) y < 0 →
      ¬JoinedIn {z : ℝ³ | ‖z‖ = 1 ∧ z ∉ cycleArcTrace σ v} x y := by
  obtain ⟨U, hU, hpU, hsep⟩ := cycleSeparationValue_edge_separation σ v c hv hc hcontact i p hp hpedge hother
  refine ⟨U, hU, hpU, ?_⟩
  intro x hx y hy hxside hyside hjoined
  exact hsep x hx y hy hxside hyside
    (cycleSeparationValue_joinedIn σ v c hv hc hcontact (fun z hz => hz.1) (fun z hz => hz.2) hjoined)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactSimpleCycles =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The contact graph with all edges incident to `v` removed. -/
def contactGraphWithout (Y : Fin 8 → ℝ³) (c : ℝ) (v : Fin 8) : SimpleGraph (Fin 8) where
  Adj i j := ContactAdj Y c i j ∧ i ≠ v ∧ j ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

lemma contact_walk_without_exists {Y : Fin 8 → ℝ³} {c : ℝ} {v a b : Fin 8}
    (h : ContactReachableWithout Y c v a b) :
    Nonempty ((contactGraphWithout Y c v).Walk a b) := by
  induction h with
  | refl => exact ⟨.nil⟩
  | tail hpath hstep ih =>
    obtain ⟨p⟩ := ih
    exact ⟨p.concat hstep⟩

lemma contact_walk_without_vertex {Y : Fin 8 → ℝ³} {c : ℝ} {v a b : Fin 8}
    (p : (contactGraphWithout Y c v).Walk a b) (ha : a ≠ v)
    (k : ℕ) (hk : k ≤ p.length) : p.getVert k ≠ v := by
  by_cases hk0 : k = 0
  · subst k
    simpa using ha
  · have hstep := p.adj_getVert_succ (i := k - 1) (by omega)
    have heq : k - 1 + 1 = k := by omega
    rw [heq] at hstep
    exact hstep.2.2

/-- A simple cyclic list of at least three actual contact vertices. -/
structure SimpleContactCycle (Y : Fin 8 → ℝ³) (c : ℝ) where
  size : ℕ
  size_pos : 0 < size
  vertex : Fin (size + 2) → Fin 8
  injective : Function.Injective vertex
  adjacent : ∀ i, ContactAdj Y c (vertex i) (vertex (i + 1))

def cycleVertexOfPath {Y : Fin 8 → ℝ³} {c : ℝ} {v a b : Fin 8}
    (p : (contactGraphWithout Y c v).Walk a b) (i : Fin (p.length + 2)) : Fin 8 :=
  if i.val = 0 then v else p.getVert (i.val - 1)

lemma cycleVertexOfPath_injective {Y : Fin 8 → ℝ³} {c : ℝ} {v a b : Fin 8}
    (p : (contactGraphWithout Y c v).Walk a b) (hp : p.IsPath) (ha : a ≠ v) :
    Function.Injective (cycleVertexOfPath p) := by
  intro i j heq
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · simp only [cycleVertexOfPath, hi, hj, if_true, if_false] at heq
    exact False.elim (contact_walk_without_vertex p ha (j.val - 1) (by omega) heq.symm)
  · simp only [cycleVertexOfPath, hi, hj, if_true, if_false] at heq
    exact False.elim (contact_walk_without_vertex p ha (i.val - 1) (by omega) heq)
  · simp only [cycleVertexOfPath, hi, hj, if_false] at heq
    have hij := hp.getVert_injOn (show i.val - 1 ≤ p.length by omega)
      (show j.val - 1 ≤ p.length by omega) heq
    apply Fin.ext
    omega

lemma cycleVertexOfPath_adjacent {Y : Fin 8 → ℝ³} {c : ℝ} {v a b : Fin 8}
    (p : (contactGraphWithout Y c v).Walk a b)
    (ha : ContactAdj Y c v a) (hb : ContactAdj Y c v b) :
    ∀ i, ContactAdj Y c (cycleVertexOfPath p i) (cycleVertexOfPath p (i + 1)) := by
  intro i
  have hi : i.val < p.length + 2 := i.isLt
  have hnext : (i + 1).val = (i.val + 1) % (p.length + 2) := by
    simp [Fin.val_add]
  by_cases hi0 : i.val = 0
  · have hs : (i + 1).val = 1 := by rw [hnext, hi0]; simp
    simpa [cycleVertexOfPath, hi0, hs] using ha
  by_cases hilast : i.val = p.length + 1
  · have hs : (i + 1).val = 0 := by rw [hnext, hilast]; simp [Nat.add_assoc]
    simpa [cycleVertexOfPath, hi0, hs, hilast] using hb.symm
  · have hs : (i + 1).val = i.val + 1 := by rw [hnext, Nat.mod_eq_of_lt (by omega)]
    have hstep := (p.adj_getVert_succ (i := i.val - 1) (by omega)).1
    have heq : i.val - 1 + 1 = i.val := by omega
    rw [heq] at hstep
    simpa [cycleVertexOfPath, hi0, hs] using hstep






























end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactCycleEmbedding =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma closedShortSphereArc_cases (a b x : ℝ³) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : x ∈ closedShortSphereArc a b) : x = a ∨ x = b ∨ x ∈ OpenContactArc a b := by
  obtain ⟨r, hr, rfl⟩ := hx
  by_cases hr0 : r = 0
  · exact Or.inl (hr0 ▸ shortSphereArc_zero a b ha)
  by_cases hr1 : r = 1
  · exact Or.inr (Or.inl (hr1 ▸ shortSphereArc_one a b hb))
  · exact Or.inr (Or.inr ⟨r, lt_of_le_of_ne hr.1 (Ne.symm hr0),
      lt_of_le_of_ne hr.2 hr1, rfl⟩)

namespace SimpleContactCycle

def next {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c) :
    Equiv.Perm (Fin (C.size + 2)) := Equiv.addRight 1

@[simp] lemma next_apply {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c)
    (i : Fin (C.size + 2)) : C.next i = i + 1 := rfl

lemma next_next_ne {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c)
    (i : Fin (C.size + 2)) : C.next (C.next i) ≠ i := by
  intro heq
  have hh : i + (1 + 1 : Fin (C.size + 2)) = i + 0 := by
    simpa only [next_apply, add_assoc, add_zero] using heq
  have hc := congrArg Fin.val (add_left_cancel hh)
  have hsize := C.size_pos
  norm_num [Fin.val_add, Nat.mod_eq_of_lt (show 2 < C.size + 2 by omega)] at hc

lemma edges_distinct {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c)
    (i j : Fin (C.size + 2)) (hij : j ≠ i) :
    ¬((C.vertex i = C.vertex j ∧ C.vertex (C.next i) = C.vertex (C.next j)) ∨
      (C.vertex i = C.vertex (C.next j) ∧ C.vertex (C.next i) = C.vertex j)) := by
  rintro (h | h)
  · exact hij (C.injective h.1).symm
  · have h1 := C.injective h.1
    have h2 := C.injective h.2
    exact C.next_next_ne i ((congrArg C.next h2).trans h1.symm)

lemma edge_avoids_other_edges {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hbound : PackingInnerBound c Y)
    (i : Fin (C.size + 2)) (p : ℝ³)
    (hp : p ∈ OpenContactArc (Y (C.vertex i)) (Y (C.vertex (C.next i)))) :
    ∀ j, j ≠ i → p ∉ closedShortSphereArc (Y (C.vertex j)) (Y (C.vertex (C.next j))) := by
  intro j hji hj
  have hiAdj := C.adjacent i
  have hjAdj := C.adjacent j
  rcases closedShortSphereArc_cases _ _ _ (hY.1 _) (hY.1 _) hj with rfl | rfl | hjopen
  · exact contact_arc_avoids_vertices Y c hY hc hbound _ _ hiAdj.1 hiAdj.2 _ hp
  · exact contact_arc_avoids_vertices Y c hY hc hbound _ _ hiAdj.1 hiAdj.2 _ hp
  · exact Set.disjoint_left.mp
      (contact_graph_arcs_disjoint Y c hY hc hbound _ _ _ _ hiAdj.1 hjAdj.1 hiAdj.2 hjAdj.2
        (C.edges_distinct i j hji)) hp hjopen

lemma trace_subset_graph {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c) :
    cycleArcTrace C.next (Y ∘ C.vertex) ⊆ contactGraphTrace Y c := by
  intro x hx
  obtain ⟨i, r, hr, rfl⟩ := Set.mem_iUnion.mp hx
  let d : ContactDart Y c := ⟨C.vertex i, C.vertex (C.next i),
    (C.adjacent i).1.symm, (C.adjacent i).2⟩
  exact contactGraphTrace_arc Y c d r hr

/-- Every simple contact cycle separates the local sides of each of its
edges even in the complement of the entire contact graph. -/
theorem edge_sides_not_joined {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hbound : PackingInnerBound c Y)
    (i : Fin (C.size + 2)) (p : ℝ³) (hp : ‖p‖ = 1)
    (hpedge : p ∈ OpenContactArc (Y (C.vertex i)) (Y (C.vertex (C.next i)))) :
    ∃ U : Set ℝ³, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U,
      0 < inner ℝ (crossVec (Y (C.vertex i)) (Y (C.vertex (C.next i)))) x →
      inner ℝ (crossVec (Y (C.vertex i)) (Y (C.vertex (C.next i)))) y < 0 →
      ¬JoinedIn (openSphericalRegion (contactGraphTrace Y c)ᶜ) x y := by
  obtain ⟨U, hU, hpU, hsep⟩ := cycle_edge_sides_not_joined C.next (Y ∘ C.vertex) c
    (fun j => hY.1 _) hc (fun j => (C.adjacent j).2) i p hp hpedge
    (C.edge_avoids_other_edges hY hc hbound i p hpedge)
  refine ⟨U, hU, hpU, ?_⟩
  intro x hx y hy hxs hys hjoined
  apply hsep x hx y hy hxs hys
  obtain ⟨γ, hγ⟩ := hjoined
  refine ⟨γ, fun t => ⟨(hγ t).1, ?_⟩⟩
  intro htrace
  exact (hγ t).2 (C.trace_subset_graph htrace)

end SimpleContactCycle


























end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactEndpointGeometry =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma closedShortSphereArc_comm (a b : ℝ³) : closedShortSphereArc a b = closedShortSphereArc b a := by
  have hsub (a b : ℝ³) : closedShortSphereArc a b ⊆ closedShortSphereArc b a := by
    rintro x ⟨r, hr, rfl⟩
    refine ⟨1 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
    unfold shortSphereArc
    congr 1
    module
  exact Set.Subset.antisymm (hsub a b) (hsub b a)

/-- A contact arc at an endpoint is locally a half of its great circle.
The auxiliary normal chooses the half pointing toward the other endpoint. -/
theorem contact_arc_endpoint_halfplane (a b n : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hab : inner ℝ a b = c) (hna : inner ℝ n a = 0) (hnb : 0 < inner ℝ n b) :
    ∃ U : Set ℝ³, IsOpen U ∧ a ∈ U ∧ ∀ y ∈ U,
      y ∈ closedShortSphereArc a b ↔
        ‖y‖ = 1 ∧ inner ℝ (crossVec a b) y = 0 ∧ 0 ≤ inner ℝ n y := by
  let U : Set ℝ³ := {y | 0 < contactEdgeCoordinateA a b c y}
  have hden : 1 - c ^ 2 ≠ 0 := by nlinarith [hc.1, hc.2]
  have hba : inner ℝ b a = c := (real_inner_comm a b).trans hab
  have hAa : contactEdgeCoordinateA a b c a = 1 := by
    unfold contactEdgeCoordinateA
    rw [real_inner_self_eq_norm_sq, ha, hba]
    field_simp
  refine ⟨U, isOpen_lt continuous_const (by unfold contactEdgeCoordinateA; fun_prop), ?_, ?_⟩
  · change 0 < contactEdgeCoordinateA a b c a
    rw [hAa]
    norm_num
  · intro y hy
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨shortSphereArc_unit a b ha hb
        (contact_endpoints_nonantipodal a b hb c hc.1 hab) r hr, ?_, ?_⟩
      · simp only [shortSphereArc, sphereNormalize_inner, inner_add_right, inner_smul_right,
          crossVec_inner_left, crossVec_inner_right, mul_zero, add_zero]
      · simp only [shortSphereArc, sphereNormalize_inner, inner_add_right, inner_smul_right,
          hna, mul_zero, zero_add]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg hr.1 hnb.le)
    · intro hh
      have hrep := contact_coplanar_representation a b y c ha hb hc hab hh.2.1
      have hnrep : inner ℝ n y = contactEdgeCoordinateB a b c y * inner ℝ n b := by
        conv_lhs => rw [hrep]
        simp only [inner_add_right, inner_smul_right, hna, mul_zero, zero_add]
      have hB : 0 ≤ contactEdgeCoordinateB a b c y := by
        have hn := hh.2.2
        rw [hnrep] at hn
        exact nonneg_of_mul_nonneg_left hn hnb
      exact closedShortSphereArc_mem_of_positive_combination a b y _ _ hy.le hB
        (add_pos_of_pos_of_nonneg hy hB) hh.1 hrep

namespace SimpleContactCycle

/-- Locally at a cycle vertex, only its two incident closed arcs occur.
This uses finiteness and contact-arc embedding, not separation. -/
theorem trace_local_incident {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hbound : PackingInnerBound c Y)
    (k : Fin (C.size + 2)) :
    ∃ U : Set ℝ³, IsOpen U ∧ Y (C.vertex k) ∈ U ∧ ∀ y ∈ U,
      y ∈ cycleArcTrace C.next (Y ∘ C.vertex) ↔
        y ∈ closedShortSphereArc (Y (C.vertex k)) (Y (C.vertex (C.next k))) ∨
        y ∈ closedShortSphereArc (Y (C.vertex (C.next.symm k))) (Y (C.vertex k)) := by
  classical
  let T : Set ℝ³ := ⋃ j : {j : Fin (C.size + 2) // j ≠ k ∧ C.next j ≠ k},
    closedShortSphereArc (Y (C.vertex j.val)) (Y (C.vertex (C.next j.val)))
  have hT : IsCompact T := by
    apply isCompact_iUnion
    intro j
    exact closedShortSphereArc_compact _ _ (hY.1 _) (hY.1 _)
      (contact_endpoints_nonantipodal _ _ (hY.1 _) c hc.1 (C.adjacent j.val).2)
  have hkT : Y (C.vertex k) ∉ T := by
    intro hh
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hh
    rcases closedShortSphereArc_cases _ _ _ (hY.1 _) (hY.1 _) hj with h | h | h
    · exact j.property.1 (C.injective (hY.2 h)).symm
    · exact j.property.2 (C.injective (hY.2 h)).symm
    · exact contact_arc_avoids_vertices Y c hY hc hbound _ _
        (C.adjacent j.val).1 (C.adjacent j.val).2 _ h
  refine ⟨Tᶜ, hT.isClosed.isOpen_compl, hkT, ?_⟩
  intro y hy
  constructor
  · intro hh
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hh
    by_cases hjk : j = k
    · subst j
      exact Or.inl hj
    by_cases hnext : C.next j = k
    · have hjprev : j = C.next.symm k := (C.next.eq_symm_apply).mpr hnext
      exact Or.inr (by simpa only [Function.comp_apply, hjprev, C.next.apply_symm_apply] using hj)
    · exact False.elim (hy (Set.mem_iUnion.mpr ⟨⟨j, hjk, hnext⟩, hj⟩))
  · rintro (h | h)
    · exact Set.mem_iUnion.mpr ⟨k, h⟩
    · exact Set.mem_iUnion.mpr ⟨C.next.symm k, by simpa only [Function.comp_apply, C.next.apply_symm_apply] using h⟩

/-- A strictly turning cycle has exactly the two boundary rays of its
convex tangent wedge in a neighborhood of the vertex. This is a statement
about the embedded trace, not yet about which complementary component lies
on each side. -/
theorem trace_local_wedge {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hbound : PackingInnerBound c Y)
    (k : Fin (C.size + 2))
    (hturn : 0 < inner ℝ (crossVec (Y (C.vertex k)) (Y (C.vertex (C.next k))))
      (Y (C.vertex (C.next.symm k)))) :
    let n₁ := crossVec (Y (C.vertex k)) (Y (C.vertex (C.next k)))
    let n₂ := crossVec (Y (C.vertex (C.next.symm k))) (Y (C.vertex k))
    ∃ U : Set ℝ³, IsOpen U ∧ Y (C.vertex k) ∈ U ∧ ∀ y ∈ U,
      y ∈ cycleArcTrace C.next (Y ∘ C.vertex) ↔
        ‖y‖ = 1 ∧ ((inner ℝ n₁ y = 0 ∧ 0 ≤ inner ℝ n₂ y) ∨
          (inner ℝ n₂ y = 0 ∧ 0 ≤ inner ℝ n₁ y)) := by
  dsimp only
  let v := Y (C.vertex k)
  let a := Y (C.vertex (C.next k))
  let b := Y (C.vertex (C.next.symm k))
  have hva : inner ℝ v a = c := (C.adjacent k).2
  have hbv : inner ℝ b v = c := by
    have hh : inner ℝ b (Y (C.vertex (C.next (C.next.symm k)))) = c :=
      (C.adjacent (C.next.symm k)).2
    simpa only [C.next.apply_symm_apply] using hh
  have hvb : inner ℝ v b = c := (real_inner_comm b v).trans hbv
  have hturn' : 0 < inner ℝ (crossVec b v) a := by
    rw [triple_cyclic b v a]
    exact hturn
  obtain ⟨U₀, hU₀, hv₀, hmodel₀⟩ := C.trace_local_incident hY hc hbound k
  obtain ⟨U₁, hU₁, hv₁, hmodel₁⟩ := contact_arc_endpoint_halfplane v a (crossVec b v) c
    (hY.1 _) (hY.1 _) hc hva (crossVec_inner_right b v) hturn'
  obtain ⟨U₂, hU₂, hv₂, hmodel₂⟩ := contact_arc_endpoint_halfplane v b (crossVec v a) c
    (hY.1 _) (hY.1 _) hc hvb (crossVec_inner_left v a) hturn
  refine ⟨U₀ ∩ U₁ ∩ U₂, (hU₀.inter hU₁).inter hU₂, ⟨⟨hv₀, hv₁⟩, hv₂⟩, ?_⟩
  intro y hy
  rw [hmodel₀ y hy.1.1]
  change (y ∈ closedShortSphereArc v a ∨ y ∈ closedShortSphereArc b v) ↔ _
  rw [closedShortSphereArc_comm b v, hmodel₁ y hy.1.2, hmodel₂ y hy.2]
  have hflip : inner ℝ (crossVec v b) y = 0 ↔ inner ℝ (crossVec b v) y = 0 := by
    rw [crossVec_swap v b, inner_neg_left]
    simp
  rw [hflip]
  tauto

end SimpleContactCycle
end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalCapPaths =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def sphericalOpenCap (p : ℝ³) (δ : ℝ) : Set ℝ³ :=
  {x | ‖x‖ = 1 ∧ δ < inner ℝ p x}

lemma sphericalOpenCap_small (p : ℝ³) (hp : ‖p‖ = 1)
    (U : Set ℝ³) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, sphericalOpenCap p δ ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  let ρ : ℝ := min ε 1 / 2
  have hρ : 0 < ρ := half_pos (lt_min hε zero_lt_one)
  have hρε : ρ < ε := by dsimp [ρ]; have := min_le_left ε 1; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; have := min_le_right ε 1; linarith
  let δ : ℝ := 1 - ρ ^ 2 / 2
  have hδ0 : 0 < δ := by dsimp [δ]; nlinarith
  have hδ1 : δ < 1 := by dsimp [δ]; nlinarith [sq_pos_of_pos hρ]
  refine ⟨δ, ⟨hδ0, hδ1⟩, ?_⟩
  intro y hy
  have hsq : dist y p ^ 2 = 2 - 2 * inner ℝ p y := by
    rw [dist_eq_norm, norm_sub_sq_real, hy.1, hp, real_inner_comm p y]
    ring
  have hcap := hy.2
  change 1 - ρ ^ 2 / 2 < inner ℝ p y at hcap
  apply hball
  change dist y p < ε
  nlinarith [dist_nonneg (x := y) (y := p),
    mul_pos (sub_pos.mpr hρε) (show 0 < ε + ρ by linarith)]

lemma sphericalOpenCap_nonantipodal (p : ℝ³) (δ : ℝ) (hδ : 0 < δ)
    {a b : ℝ³} (ha : a ∈ sphericalOpenCap p δ) (hb : b ∈ sphericalOpenCap p δ) : a ≠ -b := by
  intro heq
  have hpa := ha.2
  have hpb := hb.2
  rw [heq, inner_neg_right] at hpa
  linarith

lemma sphericalOpenCap_arcClosed (p : ℝ³) (δ : ℝ) (hδ : 0 < δ) :
    ShortArcClosed (sphericalOpenCap p δ) := by
  intro a ha b hb hanti r hr
  let d := min (inner ℝ p a) (inner ℝ p b)
  have hd : δ < d := lt_min ha.2 hb.2
  let normal : Fin 0 → ℝ³ := Fin.elim0
  have ha' : a ∈ sphericalHalfspacePatch normal p d :=
    ⟨ha.1, min_le_left _ _, fun i => Fin.elim0 i⟩
  have hb' : b ∈ sphericalHalfspacePatch normal p d :=
    ⟨hb.1, min_le_right _ _, fun i => Fin.elim0 i⟩
  have hh := sphericalHalfspacePatch_arcClosed normal p d (hδ.trans hd) a ha' b hb' hanti r hr
  exact ⟨hh.1, hd.trans_le hh.2.1⟩

lemma shortSphereArc_inner_pos (n a b : ℝ³) (r : ℝ)
    (ha : 0 < inner ℝ n a) (hb : 0 < inner ℝ n b) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 < inner ℝ n (shortSphereArc a b r) :=
  sphereNormalize_inner_pos n _ (positive_segment_inner n a b r ha hb hr)

/-- Strict linear inequalities are preserved by shorter arcs in a small
spherical cap, so their intersection is path-connected. -/
lemma joinedIn_cap_strict_halfspaces {ι : Type*} (normal : ι → ℝ³)
    (p : ℝ³) (δ : ℝ) (hδ : 0 < δ) (D : Set ℝ³)
    (hin : ∀ x ∈ sphericalOpenCap p δ, (∀ i, 0 < inner ℝ (normal i) x) → x ∈ D)
    (a b : ℝ³) (ha : a ∈ sphericalOpenCap p δ) (hb : b ∈ sphericalOpenCap p δ)
    (haN : ∀ i, 0 < inner ℝ (normal i) a) (hbN : ∀ i, 0 < inner ℝ (normal i) b) :
    JoinedIn D a b := by
  have hanti := sphericalOpenCap_nonantipodal p δ hδ ha hb
  apply joinedIn_of_short_arc a b ha.1 hb.1 hanti
  intro r hr
  exact hin _ (sphericalOpenCap_arcClosed p δ hδ a ha b hb hanti r hr)
    (fun i => shortSphereArc_inner_pos (normal i) a b r (haN i) (hbN i) hr)

/-- A tangent direction satisfying finitely many strict inequalities gives
unit points satisfying the same inequalities arbitrarily close to the base.
The index type need not be finite, but is nonempty to guarantee nonzero
normalization from one of the strict inequalities. -/
lemma unit_nearby_nonnegative_normals {ι : Type*} [Nonempty ι] (normal : ι → ℝ³)
    (p d : ℝ³) (hp : ‖p‖ = 1)
    (hpN : ∀ i, 0 ≤ inner ℝ (normal i) p) (hdN : ∀ i, 0 < inner ℝ (normal i) d)
    (U : Set ℝ³) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ x ∈ U, ‖x‖ = 1 ∧ ∀ i, 0 < inner ℝ (normal i) x := by
  have hpne : p ≠ 0 := by intro h; simp [h] at hp
  let f : ℝ → ℝ³ := fun s => sphereNormalize (p + s • d)
  have hf : ContinuousAt f 0 := by
    apply ContinuousAt.comp (f := fun s : ℝ => p + s • d)
      (sphereNormalize_continuousAt _ (by simpa using hpne))
    fun_prop
  have hf0 : f 0 = p := by simp [f, sphereNormalize, hp]
  have hnear : {s | f s ∈ U} ∈ nhds (0 : ℝ) :=
    hf (by simpa only [hf0] using hU.mem_nhds hpU)
  obtain ⟨s, hsU, hs0, hs1⟩ := exists_small_positive_in_neighborhood _ hnear 1 zero_lt_one
  have hpos (i : ι) : 0 < inner ℝ (normal i) (p + s • d) := by
    simp only [inner_add_right, inner_smul_right]
    exact add_pos_of_nonneg_of_pos (hpN i) (mul_pos hs0 (hdN i))
  let i : ι := Classical.choice ‹Nonempty ι›
  refine ⟨f s, hsU, sphereNormalize_unit _ (inner_pos_ne_zero (normal i) _ (hpos i)), ?_⟩
  intro j
  exact sphereNormalize_inner_pos _ _ (hpos j)

lemma unit_nearby_strict_normals {ι : Type*} [Nonempty ι] (normal : ι → ℝ³)
    (p d : ℝ³) (hp : ‖p‖ = 1)
    (hpN : ∀ i, inner ℝ (normal i) p = 0) (hdN : ∀ i, 0 < inner ℝ (normal i) d)
    (U : Set ℝ³) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ x ∈ U, ‖x‖ = 1 ∧ ∀ i, 0 < inner ℝ (normal i) x :=
  unit_nearby_nonnegative_normals normal p d hp (fun i => (hpN i).ge) hdN U hU hpU

lemma unit_both_sides_in_open (p n : ℝ³) (hp : ‖p‖ = 1) (hn : n ≠ 0)
    (hplane : inner ℝ n p = 0) (U : Set ℝ³) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ x ∈ U, ∃ y ∈ U, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      0 < inner ℝ n x ∧ inner ℝ n y < 0 := by
  have hnn : 0 < inner ℝ n n := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  obtain ⟨x, hx, hxu, hxN⟩ := unit_nearby_strict_normals (fun _ : Unit => n) p n hp
    (fun _ => hplane) (fun _ => hnn) U hU hpU
  obtain ⟨y, hy, hyu, hyN⟩ := unit_nearby_strict_normals (fun _ : Unit => -n) p (-n) hp
    (fun _ => by simp [hplane]) (fun _ => by simpa using hnn) U hU hpU
  refine ⟨x, hx, y, hy, hxu, hyu, hxN (), ?_⟩
  have hh := hyN ()
  simp only [inner_neg_left] at hh
  linarith

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.SphericalWedgePaths =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def sphericalWedgeTrace (n₁ n₂ : ℝ³) : Set ℝ³ :=
  {x | (inner ℝ n₁ x = 0 ∧ 0 ≤ inner ℝ n₂ x) ∨
    (inner ℝ n₂ x = 0 ∧ 0 ≤ inner ℝ n₁ x)}

lemma wedge_interior_off_trace (n₁ n₂ x : ℝ³)
    (hx₁ : 0 < inner ℝ n₁ x) (hx₂ : 0 < inner ℝ n₂ x) :
    x ∉ sphericalWedgeTrace n₁ n₂ := by
  rintro (h | h)
  · linarith [h.1]
  · linarith [h.1]

lemma wedge_exterior_off_trace (n₁ n₂ x : ℝ³)
    (hx : inner ℝ n₁ x < 0 ∨ inner ℝ n₂ x < 0) :
    x ∉ sphericalWedgeTrace n₁ n₂ := by
  rintro (h | h) <;> rcases hx with hx | hx <;> linarith [h.1, h.2]














lemma joinedIn_cap_wedge_interior (p n₁ n₂ : ℝ³) (δ : ℝ) (hδ : 0 < δ)
    (D : Set ℝ³)
    (hin : ∀ x ∈ sphericalOpenCap p δ, 0 < inner ℝ n₁ x → 0 < inner ℝ n₂ x → x ∈ D)
    (a b : ℝ³) (ha : a ∈ sphericalOpenCap p δ) (hb : b ∈ sphericalOpenCap p δ)
    (ha₁ : 0 < inner ℝ n₁ a) (ha₂ : 0 < inner ℝ n₂ a)
    (hb₁ : 0 < inner ℝ n₁ b) (hb₂ : 0 < inner ℝ n₂ b) : JoinedIn D a b := by
  let normal : Bool → ℝ³ := fun i => if i then n₁ else n₂
  apply joinedIn_cap_strict_halfspaces normal p δ hδ D
    (fun x hx hN => hin x hx (hN true) (hN false)) a b ha hb
  · intro i; cases i <;> simp [normal, ha₁, ha₂]
  · intro i; cases i <;> simp [normal, hb₁, hb₂]

/-- The outside of a convex wedge in a cap is the union of two negative
halfcaps. A point in their intersection connects any pair by at most two
short arcs. -/
lemma joinedIn_cap_wedge_exterior (p n₁ n₂ : ℝ³) (δ : ℝ) (hδ : 0 < δ)
    (D : Set ℝ³)
    (hin : ∀ x ∈ sphericalOpenCap p δ, (inner ℝ n₁ x < 0 ∨ inner ℝ n₂ x < 0) → x ∈ D)
    (z : ℝ³) (hz : z ∈ sphericalOpenCap p δ)
    (hz₁ : inner ℝ n₁ z < 0) (hz₂ : inner ℝ n₂ z < 0)
    (a b : ℝ³) (ha : a ∈ sphericalOpenCap p δ) (hb : b ∈ sphericalOpenCap p δ)
    (haN : inner ℝ n₁ a < 0 ∨ inner ℝ n₂ a < 0)
    (hbN : inner ℝ n₁ b < 0 ∨ inner ℝ n₂ b < 0) : JoinedIn D a b := by
  have hpath (x : ℝ³) (hx : x ∈ sphericalOpenCap p δ)
      (hxN : inner ℝ n₁ x < 0 ∨ inner ℝ n₂ x < 0) : JoinedIn D x z := by
    rcases hxN with h₁ | h₂
    · apply joinedIn_cap_strict_halfspaces (fun _ : Unit => -n₁) p δ hδ D
        (fun y hy hN => hin y hy (Or.inl (by have hh := hN (); simpa using hh))) x z hx hz
      · intro i; simpa using h₁
      · intro i; simpa using hz₁
    · apply joinedIn_cap_strict_halfspaces (fun _ : Unit => -n₂) p δ hδ D
        (fun y hy hN => hin y hy (Or.inr (by have hh := hN (); simpa using hh))) x z hx hz
      · intro i; simpa using h₂
      · intro i; simpa using hz₂
  exact (hpath a ha haN).trans (hpath b hb hbN).symm

/-- Local path-connectedness propagates one known separation across an
edge to all points in the two vertex sectors. -/
theorem cap_wedge_separation (T : Set ℝ³) (p n₁ n₂ : ℝ³) (δ : ℝ) (hδ : 0 < δ)
    (htrace : ∀ x ∈ sphericalOpenCap p δ, x ∈ T ↔ x ∈ sphericalWedgeTrace n₁ n₂)
    (z : ℝ³) (hz : z ∈ sphericalOpenCap p δ)
    (hz₁ : inner ℝ n₁ z < 0) (hz₂ : inner ℝ n₂ z < 0)
    (x₀ y₀ : ℝ³) (hx₀ : x₀ ∈ sphericalOpenCap p δ) (hy₀ : y₀ ∈ sphericalOpenCap p δ)
    (hx₁ : 0 < inner ℝ n₁ x₀) (hx₂ : 0 < inner ℝ n₂ x₀)
    (hy₀N : inner ℝ n₁ y₀ < 0 ∨ inner ℝ n₂ y₀ < 0)
    (hsep : ¬JoinedIn (openSphericalRegion Tᶜ) x₀ y₀) :
    ∀ x ∈ sphericalOpenCap p δ, ∀ y ∈ sphericalOpenCap p δ,
      0 < inner ℝ n₁ x → 0 < inner ℝ n₂ x →
      (inner ℝ n₁ y < 0 ∨ inner ℝ n₂ y < 0) →
      ¬JoinedIn (openSphericalRegion Tᶜ) x y := by
  intro x hx y hy hxN₁ hxN₂ hyN hxy
  have hin (w : ℝ³) (hw : w ∈ sphericalOpenCap p δ)
      (hw₁ : 0 < inner ℝ n₁ w) (hw₂ : 0 < inner ℝ n₂ w) :
      w ∈ openSphericalRegion Tᶜ :=
    ⟨hw.1, fun ht => wedge_interior_off_trace n₁ n₂ w hw₁ hw₂ ((htrace w hw).mp ht)⟩
  have hout (w : ℝ³) (hw : w ∈ sphericalOpenCap p δ)
      (hwN : inner ℝ n₁ w < 0 ∨ inner ℝ n₂ w < 0) :
      w ∈ openSphericalRegion Tᶜ :=
    ⟨hw.1, fun ht => wedge_exterior_off_trace n₁ n₂ w hwN ((htrace w hw).mp ht)⟩
  have hleft := joinedIn_cap_wedge_interior p n₁ n₂ δ hδ _ hin x₀ x hx₀ hx hx₁ hx₂ hxN₁ hxN₂
  have hright := joinedIn_cap_wedge_exterior p n₁ n₂ δ hδ _ hout z hz hz₁ hz₂
    y y₀ hy hy₀ hyN hy₀N
  exact hsep ((hleft.trans hxy).trans hright)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.CycleVertexSeparation =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma contact_arc_point_near_left (a b n : ℝ³) (c : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : 0 < c) (hab : inner ℝ a b = c)
    (hna : inner ℝ n a = 0) (hnb : 0 < inner ℝ n b)
    (U : Set ℝ³) (hU : IsOpen U) (haU : a ∈ U) :
    ∃ q ∈ U, ‖q‖ = 1 ∧ q ∈ OpenContactArc a b ∧ 0 < inner ℝ n q := by
  have hanti := contact_endpoints_nonantipodal a b hb c hc hab
  have hnear : {r | shortSphereArc a b r ∈ U} ∈ nhds (0 : ℝ) :=
    (shortSphereArc_continuousAt a b ha hb hanti 0 ⟨le_rfl, zero_le_one⟩)
      (by simpa only [shortSphereArc_zero a b ha] using hU.mem_nhds haU)
  obtain ⟨r, hrU, hr0, hr1⟩ := exists_small_positive_in_neighborhood _ hnear 1 zero_lt_one
  refine ⟨shortSphereArc a b r, hrU, shortSphereArc_unit a b ha hb hanti r ⟨hr0.le, hr1.le⟩,
    ⟨r, hr0, hr1, rfl⟩, ?_⟩
  apply sphereNormalize_inner_pos
  simp only [inner_add_right, inner_smul_right, hna, mul_zero, zero_add]
  exact mul_pos hr0 hnb

namespace SimpleContactCycle

/-- The two local sectors at a strictly turning vertex of an embedded
contact cycle cannot be joined in the complement of that entire cycle. -/
theorem vertex_sectors_not_joined {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hbound : PackingInnerBound c Y)
    (k : Fin (C.size + 2))
    (hturn : 0 < inner ℝ (crossVec (Y (C.vertex k)) (Y (C.vertex (C.next k))))
      (Y (C.vertex (C.next.symm k)))) :
    let n₁ := crossVec (Y (C.vertex k)) (Y (C.vertex (C.next k)))
    let n₂ := crossVec (Y (C.vertex (C.next.symm k))) (Y (C.vertex k))
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x ∈ sphericalOpenCap (Y (C.vertex k)) δ,
      ∀ y ∈ sphericalOpenCap (Y (C.vertex k)) δ,
        0 < inner ℝ n₁ x → 0 < inner ℝ n₂ x →
        (inner ℝ n₁ y < 0 ∨ inner ℝ n₂ y < 0) →
        ¬JoinedIn (openSphericalRegion (cycleArcTrace C.next (Y ∘ C.vertex))ᶜ) x y := by
  let v := Y (C.vertex k)
  let a := Y (C.vertex (C.next k))
  let b := Y (C.vertex (C.next.symm k))
  let n₁ := crossVec v a
  let n₂ := crossVec b v
  let T := cycleArcTrace C.next (Y ∘ C.vertex)
  have hv : ‖v‖ = 1 := hY.1 _
  have hn₁v : inner ℝ n₁ v = 0 := crossVec_inner_left v a
  have hn₁a : inner ℝ n₁ a = 0 := crossVec_inner_right v a
  have hn₂v : inner ℝ n₂ v = 0 := crossVec_inner_right b v
  have hn₂b : inner ℝ n₂ b = 0 := crossVec_inner_left b v
  have hturn' : 0 < inner ℝ n₂ a := by
    change 0 < inner ℝ (crossVec b v) a
    rw [triple_cyclic b v a]
    exact hturn
  have hn₁ne : n₁ ≠ 0 := by
    intro h
    have hh : 0 < inner ℝ n₁ b := hturn
    rw [h, inner_zero_left] at hh
    exact lt_irrefl _ hh
  obtain ⟨U, hU, hvU, hmodel⟩ := C.trace_local_wedge hY hc hbound k hturn
  obtain ⟨δ, hδ, hcapU⟩ := sphericalOpenCap_small v hv U hU hvU
  have htrace (x : ℝ³) (hx : x ∈ sphericalOpenCap v δ) :
      x ∈ T ↔ x ∈ sphericalWedgeTrace n₁ n₂ := by
    have hh := hmodel x (hcapU hx)
    change (x ∈ T ↔ ‖x‖ = 1 ∧ x ∈ sphericalWedgeTrace n₁ n₂) at hh
    exact hh.trans ⟨And.right, fun h => ⟨hx.1, h⟩⟩
  let V : Set ℝ³ := {x | δ < inner ℝ v x}
  have hV : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  have hvV : v ∈ V := by simpa [V, real_inner_self_eq_norm_sq, hv] using hδ.2
  let normal : Bool → ℝ³ := fun i => if i then -n₁ else -n₂
  have hpN : ∀ i, inner ℝ (normal i) v = 0 := by
    intro i; cases i <;> simp [normal, hn₁v, hn₂v]
  have hdN : ∀ i, 0 < inner ℝ (normal i) (-(a + b)) := by
    intro i; cases i
    · simpa [normal, inner_add_right, hn₂b] using hturn'
    · have hh : 0 < inner ℝ n₁ b := hturn
      simpa [normal, inner_add_right, hn₁a] using hh
  obtain ⟨z, hzV, hzu, hzN⟩ := unit_nearby_strict_normals normal v (-(a + b)) hv hpN hdN V hV hvV
  have hz₁ : inner ℝ n₁ z < 0 := by simpa [normal] using hzN true
  have hz₂ : inner ℝ n₂ z < 0 := by simpa [normal] using hzN false
  obtain ⟨q, hqV, hqu, hqedge, hq₂⟩ := contact_arc_point_near_left v a n₂ c hv (hY.1 _) hc.1
    (C.adjacent k).2 hn₂v hturn' V hV hvV
  have hq₁ : inner ℝ n₁ q = 0 := by
    obtain ⟨r, hr0, hr1, hr⟩ := hqedge
    rw [hr]
    change inner ℝ n₁ (sphereNormalize ((1 - r) • v + r • a)) = 0
    simp only [sphereNormalize_inner, inner_add_right, inner_smul_right, hn₁v, hn₁a,
      mul_zero, add_zero]
  obtain ⟨E, hE, hqE, hsep⟩ := cycle_edge_sides_not_joined C.next (Y ∘ C.vertex) c
    (fun i => hY.1 _) hc (fun i => (C.adjacent i).2) k q hqu hqedge
    (C.edge_avoids_other_edges hY hc hbound k q hqedge)
  let W := E ∩ V ∩ {x : ℝ³ | 0 < inner ℝ n₂ x}
  have hW : IsOpen W := (hE.inter hV).inter (isOpen_lt continuous_const (by fun_prop))
  have hqW : q ∈ W := ⟨⟨hqE, hqV⟩, hq₂⟩
  obtain ⟨x₀, hxW, y₀, hyW, hxu, hyu, hx₁, hy₁⟩ :=
    unit_both_sides_in_open q n₁ hqu hn₁ne hq₁ W hW hqW
  have href : ¬JoinedIn (openSphericalRegion Tᶜ) x₀ y₀ :=
    hsep x₀ hxW.1.1 y₀ hyW.1.1 hx₁ hy₁
  exact ⟨δ, hδ, cap_wedge_separation T v n₁ n₂ δ hδ.1 htrace z ⟨hzu, hzV⟩ hz₁ hz₂
    x₀ y₀ ⟨hxu, hxW.1.2⟩ ⟨hyu, hyW.1.2⟩ hx₁ hxW.2 (Or.inl hy₁) href⟩

lemma next_symm_zero {Y : Fin 8 → ℝ³} {c : ℝ} (C : SimpleContactCycle Y c) :
    C.next.symm 0 = Fin.last (C.size + 1) := by
  apply C.next.injective
  simp [next_apply]

end SimpleContactCycle




































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactLocalStars =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Near a graph vertex only its own incident contact arcs occur. Other
vertices and nonincident arcs are excluded by a finite compact set. -/
theorem contactGraphTrace_local_star (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hbound : PackingInnerBound c Y)
    (v : Fin 8) :
    ∃ U : Set ℝ³, IsOpen U ∧ Y v ∈ U ∧ ∀ x ∈ U,
      x ∈ contactGraphTrace Y c ↔ x = Y v ∨
        ∃ j : ContactNeighbor Y c v, x ∈ closedShortSphereArc (Y v) (Y j) := by
  classical
  let A : Set ℝ³ := Set.range (fun j : {j : Fin 8 // j ≠ v} => Y j.val)
  let B : Set ℝ³ := ⋃ d : {d : ContactDart Y c // d.1 ≠ v ∧ d.2.val ≠ v},
    closedShortSphereArc (Y d.val.1) (Y d.val.2.val)
  have hA : IsCompact A := (Set.finite_range _).isCompact
  have hB : IsCompact B := by
    apply isCompact_iUnion
    intro d
    exact closedShortSphereArc_compact _ _ (hY.1 _) (hY.1 _)
      (contact_endpoints_nonantipodal _ _ (hY.1 _) c hc.1 d.val.2.property.2)
  have hvA : Y v ∉ A := by
    rintro ⟨j, hj⟩
    exact j.property (hY.2 hj)
  have hvB : Y v ∉ B := by
    intro hh
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hh
    rcases closedShortSphereArc_cases _ _ _ (hY.1 _) (hY.1 _) hd with h | h | h
    · exact d.property.1 (hY.2 h).symm
    · exact d.property.2 (hY.2 h).symm
    · exact contact_arc_avoids_vertices Y c hY hc hbound _ _ d.val.2.property.1.symm
        d.val.2.property.2 v h
  refine ⟨(A ∪ B)ᶜ, (hA.union hB).isClosed.isOpen_compl, ?_, ?_⟩
  · exact fun h => h.elim hvA hvB
  · intro x hx
    constructor
    · rintro (h | h)
      · obtain ⟨j, rfl⟩ := h
        by_cases hj : j = v
        · exact Or.inl (congrArg Y hj)
        · exact False.elim (hx (Or.inl ⟨⟨j, hj⟩, rfl⟩))
      · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp h
        obtain ⟨i, j, hji, hij⟩ := d
        by_cases hi : i = v
        · subst i
          exact Or.inr ⟨⟨j, hji, hij⟩, hd⟩
        by_cases hj : j = v
        · subst j
          exact Or.inr ⟨⟨i, hji.symm, (real_inner_comm (Y i) (Y v)).trans hij⟩,
            by rwa [closedShortSphereArc_comm]⟩
        · exact False.elim (hx (Or.inr (Set.mem_iUnion.mpr
            ⟨⟨⟨i, j, hji, hij⟩, hi, hj⟩, hd⟩)))
    · rintro (rfl | ⟨j, r, hr, rfl⟩)
      · exact contactGraphTrace_vertex Y c v
      · exact contactGraphTrace_arc Y c ⟨v, j⟩ r hr

lemma closed_arc_strict_normal_right (a b x n : ℝ³)
    (hna : inner ℝ n a = 0) (hx : x ∈ closedShortSphereArc a b)
    (hpos : 0 < inner ℝ n x) : 0 < inner ℝ n b := by
  obtain ⟨r, hr, rfl⟩ := hx
  by_contra h
  have hnb : inner ℝ n b ≤ 0 := le_of_not_gt h
  have hnonpos : inner ℝ n (shortSphereArc a b r) ≤ 0 := by
    simp only [shortSphereArc, sphereNormalize_inner, inner_add_right, inner_smul_right,
      hna, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
      (mul_nonpos_of_nonneg_of_nonpos hr.1 hnb)
  exact (not_lt_of_ge hnonpos) hpos

lemma contactRotateAt_sector_empty (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y)
    (v : Fin 8) (a : ContactNeighbor Y c v) (k : ContactNeighbor Y c v) :
    ¬(0 < inner ℝ (crossVec (Y v) (Y a)) (Y k) ∧
      0 < inner ℝ (crossVec (Y (contactRotateAt Y c hY hc v a)) (Y v)) (Y k)) := by
  let b := contactRotateAt Y c hY hc v a
  let d : ContactDart Y c := ⟨b.val, ⟨v, b.property.1.symm,
    (real_inner_comm (Y v) (Y b)).trans b.property.2⟩⟩
  have hnext : (contactFaceNext Y c hY hc d).2.val = a.val := by
    change ((contactRotateAt Y c hY hc v).symm ((contactRotateAt Y c hY hc v) a)).val = a.val
    rw [Equiv.symm_apply_apply]
  rintro ⟨hleft, hright⟩
  have hl : 0 < inner ℝ (crossVec (Y d.2.val) (Y (contactFaceNext Y c hY hc d).2.val)) (Y k) := by
    simpa only [hnext] using hleft
  have hr : 0 < inner ℝ (crossVec (Y d.2.val) (Y k)) (Y d.1) := by
    change 0 < inner ℝ (crossVec (Y v) (Y k)) (Y b)
    rw [← triple_cyclic (Y b) (Y v) (Y k)]
    exact hright
  have hh := contact_corner_interior_strict Y c hY hc hirr hbound d k.val hl hr
  change inner ℝ (Y v) (Y k) < c at hh
  rw [k.property.2] at hh
  exact lt_irrefl _ hh

/-- Every consecutive sector is genuinely empty of the whole graph in a
fixed neighborhood of its vertex, not just empty of contact directions. -/
theorem contactGraphTrace_local_sectors_empty (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y) (v : Fin 8) :
    ∃ U : Set ℝ³, IsOpen U ∧ Y v ∈ U ∧
      ∀ a : ContactNeighbor Y c v, ∀ x ∈ U,
        0 < inner ℝ (crossVec (Y v) (Y a)) x →
        0 < inner ℝ (crossVec (Y (contactRotateAt Y c hY hc v a)) (Y v)) x →
        x ∉ contactGraphTrace Y c := by
  obtain ⟨U, hU, hvU, hstar⟩ := contactGraphTrace_local_star Y c hY hc hbound v
  refine ⟨U, hU, hvU, ?_⟩
  intro a x hx hleft hright hgraph
  rcases (hstar x hx).mp hgraph with rfl | ⟨k, hk⟩
  · rw [crossVec_inner_left] at hleft
    exact lt_irrefl _ hleft
  · apply contactRotateAt_sector_empty Y c hY hc hbound hirr v a k
    exact ⟨closed_arc_strict_normal_right _ _ _ _ (crossVec_inner_left _ _) hk hleft,
      closed_arc_strict_normal_right _ _ _ _ (crossVec_inner_right _ _) hk hright⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactSectorNeighborhoods =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem contact_sector_boundary_local (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (v a b : Fin 8) (ha : ContactAdj Y c v a) (hb : ContactAdj Y c v b)
    (hturn : 0 < inner ℝ (crossVec (Y v) (Y a)) (Y b)) :
    ∃ U : Set ℝ³, IsOpen U ∧ Y v ∈ U ∧ ∀ x ∈ U, ‖x‖ = 1 →
      x ∈ sphericalWedgeTrace (crossVec (Y v) (Y a)) (crossVec (Y b) (Y v)) →
      x ∈ contactGraphTrace Y c := by
  have ht' : 0 < inner ℝ (crossVec (Y b) (Y v)) (Y a) := by
    rw [triple_cyclic]
    exact hturn
  obtain ⟨U₁, hU₁, hv₁, hmodel₁⟩ := contact_arc_endpoint_halfplane (Y v) (Y a)
    (crossVec (Y b) (Y v)) c (hY.1 v) (hY.1 a) hc ha.2 (crossVec_inner_right _ _) ht'
  obtain ⟨U₂, hU₂, hv₂, hmodel₂⟩ := contact_arc_endpoint_halfplane (Y v) (Y b)
    (crossVec (Y v) (Y a)) c (hY.1 v) (hY.1 b) hc hb.2 (crossVec_inner_left _ _) hturn
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hv₁, hv₂⟩, ?_⟩
  intro x hx hxu htrace
  rcases htrace with h | h
  · obtain ⟨r, hr, rfl⟩ := (hmodel₁ x hx.1).mpr ⟨hxu, h.1, h.2⟩
    exact contactGraphTrace_arc Y c ⟨v, a, ha.1.symm, ha.2⟩ r hr
  · have hplane : inner ℝ (crossVec (Y v) (Y b)) x = 0 := by
      have hh := h.1
      rw [crossVec_swap, inner_neg_left] at hh
      exact neg_eq_zero.mp hh
    obtain ⟨r, hr, rfl⟩ := (hmodel₂ x hx.2).mpr ⟨hxu, hplane, h.2⟩
    exact contactGraphTrace_arc Y c ⟨v, b, hb.1.symm, hb.2⟩ r hr

/-- Off-graph unit points near a nonisolated vertex lie strictly inside
one of its consecutive contact sectors. Sector coverage was previously
non-strict; the endpoint arc models now exclude its boundary cases. -/
theorem contact_strict_sectors_cover_locally (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : PackingIrreducible c Y) (v : Fin 8)
    (hne : ∃ j, j ≠ v ∧ inner ℝ (Y v) (Y j) = c) :
    ∃ U : Set ℝ³, IsOpen U ∧ Y v ∈ U ∧ ∀ x ∈ U, ‖x‖ = 1 →
      x ∉ contactGraphTrace Y c → ∃ a : ContactNeighbor Y c v,
        0 < inner ℝ (crossVec (Y v) (Y a)) x ∧
        0 < inner ℝ (crossVec (Y (contactRotateAt Y c hY hc v a)) (Y v)) x := by
  classical
  have hloc (a : ContactNeighbor Y c v) := contact_sector_boundary_local Y c hY hc v a
    (contactRotateAt Y c hY hc v a)
    ⟨a.property.1.symm, a.property.2⟩
    ⟨(contactRotateAt Y c hY hc v a).property.1.symm, (contactRotateAt Y c hY hc v a).property.2⟩
    (by rw [triple_cyclic]; exact contactRotateAt_triple_pos Y c hY hc hirr v a)
  choose U hU hvU hbd using hloc
  refine ⟨⋂ a, U a, isOpen_iInter_of_finite hU, Set.mem_iInter.mpr hvU, ?_⟩
  intro x hx hxu hxoff
  obtain ⟨a, ha₁, ha₂⟩ := contactRotateAt_sectors_cover Y c hY hc hirr v hne x
  have hxU := Set.mem_iInter.mp hx a
  have hne₁ : inner ℝ (crossVec (Y v) (Y a)) x ≠ 0 := by
    intro h
    exact hxoff (hbd a x hxU hxu (Or.inl ⟨h, ha₂⟩))
  have hne₂ : inner ℝ (crossVec (Y (contactRotateAt Y c hY hc v a)) (Y v)) x ≠ 0 := by
    intro h
    exact hxoff (hbd a x hxU hxu (Or.inr ⟨h, ha₁⟩))
  exact ⟨a, lt_of_le_of_ne ha₁ hne₁.symm, lt_of_le_of_ne ha₂ hne₂.symm⟩

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ComponentWedgeModel =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma mem_closed_of_mem_closure_local (F H W : Set ℝ³) (hH : IsClosed H) (hW : IsOpen W)
    (hsub : F ∩ W ⊆ H) (y : ℝ³) (hy : y ∈ closure F) (hyW : y ∈ W) : y ∈ H := by
  by_contra hyH
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((hW.inter hH.isOpen_compl).mem_nhds ⟨hyW, hyH⟩)
  obtain ⟨z, hzF, hdist⟩ := Metric.mem_closure_iff.mp hy ε hε
  have hz := hball (by simpa only [Metric.mem_ball, dist_comm] using hdist)
  exact hz.2 (hsub ⟨hzF, hz.1⟩)

lemma mem_closure_cap_strict_normals {ι : Type*} [Nonempty ι] (normal : ι → ℝ³)
    (p d y : ℝ³) (δ : ℝ) (hy : y ∈ sphericalOpenCap p δ)
    (hyN : ∀ i, 0 ≤ inner ℝ (normal i) y) (hdN : ∀ i, 0 < inner ℝ (normal i) d) :
    y ∈ closure {x : ℝ³ | x ∈ sphericalOpenCap p δ ∧ ∀ i, 0 < inner ℝ (normal i) x} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let U := Metric.ball y ε ∩ {x : ℝ³ | δ < inner ℝ p x}
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hyU : y ∈ U := ⟨Metric.mem_ball_self hε, hy.2⟩
  obtain ⟨x, hxU, hxu, hxN⟩ := unit_nearby_nonnegative_normals normal y d hy.1 hyN hdN U hU hyU
  exact ⟨x, ⟨⟨hxu, hxU.2⟩, hxN⟩, by simpa only [Metric.mem_ball, dist_comm] using hxU.1⟩

/-- Once a component meets the interior of a locally empty wedge and is
separated from its exterior, its closure has the exact closed-wedge model.
No global boundary parametrization or disk theorem is assumed. -/
theorem component_wedge_local_model (U : Set ℝ³) (a p n₁ n₂ d : ℝ³)
    (δ : ℝ) (hδ : 0 < δ)
    (hd₁ : 0 < inner ℝ n₁ d) (hd₂ : 0 < inner ℝ n₂ d)
    (hinside : ∀ y ∈ sphericalOpenCap p δ,
      0 < inner ℝ n₁ y → 0 < inner ℝ n₂ y → y ∈ U)
    (x : ℝ³) (hx : x ∈ pathComponentIn (openSphericalRegion U) a)
    (hxcap : x ∈ sphericalOpenCap p δ) (hx₁ : 0 < inner ℝ n₁ x) (hx₂ : 0 < inner ℝ n₂ x)
    (hsep : ∀ y ∈ sphericalOpenCap p δ,
      (inner ℝ n₁ y < 0 ∨ inner ℝ n₂ y < 0) → ¬JoinedIn (openSphericalRegion U) x y) :
    ∀ y : ℝ³, δ < inner ℝ p y →
      (y ∈ closedSphericalComponent U a ↔
        ‖y‖ = 1 ∧ 0 ≤ inner ℝ n₁ y ∧ 0 ≤ inner ℝ n₂ y) := by
  let F := pathComponentIn (openSphericalRegion U) a
  let W : Set ℝ³ := {y | δ < inner ℝ p y}
  let H : Set ℝ³ := {y | ‖y‖ = 1 ∧ 0 ≤ inner ℝ n₁ y ∧ 0 ≤ inner ℝ n₂ y}
  have hW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
  have hH : IsClosed H := by
    have hn : IsClosed {y : ℝ³ | ‖y‖ = 1} := isClosed_eq continuous_norm continuous_const
    have hn₁ : IsClosed {y : ℝ³ | 0 ≤ inner ℝ n₁ y} := isClosed_le continuous_const (by fun_prop)
    have hn₂ : IsClosed {y : ℝ³ | 0 ≤ inner ℝ n₂ y} := isClosed_le continuous_const (by fun_prop)
    exact hn.inter (hn₁.inter hn₂)
  have hsub : F ∩ W ⊆ H := by
    intro y hy
    have hyu := (pathComponentIn_subset hy.1).1
    have hxy : JoinedIn (openSphericalRegion U) x y := hx.symm.trans hy.1
    refine ⟨hyu, le_of_not_gt ?_, le_of_not_gt ?_⟩
    · intro hneg
      exact hsep y ⟨hyu, hy.2⟩ (Or.inl hneg) hxy
    · intro hneg
      exact hsep y ⟨hyu, hy.2⟩ (Or.inr hneg) hxy
  let normal : Bool → ℝ³ := fun i => if i then n₁ else n₂
  let I : Set ℝ³ := {y | y ∈ sphericalOpenCap p δ ∧ ∀ i, 0 < inner ℝ (normal i) y}
  have hIF : I ⊆ F := by
    intro y hy
    have hy₁ : 0 < inner ℝ n₁ y := hy.2 true
    have hy₂ : 0 < inner ℝ n₂ y := hy.2 false
    have hin (z : ℝ³) (hz : z ∈ sphericalOpenCap p δ)
        (hz₁ : 0 < inner ℝ n₁ z) (hz₂ : 0 < inner ℝ n₂ z) : z ∈ openSphericalRegion U :=
      ⟨hz.1, hinside z hz hz₁ hz₂⟩
    exact hx.trans (joinedIn_cap_wedge_interior p n₁ n₂ δ hδ _ hin x y hxcap hy.1 hx₁ hx₂ hy₁ hy₂)
  intro y hycap
  constructor
  · intro hyD
    exact mem_closed_of_mem_closure_local F H W hH hW hsub y hyD hycap
  · intro hyH
    have hyN : ∀ i, 0 ≤ inner ℝ (normal i) y := by
      intro i; cases i <;> simp [normal, hyH.2.1, hyH.2.2]
    have hdN : ∀ i, 0 < inner ℝ (normal i) d := by
      intro i; cases i <;> simp [normal, hd₁, hd₂]
    exact closure_mono hIF (mem_closure_cap_strict_normals normal p d y δ ⟨hyH.1, hycap⟩ hyN hdN)

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactVertexFaceModel =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)





































































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactEdgeFaceModel =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem contactGraphTrace_local_plane (Y : Fin 8 → ℝ³) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hbound : PackingInnerBound c Y)
    (v a : Fin 8) (ha : ContactAdj Y c v a) (p : ℝ³) (hp : p ∈ OpenContactArc (Y v) (Y a)) :
    ∃ U : Set ℝ³, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U,
      x ∈ contactGraphTrace Y c ↔ ‖x‖ = 1 ∧ inner ℝ (crossVec (Y v) (Y a)) x = 0 := by
  classical
  let other : ContactDart Y c → Prop := fun d =>
    ¬((v = d.1 ∧ a = d.2.val) ∨ (v = d.2.val ∧ a = d.1))
  let B : Set ℝ³ := Set.range Y ∪ ⋃ d : {d : ContactDart Y c // other d},
    closedShortSphereArc (Y d.val.1) (Y d.val.2.val)
  have hB : IsCompact B := by
    apply (Set.finite_range Y).isCompact.union
    apply isCompact_iUnion
    intro d
    exact closedShortSphereArc_compact _ _ (hY.1 _) (hY.1 _)
      (contact_endpoints_nonantipodal _ _ (hY.1 _) c hc.1 d.val.2.property.2)
  have hpB : p ∉ B := by
    rintro (h | h)
    · obtain ⟨j, rfl⟩ := h
      exact contact_arc_avoids_vertices Y c hY hc hbound v a ha.1 ha.2 j hp
    · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp h
      rcases closedShortSphereArc_cases _ _ _ (hY.1 _) (hY.1 _) hd with h | h | h
      · rw [h] at hp
        exact contact_arc_avoids_vertices Y c hY hc hbound v a ha.1 ha.2 _ hp
      · rw [h] at hp
        exact contact_arc_avoids_vertices Y c hY hc hbound v a ha.1 ha.2 _ hp
      · exact Set.disjoint_left.mp (contact_graph_arcs_disjoint Y c hY hc hbound v a
          d.val.1 d.val.2.val ha.1 d.val.2.property.1.symm ha.2 d.val.2.property.2 d.property) hp h
  obtain ⟨V, hV, hpV, hplane⟩ := contact_arc_local_plane (Y v) (Y a) p c (hY.1 v) (hY.1 a) hc ha.2 hp
  refine ⟨V ∩ Bᶜ, hV.inter hB.isClosed.isOpen_compl, ⟨hpV, hpB⟩, ?_⟩
  intro x hx
  rw [← hplane x hx.1]
  constructor
  · rintro (h | h)
    · exact False.elim (hx.2 (Or.inl h))
    · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp h
      by_cases ho : other d
      · exact False.elim (hx.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨d, ho⟩, hd⟩)))
      · have he : (v = d.1 ∧ a = d.2.val) ∨ (v = d.2.val ∧ a = d.1) := not_not.mp ho
        rcases he with he | he
        · simpa only [he.1, he.2] using hd
        · simpa only [he.1, he.2, closedShortSphereArc_comm (Y d.2.val) (Y d.1)] using hd
  · rintro ⟨r, hr, rfl⟩
    exact contactGraphTrace_arc Y c ⟨v, a, ha.1.symm, ha.2⟩ r hr























































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.PuncturedSphericalCaps =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma unit_nearby_avoiding_two_planes (p n m : ℝ³) (hp : ‖p‖ = 1)
    (hn : n ≠ 0) (hm : m ≠ 0) (hnp : inner ℝ n p = 0) (hmp : inner ℝ m p = 0)
    (U : Set ℝ³) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ z ∈ U, ‖z‖ = 1 ∧ inner ℝ n z ≠ 0 ∧ inner ℝ m z ≠ 0 := by
  have hnn : 0 < inner ℝ n n := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hmm : 0 < inner ℝ m m := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hex : ∃ d m' : ℝ³, (m' = m ∨ m' = -m) ∧ 0 < inner ℝ n d ∧ 0 < inner ℝ m' d := by
    by_cases hmn : inner ℝ m n = 0
    · have hnm : inner ℝ n m = 0 := (real_inner_comm m n).trans hmn
      exact ⟨n + m, m, Or.inl rfl, by simpa [inner_add_right, hnm] using hnn,
        by simpa [inner_add_right, hmn] using hmm⟩
    · by_cases hpos : 0 < inner ℝ m n
      · exact ⟨n, m, Or.inl rfl, hnn, hpos⟩
      · refine ⟨n, -m, Or.inr rfl, hnn, ?_⟩
        rw [inner_neg_left]
        exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hmn)
  obtain ⟨d, m', hm', hd₁, hd₂⟩ := hex
  have hm'p : inner ℝ m' p = 0 := by rcases hm' with rfl | rfl <;> simp [hmp]
  let normal : Bool → ℝ³ := fun i => if i then n else m'
  obtain ⟨z, hzU, hzu, hzN⟩ := unit_nearby_strict_normals normal p d hp
    (fun i => by cases i <;> simp [normal, hnp, hm'p])
    (fun i => by cases i <;> simp [normal, hd₁, hd₂]) U hU hpU
  refine ⟨z, hzU, hzu, (hzN true).ne', ?_⟩
  have hh : 0 < inner ℝ m' z := hzN false
  rcases hm' with rfl | rfl
  · exact hh.ne'
  · rw [inner_neg_left] at hh
    exact (neg_pos.mp hh).ne

lemma cap_cross_ne_zero (p x : ℝ³) (hp : ‖p‖ = 1) (δ : ℝ) (hδ : 0 < δ)
    (hx : x ∈ sphericalOpenCap p δ) (hne : x ≠ p) : crossVec p x ≠ 0 := by
  intro hzero
  have hh := crossVec_norm_sq p x
  rw [hzero, norm_zero, hp, hx.1] at hh
  have hpos := hδ.trans hx.2
  have heq : inner ℝ p x = 1 := by nlinarith
  have hdist := norm_sub_sq_real x p
  rw [hx.1, hp, real_inner_comm p x, heq] at hdist
  have hz : ‖x - p‖ = 0 := by nlinarith [norm_nonneg (x - p)]
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp hz))

lemma short_arc_avoids_point_of_plane (p x z n : ℝ³)
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hanti : x ≠ -z)
    (hnp : inner ℝ n p = 0) (hnx : inner ℝ n x = 0) (hnz : inner ℝ n z ≠ 0)
    (hxp : x ≠ p) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : shortSphereArc x z r ≠ p := by
  by_cases hr0 : r = 0
  · simpa only [hr0, shortSphereArc_zero x z hx] using hxp
  · intro heq
    have hv : ‖(1 - r) • x + r • z‖ ≠ 0 := norm_ne_zero_iff.mpr
      (shortSphereArc_combination_ne_zero x z hx hz hanti r hr)
    have hh := congrArg (fun y : ℝ³ => inner ℝ n y) heq
    simp only [shortSphereArc, sphereNormalize_inner, inner_add_right, inner_smul_right,
      hnx, hnp, mul_zero, zero_add] at hh
    exact (mul_ne_zero (inv_ne_zero hv) (mul_ne_zero hr0 hnz)) hh

/-- Removing the center of a small spherical cap does not disconnect it.
A point off two great-circle planes supplies two short arcs avoiding the
center, including when the direct arc would pass through the puncture. -/
theorem punctured_spherical_cap_joined (p : ℝ³) (hp : ‖p‖ = 1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (x y : ℝ³)
    (hx : x ∈ sphericalOpenCap p δ) (hy : y ∈ sphericalOpenCap p δ)
    (hxp : x ≠ p) (hyp : y ≠ p) :
    JoinedIn {z : ℝ³ | z ∈ sphericalOpenCap p δ ∧ z ≠ p} x y := by
  let n := crossVec p x
  let m := crossVec p y
  have hn := cap_cross_ne_zero p x hp δ hδ.1 hx hxp
  have hm := cap_cross_ne_zero p y hp δ hδ.1 hy hyp
  let U : Set ℝ³ := {z | δ < inner ℝ p z}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hpU : p ∈ U := by simpa [U, real_inner_self_eq_norm_sq, hp] using hδ.2
  obtain ⟨z, hzU, hzu, hnz, hmz⟩ := unit_nearby_avoiding_two_planes p n m hp hn hm
    (crossVec_inner_left _ _) (crossVec_inner_left _ _) U hU hpU
  have hzcap : z ∈ sphericalOpenCap p δ := ⟨hzu, hzU⟩
  have hpath (a q : ℝ³) (ha : a ∈ sphericalOpenCap p δ) (hap : a ≠ p)
      (hqp : inner ℝ q p = 0) (hqa : inner ℝ q a = 0) (hqz : inner ℝ q z ≠ 0) :
      JoinedIn {z : ℝ³ | z ∈ sphericalOpenCap p δ ∧ z ≠ p} a z := by
    have hanti := sphericalOpenCap_nonantipodal p δ hδ.1 ha hzcap
    apply joinedIn_of_short_arc a z ha.1 hzu hanti
    intro r hr
    exact ⟨sphericalOpenCap_arcClosed p δ hδ.1 a ha z hzcap hanti r hr,
      short_arc_avoids_point_of_plane p a z q ha.1 hzu hanti hqp hqa hqz hap r hr⟩
  exact (hpath x n hx hxp (crossVec_inner_left _ _) (crossVec_inner_right _ _) hnz).trans
    (hpath y m hy hyp (crossVec_inner_left _ _) (crossVec_inner_right _ _) hmz).symm

end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.ContactFaceLocalModels =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)








































lemma contactGraphTrace_vertex_or_edge (Y : Fin 8 → ℝ³) (c : ℝ) (hY : IsConfiguration Y)
    (p : ℝ³) (hp : p ∈ contactGraphTrace Y c) :
    (∃ v, p = Y v) ∨ ∃ d : ContactDart Y c, p ∈ OpenContactArc (Y d.1) (Y d.2.val) := by
  rcases hp with h | h
  · obtain ⟨v, rfl⟩ := h
    exact Or.inl ⟨v, rfl⟩
  · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp h
    rcases closedShortSphereArc_cases _ _ _ (hY.1 _) (hY.1 _) hd with h | h | h
    · exact Or.inl ⟨d.1, h⟩
    · exact Or.inl ⟨d.2.val, h⟩
    · exact Or.inr ⟨d, h⟩

































































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.FaceEdgePropagation =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma shortSphereArc_plane (a b : ℝ³) (r : ℝ) :
    inner ℝ (crossVec a b) (shortSphereArc a b r) = 0 := by
  simp only [shortSphereArc, sphereNormalize_inner, inner_add_right, inner_smul_right,
    crossVec_inner_left, crossVec_inner_right, mul_zero, add_zero]















































































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.FaceDartPropagation =====================
section


set_option maxHeartbeats 1500000
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def FaceSupportsDart (Y : Fin 8 → ℝ³) (c : ℝ) (D : Set ℝ³) (d : ContactDart Y c) : Prop :=
  (∀ r ∈ Set.Icc (0 : ℝ) 1, shortSphereArc (Y d.1) (Y d.2.val) r ∈ D) ∧
    ∀ x ∈ D, 0 ≤ inner ℝ (crossVec (Y d.1) (Y d.2.val)) x

lemma global_halfspace_of_open_local_support (D : Set ℝ³)
    (hunit : ∀ x ∈ D, ‖x‖ = 1) (hconv : ShortArcClosed D)
    (p n : ℝ³) (hp : p ∈ D) (hplane : inner ℝ n p = 0)
    (U : Set ℝ³) (hU : IsOpen U) (hpU : p ∈ U)
    (hlocal : ∀ x ∈ D, x ∈ U → 0 ≤ inner ℝ n x) : ∀ x ∈ D, 0 ≤ inner ℝ n x := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  exact global_halfspace_of_local_support D hunit hconv p n hp hplane
    ⟨ε, hε, fun x hx hdist => hlocal x hx (hball hdist)⟩

lemma contact_ray_in_empty_closed_wedge (p u w a : ℝ³) (c : ℝ)
    (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (ha : ‖a‖ = 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hpu : inner ℝ p u = c) (hpw : inner ℝ p w = c) (hpa : inner ℝ p a = c)
    (hturn : 0 < inner ℝ (crossVec p u) w)
    (h₁ : 0 ≤ inner ℝ (crossVec p u) a) (h₂ : 0 ≤ inner ℝ (crossVec w p) a)
    (hempty : ¬(0 < inner ℝ (crossVec p u) a ∧ 0 < inner ℝ (crossVec w p) a)) :
    a = u ∨ a = w := by
  by_cases hz₁ : inner ℝ (crossVec p u) a = 0
  · apply Or.inl
    apply supporting_contact_ray_unique p u w a c hp hu ha hc hpu hpa hturn hz₁
    rwa [← triple_cyclic w p a]
  · have hz₂ : inner ℝ (crossVec w p) a = 0 := by
      by_contra h
      exact hempty ⟨lt_of_le_of_ne h₁ (Ne.symm hz₁), lt_of_le_of_ne h₂ (Ne.symm h)⟩
    apply Or.inr
    apply supporting_contact_ray_unique p w (-u) a c hp hw ha hc hpw hpa
    · rw [inner_neg_right, triple_swap_last p w u, neg_neg]
      exact hturn
    · rw [crossVec_swap w p, inner_neg_left, hz₂, neg_zero]
    · rw [inner_neg_right, triple_swap_last p a u, neg_neg]
      exact h₁







































































































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.EnergyBounds =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)









lemma norm_rpow_two_mul (v : ℝ³) (p : ℝ) :
    ‖v‖ ^ (-(2 * p)) = (‖v‖ ^ 2) ^ (-p) := by
  calc
    ‖v‖ ^ (-(2 * p)) = (√(‖v‖ ^ 2)) ^ (-(2 * p)) := by
      rw [Real.sqrt_sq (norm_nonneg v)]
    _ = (‖v‖ ^ 2) ^ (-(2 * p) / 2) :=
      sqrt_rpow_neg (‖v‖ ^ 2) (2 * p) (sq_nonneg ‖v‖)
    _ = (‖v‖ ^ 2) ^ (-p) := by ring_nf















































































end SquareAntiprismVerification
end
end

-- ===================== AllS.Units.N_GI.N_rank_positive.N_positive_max =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

lemma rank_positive_positive_max (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖ = 1) :
    0 < packingMaxInner Y :=
  packingMaxInner_pos Y hY

#print axioms rank_positive_positive_max

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_rank_positive.N_assemble =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

lemma rank_positive_assemble (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖ = 1) :
    0 < packingMaxInner Y :=
  rank_positive_positive_max Y hY

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== Lean_Code.StationarityAlgebra =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def antiprismDistanceModel (a : ℝ) : Fin 8 → Fin 8 → ℝ :=
  ![![0, dA a, dB a, dA a, dC a, dD a, dD a, dC a],
    ![dA a, 0, dA a, dB a, dC a, dC a, dD a, dD a],
    ![dB a, dA a, 0, dA a, dD a, dC a, dC a, dD a],
    ![dA a, dB a, dA a, 0, dD a, dD a, dC a, dC a],
    ![dC a, dC a, dD a, dD a, 0, dA a, dB a, dA a],
    ![dD a, dC a, dC a, dD a, dA a, 0, dA a, dB a],
    ![dD a, dD a, dC a, dC a, dB a, dA a, 0, dA a],
    ![dC a, dD a, dD a, dC a, dA a, dB a, dA a, 0]]

set_option maxHeartbeats 3000000 in
lemma antiprism_sq_distance (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (i j : Fin 8) :
    ‖X a i - X a j‖ ^ 2 = antiprismDistanceModel a i j := by
  rw [X_eq_Xc]
  have hr : √(1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith [ha.2])
  have hh : √a ^ 2 = a := Real.sq_sqrt ha.1.le
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [Xc, norm_vec3_sub, r, h, antiprismDistanceModel, dA, dB, dC, dD] <;>
    (try rw [Real.sq_sqrt (by positivity)]) <;>
    ring_nf <;> (try simp only [hr, hh, hs]) <;> ring

def forceRadialCoefficient (s a : ℝ) : ℝ :=
  2 * dA a ^ (-q s) + dB a ^ (-q s) - 2 * dC a ^ (-q s) - 2 * dD a ^ (-q s)

set_option maxHeartbeats 3000000 in
/-- The finite symmetry calculation behind full stationarity: when `F=0`,
the weighted sum of the other vertices is radial at each of the eight points. -/
lemma antiprism_weighted_sum_radial (s a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hF : F s a = 0) (i : Fin 8) :
    (∑ j : Fin 8 with j ≠ i, (‖X a i - X a j‖ ^ 2) ^ (-q s) • X a j) =
      forceRadialCoefficient s a • X a i := by
  simp_rw [antiprism_sq_distance a ha]
  have hbal : dA a ^ (-q s) = -dB a ^ (-q s) +
      (1 + √2 / 2) * dC a ^ (-q s) + (1 - √2 / 2) * dD a ^ (-q s) := by
    unfold F at hF
    linarith
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [X_eq_Xc]
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [Finset.sum_filter, Fin.sum_univ_succ, antiprismDistanceModel, Xc,
      forceRadialCoefficient, hbal] <;>
    ring_nf <;> (try simp only [hs]) <;> ring

end SquareAntiprismVerification
end
end
