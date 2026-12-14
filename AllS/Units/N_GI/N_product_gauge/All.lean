import AllS.Units.N_GI.N_weighted_two_value.All
import Lean_Code.All2
import AllS.Units.N_GI.N_contact_taylor.All
import Lean_Code.All1
import Blueprint.All
import Mathlib.Topology.Order.Compact
import AllS.Units.N_GI.N_boundary_basis.All
import MathPart

/-! Amalgamation (`tools/pilot/merge.py`) of 30 modules, in this order:
  AllS.Units.N_GI.N_tiling_data.N_partition_by_length
  AllS.Units.N_GI.N_tiling_data.N_counts
  AllS.Units.N_GI.N_tiling_data.N_angle_sum
  AllS.Units.N_GI.N_weak_euler.N_rotation_constant
  AllS.Units.N_GI.N_weak_euler.N_joint_invariants
  AllS.Units.N_GI.N_weak_euler.N_permutation_bound
  AllS.Units.N_GI.N_weak_euler.N_weak_count
  AllS.Units.N_GI.N_weak_euler.N_assemble
  AllS.Units.N_GI.N_tiling_data.N_construct_existing_data
  AllS.Units.N_GI.N_tiling_data.N_face_arrays
  AllS.Units.N_GI.N_rhombus_excess_lower.N_angle_interval
  AllS.Units.N_GI.N_rhombus_excess_lower.N_endpoint_value
  AllS.Units.N_GI.N_rhombus_excess_lower.N_one_face_lower
  AllS.Units.N_GI.N_rhombus_excess_lower.N_summed_excess
  AllS.Units.N_GI.N_product_gauge.N_compact_action
  AllS.Units.N_GI.N_product_gauge.N_attained_extrema
  AllS.Units.N_GI.N_product_gauge.N_continuous_extrema
  AllS.Units.N_GI.N_product_gauge.N_orbit
  AllS.Units.N_GI.N_product_gauge.N_invariant_and_one
  AllS.Units.N_GI.N_product_gauge.N_assemble
  AllS.Units.N_GI.N_product_slice.N_positive_factors
  AllS.Units.N_GI.N_product_slice.N_gnomonic_inverse
  AllS.Units.N_GI.N_product_gauge.N_axis_rotation
  AllS.Units.N_GI.N_product_gauge.N_chord_stationarity
  AllS.Units.N_GI.N_product_slice.N_slice_stationarity
  AllS.Units.N_GI.N_product_slice.N_alignment
  AllS.Units.N_GI.N_boundary_polynomials.N_polynomial_model
  AllS.Units.N_GI.N_boundary_polynomials.N_sqrt_majorant
  AllS.Units.N_GI.N_boundary_polynomials.N_gnomonic_quadratic
  AllS.Units.N_GI.N_boundary_polynomials.N_physical_inequalities
-/

-- ===================== AllS.Units.N_GI.N_tiling_data.N_partition_by_length =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem tiling_data_partition_by_length (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    {M : Type*} [AddCommMonoid M] (w : ContactBoundaryOrbit Y c hY hc → M) :
    (∑ f : BoundaryOfLength Y c hY hc 3, w f.val) +
      (∑ f : BoundaryOfLength Y c hY hc 4, w f.val) = ∑ f, w f := by
  classical
  let p := fun f : ContactBoundaryOrbit Y c hY hc => (boundaryOrbitCycle Y c hY hc f).size + 1 = 3
  have hiff (f : ContactBoundaryOrbit Y c hY hc) :
      ¬ p f ↔ (boundaryOrbitCycle Y c hY hc f).size + 1 = 4 := by
    have h := face_lengths_length_three_four (boundaryOrbitCycle Y c hY hc f) hirr hcupper
      (hsupport (boundaryOrbitCycle Y c hY hc f))
    dsimp [p]
    omega
  let e := Equiv.subtypeEquivRight hiff
  have heq : (∑ f : {f // ¬ p f}, w f.val) = ∑ f : BoundaryOfLength Y c hY hc 4, w f.val :=
    Equiv.sum_comp e (fun f => w f.val)
  have h := Fintype.sum_subtype_add_sum_subtype p w
  rw [heq] at h
  exact h

#print axioms tiling_data_partition_by_length

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_tiling_data.N_counts =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem tiling_data_counts (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    Fintype.card (BoundaryOfLength Y c hY hc 3) + Fintype.card (BoundaryOfLength Y c hY hc 4) =
      Fintype.card (ContactBoundaryOrbit Y c hY hc) ∧
    3 * Fintype.card (BoundaryOfLength Y c hY hc 3) + 4 * Fintype.card (BoundaryOfLength Y c hY hc 4) =
      Fintype.card (ContactDart Y c) := by
  classical
  constructor
  · simpa using tiling_data_partition_by_length Y c hY hc hcupper hirr hsupport (fun _ => (1 : ℕ))
  · have h := tiling_data_partition_by_length Y c hY hc hcupper hirr hsupport
      (fun f => (boundaryOrbitCycle Y c hY hc f).size + 1)
    have h3 : ∀ f : BoundaryOfLength Y c hY hc 3, (boundaryOrbitCycle Y c hY hc f.val).size + 1 = 3 :=
      fun f => f.property
    have h4 : ∀ f : BoundaryOfLength Y c hY hc 4, (boundaryOrbitCycle Y c hY hc f.val).size + 1 = 4 :=
      fun f => f.property
    simp only [h3, h4, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    simpa only [mul_comm] using h.trans (boundary_cycles_count_darts Y c hY hc)

#print axioms tiling_data_counts

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_tiling_data.N_angle_sum =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem tiling_data_angle_sum (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10) (hirr : PackingIrreducible c Y)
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
  rw [h3, h4, tiling_data_partition_by_length Y c hY hc hcupper hirr hsupport
    (fun f => boundaryCornerSum (boundaryOrbitCycle Y c hY hc f) v)]
  exact boundary_corner_sum_at_vertex Y c hY hc hirr v
    (covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport v)

#print axioms tiling_data_angle_sum

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weak_euler.N_rotation_constant =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem weak_euler_rotation_constant (Y : Fin 8 → Point) (c : ℝ)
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

def contactBaseDart (Y : Fin 8 → Point) (c : ℝ)
    (hne : ∀ i, ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) (i : Fin 8) : ContactDart Y c :=
  ⟨i, ⟨Classical.choose (hne i), Classical.choose_spec (hne i)⟩⟩

#print axioms weak_euler_rotation_constant

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weak_euler.N_joint_invariants =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem weak_euler_joint_invariants (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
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
    weak_euler_rotation_constant Y c hY hc v hrot' d.1 d.2 (contactBaseDart Y c hne d.1).2
  have hadj (i j : Fin 8) (hij : ContactAdj Y c i j) : g i = g j := by
    let d : ContactDart Y c := ⟨i, ⟨j, hij.1.symm, hij.2⟩⟩
    exact (hbase d).symm.trans ((hrev d).symm.trans (hbase (contactReverse Y c d)))
  have hne' (i : Fin 8) : ∃ j, ContactAdj Y c i j := by
    obtain ⟨j, hj, hc⟩ := hne i
    exact ⟨j, hj.symm, hc⟩
  have hpath (i j : Fin 8) : ContactReachable Y c i j := by
    apply (mem_contactComponent Y c i j).mp
    rw [components_component_unique Y c hY.1 hc.1 hcupper hirr i j (hne' i) (hne' j)]
    exact contactComponent_root Y c j
  have hg (i j : Fin 8) : g i = g j := by
    have hp := hpath i j
    induction hp with
    | refl => rfl
    | tail hpath hstep ih => exact ih.trans (hadj _ _ hstep)
  intro d e
  exact (hbase d).trans ((hg d.1 e.1).trans (hbase e).symm)

#print axioms weak_euler_joint_invariants

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weak_euler.N_permutation_bound =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

variable {α : Type*} [Fintype α]

theorem weak_euler_permutation_bound (e f : Equiv.Perm α) (a : α)
    (hconnected : ∀ v : EuclideanSpace ℝ α,
      (∀ i, v (e i) = v i) → (∀ i, v (f i) = v i) → ∀ i j, v i = v j) :
    Fintype.card (PermutationOrbit e) + Fintype.card (PermutationOrbit f) +
      Fintype.card (PermutationOrbit (e.trans f)) ≤ Fintype.card α + 2 := by
  have h := permutation_cycle_dimension_bound e f
  have hk := permutation_common_fixed_finrank_le_one e f a hconnected
  omega

#print axioms weak_euler_permutation_bound

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weak_euler.N_weak_count =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem weak_euler_weak_count (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hirr : PackingIrreducible c Y)
    (hne : ∀ i, ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c) :
    2 * Fintype.card (ContactBoundaryOrbit Y c hY hc) + 12 ≤ Fintype.card (ContactDart Y c) := by
  have h := weak_euler_permutation_bound (contactReverse Y c) (contactRotate Y c hY hc).symm
    (contactBaseDart Y c hne 0) (weak_euler_joint_invariants Y c hY hc hcupper hirr hne)
  rw [permutation_orbit_symm_card, contact_rotation_orbit_count Y c hY hc hne] at h
  change Fintype.card (PermutationOrbit (contactReverse Y c)) + 8 +
    Fintype.card (ContactBoundaryOrbit Y c hY hc) ≤ Fintype.card (ContactDart Y c) + 2 at h
  have hD := contact_reverse_dart_count Y c
  omega

#print axioms weak_euler_weak_count

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weak_euler.N_assemble =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem weak_euler_assemble (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    2 * Fintype.card (ContactBoundaryOrbit Y c hY hc) + 12 ≤ Fintype.card (ContactDart Y c) := by
  exact weak_euler_weak_count Y c hY hc hcupper hirr
    (covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport)

#print axioms weak_euler_assemble

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_tiling_data.N_construct_existing_data =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem tiling_data_euler_lower (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    12 ≤ Fintype.card (BoundaryOfLength Y c hY hc 3) + 2 * Fintype.card (BoundaryOfLength Y c hY hc 4) := by
  have hEuler := weak_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport
  have hcounts := tiling_data_counts Y c hY hc hcupper hirr hsupport
  omega

def tiling_data_construct_existing_data (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10) (hirr : PackingIrreducible c Y)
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
  angle_sum v := tiling_data_angle_sum Y c hY hc hcupper hirr hbound hne hsupport v
  euler_lower_bound := tiling_data_euler_lower Y c hY hc hcupper hirr hbound hne hsupport

#print axioms tiling_data_construct_existing_data

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_tiling_data.N_face_arrays =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem tiling_data_reindex_sum {M : Type*} [AddCommMonoid M]
    {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0:ℝ) 1}
    (C : ContactBoundaryCycle Y c hY hc) {n : ℕ} (hlen : C.size+1=n) (w : Fin 8 → M) :
    (∑ j : Fin n, w (C.reindex hlen j)) = ∑ i, w (C.vertex i) := by
  exact Equiv.sum_comp (finIndexEquiv hlen.symm) (fun i => w (C.vertex i))

theorem tiling_data_array_sum {M : Type*} [AddCommMonoid M]
    (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (n : ℕ) (w : Fin 8 → M) :
    (∑ f, ∑ j, w (boundaryArray Y c hY hc n f j)) =
      ∑ f : BoundaryOfLength Y c hY hc n, ∑ i, w ((boundaryOrbitCycle Y c hY hc f.val).vertex i) := by
  classical
  let e := (Fintype.equivFin (BoundaryOfLength Y c hY hc n)).symm
  calc
    _ = ∑ f, ∑ i, w ((boundaryOrbitCycle Y c hY hc (e f).val).vertex i) := by
      apply Finset.sum_congr rfl
      intro f _
      exact tiling_data_reindex_sum (boundaryOrbitCycle Y c hY hc (e f).val) (e f).property w
    _ = _ := Equiv.sum_comp e (fun f => ∑ i, w ((boundaryOrbitCycle Y c hY hc f.val).vertex i))

theorem tiling_data_face_arrays {M : Type*} [AddCommMonoid M]
    (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (w : Fin 8 → M) :
    (∑ f, ∑ j, w (boundaryArray Y c hY hc 3 f j)) +
      (∑ f, ∑ j, w (boundaryArray Y c hY hc 4 f j)) =
      ∑ d : ContactDart Y c, w d.1 := by
  rw [tiling_data_array_sum, tiling_data_array_sum]
  exact (tiling_data_partition_by_length Y c hY hc hcupper hirr hsupport
    (fun f => ∑ i, w ((boundaryOrbitCycle Y c hY hc f).vertex i))).trans
    (sum_over_permutation_cycles (contactFaceNext Y c hY hc) (fun d => w d.1))

theorem tiling_data_vertex_incidence (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (v : Fin 8) :
    faceCornerCount (boundaryArray Y c hY hc 3) v +
      faceCornerCount (boundaryArray Y c hY hc 4) v = Fintype.card (ContactNeighbor Y c v) := by
  classical
  have h := tiling_data_face_arrays Y c hY hc hcupper hirr hsupport
    (fun i => if i=v then (1:ℕ) else 0)
  have hr : (∑ d : ContactDart Y c, if d.1=v then (1:ℕ) else 0) =
      Fintype.card (ContactNeighbor Y c v) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single v]
    · simp
    · intro i _ hiv
      simp [hiv]
    · simp
  rw [hr] at h
  simpa only [faceCornerCount, faceCornersAt, Finset.card_filter, Fintype.sum_prod_type] using h

#print axioms tiling_data_face_arrays
#print axioms tiling_data_vertex_incidence
theorem tiling_data_boundary_adjacency (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    (tiling_data_construct_existing_data Y c hY hc hcupper hirr hbound hne hsupport).BoundaryAdjacency := by
  classical
  intro f k
  let b : BoundaryOfLength Y c hY hc 4 := (Fintype.equivFin (BoundaryOfLength Y c hY hc 4)).symm f
  let C := boundaryOrbitCycle Y c hY hc b.val
  let i : Fin (C.size + 1) := Fin.cast b.property.symm k
  have hk : boundaryArray Y c hY hc 4 f k = C.vertex i := rfl
  have hknext : boundaryArray Y c hY hc 4 f (k + 1) = C.vertex (i + 1) := by
    change C.vertex (Fin.cast b.property.symm (k + 1)) = _
    rw [fin_cast_add_one]
  obtain ⟨g, j, hgf, hreverse⟩ := opposite_boundary_orbit Y c hY hc hirr hsupport b.val i
  let D := boundaryOrbitCycle Y c hY hc g
  have hbase : D.vertex j = C.vertex (i + 1) := by
    rw [C.vertex_next]
    exact congrArg Sigma.fst hreverse
  have htip : D.vertex (j + 1) = C.vertex i := by
    rw [D.vertex_next]
    exact congrArg (fun d : ContactDart Y c => d.2.val) hreverse
  have hlength := face_lengths_length_three_four D hirr hcupper (hsupport D)
  change (∃ t : Fin 8, (∀ l : Fin 4, t ≠ boundaryArray Y c hY hc 4 f l) ∧
      inner ℝ (Y (boundaryArray Y c hY hc 4 f k)) (Y t) = c ∧
      inner ℝ (Y (boundaryArray Y c hY hc 4 f (k + 1))) (Y t) = c) ∨
    (∃ g' : Fin (Fintype.card (BoundaryOfLength Y c hY hc 4)), g' ≠ f ∧
      ∃ l : Fin 4, boundaryArray Y c hY hc 4 g' l = boundaryArray Y c hY hc 4 f k)
  rcases hlength with h3 | h4
  · left
    let t := D.vertex (j + 1 + 1)
    have hturn := D.strict_turn hirr j
    have houtside : inner ℝ (crossVec (Y (C.vertex i)) (Y (C.vertex (i + 1)))) (Y t) < 0 := by
      rw [hbase, htip, crossVec_swap, inner_neg_left] at hturn
      change 0 < -inner ℝ (crossVec (Y (C.vertex i)) (Y (C.vertex (i + 1)))) (Y t) at hturn
      linarith
    refine ⟨t, ?_, ?_, ?_⟩
    · intro l heq
      have hl := C.edge_vertex_nonneg (hsupport C) i (Fin.cast b.property.symm l)
      change 0 ≤ inner ℝ (crossVec (Y (C.vertex i)) (Y (C.vertex (i + 1))))
        (Y (boundaryArray Y c hY hc 4 f l)) at hl
      rw [← heq] at hl
      linarith
    · rw [hk, ← htip]
      exact D.contact (j + 1)
    · rw [hknext, ← hbase]
      apply D.triangle_contacts h3
      intro h
      have ht := D.strict_turn hirr j
      rw [← h, crossVec_inner_left] at ht
      exact lt_irrefl 0 ht
  · right
    let b' : BoundaryOfLength Y c hY hc 4 := ⟨g, h4⟩
    let f' := (Fintype.equivFin (BoundaryOfLength Y c hY hc 4)) b'
    refine ⟨f', ?_, Fin.cast h4 (j + 1), ?_⟩
    · intro heq
      have hb : b' = b := by
        have h := congrArg (Fintype.equivFin (BoundaryOfLength Y c hY hc 4)).symm heq
        simpa only [f', Equiv.symm_apply_apply] using h
      exact hgf (congrArg Subtype.val hb)
    · rw [hk]
      change boundaryArray Y c hY hc 4 ((Fintype.equivFin (BoundaryOfLength Y c hY hc 4)) b')
        (Fin.cast h4 (j + 1)) = _
      exact (boundaryArray_ofLength Y c hY hc 4 b' (Fin.cast h4 (j+1))).trans htip

#print axioms tiling_data_boundary_adjacency
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_rhombus_excess_lower.N_angle_interval =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem rhombus_excess_lower_angle_interval {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (f : Fin D.quadCount) (j : Fin 4) :
    D.angle f j ∈ Set.Ioo D.alpha (2 * D.alpha) ∧
      D.excess f = rhombusArea (1/c) (D.angle f j) :=
  D.corner_geometry hY hc f j

#print axioms rhombus_excess_lower_angle_interval

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_rhombus_excess_lower.N_endpoint_value =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem rhombus_excess_lower_endpoint_value {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    rhombusArea (1/c) D.alpha = 2 * (3 * D.alpha - Real.pi) ∧
      rhombusArea (1/c) (2 * D.alpha) = 2 * (3 * D.alpha - Real.pi) := by
  have hd : 0 < 1+c := by linarith [hc.1]
  have hr : c/(1+c) ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · exact (by norm_num : (-1:ℝ) ≤ 0).trans (div_nonneg hc.1.le hd.le)
    · exact (div_le_one hd).mpr (by linarith)
  apply rhombusArea_endpoints c D.alpha hc.1 (equilateral_angle_Ioo c hc)
  exact Real.cos_arccos hr.1 hr.2

#print axioms rhombus_excess_lower_endpoint_value

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_rhombus_excess_lower.N_one_face_lower =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem rhombus_excess_lower_one_face_lower {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (f : Fin D.quadCount) :
    2 * D.triangleExcess ≤ D.excess f := by
  have hα := equilateral_angle_Ioo c hc
  have hgeom := rhombus_excess_lower_angle_interval D hY hc f 0
  have hend := rhombus_excess_lower_endpoint_value D hc
  rw [hgeom.2]
  exact Blueprint.TailEulerArithmetic.concave_endpoint_lower (by dsimp [ContactTilingData.alpha]; linarith [hα.1])
    (rhombusArea_strictConcave_equilateral_interval c D.alpha hc hα).concaveOn
    hend.1 hend.2 ⟨hgeom.1.1.le,hgeom.1.2.le⟩

#print axioms rhombus_excess_lower_one_face_lower

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_rhombus_excess_lower.N_summed_excess =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem rhombus_excess_lower_summed_excess {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (D.quadCount : ℝ) * D.triangleExcess ≤ D.quadTotal := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun f _ => rhombus_excess_lower_one_face_lower D hY hc f)
  simpa [ContactTilingData.quadTotal, mul_assoc, mul_left_comm, mul_comm] using h

#print axioms rhombus_excess_lower_summed_excess

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_gauge.N_compact_action =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

/-- The same closed bounded operator model as upstream OrbitClosure, with no
unrelated eventual-large-s theorem imported. -/
def gaugeOrthogonalOperators : Set (Point →L[ℝ] Point) := {T | ∀ x, ‖T x‖=‖x‖}

abbrev gaugePermutationTopology : TopologicalSpace (Equiv.Perm (Fin 8)) := ⊥
attribute [local instance] gaugePermutationTopology
local instance : DiscreteTopology (Equiv.Perm (Fin 8)) := ⟨rfl⟩

abbrev GaugeAction := (Point →L[ℝ] Point) × Equiv.Perm (Fin 8)
def gaugeActions : Set GaugeAction := gaugeOrthogonalOperators ×ˢ Set.univ

def gaugeOrthogonalEquiv (T : Point →L[ℝ] Point) (hT : T∈gaugeOrthogonalOperators) :
    Point ≃ₗᵢ[ℝ] Point :=
  let f : Point →ₗᵢ[ℝ] Point := {toLinearMap := T.toLinearMap,norm_map' := hT}
  LinearIsometryEquiv.ofSurjective f (LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective)

@[simp] theorem gaugeOrthogonalEquiv_apply (T : Point →L[ℝ] Point)
    (hT : T∈gaugeOrthogonalOperators) (x : Point) : gaugeOrthogonalEquiv T hT x=T x := rfl

theorem gaugeOrthogonalOperators_isClosed : IsClosed gaugeOrthogonalOperators := by
  have he : gaugeOrthogonalOperators=⋂x : Point,{T : Point →L[ℝ] Point | ‖T x‖=‖x‖} := by
    ext T; simp [gaugeOrthogonalOperators]
  rw [he]
  apply isClosed_iInter
  intro x
  apply isClosed_eq <;> fun_prop

theorem gaugeOrthogonalOperators_isCompact : IsCompact gaugeOrthogonalOperators := by
  apply (isCompact_closedBall (0 : Point →L[ℝ] Point) 1).of_isClosed_subset gaugeOrthogonalOperators_isClosed
  intro T hT
  rw [Metric.mem_closedBall,dist_zero_right]
  apply T.opNorm_le_bound (by norm_num)
  intro x
  rw [hT x,one_mul]

theorem product_gauge_compact_action : IsCompact gaugeActions :=
  gaugeOrthogonalOperators_isCompact.prod isCompact_univ

theorem gaugeActions_nonempty : gaugeActions.Nonempty :=
  ⟨(ContinuousLinearMap.id ℝ Point,Equiv.refl _),(fun _ => rfl),Set.mem_univ _⟩

def alignedConfiguration (Y : Fin 8 → Point) (a : GaugeAction) (i : Fin 8) : Point := a.1 (Y (a.2 i))
def gaugeProduct (Y : Fin 8 → Point) (a : GaugeAction) : ℝ :=
  ∏i,max (inner ℝ (packingReference i) (alignedConfiguration Y a i)) 0

def gaugeChordSquare (Y : Fin 8 → Point) (a : GaugeAction) : ℝ :=
  ∑i,‖alignedConfiguration Y a i-packingReference i‖^2

def productGauge (Y : Fin 8 → Point) : ℝ := sSup (gaugeProduct Y '' gaugeActions)
def chordOrbitSquare (Y : Fin 8 → Point) : ℝ := sInf (gaugeChordSquare Y '' gaugeActions)

theorem alignedConfiguration_continuous (i : Fin 8) :
    Continuous (fun p : (Fin 8 → Point) × GaugeAction => alignedConfiguration p.1 p.2 i) := by
  unfold alignedConfiguration
  apply Continuous.clm_apply
  · fun_prop
  · rw [continuous_iff_continuousAt]
    intro p
    have hc : Continuous (fun p : (Fin 8 → Point) × GaugeAction => p.2.2) := by fun_prop
    have he : ∀ᶠ z in nhds p,z.2.2=p.2.2 :=
      hc.continuousAt.eventually (isOpen_discrete _ |>.mem_nhds (Set.mem_singleton p.2.2))
    apply ((continuous_apply (p.2.2 i)).comp continuous_fst).continuousAt.congr_of_eventuallyEq
    filter_upwards [he] with z hz
    rw [hz]
    rfl

theorem gaugeProduct_continuous :
    Continuous (fun p : (Fin 8 → Point) × GaugeAction => gaugeProduct p.1 p.2) := by
  unfold gaugeProduct
  apply continuous_finsetProd
  intro i _
  exact (continuous_const.inner (alignedConfiguration_continuous i)).max continuous_const

theorem gaugeChordSquare_continuous :
    Continuous (fun p : (Fin 8 → Point) × GaugeAction => gaugeChordSquare p.1 p.2) := by
  unfold gaugeChordSquare
  apply continuous_finsetSum
  intro i _
  exact ((alignedConfiguration_continuous i).sub continuous_const).norm.pow 2

#print axioms product_gauge_compact_action
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_gauge.N_attained_extrema =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] gaugePermutationTopology
local instance : DiscreteTopology (Equiv.Perm (Fin 8)) := ⟨rfl⟩

theorem product_gauge_attained_extrema (Y : Fin 8 → Point) :
    (∃a∈gaugeActions,productGauge Y=gaugeProduct Y a ∧ ∀b∈gaugeActions,gaugeProduct Y b≤gaugeProduct Y a) ∧
    (∃a∈gaugeActions,chordOrbitSquare Y=gaugeChordSquare Y a ∧ ∀b∈gaugeActions,gaugeChordSquare Y a≤gaugeChordSquare Y b) := by
  constructor
  · exact product_gauge_compact_action.exists_sSup_image_eq_and_ge gaugeActions_nonempty
      (gaugeProduct_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  · exact product_gauge_compact_action.exists_sInf_image_eq_and_le gaugeActions_nonempty
      (gaugeChordSquare_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn

theorem gaugeProduct_le_productGauge (Y : Fin 8 → Point) (a : GaugeAction) (ha : a∈gaugeActions) :
    gaugeProduct Y a≤productGauge Y := by
  obtain ⟨b,hb,he,hm⟩ := (product_gauge_attained_extrema Y).1
  rw [he]
  exact hm a ha

theorem chordOrbitSquare_le_gaugeChordSquare (Y : Fin 8 → Point) (a : GaugeAction) (ha : a∈gaugeActions) :
    chordOrbitSquare Y≤gaugeChordSquare Y a := by
  obtain ⟨b,hb,he,hm⟩ := (product_gauge_attained_extrema Y).2
  rw [he]
  exact hm a ha

#print axioms product_gauge_attained_extrema
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_gauge.N_continuous_extrema =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] gaugePermutationTopology
local instance : DiscreteTopology (Equiv.Perm (Fin 8)) := ⟨rfl⟩

theorem product_gauge_continuous_extrema : Continuous productGauge ∧ Continuous chordOrbitSquare :=
  ⟨product_gauge_compact_action.continuous_sSup gaugeProduct_continuous,
   product_gauge_compact_action.continuous_sInf gaugeChordSquare_continuous⟩

#print axioms product_gauge_continuous_extrema
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_gauge.N_orbit =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem gauge_congruent_symm {Y Z : Fin 8 → Point} (h : Congruent Y Z) : Congruent Z Y := by
  obtain ⟨U,σ,h⟩ := h
  refine ⟨U.symm,σ.symm,fun i => ?_⟩
  rw [h (σ.symm i),Equiv.apply_symm_apply,U.symm_apply_apply]

theorem gauge_congruent_trans {Y Z W : Fin 8 → Point}
    (h : Congruent Y Z) (h' : Congruent Z W) : Congruent Y W := by
  obtain ⟨U,σ,h⟩ := h
  obtain ⟨V,τ,h'⟩ := h'
  exact ⟨V.trans U,σ.trans τ,fun i => (h i).trans (congrArg U (h' (σ i)))⟩

theorem alignedConfiguration_range (Y : Fin 8 → Point) :
    alignedConfiguration Y '' gaugeActions={Z | Congruent Z Y} := by
  ext Z
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨gaugeOrthogonalEquiv a.1 ha.1,a.2,fun _ => rfl⟩
  · rintro ⟨U,σ,h⟩
    exact ⟨(U.toLinearIsometry.toContinuousLinearMap,σ),⟨U.norm_map,Set.mem_univ _⟩,funext (fun i => (h i).symm)⟩

theorem congruence_orbit_eq {Y Z : Fin 8 → Point} (h : Congruent Y Z) :
    {W | Congruent W Y}={W | Congruent W Z} := by
  ext W
  exact ⟨fun h' => gauge_congruent_trans h' h,fun h' => gauge_congruent_trans h' (gauge_congruent_symm h)⟩

theorem gaugeProduct_image_eq (Y : Fin 8 → Point) :
    gaugeProduct Y '' gaugeActions=
      (fun Z : Fin 8 → Point => ∏i,max (inner ℝ (packingReference i) (Z i)) 0) '' {Z | Congruent Z Y} := by
  rw [←alignedConfiguration_range Y,Set.image_image]
  rfl

theorem gaugeChordSquare_image_eq (Y : Fin 8 → Point) :
    gaugeChordSquare Y '' gaugeActions=
      (fun Z : Fin 8 → Point => ∑i,‖Z i-packingReference i‖^2) '' {Z | Congruent Z Y} := by
  rw [←alignedConfiguration_range Y,Set.image_image]
  rfl

theorem gauges_congruence_invariant {Y Z : Fin 8 → Point} (h : Congruent Y Z) :
    productGauge Y=productGauge Z ∧ chordOrbitSquare Y=chordOrbitSquare Z := by
  unfold productGauge chordOrbitSquare
  rw [gaugeProduct_image_eq,gaugeProduct_image_eq,gaugeChordSquare_image_eq,gaugeChordSquare_image_eq,congruence_orbit_eq h]
  exact ⟨rfl,rfl⟩

#print axioms gauges_congruence_invariant
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_gauge.N_invariant_and_one =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem alignedConfiguration_norm (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (a : GaugeAction) (ha : a∈gaugeActions) (i : Fin 8) : ‖alignedConfiguration Y a i‖=1 :=
  (ha.1 _).trans (hY _)

theorem gauge_factor_bounds (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (a : GaugeAction) (ha : a∈gaugeActions) (i : Fin 8) :
    0≤ max (inner ℝ (packingReference i) (alignedConfiguration Y a i)) 0 ∧
    max (inner ℝ (packingReference i) (alignedConfiguration Y a i)) 0≤1 := by
  refine ⟨le_max_right _ _,max_le ?_ (by norm_num)⟩
  have hh := real_inner_le_norm (packingReference i) (alignedConfiguration Y a i)
  simpa only [packingReference_norm,alignedConfiguration_norm Y hY a ha,one_mul] using hh

theorem productGauge_bounds (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1) :
    0≤productGauge Y ∧ productGauge Y≤1 := by
  obtain ⟨a,ha,he,hm⟩ := (product_gauge_attained_extrema Y).1
  rw [he]
  exact ⟨Finset.prod_nonneg (fun i _ => (gauge_factor_bounds Y hY a ha i).1),
    Finset.prod_le_one (fun i _ => (gauge_factor_bounds Y hY a ha i).1)
      (fun i _ => (gauge_factor_bounds Y hY a ha i).2)⟩

theorem gaugeProduct_le_factor (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (a : GaugeAction) (ha : a∈gaugeActions) (i : Fin 8) :
    gaugeProduct Y a≤ max (inner ℝ (packingReference i) (alignedConfiguration Y a i)) 0 := by
  simpa only [gaugeProduct,Finset.prod_singleton] using Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ ({i} : Finset (Fin 8)))
    (fun j _ => (gauge_factor_bounds Y hY a ha j).1)
    (fun j _ _ => (gauge_factor_bounds Y hY a ha j).2)

theorem productGauge_eq_one_iff (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1) :
    productGauge Y=1 ↔ Congruent Y packingReference := by
  constructor
  · intro he
    obtain ⟨a,ha,hprod,hm⟩ := (product_gauge_attained_extrema Y).1
    have halign : alignedConfiguration Y a=packingReference := by
      funext i
      have hfac : max (inner ℝ (packingReference i) (alignedConfiguration Y a i)) 0=1 :=
        le_antisymm (gauge_factor_bounds Y hY a ha i).2
          (by simpa only [←hprod,he] using gaugeProduct_le_factor Y hY a ha i)
      have hpos : 0 < inner ℝ (packingReference i) (alignedConfiguration Y a i) := by
        by_contra hn
        rw [max_eq_right (le_of_not_gt hn)] at hfac
        norm_num at hfac
      rw [max_eq_left hpos.le] at hfac
      have hd := norm_sub_sq_real (packingReference i) (alignedConfiguration Y a i)
      rw [packingReference_norm,alignedConfiguration_norm Y hY a ha,hfac] at hd
      have hn : ‖packingReference i-alignedConfiguration Y a i‖=0 := by nlinarith [norm_nonneg (packingReference i-alignedConfiguration Y a i)]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
    apply gauge_congruent_symm
    change packingReference∈{Z | Congruent Z Y}
    rw [←alignedConfiguration_range Y]
    exact ⟨a,ha,halign⟩
  · intro h
    have hp : packingReference∈alignedConfiguration Y '' gaugeActions := by
      rw [alignedConfiguration_range]
      exact gauge_congruent_symm h
    obtain ⟨a,ha,he⟩ := hp
    have hone : gaugeProduct Y a=1 := by
      unfold gaugeProduct
      simp only [he,real_inner_self_eq_norm_sq,packingReference_norm,one_pow,max_eq_left (show (0:ℝ)≤1 by norm_num),Finset.prod_const_one]
    exact le_antisymm (productGauge_bounds Y hY).2 (hone ▸ gaugeProduct_le_productGauge Y a ha)

theorem product_gauge_invariant_and_one (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1) :
    (∀Z,Congruent Y Z → productGauge Y=productGauge Z ∧ chordOrbitSquare Y=chordOrbitSquare Z) ∧
    0≤productGauge Y ∧ productGauge Y≤1 ∧ (productGauge Y=1 ↔ Congruent Y packingReference) :=
  ⟨fun _ h => gauges_congruence_invariant h,(productGauge_bounds Y hY).1,
    (productGauge_bounds Y hY).2,productGauge_eq_one_iff Y hY⟩

#print axioms product_gauge_invariant_and_one
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_gauge.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem gauge_productObjective (Y : Fin 8 → Point) (a : GaugeAction) (ha : a∈gaugeActions) :
    gaugeProduct Y a=productObjective Y (gaugeOrthogonalEquiv a.1 ha.1) a.2 := rfl

theorem product_gauge_assemble (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1) :
    Continuous productGauge ∧ Continuous chordOrbitSquare ∧
    (∀Z,Congruent Y Z → productGauge Y=productGauge Z ∧ chordOrbitSquare Y=chordOrbitSquare Z) ∧
    0≤productGauge Y ∧ productGauge Y≤1 ∧ (productGauge Y=1 ↔ Congruent Y packingReference) ∧
    (∃(U : Point ≃ₗᵢ[ℝ] Point)(σ : Equiv.Perm (Fin 8)),
      productGauge Y=productObjective Y U σ ∧ ∀(V : Point ≃ₗᵢ[ℝ] Point)(τ : Equiv.Perm (Fin 8)),
        productObjective Y V τ≤productObjective Y U σ) ∧
    (∃(U : Point ≃ₗᵢ[ℝ] Point)(σ : Equiv.Perm (Fin 8)),
      chordOrbitSquare Y=(∑i,‖U (Y (σ i))-packingReference i‖^2) ∧
      ∀(V : Point ≃ₗᵢ[ℝ] Point)(τ : Equiv.Perm (Fin 8)),
        (∑i,‖U (Y (σ i))-packingReference i‖^2)≤(∑i,‖V (Y (τ i))-packingReference i‖^2)) := by
  obtain ⟨hg,hlo,hup,hone⟩ := product_gauge_invariant_and_one Y hY
  refine ⟨product_gauge_continuous_extrema.1,product_gauge_continuous_extrema.2,hg,hlo,hup,hone,?_,?_⟩
  · obtain ⟨a,ha,he,hm⟩ := (product_gauge_attained_extrema Y).1
    refine ⟨gaugeOrthogonalEquiv a.1 ha.1,a.2,he,fun V τ => ?_⟩
    exact hm (V.toLinearIsometry.toContinuousLinearMap,τ) ⟨V.norm_map,Set.mem_univ _⟩
  · obtain ⟨a,ha,he,hm⟩ := (product_gauge_attained_extrema Y).2
    refine ⟨gaugeOrthogonalEquiv a.1 ha.1,a.2,he,fun V τ => ?_⟩
    exact hm (V.toLinearIsometry.toContinuousLinearMap,τ) ⟨V.norm_map,Set.mem_univ _⟩

#print axioms product_gauge_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_slice.N_positive_factors =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def productFactor (Y : Fin 8 → Point) (i : Fin 8) : ℝ := inner ℝ (packingReference i) (Y i)
def gnomonicTangent (Y : Fin 8 → Point) (i : Fin 8) : Point :=
  (productFactor Y i)⁻¹ • Y i-packingReference i

def IsProductAligned (Y : Fin 8 → Point) : Prop :=
  ∀a∈gaugeActions,gaugeProduct Y a≤∏i,max (productFactor Y i) 0

theorem productGauge_aligned_value (Y : Fin 8 → Point) (hal : IsProductAligned Y) :
    productGauge Y=∏i,max (productFactor Y i) 0 := by
  obtain ⟨a,ha,he,hm⟩ := (product_gauge_attained_extrema Y).1
  apply le_antisymm
  · rw [he];exact hal a ha
  · exact gaugeProduct_le_productGauge Y (ContinuousLinearMap.id ℝ Point,Equiv.refl _)
      ⟨fun _ => rfl,Set.mem_univ _⟩

theorem product_positive_factors (Y : Fin 8 → Point)
    (hp : 0<∏i,max (productFactor Y i) 0) : ∀i,0<productFactor Y i := by
  intro i
  by_contra hn
  have hz : max (productFactor Y i) 0=0 := max_eq_right (le_of_not_gt hn)
  have hzprod : (∏j,max (productFactor Y j) 0)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz
  linarith

theorem gnomonicTangent_orthogonal (Y : Fin 8 → Point) (i : Fin 8) (hi : 0<productFactor Y i) :
    inner ℝ (packingReference i) (gnomonicTangent Y i)=0 := by
  simp only [gnomonicTangent,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,packingReference_norm,one_pow]
  change (productFactor Y i)⁻¹*productFactor Y i-1=0
  rw [inv_mul_cancel₀ hi.ne',sub_self]

theorem product_slice_positive_factors (Y : Fin 8 → Point)
    (hal : IsProductAligned Y) (hp : 0<productGauge Y) :
    ∀i,0<productFactor Y i ∧ inner ℝ (packingReference i) (gnomonicTangent Y i)=0 := by
  rw [productGauge_aligned_value Y hal] at hp
  intro i
  have hi := product_positive_factors Y hp i
  exact ⟨hi,gnomonicTangent_orthogonal Y i hi⟩

#print axioms product_slice_positive_factors
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_slice.N_gnomonic_inverse =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem gnomonic_inverse (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1) (i : Fin 8)
    (hi : 0<productFactor Y i) :
    productFactor Y i=1/√(1+‖gnomonicTangent Y i‖^2) ∧
    Y i=(√(1+‖gnomonicTangent Y i‖^2))⁻¹ • (packingReference i+gnomonicTangent Y i) := by
  have hv : packingReference i+gnomonicTangent Y i=(productFactor Y i)⁻¹ • Y i := by
    unfold gnomonicTangent
    abel
  have hn : ‖packingReference i+gnomonicTangent Y i‖=(productFactor Y i)⁻¹ := by
    rw [hv,norm_smul,hY i,mul_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hi)]
  have hs : (productFactor Y i)⁻¹^2=1+‖gnomonicTangent Y i‖^2 := by
    have hh := norm_add_sq_real (packingReference i) (gnomonicTangent Y i)
    rw [hn,packingReference_norm,gnomonicTangent_orthogonal Y i hi] at hh
    simpa using hh
  have hsqrt : √(1+‖gnomonicTangent Y i‖^2)=(productFactor Y i)⁻¹ := by
    rw [←hs,Real.sqrt_sq (inv_nonneg.mpr hi.le)]
  constructor
  · rw [hsqrt,one_div,inv_inv]
  · rw [hsqrt,inv_inv,hv,smul_smul,mul_inv_cancel₀ hi.ne',one_smul]








end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_gauge.N_axis_rotation =====================
section


noncomputable section
open Real SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def axisRotate (k : Fin 3) (t : ℝ) (x : Point) : Point :=
  ![!₂[x 0,cos t*x 1-sin t*x 2,sin t*x 1+cos t*x 2],
    !₂[cos t*x 0+sin t*x 2,x 1,-sin t*x 0+cos t*x 2],
    !₂[cos t*x 0-sin t*x 1,sin t*x 0+cos t*x 1,x 2]] k

def axisRotationLinear (k : Fin 3) (t : ℝ) : Point →ₗ[ℝ] Point where
  toFun := axisRotate k t
  map_add' x y := by ext j; fin_cases k <;> fin_cases j <;> simp [axisRotate] <;> ring
  map_smul' a x := by ext j; fin_cases k <;> fin_cases j <;> simp [axisRotate] <;> ring

theorem axisRotate_norm (k : Fin 3) (t : ℝ) (x : Point) : ‖axisRotate k t x‖=‖x‖ := by
  have h : inner ℝ (axisRotate k t x) (axisRotate k t x)=inner ℝ x x := by
    have ht := sin_sq_add_cos_sq t
    simp only [inner_coordinate_sum]
    fin_cases k <;> simp [axisRotate,Fin.sum_univ_succ]
    · linear_combination (x 1)^2*ht+(x 2)^2*ht
    · linear_combination (x 0)^2*ht+(x 2)^2*ht
    · linear_combination (x 0)^2*ht+(x 1)^2*ht
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (axisRotate k t x),norm_nonneg x]

def axisRotationIsometry (k : Fin 3) (t : ℝ) : Point →ₗᵢ[ℝ] Point where
  toLinearMap := axisRotationLinear k t
  norm_map' := axisRotate_norm k t

def axisRotationOperator (k : Fin 3) (t : ℝ) : Point →L[ℝ] Point :=
  (axisRotationIsometry k t).toContinuousLinearMap

@[simp] theorem axisRotationOperator_apply (k : Fin 3) (t : ℝ) (x : Point) :
    axisRotationOperator k t x=axisRotate k t x := rfl

theorem axisRotationOperator_mem (k : Fin 3) (t : ℝ) : axisRotationOperator k t∈gaugeOrthogonalOperators :=
  axisRotate_norm k t

@[simp] theorem axisRotate_zero (k : Fin 3) (x : Point) : axisRotate k 0 x=x := by
  ext j
  fin_cases k <;> fin_cases j <;> simp [axisRotate]

theorem axisRotate_inner_hasDerivAt (k : Fin 3) (x y : Point) :
    HasDerivAt (fun t : ℝ => inner ℝ x (axisRotate k t y)) (-(crossVec x y) k) 0 := by
  have hc := (hasDerivAt_cos (0:ℝ))
  have hs := (hasDerivAt_sin (0:ℝ))
  simp only [inner_coordinate_sum,Fin.sum_univ_three]
  fin_cases k
  · change HasDerivAt (fun t => x 0*y 0+x 1*(cos t*y 1-sin t*y 2)+x 2*(sin t*y 1+cos t*y 2))
      (-(x 1*y 2-x 2*y 1)) 0
    convert! ((hasDerivAt_const (0:ℝ) (x 0*y 0)).add
      (((hc.mul_const (y 1)).sub (hs.mul_const (y 2))).const_mul (x 1))).add
      (((hs.mul_const (y 1)).add (hc.mul_const (y 2))).const_mul (x 2)) using 1 <;>
      simp [crossVec] <;> (try rfl) <;> (try funext t) <;> ring
  · change HasDerivAt (fun t => x 0*(cos t*y 0+sin t*y 2)+x 1*y 1+x 2*(-sin t*y 0+cos t*y 2))
      (-(x 2*y 0-x 0*y 2)) 0
    convert! ((((hc.mul_const (y 0)).add (hs.mul_const (y 2))).const_mul (x 0)).add
      (hasDerivAt_const (0:ℝ) (x 1*y 1))).add
      ((((hs.neg).mul_const (y 0)).add (hc.mul_const (y 2))).const_mul (x 2)) using 1 <;>
      simp [crossVec] <;> (try rfl) <;> (try funext t) <;> ring
  · change HasDerivAt (fun t => x 0*(cos t*y 0-sin t*y 1)+x 1*(sin t*y 0+cos t*y 1)+x 2*y 2)
      (-(x 0*y 1-x 1*y 0)) 0
    convert! ((((hc.mul_const (y 0)).sub (hs.mul_const (y 1))).const_mul (x 0)).add
      (((hs.mul_const (y 0)).add (hc.mul_const (y 1))).const_mul (x 1))).add
      (hasDerivAt_const (0:ℝ) (x 2*y 2)) using 1 <;>
      simp [crossVec] <;> (try rfl) <;> (try funext t) <;> ring

#print axioms axisRotate_inner_hasDerivAt
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_gauge.N_chord_stationarity =====================
section


noncomputable section
open SquareAntiprismVerification Filter
namespace Blueprint.Thomson.Tail.Implementation

def gaugeActionCompose (a b : GaugeAction) : GaugeAction := (a.1.comp b.1,a.2.trans b.2)

theorem gaugeActionCompose_mem (a b : GaugeAction) (ha : a∈gaugeActions) (hb : b∈gaugeActions) :
    gaugeActionCompose a b∈gaugeActions :=
  ⟨fun x => (ha.1 (b.1 x)).trans (hb.1 x),Set.mem_univ _⟩

theorem alignedConfiguration_comp (Y : Fin 8 → Point) (a b : GaugeAction) :
    alignedConfiguration (alignedConfiguration Y b) a=alignedConfiguration Y (gaugeActionCompose a b) := rfl

def IsChordAligned (Y : Fin 8 → Point) : Prop :=
  ∀a∈gaugeActions,chordSquare Y≤gaugeChordSquare Y a

theorem attained_chord_alignment (Y : Fin 8 → Point) (a : GaugeAction) (ha : a∈gaugeActions)
    (hmin : ∀b∈gaugeActions,gaugeChordSquare Y a≤gaugeChordSquare Y b) :
    IsChordAligned (alignedConfiguration Y a) := by
  intro b hb
  exact hmin (gaugeActionCompose b a) (gaugeActionCompose_mem b a hb ha)

theorem chordSquare_correlation (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1) :
    chordSquare Y=16-2*∑i,inner ℝ (packingReference i) (Y i) := by
  unfold chordSquare
  calc
    _=∑i,(2-2*inner ℝ (packingReference i) (Y i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sub_sq_real,hY i,packingReference_norm i,real_inner_comm]
      ring
    _=16-2*∑i,inner ℝ (packingReference i) (Y i) := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum]
      norm_num

theorem chord_alignment_cross_zero (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hmin : IsChordAligned Y) : (∑i,crossVec (packingReference i) (Y i))=0 := by
  ext k
  let f : ℝ → ℝ := fun t => ∑i,inner ℝ (packingReference i) (axisRotate k t (Y i))
  have hf : HasDerivAt f (∑i,-(crossVec (packingReference i) (Y i)) k) 0 :=
    HasDerivAt.fun_sum (fun i _ => axisRotate_inner_hasDerivAt k (packingReference i) (Y i))
  have hmax : IsLocalMax f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have hm := hmin (axisRotationOperator k t,Equiv.refl _) ⟨axisRotationOperator_mem k t,Set.mem_univ _⟩
    change chordSquare Y≤chordSquare (fun i => axisRotate k t (Y i)) at hm
    rw [chordSquare_correlation Y hY,chordSquare_correlation _ (fun i => (axisRotate_norm k t (Y i)).trans (hY i))] at hm
    change f t≤f 0
    have h0 : f 0=∑i,inner ℝ (packingReference i) (Y i) := by simp [f]
    rw [h0]
    linarith
  have hz := hmax.hasDerivAt_eq_zero hf
  simpa only [Finset.sum_neg_distrib,neg_eq_zero,WithLp.ofLp_sum,Finset.sum_apply,PiLp.zero_apply] using hz

theorem chord_alignment_exists (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1) :
    ∃(U : Point ≃ₗᵢ[ℝ] Point)(σ : Equiv.Perm (Fin 8)),
      let Z : Fin 8 → Point := fun i => U (Y (σ i))
      (∀i,‖Z i‖=1) ∧ chordSquare Z=chordOrbitSquare Y ∧ IsChordAligned Z ∧
      (∑i,crossVec (packingReference i) (Z i))=0 := by
  obtain ⟨a,ha,he,hm⟩ := (product_gauge_attained_extrema Y).2
  have hn := alignedConfiguration_norm Y hY a ha
  have hal := attained_chord_alignment Y a ha hm
  exact ⟨gaugeOrthogonalEquiv a.1 ha.1,a.2,hn,he.symm,hal,chord_alignment_cross_zero _ hn hal⟩

#print axioms chord_alignment_exists
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_slice.N_slice_stationarity =====================
section


noncomputable section
open Real SquareAntiprismVerification Filter
namespace Blueprint.Thomson.Tail.Implementation

theorem gnomonic_cross (Y : Fin 8 → Point) (i : Fin 8) :
    crossVec (packingReference i) (gnomonicTangent Y i)=
      (productFactor Y i)⁻¹ • crossVec (packingReference i) (Y i) := by
  ext k
  fin_cases k <;> simp [crossVec,gnomonicTangent] <;> ring

theorem product_slice_slice_stationarity (Y : Fin 8 → Point)
    (hal : IsProductAligned Y) (hp : 0<productGauge Y) :
    (∑i,crossVec (packingReference i) (gnomonicTangent Y i))=0 := by
  have hsi (i : Fin 8) : 0<productFactor Y i := (product_slice_positive_factors Y hal hp i).1
  ext k
  let g : Fin 8 → ℝ → ℝ := fun i t => inner ℝ (packingReference i) (axisRotate k t (Y i))
  have hg0 (i : Fin 8) : g i 0=productFactor Y i := by simp [g,productFactor]
  have hd (i : Fin 8) : HasDerivAt (g i) (-(crossVec (packingReference i) (Y i)) k) 0 :=
    axisRotate_inner_hasDerivAt k (packingReference i) (Y i)
  have he : ∀ᶠt in nhds (0:ℝ),∀i,0<g i t := by
    apply Filter.eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt (hd i).continuousAt (by rw [hg0];exact hsi i)
  let f : ℝ → ℝ := fun t => ∑i,log (g i t)
  have hf : HasDerivAt f (∑i,-(crossVec (packingReference i) (Y i)) k/productFactor Y i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [hg0] using (hd i).log (by rw [hg0];exact (hsi i).ne')
  have hmax : IsLocalMax f 0 := by
    filter_upwards [he] with t ht
    have hm := hal (axisRotationOperator k t,Equiv.refl _) ⟨axisRotationOperator_mem k t,Set.mem_univ _⟩
    have hleft : gaugeProduct Y (axisRotationOperator k t,Equiv.refl _) =∏i,g i t := by
      apply Finset.prod_congr rfl
      intro i _
      exact max_eq_left (ht i).le
    have hright : (∏i,max (productFactor Y i) 0)=∏i,g i 0 := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hg0,max_eq_left (hsi i).le]
    rw [hleft,hright] at hm
    change f t≤f 0
    change (∑i,log (g i t))≤∑i,log (g i 0)
    rw [←Real.log_prod (fun i _ => (ht i).ne'),←Real.log_prod (fun i _ => by rw [hg0];exact (hsi i).ne')]
    exact Real.log_le_log (Finset.prod_pos (fun i _ => ht i)) hm
  have hz := hmax.hasDerivAt_eq_zero hf
  have heq : (∑i,-(crossVec (packingReference i) (Y i)) k/productFactor Y i)=
      -(∑i,(crossVec (packingReference i) (gnomonicTangent Y i)) k) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [gnomonic_cross,PiLp.smul_apply]
    simp only [smul_eq_mul]
    ring
  rw [heq,neg_eq_zero] at hz
  simpa only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.zero_apply] using hz

#print axioms product_slice_slice_stationarity
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_product_slice.N_alignment =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem attained_product_alignment (Y : Fin 8 → Point) (a : GaugeAction) (ha : a∈gaugeActions)
    (hmax : ∀b∈gaugeActions,gaugeProduct Y b≤gaugeProduct Y a) :
    IsProductAligned (alignedConfiguration Y a) := by
  intro b hb
  exact hmax (gaugeActionCompose b a) (gaugeActionCompose_mem b a hb ha)

theorem product_alignment_exists (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1) :
    ∃(U : Point ≃ₗᵢ[ℝ] Point)(σ : Equiv.Perm (Fin 8)),
      let Z : Fin 8 → Point := fun i => U (Y (σ i))
      (∀i,‖Z i‖=1) ∧ IsProductAligned Z ∧ productGauge Z=productGauge Y ∧
      productGauge Y=productObjective Y U σ := by
  obtain ⟨a,ha,he,hm⟩ := (product_gauge_attained_extrema Y).1
  have hc : Congruent (alignedConfiguration Y a) Y :=
    ⟨gaugeOrthogonalEquiv a.1 ha.1,a.2,fun _ => rfl⟩
  exact ⟨gaugeOrthogonalEquiv a.1 ha.1,a.2,alignedConfiguration_norm Y hY a ha,
    attained_product_alignment Y a ha hm,(gauges_congruence_invariant hc).1,he⟩

#print axioms product_alignment_exists
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_polynomials.N_polynomial_model =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def boundaryRho : ℝ := 61/200

def boundaryContactRow (e : ContactIndex) (j : Fin 13) : ℝ :=
  -2*(inner ℝ (packingReference (contactNext e)) (boundaryPhysical j e.1)+
      inner ℝ (packingReference e.1) (boundaryPhysical j (contactNext e)))

def boundaryContactT (e : ContactIndex) (j l : Fin 13) : ℝ :=
  inner ℝ (boundaryPhysical j e.1) (boundaryPhysical l e.1)+
    inner ℝ (boundaryPhysical j (contactNext e)) (boundaryPhysical l (contactNext e))

def boundaryContactM (e : ContactIndex) (j l : Fin 13) : ℝ :=
  packingHeight*boundaryContactT e j l-
    inner ℝ (boundaryPhysical j e.1) (boundaryPhysical l (contactNext e))-
    inner ℝ (boundaryPhysical j (contactNext e)) (boundaryPhysical l e.1)

def boundaryContactPolynomial (e : ContactIndex) (y : Fin 13 → ℝ) : ℝ :=
  gap+boundaryRho*(∑j,boundaryContactRow e j*y j)+
    boundaryRho^2*(∑j,∑l,y j*(boundaryContactM e j l+(gap/2)*boundaryContactT e j l)*y l)

def boundaryDisplacement (y : Fin 13 → ℝ) (i : Fin 8) : Point :=
  boundaryRho • tangentVector (boundarySynthesis y) i

theorem boundaryDisplacement_expansion (y : Fin 13 → ℝ) (i : Fin 8) :
    boundaryDisplacement y i=boundaryRho • (∑j,y j • boundaryPhysical j i) := by
  rw [boundaryDisplacement,boundarySynthesis_tangent]

theorem boundaryDisplacement_dot (y : Fin 13 → ℝ) (i k : Fin 8) :
    inner ℝ (boundaryDisplacement y i) (boundaryDisplacement y k)=
      boundaryRho^2*(∑j,∑l,y j*inner ℝ (boundaryPhysical j i) (boundaryPhysical l k)*y l) := by
  rw [boundaryDisplacement_expansion,boundaryDisplacement_expansion]
  simp only [inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial]
  have hh : inner ℝ (∑j,y j • boundaryPhysical j i) (∑l,y l • boundaryPhysical l k)=
      ∑j,∑l,y j*inner ℝ (boundaryPhysical j i) (boundaryPhysical l k)*y l := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    simp only [inner_smul_left,starRingEnd_apply,star_trivial,inner_sum,inner_smul_right,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hh]
  ring

set_option maxHeartbeats 2000000 in
theorem boundaryContactPolynomial_physical (e : ContactIndex) (y : Fin 13 → ℝ) :
    boundaryContactPolynomial e y=
      gap-2*(inner ℝ (packingReference e.1) (boundaryDisplacement y (contactNext e))+
        inner ℝ (packingReference (contactNext e)) (boundaryDisplacement y e.1))+
      (packingHeight+gap/2)*(‖boundaryDisplacement y e.1‖^2+‖boundaryDisplacement y (contactNext e)‖^2)-
      2*inner ℝ (boundaryDisplacement y e.1) (boundaryDisplacement y (contactNext e)) := by
  have hlin : boundaryRho*(∑j,boundaryContactRow e j*y j)=
      -2*(inner ℝ (packingReference e.1) (boundaryDisplacement y (contactNext e))+
        inner ℝ (packingReference (contactNext e)) (boundaryDisplacement y e.1)) := by
    simp only [boundaryContactRow,boundaryDisplacement_expansion,inner_smul_right,inner_sum,
      mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hquad : boundaryRho^2*(∑j,∑l,y j*(boundaryContactM e j l+(gap/2)*boundaryContactT e j l)*y l)=
      (packingHeight+gap/2)*(‖boundaryDisplacement y e.1‖^2+‖boundaryDisplacement y (contactNext e)‖^2)-
      inner ℝ (boundaryDisplacement y e.1) (boundaryDisplacement y (contactNext e))-
      inner ℝ (boundaryDisplacement y (contactNext e)) (boundaryDisplacement y e.1) := by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,boundaryDisplacement_dot,
      boundaryDisplacement_dot,boundaryDisplacement_dot,boundaryDisplacement_dot]
    simp only [boundaryContactM,boundaryContactT,mul_add,add_mul,mul_sub,sub_mul,
      Finset.mul_sum,Finset.sum_mul]
    simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [boundaryContactPolynomial,hlin,hquad,real_inner_comm (boundaryDisplacement y (contactNext e)) (boundaryDisplacement y e.1)]
  ring

#print axioms boundaryContactPolynomial_physical
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_polynomials.N_sqrt_majorant =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_polynomials_sqrt_majorant (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    √((1+u)*(1+v))≤1+(u+v)/2 := by
  apply (Real.sqrt_le_left (by linarith)).mpr
  nlinarith [sq_nonneg (u-v)]

theorem boundary_sqrt_product_majorant (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    √(1+u)*√(1+v)≤1+(u+v)/2 := by
  rw [←Real.sqrt_mul (by linarith : 0≤1+u)]
  exact boundary_polynomials_sqrt_majorant u v hu hv

#print axioms boundary_polynomials_sqrt_majorant
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_polynomials.N_gnomonic_quadratic =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_gnomonic_quadratic (P Q t v Y Z : Point) (a b : ℝ)
    (hPQ : inner ℝ P Q=a) (hc : 0≤a+b/2)
    (hY : Y=(√(1+‖t‖^2))⁻¹ • (P+t))
    (hZ : Z=(√(1+‖v‖^2))⁻¹ • (Q+v))
    (hbound : inner ℝ Y Z≤a+b/2) :
    0≤b-2*(inner ℝ P v+inner ℝ Q t)+(a+b/2)*(‖t‖^2+‖v‖^2)-2*inner ℝ t v := by
  have ht : 0<√(1+‖t‖^2) := Real.sqrt_pos.mpr (by positivity)
  have hv : 0<√(1+‖v‖^2) := Real.sqrt_pos.mpr (by positivity)
  have he : inner ℝ Y Z*(√(1+‖t‖^2)*√(1+‖v‖^2))=
      a+inner ℝ P v+inner ℝ Q t+inner ℝ t v := by
    rw [hY,hZ]
    simp only [inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial,
      inner_add_left,inner_add_right,hPQ,real_inner_comm t Q]
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_right hbound (mul_nonneg ht.le hv.le)
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (boundary_sqrt_product_majorant (‖t‖^2) (‖v‖^2) (sq_nonneg _) (sq_nonneg _)) hc
  linarith

#print axioms boundary_gnomonic_quadratic
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_polynomials.N_physical_inequalities =====================
section


noncomputable section
open Real
open SquareAntiprismVerification (packingMaxInner inner_le_packingMaxInner)
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_polynomials_physical_inequalities (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hal : IsProductAligned Y) (hg : productGauge Y=239/250)
    (hm : packingMaxInner Y≤packingHeight+33/2000)
    (y : Fin 13 → ℝ) (hy : ∀i,gnomonicTangent Y i=boundaryDisplacement y i) :
    ∀e : ContactIndex,0≤boundaryContactPolynomial e y := by
  have hp : 0<productGauge Y := by rw [hg]; norm_num
  intro e
  have hc : 0≤packingHeight+gap/2 := by
    dsimp [gap]
    linarith [packingHeight_mem_Ioo.1]
  have hPi : inner ℝ (packingReference e.1) (packingReference (contactNext e))=packingHeight :=
    (constants_pair_table.2.2.2.1 e).1
  have hgi := (gnomonic_inverse Y hY e.1 (product_slice_positive_factors Y hal hp e.1).1).2
  have hgj := (gnomonic_inverse Y hY (contactNext e) (product_slice_positive_factors Y hal hp (contactNext e)).1).2
  rw [hy] at hgi hgj
  have hb : inner ℝ (Y e.1) (Y (contactNext e))≤packingHeight+gap/2 := by
    have h := (inner_le_packingMaxInner Y e.1 (contactNext e) (contactNext_ne e)).trans hm
    dsimp [gap]
    linarith [h]
  rw [boundaryContactPolynomial_physical]
  exact boundary_gnomonic_quadratic _ _ _ _ _ _ _ _ hPi hc hgi hgj hb

#print axioms boundary_polynomials_physical_inequalities
end Blueprint.Thomson.Tail.Implementation
end
end
