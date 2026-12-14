import AllS.Units.N_GI.N_product_gauge.All
import Lean_Code.All2
import Mathlib.Combinatorics.SimpleGraph.Finite
import AllS.Units.N_GI.N_contact_taylor.All
import Mathlib.Combinatorics.SimpleGraph.Dart
import Lean_Code.All1
import Lean_Code.All
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Blueprint.All

/-! Amalgamation (`tools/pilot/merge.py`) of 57 modules, in this order:
  AllS.Units.N_GI.N_auxiliary_graphs.N_diagonal_simple
  AllS.Units.N_GI.N_rhombus_angles.N_alternating
  AllS.Units.N_GI.N_rhombus_angles.N_triangle_incidence
  AllS.Units.N_GI.N_rhombus_angles.N_types
  AllS.Units.N_GI.N_rhombus_angles.N_assemble
  AllS.Units.N_GI.N_auxiliary_graphs.N_diagonal_degrees
  AllS.Units.N_GI.N_sphere_euler.N_euler_exact
  AllS.Units.N_GI.N_degree.N_contact_order
  AllS.Units.N_GI.N_degree.N_degree_four
  AllS.Units.N_GI.N_sphere_euler.N_vertex_face_counts
  AllS.Units.N_GI.N_sphere_euler.N_assemble
  AllS.Units.N_GI.N_auxiliary_graphs.N_incidence_identity
  AllS.Units.N_GI.N_auxiliary_graphs.N_shared_triangle_degrees
  AllS.Units.N_GI.N_cube_k2.N_no_high
  AllS.Units.N_GI.N_cube_k2.N_all_quads_contain_u
  AllS.Units.N_GI.N_cube_k2.N_impossible
  AllS.Units.N_GI.N_cubic_quads.N_root_faces
  AllS.Units.N_GI.N_cubic_quads.N_seven_distinct
  AllS.Units.N_GI.N_cubic_quads.N_eighth_vertex
  AllS.Units.N_GI.N_cubic_quads.N_cube_labeling
  AllS.Units.N_GI.N_cubic_quads.N_assemble
  AllS.Units.N_GI.N_cube_k08.N_all_equal
  AllS.Units.N_GI.N_cube_k08.N_delete_matching
  AllS.Units.N_GI.N_cube_k08.N_all_cubic
  AllS.Units.N_GI.N_cube_k08.N_assemble
  AllS.Units.N_GI.N_cube_k4.N_types_fixed
  AllS.Units.N_GI.N_cube_k4.N_quads_alternate
  AllS.Units.N_GI.N_cube_k4.N_matching_s
  AllS.Units.N_GI.N_auxiliary_graphs.N_assemble
  AllS.Units.N_GI.N_cube_k6.N_symmetry
  AllS.Units.N_GI.N_cube_k6.N_disjoint_arithmetic
  AllS.Units.N_GI.N_cube_k6.N_triangle_face_pair
  AllS.Units.N_GI.N_cube_k6.N_disjoint_geometry
  AllS.Units.N_GI.N_cube_k6.N_single_vertex_labeling
  AllS.Units.N_GI.N_cube_k6.N_single_vertex_geometry
  AllS.Units.N_GI.N_cube_k6.N_shared_edge_geometry
  AllS.Units.N_GI.N_matching_delete.N_cyclic_order
  AllS.Units.N_GI.N_matching_delete.N_graph
  AllS.Units.N_GI.N_matching_delete.N_rotation
  AllS.Units.N_GI.N_matching_delete.N_actual_rotation
  AllS.Units.N_GI.N_matching_delete.N_face_data
  AllS.Units.N_GI.N_matching_delete.N_merged_faces
  AllS.Units.N_GI.N_matching_delete.N_unchanged_faces
  AllS.Units.N_GI.N_matching_delete.N_quad_assembly
  AllS.Units.N_GI.N_matching_delete.N_shared_edges
  AllS.Units.N_GI.N_cube_k4.N_cube_after_deletion
  AllS.Units.N_GI.N_cube_k4.N_assemble
  AllS.Units.N_GI.N_cube_k6.N_shared_edge_delete
  AllS.Units.N_FI.N_definitions.N_profile
  AllS.Units.N_FI.N_definitions.N_tags
  AllS.Units.N_FI.N_no_antipodes.N_antipodal_identity
  AllS.Units.N_FI.N_no_antipodes.N_third_vertex
  AllS.Units.N_FI.N_no_antipodes.N_exclude
  AllS.Units.N_FI.N_zero_tensors.N_norm_square_identity
  AllS.Units.N_FI.N_zero_tensors.N_equivalence
  AllS.Units.N_GI.N_nearest_chart.N_orthogonal_slice
  AllS.Units.N_GI.N_nearest_chart.N_assemble
-/

-- ===================== AllS.Units.N_GI.N_auxiliary_graphs.N_diagonal_simple =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

/-- The rank-three Gram identity proves that the two distinct known common
neighbors exhaust the intersection of the two contact circles. -/
theorem common_contact_neighbors_exhaust (a b d e z : Point) (c : ℝ)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hd : ‖d‖=1) (he : ‖e‖=1) (hz : ‖z‖=1)
    (hc : 0<c) (had : a≠d) (hbe : b≠e)
    (hab : inner ℝ a b=c) (hdb : inner ℝ d b=c)
    (hae : inner ℝ a e=c) (hde : inner ℝ d e=c)
    (haz : inner ℝ a z=c) (hdz : inner ℝ d z=c) : z=b ∨ z=e := by
  by_cases hzb : z=b
  · exact Or.inl hzb
  have hbd : inner ℝ b d=c := (real_inner_comm d b).trans hdb
  have hea : inner ℝ e a=c := (real_inner_comm a e).trans hae
  have hza : inner ℝ z a=c := (real_inner_comm a z).trans haz
  let Q : Fin 4 → Point := ![a,b,d,e]
  have hQ : ∀ i, ‖Q i‖=1 := by intro i; fin_cases i <;> simp [Q,ha,hb,hd,he]
  have hgram := rhombus_diagonal_identity Q c hQ had hbe hab hbd hde hea
  change (1+inner ℝ a d)*(1+inner ℝ b e)=4*c^2 at hgram
  have hn : 1+inner ℝ a d ≠ 0 := by
    intro h
    rw [h,zero_mul] at hgram
    nlinarith [sq_pos_of_pos hc]
  have h1 := contact_rhombus_sum_relation a b d e c ha hb hd he had hbe hab hbd hde hea
  have h2 := contact_rhombus_sum_relation a b d z c ha hb hd hz had (Ne.symm hzb) hab hbd hdz hza
  have hsame := congrArg (fun w : Point => (1+inner ℝ a d)⁻¹ • w) (h2.trans h1.symm)
  simp only [smul_smul, inv_mul_cancel₀ hn, one_smul] at hsame
  exact Or.inr (add_left_cancel hsame)

theorem auxiliary_graphs_diagonal_neighbors (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : 0<c) (v : Fin 4 → Fin 8)
    (hinj : Function.Injective v) (hside : ∀ j, inner ℝ (Y (v j)) (Y (v (j+1)))=c)
    (z : Fin 8) (hz0 : inner ℝ (Y (v 0)) (Y z)=c) (hz2 : inner ℝ (Y (v 2)) (Y z)=c) :
    z=v 1 ∨ z=v 3 := by
  have h02 : Y (v 0) ≠ Y (v 2) := fun h => (by decide : (0:Fin 4)≠2) (hinj (hY.2 h))
  have h13 : Y (v 1) ≠ Y (v 3) := fun h => (by decide : (1:Fin 4)≠3) (hinj (hY.2 h))
  have h21 : inner ℝ (Y (v 2)) (Y (v 1))=c := (real_inner_comm _ _).trans (hside 1)
  have h03 : inner ℝ (Y (v 0)) (Y (v 3))=c := (real_inner_comm _ _).trans (hside 3)
  rcases common_contact_neighbors_exhaust (Y (v 0)) (Y (v 1)) (Y (v 2)) (Y (v 3)) (Y z) c
    (hY.1 _) (hY.1 _) (hY.1 _) (hY.1 _) (hY.1 _) hc h02 h13
    (hside 0) h21 h03 (hside 2) hz0 hz2 with h | h
  · exact Or.inl (hY.2 h)
  · exact Or.inr (hY.2 h)

#print axioms common_contact_neighbors_exhaust
#print axioms auxiliary_graphs_diagonal_neighbors
abbrev QuadFace (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) := BoundaryOfLength Y c hY hc 4

def quadFaceVertex {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) : Fin 8 :=
  (boundaryOrbitCycle Y c hY hc f.val).reindex f.property i

def quadFaceDart {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) : ContactDart Y c :=
  (boundaryOrbitCycle Y c hY hc f.val).point (Fin.cast f.property.symm i)

theorem quadFaceVertex_injective {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    Function.Injective (quadFaceVertex f) :=
  (boundaryOrbitCycle Y c hY hc f.val).reindex_injective f.property (hsupport _)

theorem quadFaceVertex_side {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) :
    inner ℝ (Y (quadFaceVertex f i)) (Y (quadFaceVertex f (i+1)))=c :=
  (boundaryOrbitCycle Y c hY hc f.val).reindex_side f.property i

theorem quadFaceVertex_corner_orientation {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (i : Fin 4) :
    0 < inner ℝ (crossVec (Y (quadFaceVertex f i)) (Y (quadFaceVertex f (i+1))))
      (Y (quadFaceVertex f (i+3))) := by
  let Q := face_lengths_polygon (n := 1) (boundaryOrbitCycle Y c hY hc f.val) f.property (hsupport _)
  exact Q.support i (i+3) (by fin_cases i <;> decide) (by fin_cases i <;> decide)

theorem quadFaceDart_fst {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) :
    (quadFaceDart f i).1=quadFaceVertex f i := rfl

theorem quadFaceDart_tip {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) :
    (quadFaceDart f i).2.val=quadFaceVertex f (i+1) := by
  let C := boundaryOrbitCycle Y c hY hc f.val
  change (C.point (Fin.cast f.property.symm i)).2.val=C.vertex (Fin.cast f.property.symm (i+1))
  rw [fin_cast_add_one]
  exact (C.vertex_next _).symm

theorem quadFaceDart_class {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) :
    (Quotient.mk (permutationOrbitSetoid (contactFaceNext Y c hY hc)) (quadFaceDart f i)) = f.val :=
  orbitPermutationCycle_class (contactFaceNext Y c hY hc) f.val (Fin.cast f.property.symm i)

theorem quadFace_common_neighbors {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (i : Fin 4) (z : Fin 8)
    (h0 : inner ℝ (Y (quadFaceVertex f i)) (Y z)=c)
    (h2 : inner ℝ (Y (quadFaceVertex f (i+2))) (Y z)=c) :
    z=quadFaceVertex f (i+1) ∨ z=quadFaceVertex f (i+3) := by
  have hinj : Function.Injective (fun k => quadFaceVertex f (i+k)) := by
    intro a b hab
    exact add_left_cancel (quadFaceVertex_injective f hsupport hab)
  have hside (k : Fin 4) : inner ℝ (Y (quadFaceVertex f (i+k)))
      (Y (quadFaceVertex f (i+(k+1))))=c := by
    simpa only [add_assoc] using quadFaceVertex_side f (i+k)
  exact auxiliary_graphs_diagonal_neighbors Y c hY hc.1
    (fun k => quadFaceVertex f (i+k)) hinj hside z (by simpa using h0) h2

#print axioms quadFace_common_neighbors

theorem quadFace_opposite_next_contact {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) :
    inner ℝ (Y (quadFaceVertex f (i+2))) (Y (quadFaceVertex f (i+1)))=c := by
  have h := quadFaceVertex_side f (i+1)
  rw [show i+1+1=i+2 by fin_cases i <;> decide] at h
  exact (real_inner_comm _ _).trans h

theorem quadFace_previous_contacts {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) :
    inner ℝ (Y (quadFaceVertex f i)) (Y (quadFaceVertex f (i+3)))=c ∧
      inner ℝ (Y (quadFaceVertex f (i+2))) (Y (quadFaceVertex f (i+3)))=c := by
  constructor
  · have h := quadFaceVertex_side f (i+3)
    rw [show i+3+1=i by fin_cases i <;> decide] at h
    exact (real_inner_comm _ _).trans h
  · simpa only [show i+2+1=i+3 by fin_cases i <;> decide] using quadFaceVertex_side f (i+2)

theorem actual_contactDart_ext {Y : Fin 8 → Point} {c : ℝ} (d e : ContactDart Y c)
    (hb : d.1=e.1) (ht : d.2.val=e.2.val) : d=e := by
  rcases d with ⟨u,a⟩
  rcases e with ⟨v,b⟩
  dsimp only at hb ht
  subst v
  have hab : a=b := Subtype.ext ht
  rw [hab]

theorem auxiliary_graphs_diagonal_simple {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f g : QuadFace Y c hY hc)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (i j : Fin 4) (hbase : quadFaceVertex f i=quadFaceVertex g j)
    (hop : quadFaceVertex f (i+2)=quadFaceVertex g (j+2)) : f=g ∧ i=j := by
  have hn := quadFace_common_neighbors f hsupport i (quadFaceVertex g (j+1))
    (by rw [hbase]; exact quadFaceVertex_side g j)
    (by rw [hop]; exact quadFace_opposite_next_contact g j)
  have hp := quadFace_common_neighbors f hsupport i (quadFaceVertex g (j+3))
    (by rw [hbase]; exact (quadFace_previous_contacts g j).1)
    (by rw [hop]; exact (quadFace_previous_contacts g j).2)
  have hne : quadFaceVertex g (j+1) ≠ quadFaceVertex g (j+3) := by
    intro h
    have hh := quadFaceVertex_injective g hsupport h
    have hbad : j+1 ≠ j+3 := by fin_cases j <;> decide
    exact hbad hh
  have hnext : quadFaceVertex g (j+1)=quadFaceVertex f (i+1) := by
    rcases hn with hn | hn
    · exact hn
    · rcases hp with hp | hp
      · have hg := quadFaceVertex_corner_orientation g hsupport j
        have hf := quadFaceVertex_corner_orientation f hsupport i
        rw [←hbase,hn,hp] at hg
        rw [triple_swap_last] at hg
        linarith
      · exact False.elim (hne (hn.trans hp.symm))
  have hd : quadFaceDart f i=quadFaceDart g j := by
    exact actual_contactDart_ext _ _ hbase
      ((quadFaceDart_tip f i).trans (hnext.symm.trans (quadFaceDart_tip g j).symm))
  have hfge : f=g := by
    apply Subtype.ext
    exact (quadFaceDart_class f i).symm.trans
      ((congrArg (Quotient.mk (permutationOrbitSetoid (contactFaceNext Y c hY hc))) hd).trans
        (quadFaceDart_class g j))
  refine ⟨hfge, ?_⟩
  subst g
  exact quadFaceVertex_injective f hsupport hbase

#print axioms auxiliary_graphs_diagonal_simple

theorem auxiliary_graphs_diagonal_noncontact {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (i : Fin 4) :
    inner ℝ (Y (quadFaceVertex f i)) (Y (quadFaceVertex f (i+2))) < c := by
  exact (boundaryOrbitCycle Y c hY hc f.val).reindex_diagonal f.property hirr hbound
    (hsupport _) i (i+2) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)

#print axioms auxiliary_graphs_diagonal_noncontact

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_rhombus_angles.N_alternating =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem rhombus_angles_opposite (c : ℝ) (Y : Fin 4 → Point) (j : Fin 4) :
    quadrilateralAngle c Y (j+2) = quadrilateralAngle c Y j := by
  fin_cases j <;> simp [quadrilateralAngle_alternates]

theorem rhombus_angles_alternating {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (f : Fin D.quadCount) :
    (∀ j, D.angle f j ∈ Set.Ioo D.alpha (2*D.alpha)) ∧
    (∀ j, D.angle f (j+2) = D.angle f j) ∧
    Real.tan (D.angle f 0 / 2) * Real.tan (D.angle f 1 / 2) = 1/c := by
  refine ⟨fun j => (D.corner_geometry hY hc f j).1, ?_, ?_⟩
  · exact fun j => rhombus_angles_opposite c (fun k => Y (D.quad f k)) j
  · have hne02 : Y (D.quad f 0) ≠ Y (D.quad f 2) :=
      fun h => (by decide : (0:Fin 4) ≠ 2) (D.quad_injective f (hY.2 h))
    have hne13 : Y (D.quad f 1) ≠ Y (D.quad f 3) :=
      fun h => (by decide : (1:Fin 4) ≠ 3) (D.quad_injective f (hY.2 h))
    have h := contact_rhombus_relation (fun k => Y (D.quad f k)) c
      (fun k => hY.1 _) hc hne02 hne13 (D.quad_contacts f 0)
      (D.quad_contacts f 1) (D.quad_contacts f 2) (D.quad_contacts f 3)
    simpa [ContactTilingData.angle, quadrilateralAngle, contactAngle_comm] using h.2.2

#print axioms rhombus_angles_alternating

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_rhombus_angles.N_triangle_incidence =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem rhombus_angles_angle_weight_bound (t q : ℕ) (α : ℝ) (θ : Fin q → ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi/2))
    (hθ : ∀ j, θ j < 2*α) (hsum : (t:ℝ)*α + ∑ j, θ j = 2*Real.pi) :
    5 ≤ t+2*q := by
  have hle : (∑ j, θ j) ≤ (q:ℝ)*(2*α) := by
    calc
      _ ≤ ∑ _j : Fin q, 2*α := Finset.sum_le_sum (fun j _ => (hθ j).le)
      _ = _ := by simp
  by_contra hn
  have hnat : t+2*q ≤ 4 := by omega
  have hr : (t:ℝ)+2*(q:ℝ) ≤ 4 := by exact_mod_cast hnat
  have hp := mul_le_mul_of_nonneg_right hr hα.1.le
  nlinarith [hα.2]

theorem rhombus_angles_triangle_incidence (t q d : ℕ) (α : ℝ) (θ : Fin q → ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi/2))
    (hθ : ∀ j, θ j < 2*α) (hsum : (t:ℝ)*α + ∑ j, θ j = 2*Real.pi)
    (hdegree : t+q=d) :
    (d=3 → t≤1) ∧ (d=4 → t≤3) := by
  have h := rhombus_angles_angle_weight_bound t q α θ hα hθ hsum
  omega

#print axioms rhombus_angles_triangle_incidence

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_rhombus_angles.N_types =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem rhombus_angles_equal_type (α : ℝ) (θ : Fin 1 → ℝ)
    (hsum : 3*α + ∑ j, θ j = 2*Real.pi) (j : Fin 1) :
    θ j = 2*Real.pi - 3*α := by
  have hj : j=0 := Subsingleton.elim _ _
  rw [hj]
  simp only [Fin.sum_univ_one] at hsum
  linarith

theorem rhombus_angles_high_type (α : ℝ) (θ : Fin 2 → ℝ)
    (hθ : ∀ j, θ j < 2*α) (hsum : α + ∑ j, θ j = 2*Real.pi) (j : Fin 2) :
    2*Real.pi - 3*α < θ j := by
  have h0 := hθ 0
  have h1 := hθ 1
  simp only [Fin.sum_univ_two] at hsum
  have hj : j=0 ∨ j=1 := by fin_cases j <;> decide
  rcases hj with rfl | rfl <;> linarith

theorem rhombus_angles_low_type (t q : ℕ) (α : ℝ) (θ : Fin q → ℝ)
    (hdegree : t+q=4) (ht : t≤2)
    (hθ : ∀ j, α < θ j) (hsum : (t:ℝ)*α + ∑ j, θ j = 2*Real.pi) (j : Fin q) :
    θ j < 2*Real.pi - 3*α := by
  interval_cases t
  · have hq : q=4 := by omega
    subst q
    have h0 := hθ 0
    have h1 := hθ 1
    have h2 := hθ 2
    have h3 := hθ 3
    simp only [Nat.cast_zero, zero_mul, zero_add, Fin.sum_univ_four] at hsum
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl | rfl <;> linarith
  · have hq : q=3 := by omega
    subst q
    have h0 := hθ 0
    have h1 := hθ 1
    have h2 := hθ 2
    simp only [Nat.cast_one, one_mul, Fin.sum_univ_three] at hsum
    have hj : j=0 ∨ j=1 ∨ j=2 := by fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl <;> linarith
  · have hq : q=2 := by omega
    subst q
    have h0 := hθ 0
    have h1 := hθ 1
    simp only [Nat.cast_ofNat, Fin.sum_univ_two] at hsum
    have hj : j=0 ∨ j=1 := by fin_cases j <;> decide
    rcases hj with rfl | rfl <;> linarith

#print axioms rhombus_angles_equal_type
#print axioms rhombus_angles_high_type
#print axioms rhombus_angles_low_type

end Blueprint.Thomson.Tail.Implementation

namespace Blueprint.Thomson.Tail.Implementation

theorem rhombus_angles_types (t q : ℕ) (α : ℝ) (θ : Fin q → ℝ)
    (hθ : ∀ j, θ j ∈ Set.Ioo α (2*α))
    (hsum : (t:ℝ)*α + ∑ j, θ j = 2*Real.pi) :
    (t+q=4 → t=3 → ∀ j, θ j = 2*Real.pi-3*α) ∧
    (t+q=4 → t≤2 → ∀ j, θ j < 2*Real.pi-3*α) ∧
    (t+q=3 → t=1 → ∀ j, 2*Real.pi-3*α < θ j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdeg ht
    subst t
    have hq : q=1 := by omega
    subst q
    exact rhombus_angles_equal_type α θ (by simpa using hsum)
  · intro hdeg ht
    exact rhombus_angles_low_type t q α θ hdeg ht (fun j => (hθ j).1) hsum
  · intro hdeg ht
    subst t
    have hq : q=2 := by omega
    subst q
    exact rhombus_angles_high_type α θ (fun j => (hθ j).2) (by simpa using hsum)

#print axioms rhombus_angles_types
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_rhombus_angles.N_assemble =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def vertexQuadCornerEquiv {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (v : Fin 8) :
    ↥(faceCornersAt D.quad v) ≃ Fin (faceCornerCount D.quad v) :=
  (Fintype.equivFin _).trans (finIndexEquiv (faceCornerCount_eq_fintype_card D.quad v).symm)

def vertexQuadAngle {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (v : Fin 8) (j : Fin (faceCornerCount D.quad v)) : ℝ :=
  D.angle ((vertexQuadCornerEquiv D v).symm j).val.1
    ((vertexQuadCornerEquiv D v).symm j).val.2

theorem vertexQuadAngle_sum {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (v : Fin 8) :
    (faceCornerCount D.tri v : ℝ)*D.alpha + ∑ j, vertexQuadAngle D v j = 2*Real.pi := by
  have hs : (∑ j, vertexQuadAngle D v j) = faceIncidentSum D.quad D.angle v := by
    rw [faceIncidentSum_eq_subtype_sum]
    exact Equiv.sum_comp (vertexQuadCornerEquiv D v).symm (fun p => D.angle p.val.1 p.val.2)
  rw [hs]
  exact D.angle_sum v

theorem vertexQuadAngle_bounds {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (v : Fin 8) (j : Fin (faceCornerCount D.quad v)) :
    vertexQuadAngle D v j ∈ Set.Ioo D.alpha (2*D.alpha) :=
  (D.corner_geometry hY hc _ _).1

theorem vertexQuadAngle_at_corner {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (f : Fin D.quadCount) (j : Fin 4) :
    vertexQuadAngle D (D.quad f j)
      (vertexQuadCornerEquiv D (D.quad f j) ⟨(f,j),D.corner_mem f j⟩) = D.angle f j := by
  simp only [vertexQuadAngle, Equiv.symm_apply_apply]

theorem rhombus_angles_assemble (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    let D := tiling_data_construct_existing_data Y c hY hc hcupper hirr hbound hne hsupport
    (∀ v, (Fintype.card (ContactNeighbor Y c v)=3 → faceCornerCount D.tri v≤1) ∧
      (Fintype.card (ContactNeighbor Y c v)=4 → faceCornerCount D.tri v≤3)) ∧
    (∀ f j, let v := D.quad f j
      (Fintype.card (ContactNeighbor Y c v)=4 → faceCornerCount D.tri v=3 → D.angle f j=D.beta) ∧
      (Fintype.card (ContactNeighbor Y c v)=4 → faceCornerCount D.tri v≤2 → D.angle f j<D.beta) ∧
      (Fintype.card (ContactNeighbor Y c v)=3 → faceCornerCount D.tri v=1 → D.beta<D.angle f j)) := by
  dsimp only
  let D := tiling_data_construct_existing_data Y c hY hc hcupper hirr hbound hne hsupport
  have hdegree (v : Fin 8) : faceCornerCount D.tri v + faceCornerCount D.quad v =
      Fintype.card (ContactNeighbor Y c v) := tiling_data_vertex_incidence Y c hY hc hcupper hirr hsupport v
  constructor
  · intro v
    exact rhombus_angles_triangle_incidence _ _ _ D.alpha (vertexQuadAngle D v)
      (equilateral_angle_Ioo c hc) (fun j => (vertexQuadAngle_bounds D hY hc v j).2)
      (vertexQuadAngle_sum D v) (hdegree v)
  · intro f j
    let v := D.quad f j
    have h := rhombus_angles_types (faceCornerCount D.tri v) (faceCornerCount D.quad v)
      D.alpha (vertexQuadAngle D v) (vertexQuadAngle_bounds D hY hc v) (vertexQuadAngle_sum D v)
    let idx := vertexQuadCornerEquiv D v ⟨(f,j),D.corner_mem f j⟩
    have heq : vertexQuadAngle D v idx = D.angle f j := vertexQuadAngle_at_corner D f j
    refine ⟨?_, ?_, ?_⟩
    · intro hd ht
      have hh := h.1 ((hdegree v).trans hd) ht idx
      rw [heq] at hh
      exact hh
    · intro hd ht
      have hh := h.2.1 ((hdegree v).trans hd) ht idx
      rw [heq] at hh
      exact hh
    · intro hd ht
      have hh := h.2.2 ((hdegree v).trans hd) ht idx
      rw [heq] at hh
      exact hh

#print axioms rhombus_angles_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_auxiliary_graphs.N_diagonal_degrees =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def DiagonalAdj {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (v w : Fin 8) : Prop :=
  ∃ f : QuadFace Y c hY hc, ∃ i : Fin 4,
    quadFaceVertex f i=v ∧ quadFaceVertex f (i+2)=w

def diagonalGraph {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1}
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) : SimpleGraph (Fin 8) where
  Adj := DiagonalAdj (Y:=Y) (c:=c) (hY:=hY) (hc:=hc)
  symm := ⟨by
    rintro v w ⟨f,i,hv,hw⟩
    refine ⟨f,i+2,hw,?_⟩
    simpa only [show i+2+2=i by fin_cases i <;> decide] using hv⟩
  loopless := ⟨by
    rintro v ⟨f,i,hv,hw⟩
    have hi := quadFaceVertex_injective f hsupport (hv.trans hw.symm)
    have hh : i≠i+2 := by fin_cases i <;> decide
    exact hh hi⟩

def quadFaceCornersAt {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (v : Fin 8) : Finset (QuadFace Y c hY hc × Fin 4) := by
  classical
  exact Finset.univ.filter (fun p => quadFaceVertex p.1 p.2=v)

theorem diagonalNeighborFinset_eq {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1}
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (v : Fin 8) :
    (diagonalGraph hsupport).neighborFinset v =
      (quadFaceCornersAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) v).image
        (fun p => quadFaceVertex p.1 (p.2+2)) := by
  classical
  apply Finset.ext
  intro w
  rw [SimpleGraph.mem_neighborFinset]
  change DiagonalAdj v w ↔ _
  simp only [DiagonalAdj, Finset.mem_image,
    quadFaceCornersAt, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f,i,hv,hw⟩
    exact ⟨(f,i),hv,hw⟩
  · rintro ⟨⟨f,i⟩,hv,hw⟩
    exact ⟨f,i,hv,hw⟩

theorem diagonalGraph_degree_eq_corner_count {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1}
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (v : Fin 8) :
    (diagonalGraph hsupport).degree v =
      (quadFaceCornersAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) v).card := by
  classical
  rw [SimpleGraph.degree,diagonalNeighborFinset_eq]
  apply Finset.card_image_of_injOn
  rintro ⟨f,i⟩ hf ⟨g,j⟩ hg heq
  have hfv : quadFaceVertex f i=v := (Finset.mem_filter.mp hf).2
  have hgv : quadFaceVertex g j=v := (Finset.mem_filter.mp hg).2
  have h := auxiliary_graphs_diagonal_simple f g hsupport i j (hfv.trans hgv.symm) heq
  exact Prod.ext h.1 h.2

theorem quadFaceCornersAt_card {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (v : Fin 8) :
    (quadFaceCornersAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) v).card =
      faceCornerCount (boundaryArray Y c hY hc 4) v := by
  classical
  simp only [quadFaceCornersAt,faceCornerCount,faceCornersAt,Finset.card_filter,Fintype.sum_prod_type]
  exact (Equiv.sum_comp (Fintype.equivFin (QuadFace Y c hY hc)).symm
    (fun f => ∑ j : Fin 4, if quadFaceVertex f j=v then (1:ℕ) else 0)).symm

theorem auxiliary_graphs_diagonal_degrees (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (v : Fin 8) :
    (diagonalGraph hsupport).degree v + faceCornerCount (boundaryArray Y c hY hc 3) v =
      Fintype.card (ContactNeighbor Y c v) := by
  rw [diagonalGraph_degree_eq_corner_count hsupport v,quadFaceCornersAt_card,add_comm]
  exact tiling_data_vertex_incidence Y c hY hc hcupper hirr hsupport v

theorem diagonalGraph_noncontact {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (v w : Fin 8)
    (hvw : (diagonalGraph hsupport).Adj v w) : inner ℝ (Y v) (Y w)<c := by
  obtain ⟨f,i,rfl,rfl⟩ := hvw
  exact auxiliary_graphs_diagonal_noncontact f hirr hbound hsupport i


theorem diagonalGraph_typed_degrees (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (v : Fin 8) :
    let d := Fintype.card (ContactNeighbor Y c v)
    let t := faceCornerCount (boundaryArray Y c hY hc 3) v
    (d=4 → t=3 → (diagonalGraph hsupport).degree v=1) ∧
    (d=4 → t≤2 → (diagonalGraph hsupport).degree v=4-t) ∧
    (d=3 → t=1 → (diagonalGraph hsupport).degree v=2) ∧
    (d=3 → t=0 → (diagonalGraph hsupport).degree v=3) := by
  have h := auxiliary_graphs_diagonal_degrees Y c hY hc hcupper hirr hsupport v
  dsimp only
  omega

theorem diagonalGraph_no_mixed_types (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (v w : Fin 8)
    (hvw : (diagonalGraph hsupport).Adj v w) :
    let d := fun x => Fintype.card (ContactNeighbor Y c x)
    let t := faceCornerCount (boundaryArray Y c hY hc 3)
    ¬ (d v=4 ∧ t v=3 ∧ d w=4 ∧ t w≤2) ∧
    ¬ (d v=4 ∧ t v=3 ∧ d w=3 ∧ t w=1) ∧
    ¬ (d v=4 ∧ t v≤2 ∧ d w=3 ∧ t w=1) := by
  dsimp only
  obtain ⟨f,i,rfl,rfl⟩ := hvw
  let D := tiling_data_construct_existing_data Y c hY hc hcupper hirr hbound hne hsupport
  let f' : Fin D.quadCount := (Fintype.equivFin (QuadFace Y c hY hc)) f
  have hvert (j : Fin 4) : D.quad f' j = quadFaceVertex f j :=
    boundaryArray_ofLength Y c hY hc 4 f j
  have hleft := (rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).2 f' i
  have hright := (rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).2 f' (i+2)
  change (_ → _ → D.angle f' i=D.beta) ∧ (_ → _ → D.angle f' i<D.beta) ∧
    (_ → _ → D.beta<D.angle f' i) at hleft
  change (_ → _ → D.angle f' (i+2)=D.beta) ∧ (_ → _ → D.angle f' (i+2)<D.beta) ∧
    (_ → _ → D.beta<D.angle f' (i+2)) at hright
  have hd (j : Fin 4) : Fintype.card (ContactNeighbor Y c (D.quad f' j)) =
      Fintype.card (ContactNeighbor Y c (quadFaceVertex f j)) :=
    congrArg (fun v => Fintype.card (ContactNeighbor Y c v)) (hvert j)
  have ht (j : Fin 4) : faceCornerCount D.tri (D.quad f' j) =
      faceCornerCount (boundaryArray Y c hY hc 3) (quadFaceVertex f j) :=
    congrArg (faceCornerCount D.tri) (hvert j)
  have hang : D.angle f' (i+2)=D.angle f' i :=
    rhombus_angles_opposite c (fun j => Y (D.quad f' j)) i
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hdv,htv,hdw,htw⟩
    have h1 := hleft.1 ((hd i).trans hdv) ((ht i).trans htv)
    have h2 := hright.2.1 ((hd (i+2)).trans hdw) (le_of_eq_of_le (ht (i+2)) htw)
    linarith
  · rintro ⟨hdv,htv,hdw,htw⟩
    have h1 := hleft.1 ((hd i).trans hdv) ((ht i).trans htv)
    have h2 := hright.2.2 ((hd (i+2)).trans hdw) ((ht (i+2)).trans htw)
    linarith
  · rintro ⟨hdv,htv,hdw,htw⟩
    have h1 := hleft.2.1 ((hd i).trans hdv) (le_of_eq_of_le (ht i) htv)
    have h2 := hright.2.2 ((hd (i+2)).trans hdw) ((ht (i+2)).trans htw)
    linarith

#print axioms diagonalGraph_typed_degrees
#print axioms diagonalGraph_no_mixed_types

#print axioms auxiliary_graphs_diagonal_degrees
#print axioms diagonalGraph_noncontact
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_sphere_euler.N_euler_exact =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem sphere_euler_euler_exact_of_data {Y : Fin 8 → Point} {c : ℝ}
    (D : ContactTilingData Y c) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (E : ℕ) (hD : 3*D.triCount + 4*D.quadCount = 2*E) :
    D.triCount + 2*D.quadCount = 12 :=
  Blueprint.TailEulerArithmetic.euler_count_of_excess D.triCount D.quadCount E
    D.alpha D.quadTotal hD D.euler_lower_bound
    (equilateral_angle_gt_two_pi_fifths c hc.1 hcupper)
    (rhombus_excess_lower_summed_excess D hY hc) D.total_excess_before_euler

theorem sphere_euler_euler_exact (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    Fintype.card (BoundaryOfLength Y c hY hc 3) +
      2 * Fintype.card (BoundaryOfLength Y c hY hc 4) = 12 := by
  let D := tiling_data_construct_existing_data Y c hY hc hcupper hirr hbound hne hsupport
  apply sphere_euler_euler_exact_of_data D hY hc hcupper
    (Fintype.card (PermutationOrbit (contactReverse Y c)))
  change 3 * Fintype.card (BoundaryOfLength Y c hY hc 3) +
    4 * Fintype.card (BoundaryOfLength Y c hY hc 4) = _
  rw [(tiling_data_counts Y c hY hc hcupper hirr hsupport).2, contact_reverse_dart_count]

#print axioms sphere_euler_euler_exact

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_degree.N_contact_order =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem degree_contact_order (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (i : Fin 8) (hne : ∃j, j≠i ∧ inner ℝ (Y i) (Y j)=c) :
    ∃ D : ContactOrderData Y c i,
      (∀k, Real.arccos (c/(1+c))≤D.gap k) ∧
      (∀k,D.gap k<Real.pi) ∧ (∑k,D.gap k)=2*Real.pi := by
  have hc1 : c∈Set.Ioo (0:ℝ) 1 := ⟨hc,by linarith⟩
  obtain ⟨D⟩ := contact_order_exists Y c i hY hc1 hne
  exact ⟨D,D.gap_lower_bound hY.1 hc1 hirr hbound,D.gap_lt_pi hY.1 hc1 hirr,D.gap_sum⟩

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_degree.N_degree_four =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem degree_degree_four (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (i : Fin 8) (hne : ∃j, j≠i ∧ inner ℝ (Y i) (Y j)=c) :
    3≤(contactNeighborsWithin Y c Finset.univ i).card ∧
    (contactNeighborsWithin Y c Finset.univ i).card≤4 := by
  constructor
  · apply irreducible_degree_in_closed_set Y c hY.1 ⟨hc,by linarith⟩ hirr Finset.univ i
    · obtain ⟨j,hji,hij⟩ := hne
      exact ⟨j,hji.symm,hij⟩
    · intro j hj
      exact Finset.mem_univ j
  · obtain ⟨D,hlower,hupper,hsum⟩ := degree_contact_order Y c hY hc hcupper hirr hbound i hne
    rw [D.neighbor_card]
    exact angle_sum_at_most_four (D.size+1) (Real.arccos (c/(1+c)))
      (equilateral_angle_gt_two_pi_fifths c hc hcupper) D.gap hlower hsum

#print axioms degree_degree_four
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_sphere_euler.N_vertex_face_counts =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def degreeThreeVertices (Y : Fin 8 → Point) (c : ℝ) : Finset (Fin 8) := by
  classical
  exact Finset.univ.filter (fun v => Fintype.card (ContactNeighbor Y c v) = 3)

theorem contactNeighbor_card_eq (Y : Fin 8 → Point) (c : ℝ) (v : Fin 8) :
    Fintype.card (ContactNeighbor Y c v) = (contactNeighborsWithin Y c Finset.univ v).card := by
  classical
  simp only [ContactNeighbor, Fintype.card_subtype, contactNeighborsWithin, Finset.mem_univ, true_and]

theorem sphere_euler_degree_sum (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    Fintype.card (ContactDart Y c) + (degreeThreeVertices Y c).card = 32 ∧
      (degreeThreeVertices Y c).card ≤ 8 := by
  classical
  have hactive := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hv (v : Fin 8) : Fintype.card (ContactNeighbor Y c v) +
      (if Fintype.card (ContactNeighbor Y c v) = 3 then 1 else 0) = 4 := by
    have h := degree_degree_four Y c hY hc.1 hcupper hirr hbound v (hactive v)
    rw [← contactNeighbor_card_eq] at h
    split_ifs <;> omega
  have hs := congrArg (fun f : Fin 8 → ℕ => ∑ v, f v) (funext hv)
  have hk : (∑ v : Fin 8, if Fintype.card (ContactNeighbor Y c v) = 3 then 1 else 0) =
      (degreeThreeVertices Y c).card := by
    simp only [degreeThreeVertices, Finset.card_filter]
  simp only [Finset.sum_add_distrib, hk, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hs
  constructor
  · simpa only [ContactDart, Fintype.card_sigma] using hs
  · simpa using Finset.card_le_univ (degreeThreeVertices Y c)

theorem sphere_euler_vertex_face_counts (T Q E k : ℕ)
    (heuler : T + 2*Q = 12) (hdarts : 3*T + 4*Q = 2*E)
    (hdegree : 2*E + k = 32) (hk : k ≤ 8) :
    (8 : ℤ) - (E : ℤ) + ((T : ℤ) + (Q : ℤ)) = 2 ∧
      T = 8-k ∧ 2*Q = 4+k ∧ (k=0 ∨ k=2 ∨ k=4 ∨ k=6 ∨ k=8) := by
  omega

#print axioms sphere_euler_degree_sum
#print axioms sphere_euler_vertex_face_counts

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_sphere_euler.N_assemble =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem sphere_euler_assemble (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    let T := Fintype.card (BoundaryOfLength Y c hY hc 3)
    let Q := Fintype.card (BoundaryOfLength Y c hY hc 4)
    let E := Fintype.card (PermutationOrbit (contactReverse Y c))
    let k := (degreeThreeVertices Y c).card
    T+2*Q=12 ∧ (8 : ℤ)-(E : ℤ)+((T : ℤ)+(Q : ℤ))=2 ∧
      T=8-k ∧ 2*Q=4+k ∧ (k=0 ∨ k=2 ∨ k=4 ∨ k=6 ∨ k=8) := by
  dsimp only
  have he := sphere_euler_euler_exact Y c hY hc hcupper hirr hbound hne hsupport
  have hd := (tiling_data_counts Y c hY hc hcupper hirr hsupport).2
  rw [contact_reverse_dart_count] at hd
  have hdeg := sphere_euler_degree_sum Y c hY hc hcupper hirr hbound hne hsupport
  rw [contact_reverse_dart_count] at hdeg
  exact ⟨he, sphere_euler_vertex_face_counts _ _ _ _ he hd hdeg.1 hdeg.2⟩

#print axioms sphere_euler_assemble

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_auxiliary_graphs.N_incidence_identity =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

/-- Double counting triangular corners, with every finite vertex condition explicit. -/
theorem triangle_incidence_balance (degree t : Fin 8 → ℕ)
    (hd : ∀ v, degree v=3 ∨ degree v=4)
    (ht3 : ∀ v, degree v=3 → t v≤1) (ht4 : ∀ v, degree v=4 → t v≤3)
    (hsum : (∑ v, t v) = 3*(Finset.univ.filter (fun v => degree v=4)).card) :
    (∑ v, if degree v=4 then 3-t v else 0) =
      (Finset.univ.filter (fun v => degree v=3 ∧ t v=1)).card := by
  classical
  have hv (v : Fin 8) : t v+(if degree v=4 then 3-t v else 0) =
      (if degree v=4 then 3 else 0) + (if degree v=3 ∧ t v=1 then 1 else 0) := by
    rcases hd v with h | h
    · have ht := ht3 v h
      by_cases ht1 : t v=1
      · simp [h,ht1]
      · have ht0 : t v=0 := by omega
        simp [h,ht0]
    · have ht := ht4 v h
      simp only [h, ↓reduceIte, show ¬ (4:ℕ)=3 by decide, false_and, add_zero]
      omega
  have h := congrArg (fun f : Fin 8 → ℕ => ∑ v, f v) (funext hv)
  have hfour : (∑ v : Fin 8, if degree v=4 then 3 else 0) =
      3*(Finset.univ.filter (fun v => degree v=4)).card := by
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  simp only [Finset.sum_add_distrib, hfour] at h
  rw [hsum] at h
  simpa only [Finset.card_filter] using Nat.add_left_cancel h

theorem auxiliary_graphs_incidence_identity (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    let d := fun v => Fintype.card (ContactNeighbor Y c v)
    let t := faceCornerCount (boundaryArray Y c hY hc 3)
    (∑ v, if d v=4 then 3-t v else 0) =
      (Finset.univ.filter (fun v => d v=3 ∧ t v=1)).card := by
  classical
  let d := fun v => Fintype.card (ContactNeighbor Y c v)
  let t := faceCornerCount (boundaryArray Y c hY hc 3)
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (v : Fin 8) : d v=3 ∨ d v=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound v (ha v)
    rw [← contactNeighbor_card_eq] at hh
    change Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4
    omega
  have ht := (rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).1
  apply triangle_incidence_balance d t hd (fun v => (ht v).1) (fun v => (ht v).2)
  have heuler := sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport
  have hc4 : (Finset.univ.filter (fun v : Fin 8 => d v=4)).card =
      8-(degreeThreeVertices Y c).card := by
    have hv (v : Fin 8) : (if d v=4 then 1 else 0)+(if d v=3 then 1 else 0) = (1:ℕ) := by
      rcases hd v with h | h <;> simp [h]
    have h := congrArg (fun f : Fin 8 → ℕ => ∑ v, f v) (funext hv)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one] at h
    simp only [Finset.card_filter,degreeThreeVertices]
    change (∑ v : Fin 8, if d v=4 then 1 else 0) =
      8-(∑ v : Fin 8, if d v=3 then 1 else 0)
    omega
  rw [hc4,← heuler.2.2.1]
  have h := sum_faceCornerCount (boundaryArray Y c hY hc 3)
  exact_mod_cast h

#print axioms triangle_incidence_balance
#print axioms auxiliary_graphs_incidence_identity
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_auxiliary_graphs.N_shared_triangle_degrees =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def triangleFlagCount {n : ℕ} (b : Fin n → Bool) : ℕ := ∑ i, if b i then 1 else 0

def sharedFourFlags (b : Fin 4 → Bool) (i : Fin 4) : Bool := b i && b (i+1)
def sharedThreeFlags (b : Fin 3 → Bool) (i : Fin 3) : Bool := b i && b (i+1)

theorem sharedFourFlags_exact : ∀ b : Fin 4 → Bool, triangleFlagCount b ≤ 3 →
    (triangleFlagCount b=3 → triangleFlagCount (sharedFourFlags b)=2) ∧
    (triangleFlagCount b≤2 → triangleFlagCount (sharedFourFlags b)≤1) ∧
    (triangleFlagCount b≤1 → triangleFlagCount (sharedFourFlags b)=0) ∧
    (∀ i j : Fin 4, i≠j → sharedFourFlags b i=true → sharedFourFlags b j=true →
      i+1=j ∨ j+1=i) := by decide

theorem sharedThreeFlags_zero : ∀ b : Fin 3 → Bool, triangleFlagCount b ≤ 1 →
    triangleFlagCount (sharedThreeFlags b)=0 := by decide

def contactFaceKey {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (d : ContactDart Y c) :
    PermutationOrbit (contactFaceNext Y c hY hc) := Quotient.mk _ d

def contactTriangleFlag {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (d : ContactDart Y c) : Bool :=
  decide ((boundaryOrbitCycle Y c hY hc (contactFaceKey hY hc d)).size+1=3)

theorem contactFaceKey_next {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (d : ContactDart Y c) :
    contactFaceKey hY hc (contactFaceNext Y c hY hc d)=contactFaceKey hY hc d := by
  apply Quotient.sound
  have h : (contactFaceNext Y c hY hc).SameCycle d (contactFaceNext Y c hY hc d) := by
    simpa using sameCycle_iterate (contactFaceNext Y c hY hc) d 1
  exact h.symm

theorem contactTriangleFlag_next {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (d : ContactDart Y c) :
    contactTriangleFlag hY hc (contactFaceNext Y c hY hc d)=contactTriangleFlag hY hc d := by
  unfold contactTriangleFlag
  rw [contactFaceKey_next]

def contactSectorTriangleFlag {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8) (q : ContactNeighbor Y c v) : Bool :=
  contactTriangleFlag hY hc (contactReverse Y c ⟨v,q⟩)

theorem contactSectorTriangleFlag_rotate {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8) (q : ContactNeighbor Y c v) :
    contactSectorTriangleFlag hY hc v (contactRotateAt Y c hY hc v q)=
      contactTriangleFlag hY hc ⟨v,q⟩ := by
  have h := contactTriangleFlag_next hY hc
    (contactReverse Y c (contactRotate Y c hY hc ⟨v,q⟩))
  have he : contactFaceNext Y c hY hc
      (contactReverse Y c (contactRotate Y c hY hc ⟨v,q⟩))=⟨v,q⟩ := by
    change (contactRotate Y c hY hc).symm
      (contactReverse Y c (contactReverse Y c (contactRotate Y c hY hc ⟨v,q⟩)))=⟨v,q⟩
    change (contactRotate Y c hY hc).symm (contactRotate Y c hY hc ⟨v,q⟩)=⟨v,q⟩
    exact Equiv.symm_apply_apply _ _
  rw [he] at h
  exact h.symm


theorem contactTriangleFlag_orbit_point {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (f : PermutationOrbit (contactFaceNext Y c hY hc))
    (i : Fin ((boundaryOrbitCycle Y c hY hc f).size+1)) :
    contactTriangleFlag hY hc ((boundaryOrbitCycle Y c hY hc f).point i) =
      decide ((boundaryOrbitCycle Y c hY hc f).size+1=3) := by
  have h := orbitPermutationCycle_class (contactFaceNext Y c hY hc) f i
  unfold contactTriangleFlag contactFaceKey
  exact congrArg (fun q => decide ((boundaryOrbitCycle Y c hY hc q).size+1=3)) h

theorem contactTriangleFlag_weighted_sum {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (w : Fin 8 → ℕ) :
    (∑ f, ∑ j, w (boundaryArray Y c hY hc 3 f j)) =
      ∑ d : ContactDart Y c, if contactTriangleFlag hY hc d then w d.1 else 0 := by
  classical
  let len := fun f => (boundaryOrbitCycle Y c hY hc f).size+1
  calc
    _ = ∑ f : BoundaryOfLength Y c hY hc 3, ∑ i,
        w ((boundaryOrbitCycle Y c hY hc f.val).vertex i) := tiling_data_array_sum Y c hY hc 3 w
    _ = ∑ f ∈ Finset.univ.filter (fun f => len f=3), ∑ i,
        w ((boundaryOrbitCycle Y c hY hc f).vertex i) :=
      (Finset.sum_subtype (p:=fun f => len f=3) (Finset.univ.filter (fun f => len f=3))
        (by intro f; simp only [Finset.mem_filter,Finset.mem_univ,true_and])
        (fun f => ∑ i, w ((boundaryOrbitCycle Y c hY hc f).vertex i))).symm
    _ = ∑ f, if len f=3 then ∑ i,
        w ((boundaryOrbitCycle Y c hY hc f).vertex i) else 0 := by rw [Finset.sum_filter]
    _ = ∑ f, ∑ i, if contactTriangleFlag hY hc ((boundaryOrbitCycle Y c hY hc f).point i)
        then w ((boundaryOrbitCycle Y c hY hc f).vertex i) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [contactTriangleFlag_orbit_point, decide_eq_true_eq]
      by_cases h : len f=3
      · simp only [len] at h
        simp only [len,h,↓reduceIte]
      · simp only [len] at h
        simp only [len,h,↓reduceIte,Finset.sum_const_zero]
    _ = _ := sum_over_permutation_cycles (contactFaceNext Y c hY hc)
      (fun d => if contactTriangleFlag hY hc d then w d.1 else 0)

theorem contactTriangleFlag_vertex_count {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8) :
    (∑ q : ContactNeighbor Y c v, if contactTriangleFlag hY hc ⟨v,q⟩ then 1 else 0) =
      faceCornerCount (boundaryArray Y c hY hc 3) v := by
  classical
  have h := contactTriangleFlag_weighted_sum hY hc (fun i => if i=v then 1 else 0)
  have hr : (∑ d : ContactDart Y c, if contactTriangleFlag hY hc d then
      (if d.1=v then 1 else 0) else 0) =
      ∑ q : ContactNeighbor Y c v, if contactTriangleFlag hY hc ⟨v,q⟩ then 1 else 0 := by
    rw [Fintype.sum_sigma,Finset.sum_eq_single v]
    · simp
    · intro i _ hiv
      simp [hiv]
    · simp
  rw [hr] at h
  simpa only [faceCornerCount,faceCornersAt,Finset.card_filter,Fintype.sum_prod_type] using h.symm

theorem contactSectorTriangleFlag_vertex_count {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8) :
    (∑ q : ContactNeighbor Y c v, if contactSectorTriangleFlag hY hc v q then 1 else 0) =
      faceCornerCount (boundaryArray Y c hY hc 3) v := by
  calc
    _ = ∑ q : ContactNeighbor Y c v,
        if contactSectorTriangleFlag hY hc v (contactRotateAt Y c hY hc v q) then 1 else 0 :=
      (Equiv.sum_comp (contactRotateAt Y c hY hc v) (fun q =>
        if contactSectorTriangleFlag hY hc v q then (1:ℕ) else 0)).symm
    _ = _ := by
      simp only [contactSectorTriangleFlag_rotate]
      exact contactTriangleFlag_vertex_count hY hc v


def SharedTriangleAdj {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v w : Fin 8) : Prop :=
  ∃ q : ContactNeighbor Y c v, q.val=w ∧ contactTriangleFlag hY hc ⟨v,q⟩=true ∧
    contactTriangleFlag hY hc (contactReverse Y c ⟨v,q⟩)=true

def sharedTriangleGraph {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) : SimpleGraph (Fin 8) where
  Adj := SharedTriangleAdj hY hc
  symm := ⟨by
    rintro v w ⟨q,rfl,h1,h2⟩
    exact ⟨(contactReverse Y c ⟨v,q⟩).2,rfl,h2,h1⟩⟩
  loopless := ⟨by
    rintro v ⟨q,hq,_,_⟩
    exact q.property.1 hq⟩

def sharedTriangleNeighbors {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8) : Finset (ContactNeighbor Y c v) :=
  Finset.univ.filter (fun q => contactTriangleFlag hY hc ⟨v,q⟩=true ∧
    contactTriangleFlag hY hc (contactReverse Y c ⟨v,q⟩)=true)

theorem sharedTriangleNeighborFinset_eq {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8) :
    (sharedTriangleGraph hY hc).neighborFinset v = (sharedTriangleNeighbors hY hc v).image Subtype.val := by
  apply Finset.ext
  intro w
  rw [SimpleGraph.mem_neighborFinset]
  change SharedTriangleAdj hY hc v w ↔ _
  simp only [SharedTriangleAdj,Finset.mem_image,sharedTriangleNeighbors,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨q,hq,h1,h2⟩
    exact ⟨q,⟨h1,h2⟩,hq⟩
  · rintro ⟨q,⟨h1,h2⟩,hq⟩
    exact ⟨q,hq,h1,h2⟩

theorem sharedTriangleGraph_degree_sum {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8) :
    (sharedTriangleGraph hY hc).degree v = ∑ q : ContactNeighbor Y c v,
      if contactSectorTriangleFlag hY hc v q &&
        contactSectorTriangleFlag hY hc v (contactRotateAt Y c hY hc v q) then 1 else 0 := by
  rw [SimpleGraph.degree,sharedTriangleNeighborFinset_eq,
    Finset.card_image_of_injective _ Subtype.val_injective]
  simp only [sharedTriangleNeighbors,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro q _
  rw [contactSectorTriangleFlag_rotate]
  simp only [contactSectorTriangleFlag,Bool.and_eq_true,and_comm]

theorem contactRotateAt_fin_cycle {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8) (n : ℕ) [NeZero n]
    (hn : Fintype.card (ContactNeighbor Y c v)=n) :
    ∃ e : Fin n ≃ ContactNeighbor Y c v, ∀ i,
      contactRotateAt Y c hY hc v (e i)=e (i+1) := by
  have hpos : 0 < Fintype.card (ContactNeighbor Y c v) := hn.symm ▸ NeZero.pos n
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp hpos
  have hne : ∃ j, j≠v ∧ inner ℝ (Y v) (Y j)=c := ⟨q,q.property⟩
  let D := Classical.choice (contact_order_exists Y c v hY hc hne)
  have hlen : D.size+1=n := by
    have h := Fintype.card_congr D.labelEquiv
    simpa only [Fintype.card_fin,hn] using h
  let e : Fin n ≃ ContactNeighbor Y c v := (finIndexEquiv hlen.symm).trans D.labelEquiv
  refine ⟨e,?_⟩
  intro i
  unfold contactRotateAt
  rw [dif_pos hne]
  change D.successor (D.labelEquiv (Fin.cast hlen.symm i))=
    D.labelEquiv (Fin.cast hlen.symm (i+1))
  rw [D.successor_label,fin_cast_add_one]

theorem sharedTriangleGraph_degree_three_zero {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8)
    (hdegree : Fintype.card (ContactNeighbor Y c v)=3)
    (ht : faceCornerCount (boundaryArray Y c hY hc 3) v≤1) :
    (sharedTriangleGraph hY hc).degree v=0 := by
  obtain ⟨e,he⟩ := contactRotateAt_fin_cycle hY hc v 3 hdegree
  let b : Fin 3 → Bool := fun i => contactSectorTriangleFlag hY hc v (e i)
  have hcount : triangleFlagCount b=faceCornerCount (boundaryArray Y c hY hc 3) v :=
    (Equiv.sum_comp e (fun q => if contactSectorTriangleFlag hY hc v q then (1:ℕ) else 0)).trans
      (contactSectorTriangleFlag_vertex_count hY hc v)
  have hs : (sharedTriangleGraph hY hc).degree v=triangleFlagCount (sharedThreeFlags b) := by
    rw [sharedTriangleGraph_degree_sum,←Equiv.sum_comp e]
    simp only [triangleFlagCount,sharedThreeFlags,b,he]
    rfl
  rw [hs]
  exact sharedThreeFlags_zero b (hcount.trans_le ht)

theorem sharedTriangleGraph_degree_four_cases {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8)
    (hdegree : Fintype.card (ContactNeighbor Y c v)=4)
    (ht : faceCornerCount (boundaryArray Y c hY hc 3) v≤3) :
    let t := faceCornerCount (boundaryArray Y c hY hc 3) v
    ((sharedTriangleGraph hY hc).degree v=2 ↔ t=3) ∧
    (t≤2 → (sharedTriangleGraph hY hc).degree v≤1) ∧
    (t≤1 → (sharedTriangleGraph hY hc).degree v=0) := by
  dsimp only
  obtain ⟨e,he⟩ := contactRotateAt_fin_cycle hY hc v 4 hdegree
  let b : Fin 4 → Bool := fun i => contactSectorTriangleFlag hY hc v (e i)
  have hcount : triangleFlagCount b=faceCornerCount (boundaryArray Y c hY hc 3) v :=
    (Equiv.sum_comp e (fun q => if contactSectorTriangleFlag hY hc v q then (1:ℕ) else 0)).trans
      (contactSectorTriangleFlag_vertex_count hY hc v)
  have hs : (sharedTriangleGraph hY hc).degree v=triangleFlagCount (sharedFourFlags b) := by
    rw [sharedTriangleGraph_degree_sum,←Equiv.sum_comp e]
    simp only [triangleFlagCount,sharedFourFlags,b,he]
    rfl
  have h := sharedFourFlags_exact b (hcount.trans_le ht)
  rw [hs,←hcount]
  refine ⟨⟨?_,h.1⟩,h.2.1,h.2.2.1⟩
  intro hh
  by_contra hne
  have hle : triangleFlagCount b≤2 := by omega
  have hbad := h.2.1 hle
  omega


theorem contactTriangleFlag_closing_contact {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (d : ContactDart Y c) (hflag : contactTriangleFlag hY hc d=true) :
    inner ℝ (Y d.1) (Y (contactFaceNext Y c hY hc d).2.val)=c := by
  obtain ⟨⟨f,i⟩,hi⟩ := (cyclePartitionMap_bijective (contactFaceNext Y c hY hc)).2 d
  let C := boundaryOrbitCycle Y c hY hc f
  change C.point i=d at hi
  have hlen : C.size+1=3 := by
    have hh := contactTriangleFlag_orbit_point hY hc f i
    rw [hi,hflag] at hh
    exact of_decide_eq_true hh.symm
  have hbase : C.vertex i=d.1 := congrArg Sigma.fst hi
  have hnext : C.point (i+1)=contactFaceNext Y c hY hc d :=
    (C.step i).symm.trans (congrArg (contactFaceNext Y c hY hc) hi)
  have htip : C.vertex (i+1+1)=(contactFaceNext Y c hY hc d).2.val :=
    (C.vertex_next (i+1)).trans (congrArg (fun e : ContactDart Y c => e.2.val) hnext)
  have hneq : i≠i+1+1 := by
    intro hh
    have he : d.1=(contactFaceNext Y c hY hc d).2.val :=
      hbase.symm.trans ((congrArg C.vertex hh).trans htip)
    exact contactFaceNext_no_backtrack Y c hY hc hirr d he.symm
  have hcontact := C.triangle_contacts hlen i (i+1+1) hneq
  exact (congrArg₂ (fun v w => inner ℝ (Y v) (Y w)) hbase htip).symm.trans hcontact

theorem contactSectorTriangleFlag_contact {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (v : Fin 8) (q : ContactNeighbor Y c v)
    (hflag : contactSectorTriangleFlag hY hc v (contactRotateAt Y c hY hc v q)=true) :
    inner ℝ (Y q) (Y (contactRotateAt Y c hY hc v q))=c := by
  have h := contactTriangleFlag_closing_contact hY hc hirr
    (contactReverse Y c (contactRotate Y c hY hc ⟨v,q⟩)) hflag
  have he : contactFaceNext Y c hY hc
      (contactReverse Y c (contactRotate Y c hY hc ⟨v,q⟩))=⟨v,q⟩ := by
    change (contactRotate Y c hY hc).symm
      (contactReverse Y c (contactReverse Y c (contactRotate Y c hY hc ⟨v,q⟩)))=⟨v,q⟩
    change (contactRotate Y c hY hc).symm (contactRotate Y c hY hc ⟨v,q⟩)=⟨v,q⟩
    exact Equiv.symm_apply_apply _ _
  rw [he] at h
  exact (real_inner_comm _ _).trans h

theorem sharedTriangleGraph_two_neighbors_contact {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (v x y : Fin 8) (hdegree : Fintype.card (ContactNeighbor Y c v)=4)
    (ht : faceCornerCount (boundaryArray Y c hY hc 3) v≤3) (hxy : x≠y)
    (hx : (sharedTriangleGraph hY hc).Adj v x) (hy : (sharedTriangleGraph hY hc).Adj v y) :
    inner ℝ (Y x) (Y y)=c := by
  obtain ⟨e,he⟩ := contactRotateAt_fin_cycle hY hc v 4 hdegree
  obtain ⟨q,rfl,hqx,hqr⟩ := hx
  obtain ⟨r,rfl,hrx,hrr⟩ := hy
  obtain ⟨i,rfl⟩ := e.surjective q
  obtain ⟨j,rfl⟩ := e.surjective r
  have hij : i≠j := fun hh => hxy (congrArg (fun i => (e i).val) hh)
  let b : Fin 4 → Bool := fun i => contactSectorTriangleFlag hY hc v (e i)
  have hcount : triangleFlagCount b=faceCornerCount (boundaryArray Y c hY hc 3) v :=
    (Equiv.sum_comp e (fun q => if contactSectorTriangleFlag hY hc v q then (1:ℕ) else 0)).trans
      (contactSectorTriangleFlag_vertex_count hY hc v)
  have hsi : sharedFourFlags b i=true := by
    change (b i && b (i+1))=true
    simp only [Bool.and_eq_true]
    refine ⟨hqr,?_⟩
    change contactSectorTriangleFlag hY hc v (e (i+1))=true
    rw [←he i,contactSectorTriangleFlag_rotate]
    exact hqx
  have hsj : sharedFourFlags b j=true := by
    change (b j && b (j+1))=true
    simp only [Bool.and_eq_true]
    refine ⟨hrr,?_⟩
    change contactSectorTriangleFlag hY hc v (e (j+1))=true
    rw [←he j,contactSectorTriangleFlag_rotate]
    exact hrx
  rcases (sharedFourFlags_exact b (hcount.trans_le ht)).2.2.2 i j hij hsi hsj with h | h
  · have hr := contactSectorTriangleFlag_contact hY hc hirr v (e i)
      (by rw [contactSectorTriangleFlag_rotate]; exact hqx)
    exact (congrArg (fun q : ContactNeighbor Y c v => inner ℝ (Y (e i)) (Y q))
      ((he i).trans (congrArg e h))).symm.trans hr
  · have hr := contactSectorTriangleFlag_contact hY hc hirr v (e j)
      (by rw [contactSectorTriangleFlag_rotate]; exact hrx)
    have hh : inner ℝ (Y (e j)) (Y (e i))=c :=
      (congrArg (fun q : ContactNeighbor Y c v => inner ℝ (Y (e j)) (Y q))
        ((he j).trans (congrArg e h))).symm.trans hr
    exact (real_inner_comm _ _).trans hh































theorem auxiliary_graphs_shared_triangle_degrees (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    let S := sharedTriangleGraph hY hc
    let d := fun v => Fintype.card (ContactNeighbor Y c v)
    let t := faceCornerCount (boundaryArray Y c hY hc 3)
    (∀ v, S.degree v≤2 ∧ (S.degree v=2 ↔ d v=4 ∧ t v=3) ∧
      (d v=3 → S.degree v=0)) ∧
    (∀ v w, S.Adj v w → d v=4 ∧ d w=4) ∧
    (∀ v x y, x≠y → S.Adj v x → S.Adj v y → inner ℝ (Y x) (Y y)=c) := by
  dsimp only
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (v : Fin 8) : Fintype.card (ContactNeighbor Y c v)=3 ∨
      Fintype.card (ContactNeighbor Y c v)=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound v (ha v)
    rw [←contactNeighbor_card_eq] at hh
    omega
  have ht := (rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).1
  have hlocal (v : Fin 8) : (sharedTriangleGraph hY hc).degree v≤2 ∧
      ((sharedTriangleGraph hY hc).degree v=2 ↔
        Fintype.card (ContactNeighbor Y c v)=4 ∧ faceCornerCount (boundaryArray Y c hY hc 3) v=3) ∧
      (Fintype.card (ContactNeighbor Y c v)=3 → (sharedTriangleGraph hY hc).degree v=0) := by
    rcases hd v with h3 | h4
    · have hz := sharedTriangleGraph_degree_three_zero hY hc v h3 ((ht v).1 h3)
      simp [hz,h3]
    · have hh := sharedTriangleGraph_degree_four_cases hY hc v h4 ((ht v).2 h4)
      have htle : faceCornerCount (boundaryArray Y c hY hc 3) v≤3 := (ht v).2 h4
      constructor
      · by_cases ht3 : faceCornerCount (boundaryArray Y c hY hc 3) v=3
        · exact (hh.1.mpr ht3).le
        · have hh1 := hh.2.1 (by omega)
          omega
      · exact ⟨by simpa only [h4,true_and] using hh.1,by omega⟩
  have hadj (v w : Fin 8) (hvw : (sharedTriangleGraph hY hc).Adj v w) :
      Fintype.card (ContactNeighbor Y c v)=4 := by
    rcases hd v with h3 | h4
    · have hz := (hlocal v).2.2 h3
      have hp := ((sharedTriangleGraph hY hc).degree_pos_iff_exists_adj v).mpr ⟨w,hvw⟩
      omega
    · exact h4
  refine ⟨hlocal,?_,?_⟩
  · intro v w hvw
    exact ⟨hadj v w hvw,hadj w v ((sharedTriangleGraph hY hc).adj_symm hvw)⟩
  · intro v x y hxy hvx hvy
    exact sharedTriangleGraph_two_neighbors_contact hY hc hirr v x y (hadj v x hvx)
      ((ht v).2 (hadj v x hvx)) hxy hvx hvy


#print axioms auxiliary_graphs_shared_triangle_degrees

#print axioms contactTriangleFlag_closing_contact
#print axioms contactSectorTriangleFlag_contact
#print axioms sharedTriangleGraph_two_neighbors_contact

#print axioms sharedTriangleGraph_degree_sum
#print axioms contactRotateAt_fin_cycle
#print axioms sharedTriangleGraph_degree_three_zero
#print axioms sharedTriangleGraph_degree_four_cases

#print axioms contactTriangleFlag_weighted_sum
#print axioms contactTriangleFlag_vertex_count
#print axioms contactSectorTriangleFlag_vertex_count

#print axioms sharedFourFlags_exact
#print axioms sharedThreeFlags_zero
#print axioms contactTriangleFlag_next
#print axioms contactSectorTriangleFlag_rotate
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k2.N_no_high =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem diagonalGraph_high_neighbor_degree_three (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (v w : Fin 8)
    (hv : Fintype.card (ContactNeighbor Y c v)=3)
    (htv : faceCornerCount (boundaryArray Y c hY hc 3) v=1)
    (hvw : (diagonalGraph hsupport).Adj v w) : Fintype.card (ContactNeighbor Y c w)=3 := by
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd := degree_degree_four Y c hY hc.1 hcupper hirr hbound w (ha w)
  rw [←contactNeighbor_card_eq] at hd
  by_contra hnot
  have hw : Fintype.card (ContactNeighbor Y c w)=4 := by omega
  have ht : faceCornerCount (boundaryArray Y c hY hc 3) w≤3 :=
    ((rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).1 w).2 hw
  have hmix := diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport w v
    ((diagonalGraph hsupport).adj_symm hvw)
  by_cases h3 : faceCornerCount (boundaryArray Y c hY hc 3) w=3
  · exact hmix.2.1 ⟨hw,h3,hv,htv⟩
  · exact hmix.2.2 ⟨hw,by omega,hv,htv⟩

theorem cube_k2_no_high (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=2) (v : Fin 8)
    (hv : Fintype.card (ContactNeighbor Y c v)=3) :
    faceCornerCount (boundaryArray Y c hY hc 3) v=0 := by
  have ht : faceCornerCount (boundaryArray Y c hY hc 3) v≤1 :=
    ((rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).1 v).1 hv
  by_contra hnot
  have ht1 : faceCornerCount (boundaryArray Y c hY hc 3) v=1 := by omega
  have hdiag := (diagonalGraph_typed_degrees Y c hY hc hcupper hirr hsupport v).2.2.1 hv ht1
  have hsubset : (diagonalGraph hsupport).neighborFinset v ⊆ (degreeThreeVertices Y c).erase v := by
    intro w hw
    have hadj := ((diagonalGraph hsupport).mem_neighborFinset v w).mp hw
    apply Finset.mem_erase.mpr
    refine ⟨((diagonalGraph hsupport).ne_of_adj hadj).symm,?_⟩
    have h3 := diagonalGraph_high_neighbor_degree_three Y c hY hc hcupper hirr hbound hne hsupport v w hv ht1 hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩
  have hle := Finset.card_le_card hsubset
  have hvset : v ∈ degreeThreeVertices Y c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
  rw [Finset.card_erase_of_mem hvset,hk] at hle
  change (diagonalGraph hsupport).degree v≤1 at hle
  omega

#print axioms diagonalGraph_high_neighbor_degree_three
#print axioms cube_k2_no_high
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k2.N_all_quads_contain_u =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def quadFacesAt {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (v : Fin 8) : Finset (QuadFace Y c hY hc) :=
  Finset.univ.filter (fun f => ∃ i, quadFaceVertex f i=v)

theorem quadFaceCornersAt_image_fst {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (v : Fin 8) :
    (quadFaceCornersAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) v).image Prod.fst=quadFacesAt v := by
  apply Finset.ext
  intro f
  simp only [Finset.mem_image,quadFaceCornersAt,quadFacesAt,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨g,i⟩,hg,hgf⟩
    exact ⟨i,hgf ▸ hg⟩
  · rintro ⟨i,hi⟩
    exact ⟨(f,i),hi,rfl⟩

theorem quadFacesAt_card {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1}
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) (v : Fin 8) :
    (quadFacesAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) v).card=(diagonalGraph hsupport).degree v := by
  rw [←quadFaceCornersAt_image_fst,diagonalGraph_degree_eq_corner_count hsupport v]
  apply Finset.card_image_of_injOn
  rintro ⟨f,i⟩ hi ⟨g,j⟩ hj hfg
  change f=g at hfg
  subst g
  have hvi := (Finset.mem_filter.mp hi).2
  have hvj := (Finset.mem_filter.mp hj).2
  exact Prod.ext rfl (quadFaceVertex_injective f hsupport (hvi.trans hvj.symm))





























theorem cube_k2_all_quads_contain_u (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=2) (v : Fin 8)
    (hv : Fintype.card (ContactNeighbor Y c v)=3) (f : QuadFace Y c hY hc) :
    ∃ i, quadFaceVertex f i=v := by
  have ht0 := cube_k2_no_high Y c hY hc hcupper hirr hbound hne hsupport hk v hv
  have hdegree := (diagonalGraph_typed_degrees Y c hY hc hcupper hirr hsupport v).2.2.2 hv ht0
  have heuler := sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport
  have hQ : Fintype.card (QuadFace Y c hY hc)=3 := by
    have hh := heuler.2.2.2.1
    rw [hk] at hh
    change 2*Fintype.card (QuadFace Y c hY hc)=4+2 at hh
    omega
  have heq : quadFacesAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) v=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hQ,quadFacesAt_card hsupport v,hdegree]
  have hf : f ∈ quadFacesAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) v := by rw [heq]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp hf).2

#print axioms quadFacesAt_card

#print axioms cube_k2_all_quads_contain_u
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k2.N_impossible =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem fin4_distinct_positions (i j : Fin 4) (h : i≠j) : j=i+1 ∨ j=i+2 ∨ j=i+3 := by
  fin_cases i <;> fin_cases j <;> simp_all

theorem quadFace_oriented_pair_unique {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f g : QuadFace Y c hY hc) (u v : Fin 8)
    (hf : ∃ i, quadFaceVertex f i=u ∧ quadFaceVertex f (i+1)=v)
    (hg : ∃ j, quadFaceVertex g j=u ∧ quadFaceVertex g (j+1)=v) : f=g := by
  obtain ⟨i,hi,hii⟩ := hf
  obtain ⟨j,hj,hjj⟩ := hg
  have hd : quadFaceDart f i=quadFaceDart g j := by
    apply actual_contactDart_ext
    · exact hi.trans hj.symm
    · exact (quadFaceDart_tip f i).trans (hii.trans (hjj.symm.trans (quadFaceDart_tip g j).symm))
  apply Subtype.ext
  exact (quadFaceDart_class f i).symm.trans
    ((congrArg (Quotient.mk (permutationOrbitSetoid (contactFaceNext Y c hY hc))) hd).trans
      (quadFaceDart_class g j))

theorem quadFace_contains_contact_pair {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (u v : Fin 8) (huv : u≠v) (hcontact : inner ℝ (Y u) (Y v)=c)
    (hu : ∃ i, quadFaceVertex f i=u) (hv : ∃ j, quadFaceVertex f j=v) :
    (∃ i, quadFaceVertex f i=u ∧ quadFaceVertex f (i+1)=v) ∨
    (∃ i, quadFaceVertex f i=v ∧ quadFaceVertex f (i+1)=u) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  have hij : i≠j := fun h => huv (hi.symm.trans ((congrArg (quadFaceVertex f) h).trans hj))
  rcases fin4_distinct_positions i j hij with h | h | h
  · exact Or.inl ⟨i,hi,(congrArg (quadFaceVertex f) h.symm).trans hj⟩
  · have hl := auxiliary_graphs_diagonal_noncontact f hirr hbound hsupport i
    have h0 : inner ℝ (Y (quadFaceVertex f i)) (Y (quadFaceVertex f (i+2)))=c :=
      (congrArg₂ (fun x y => inner ℝ (Y x) (Y y)) hi
        ((congrArg (quadFaceVertex f) h.symm).trans hj)).trans hcontact
    linarith
  · right
    refine ⟨j,hj,?_⟩
    have hh : j+1=i := by rw [h]; fin_cases i <;> decide
    exact (congrArg (quadFaceVertex f) hh).trans hi

theorem quadFace_contains_noncontact_pair {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc)
    (u v : Fin 8) (huv : u≠v) (hcontact : inner ℝ (Y u) (Y v)≠c)
    (hu : ∃ i, quadFaceVertex f i=u) (hv : ∃ j, quadFaceVertex f j=v) :
    ∃ i, quadFaceVertex f i=u ∧ quadFaceVertex f (i+2)=v := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  have hij : i≠j := fun h => huv (hi.symm.trans ((congrArg (quadFaceVertex f) h).trans hj))
  rcases fin4_distinct_positions i j hij with h | h | h
  · have hh := quadFaceVertex_side f i
    have ht : inner ℝ (Y u) (Y v)=c :=
      (congrArg₂ (fun x y => inner ℝ (Y x) (Y y)) hi
        ((congrArg (quadFaceVertex f) h.symm).trans hj)).symm.trans hh
    exact (hcontact ht).elim
  · exact ⟨i,hi,(congrArg (quadFaceVertex f) h.symm).trans hj⟩
  · have hji : j+1=i := by rw [h]; fin_cases i <;> decide
    have hh := quadFaceVertex_side f j
    have ht : inner ℝ (Y v) (Y u)=c :=
      (congrArg₂ (fun x y => inner ℝ (Y x) (Y y)) hj
        ((congrArg (quadFaceVertex f) hji).trans hi)).symm.trans hh
    exact (hcontact ((real_inner_comm _ _).trans ht)).elim

theorem quadFace_three_common_pair_impossible {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (F : Fin 3 → QuadFace Y c hY hc) (hinj : Function.Injective F) (u v : Fin 8) (huv : u≠v)
    (hu : ∀ k, ∃ i, quadFaceVertex (F k) i=u) (hv : ∀ k, ∃ i, quadFaceVertex (F k) i=v) : False := by
  have h01 : F 0≠F 1 := fun h => (by decide : (0:Fin 3)≠1) (hinj h)
  have h02 : F 0≠F 2 := fun h => (by decide : (0:Fin 3)≠2) (hinj h)
  have h12 : F 1≠F 2 := fun h => (by decide : (1:Fin 3)≠2) (hinj h)
  by_cases hcontact : inner ℝ (Y u) (Y v)=c
  · have ha := quadFace_contains_contact_pair (F 0) hirr hbound hsupport u v huv hcontact (hu 0) (hv 0)
    have hb := quadFace_contains_contact_pair (F 1) hirr hbound hsupport u v huv hcontact (hu 1) (hv 1)
    have hc' := quadFace_contains_contact_pair (F 2) hirr hbound hsupport u v huv hcontact (hu 2) (hv 2)
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc' with hc' | hc'
    all_goals first
      | exact h01 (quadFace_oriented_pair_unique (F 0) (F 1) _ _ ha hb)
      | exact h02 (quadFace_oriented_pair_unique (F 0) (F 2) _ _ ha hc')
      | exact h12 (quadFace_oriented_pair_unique (F 1) (F 2) _ _ hb hc')
  · obtain ⟨i,hi,hii⟩ := quadFace_contains_noncontact_pair (F 0) u v huv hcontact (hu 0) (hv 0)
    obtain ⟨j,hj,hjj⟩ := quadFace_contains_noncontact_pair (F 1) u v huv hcontact (hu 1) (hv 1)
    exact h01 (auxiliary_graphs_diagonal_simple (F 0) (F 1) hsupport i j
      (hi.trans hj.symm) (hii.trans hjj.symm)).1

theorem cube_k2_impossible (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=2) : False := by
  obtain ⟨u,v,huv,hset⟩ := Finset.card_eq_two.mp hk
  have hu : Fintype.card (ContactNeighbor Y c u)=3 := by
    have hh : u ∈ degreeThreeVertices Y c := by rw [hset]; simp
    exact (Finset.mem_filter.mp hh).2
  have hv : Fintype.card (ContactNeighbor Y c v)=3 := by
    have hh : v ∈ degreeThreeVertices Y c := by rw [hset]; simp
    exact (Finset.mem_filter.mp hh).2
  have heuler := sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport
  have hQ : Fintype.card (QuadFace Y c hY hc)=3 := by
    have hh := heuler.2.2.2.1
    rw [hk] at hh
    change 2*Fintype.card (QuadFace Y c hY hc)=4+2 at hh
    omega
  let e : Fin 3 ≃ QuadFace Y c hY hc :=
    (finIndexEquiv hQ.symm).trans (Fintype.equivFin (QuadFace Y c hY hc)).symm
  exact quadFace_three_common_pair_impossible hirr hbound hsupport e e.injective u v huv
    (fun k => cube_k2_all_quads_contain_u Y c hY hc hcupper hirr hbound hne hsupport hk u hu (e k))
    (fun k => cube_k2_all_quads_contain_u Y c hY hc hcupper hirr hbound hne hsupport hk v hv (e k))

#print axioms quadFace_three_common_pair_impossible
#print axioms cube_k2_impossible
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cubic_quads.N_root_faces =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

/-- A cyclic order on exactly three neighbors; all darts and graphs use Mathlib. -/
structure CubicRotationData where
  graph : SimpleGraph (Fin 8)
  order : ∀ v, Fin 3 ≃ graph.neighborSet v

def CubicRotationData.rotateAt (R : CubicRotationData) (v : Fin 8) :
    Equiv.Perm (R.graph.neighborSet v) :=
  ((R.order v).symm.trans (Equiv.addRight 1)).trans (R.order v)

theorem CubicRotationData.rotateAt_order (R : CubicRotationData) (v : Fin 8) (i : Fin 3) :
    R.rotateAt v (R.order v i)=R.order v (i+1) := by simp [rotateAt]

def CubicRotationData.faceNext (R : CubicRotationData) (d : R.graph.Dart) : R.graph.Dart :=
  R.graph.dartOfNeighborSet d.snd ((R.rotateAt d.snd).symm ⟨d.fst,d.adj.symm⟩)

def CubicRotationData.facePrevious (R : CubicRotationData) (d : R.graph.Dart) : R.graph.Dart :=
  (R.graph.dartOfNeighborSet d.fst (R.rotateAt d.fst ⟨d.snd,d.adj⟩)).symm

theorem CubicRotationData.faceNext_previous (R : CubicRotationData) (d : R.graph.Dart) :
    R.faceNext (R.facePrevious d)=d := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · rfl
  · change ((R.rotateAt d.fst).symm (R.rotateAt d.fst ⟨d.snd,d.adj⟩)).val=d.snd
    rw [Equiv.symm_apply_apply]

theorem CubicRotationData.facePrevious_next (R : CubicRotationData) (d : R.graph.Dart) :
    R.facePrevious (R.faceNext d)=d := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · change ((R.rotateAt d.snd) ((R.rotateAt d.snd).symm ⟨d.fst,d.adj.symm⟩)).val=d.fst
    rw [Equiv.apply_symm_apply]
  · rfl

theorem CubicRotationData.faceNext_injective (R : CubicRotationData) : Function.Injective R.faceNext :=
  Function.LeftInverse.injective R.facePrevious_next

@[simp] theorem CubicRotationData.faceNext_base (R : CubicRotationData) (d : R.graph.Dart) :
    (R.faceNext d).fst=d.snd := rfl

theorem CubicRotationData.faceNext_rotate (R : CubicRotationData) (d : R.graph.Dart) :
    R.rotateAt d.snd ⟨(R.faceNext d).snd,(R.faceNext d).adj⟩=⟨d.fst,d.adj.symm⟩ :=
  (R.rotateAt d.snd).apply_symm_apply _

theorem CubicRotationData.rotateAt_no_two_cycle (R : CubicRotationData) (v : Fin 8)
    (q : R.graph.neighborSet v) : R.rotateAt v (R.rotateAt v q)≠q := by
  obtain ⟨i,rfl⟩ := (R.order v).surjective q
  rw [R.rotateAt_order,R.rotateAt_order]
  intro hh
  have hi := (R.order v).injective hh
  fin_cases i <;> simp_all

theorem CubicRotationData.degree (R : CubicRotationData) (v : Fin 8) : R.graph.degree v=3 := by
  have h := Fintype.card_congr (R.order v)
  rw [Fintype.card_fin] at h
  exact (R.graph.card_neighborSet_eq_degree v).symm.trans h.symm

/-- The only face facts needed by the finite cubic construction. -/
structure CubicQuadData extends CubicRotationData where
  face_four : ∀ d : graph.Dart, toCubicRotationData.faceNext (toCubicRotationData.faceNext
    (toCubicRotationData.faceNext (toCubicRotationData.faceNext d)))=d
  opposite_distinct : ∀ d : graph.Dart, d.fst≠(toCubicRotationData.faceNext d).snd
  opposite_nonadjacent : ∀ d : graph.Dart, ¬ graph.Adj d.fst (toCubicRotationData.faceNext d).snd

def CubicQuadData.rootDart (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) : Q.graph.Dart :=
  Q.graph.dartOfNeighborSet o (Q.order o i)

def CubicQuadData.rootNeighbor (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) : Fin 8 :=
  (Q.order o i).val

def CubicQuadData.rootOpposite (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) : Fin 8 :=
  (Q.faceNext (Q.rootDart o i)).snd

theorem CubicQuadData.face_third_previous (Q : CubicQuadData) (d : Q.graph.Dart) :
    Q.faceNext (Q.faceNext (Q.faceNext d))=Q.facePrevious d := by
  apply Q.faceNext_injective
  rw [Q.face_four,Q.faceNext_previous]

theorem CubicQuadData.root_third_dart (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    Q.faceNext (Q.faceNext (Q.faceNext (Q.rootDart o i)))=
      (Q.rootDart o (i+1)).symm := by
  rw [Q.face_third_previous]
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · change (Q.rotateAt o (Q.order o i)).val=(Q.order o (i+1)).val
    rw [Q.rotateAt_order]
  · rfl

theorem CubicQuadData.root_second_tip (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    (Q.faceNext (Q.faceNext (Q.rootDart o i))).snd=Q.rootNeighbor o (i+1) :=
  congrArg (fun d : Q.graph.Dart => d.fst) (Q.root_third_dart o i)

theorem cubic_quads_root_faces (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    Q.graph.Adj o (Q.rootNeighbor o i) ∧
    Q.graph.Adj (Q.rootNeighbor o i) (Q.rootOpposite o i) ∧
    Q.graph.Adj (Q.rootOpposite o i) (Q.rootNeighbor o (i+1)) ∧
    Q.graph.Adj (Q.rootNeighbor o (i+1)) o ∧
    o≠Q.rootOpposite o i ∧ ¬Q.graph.Adj o (Q.rootOpposite o i) := by
  refine ⟨(Q.order o i).property,(Q.faceNext (Q.rootDart o i)).adj,?_,
    (Q.order o (i+1)).property.symm,Q.opposite_distinct (Q.rootDart o i),Q.opposite_nonadjacent (Q.rootDart o i)⟩
  have h := (Q.faceNext (Q.faceNext (Q.rootDart o i))).adj
  exact (Q.root_second_tip o i) ▸ h

#print axioms CubicRotationData.rotateAt_no_two_cycle
#print axioms CubicRotationData.degree
#print axioms cubic_quads_root_faces
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cubic_quads.N_seven_distinct =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem CubicQuadData.rootNeighbor_injective (Q : CubicQuadData) (o : Fin 8) :
    Function.Injective (Q.rootNeighbor o) := by
  intro i j hij
  exact (Q.order o).injective (Subtype.ext hij)

@[simp] theorem CubicQuadData.rootNeighbor_ne_root (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    Q.rootNeighbor o i≠o := ((Q.graph.ne_of_adj ((cubic_quads_root_faces Q o i).1))).symm

@[simp] theorem CubicQuadData.rootOpposite_ne_root (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    Q.rootOpposite o i≠o := (Q.opposite_distinct (Q.rootDart o i)).symm

@[simp] theorem CubicQuadData.rootOpposite_ne_neighbor (Q : CubicQuadData) (o : Fin 8) (i j : Fin 3) :
    Q.rootOpposite o i≠Q.rootNeighbor o j := by
  intro h
  have hn := Q.opposite_nonadjacent (Q.rootDart o i)
  change ¬ Q.graph.Adj o (Q.rootOpposite o i) at hn
  rw [h] at hn
  exact hn (Q.order o j).property

theorem CubicQuadData.root_rotate_opposite_to_root (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    Q.rotateAt (Q.rootNeighbor o i)
      ⟨Q.rootOpposite o i,(cubic_quads_root_faces Q o i).2.1⟩ =
      ⟨o,(cubic_quads_root_faces Q o i).1.symm⟩ :=
  Q.faceNext_rotate (Q.rootDart o i)

theorem CubicQuadData.root_rotate_root_to_opposite (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    Q.rotateAt (Q.rootNeighbor o (i+1))
      ⟨o,(cubic_quads_root_faces Q o i).2.2.2.1⟩ =
      ⟨Q.rootOpposite o i,(cubic_quads_root_faces Q o i).2.2.1.symm⟩ := by
  let d : Q.graph.Dart := ⟨(Q.rootOpposite o i,Q.rootNeighbor o (i+1)),
    (cubic_quads_root_faces Q o i).2.2.1⟩
  have hd : Q.faceNext (Q.faceNext (Q.rootDart o i))=d := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext rfl (Q.root_second_tip o i)
  have hf : Q.faceNext d=(Q.rootDart o (i+1)).symm := by
    rw [←hd]
    exact Q.root_third_dart o i
  have hrot := Q.faceNext_rotate d
  have harg : (⟨(Q.faceNext d).snd,(Q.faceNext d).adj⟩ : Q.graph.neighborSet d.snd)=
      ⟨o,(cubic_quads_root_faces Q o i).2.2.2.1⟩ :=
    Subtype.ext (congrArg (fun e : Q.graph.Dart => e.snd) hf)
  exact (congrArg (Q.rotateAt d.snd) harg).symm.trans hrot

theorem CubicQuadData.rootOpposite_ne_next (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    Q.rootOpposite o i≠Q.rootOpposite o (i+1) := by
  intro heq
  let v := Q.rootNeighbor o (i+1)
  let q : Q.graph.neighborSet v := ⟨o,(cubic_quads_root_faces Q o i).2.2.2.1⟩
  let p : Q.graph.neighborSet v := ⟨Q.rootOpposite o i,(cubic_quads_root_faces Q o i).2.2.1.symm⟩
  have h1 : Q.rotateAt v q=p := Q.root_rotate_root_to_opposite o i
  have hp : p=⟨Q.rootOpposite o (i+1),(cubic_quads_root_faces Q o (i+1)).2.1⟩ :=
    Subtype.ext heq
  have h2 : Q.rotateAt v p=q :=
    (congrArg (Q.rotateAt v) hp).trans (Q.root_rotate_opposite_to_root o (i+1))
  exact Q.rotateAt_no_two_cycle v q ((congrArg (Q.rotateAt v) h1).trans h2)

theorem CubicQuadData.rootOpposite_injective (Q : CubicQuadData) (o : Fin 8) :
    Function.Injective (Q.rootOpposite o) := by
  intro i j hij
  by_contra hne
  have hcases : ∀ i j : Fin 3, i≠j → j=i+1 ∨ i=j+1 := by decide
  rcases hcases i j hne with h | h
  · exact Q.rootOpposite_ne_next o i ((h ▸ hij))
  · exact Q.rootOpposite_ne_next o j ((h ▸ hij).symm)

def CubicQuadData.rootSeven (Q : CubicQuadData) (o : Fin 8) : Fin 7 → Fin 8 :=
  ![o,Q.rootNeighbor o 0,Q.rootNeighbor o 1,Q.rootNeighbor o 2,
    Q.rootOpposite o 0,Q.rootOpposite o 1,Q.rootOpposite o 2]

theorem cubic_quads_seven_distinct (Q : CubicQuadData) (o : Fin 8) :
    Function.Injective (Q.rootSeven o) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals dsimp [CubicQuadData.rootSeven] at hij
  all_goals first
    | exact ((Q.rootNeighbor_ne_root o _) hij).elim
    | exact ((Q.rootNeighbor_ne_root o _) hij.symm).elim
    | exact ((Q.rootOpposite_ne_root o _) hij).elim
    | exact ((Q.rootOpposite_ne_root o _) hij.symm).elim
    | exact ((Q.rootOpposite_ne_neighbor o _ _) hij).elim
    | exact ((Q.rootOpposite_ne_neighbor o _ _) hij.symm).elim
    | have hh := Q.rootNeighbor_injective o hij; have hn := congrArg Fin.val hh; norm_num at hn
    | have hh := Q.rootOpposite_injective o hij; have hn := congrArg Fin.val hh; norm_num at hn

#print axioms CubicQuadData.rootOpposite_ne_next
#print axioms CubicQuadData.rootOpposite_injective
#print axioms cubic_quads_seven_distinct
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cubic_quads.N_eighth_vertex =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem CubicQuadData.root_neighborFinset (Q : CubicQuadData) (o : Fin 8) :
    Q.graph.neighborFinset o=Finset.univ.image (Q.rootNeighbor o) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact (Q.graph.mem_neighborFinset o _).mpr (Q.order o i).property
  · rw [Q.graph.card_neighborFinset_eq_degree,Q.degree,
      Finset.card_image_of_injective _ (Q.rootNeighbor_injective o),Finset.card_univ,Fintype.card_fin]

theorem CubicQuadData.root_neighbor_neighborFinset (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    Q.graph.neighborFinset (Q.rootNeighbor o i) = {o,Q.rootOpposite o i,Q.rootOpposite o (i+2)} := by
  have hnext : i+2+1=i := by fin_cases i <;> decide
  have hprev : Q.graph.Adj (Q.rootNeighbor o i) (Q.rootOpposite o (i+2)) := by
    have h := (cubic_quads_root_faces Q o (i+2)).2.2.1.symm
    rwa [hnext] at h
  have hxi : Q.rootOpposite o i≠Q.rootOpposite o (i+2) :=
    (Q.rootOpposite_injective o).ne (by fin_cases i <;> decide)
  have hcard : ({o,Q.rootOpposite o i,Q.rootOpposite o (i+2)} : Finset (Fin 8)).card=3 := by
    have h1 : Q.rootOpposite o i∉({Q.rootOpposite o (i+2)} : Finset (Fin 8)) :=
      fun h => hxi (Finset.mem_singleton.mp h)
    have h2 : o∉({Q.rootOpposite o i,Q.rootOpposite o (i+2)} : Finset (Fin 8)) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact Q.rootOpposite_ne_root o i h.symm
      · exact Q.rootOpposite_ne_root o (i+2) (Finset.mem_singleton.mp h).symm
    rw [Finset.card_insert_of_notMem h2,Finset.card_insert_of_notMem h1,Finset.card_singleton]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw
    · subst w
      exact (Q.graph.mem_neighborFinset _ _).mpr (cubic_quads_root_faces Q o i).1.symm
    · subst w
      exact (Q.graph.mem_neighborFinset _ _).mpr (cubic_quads_root_faces Q o i).2.1
    · subst w
      exact (Q.graph.mem_neighborFinset _ _).mpr hprev
  · rw [Q.graph.card_neighborFinset_eq_degree,Q.degree,hcard]

theorem CubicQuadData.rootSeven_contains_neighbor (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    ∃ j, Q.rootSeven o j=Q.rootNeighbor o i := by
  fin_cases i
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem CubicQuadData.rootSeven_contains_opposite (Q : CubicQuadData) (o : Fin 8) (i : Fin 3) :
    ∃ j, Q.rootSeven o j=Q.rootOpposite o i := by
  fin_cases i
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩

theorem cubic_quads_eighth_vertex (Q : CubicQuadData) (o : Fin 8) :
    ∃ z : Fin 8, (∀ j, Q.rootSeven o j≠z) ∧
      Q.graph.neighborFinset z=Finset.univ.image (Q.rootOpposite o) := by
  have hns : ¬ Function.Surjective (Q.rootSeven o) := by
    intro hsurj
    have hh := Fintype.card_le_of_surjective _ hsurj
    norm_num at hh
  simp only [Function.Surjective,not_forall,not_exists] at hns
  obtain ⟨z,hz⟩ := hns
  have hz0 : z≠o := fun h => hz 0 h.symm
  have hza (i : Fin 3) : z≠Q.rootNeighbor o i := by
    obtain ⟨j,hj⟩ := Q.rootSeven_contains_neighbor o i
    exact fun h => hz j (hj.trans h.symm)
  have hzx (i : Fin 3) : z≠Q.rootOpposite o i := by
    obtain ⟨j,hj⟩ := Q.rootSeven_contains_opposite o i
    exact fun h => hz j (hj.trans h.symm)
  have hno0 : ¬Q.graph.Adj z o := by
    intro hadj
    have hm := (Q.graph.mem_neighborFinset o z).mpr hadj.symm
    rw [Q.root_neighborFinset o] at hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    exact hza i hi.symm
  have hnoa (i : Fin 3) : ¬Q.graph.Adj z (Q.rootNeighbor o i) := by
    intro hadj
    have hm := (Q.graph.mem_neighborFinset _ z).mpr hadj.symm
    rw [Q.root_neighbor_neighborFinset o i] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.elim hz0 (fun h => h.elim (hzx i) (hzx (i+2)))
  let S := Finset.univ.image (Q.rootSeven o)
  have hScard : S.card=7 := by
    rw [Finset.card_image_of_injective _ (cubic_quads_seven_distinct Q o),Finset.card_univ,Fintype.card_fin]
  have hzS : z∉S := by
    rintro hm
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    exact hz j hj
  have hcover : insert z S=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hzS,hScard,Finset.card_univ,Fintype.card_fin]
  have hsub : Q.graph.neighborFinset z ⊆ Finset.univ.image (Q.rootOpposite o) := by
    intro w hw
    have hadj := (Q.graph.mem_neighborFinset z w).mp hw
    have hm : w∈insert z S := by rw [hcover]; exact Finset.mem_univ _
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact (Q.graph.irrefl hadj).elim
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
      fin_cases j
      · exact (hno0 hadj).elim
      · exact (hnoa 0 hadj).elim
      · exact (hnoa 1 hadj).elim
      · exact (hnoa 2 hadj).elim
      · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
  refine ⟨z,hz,Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [Finset.card_image_of_injective _ (Q.rootOpposite_injective o),Finset.card_univ,Fintype.card_fin,
    Q.graph.card_neighborFinset_eq_degree,Q.degree]

#print axioms CubicQuadData.root_neighbor_neighborFinset
#print axioms cubic_quads_eighth_vertex
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cubic_quads.N_cube_labeling =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

abbrev CubeVertex := Fin 2 × Fin 4

def HasSpanningCube (G : SimpleGraph (Fin 8)) : Prop :=
  ∃ e : CubeVertex ≃ Fin 8, ∀ i j : Fin 4, i≠j → G.Adj (e (0,i)) (e (1,j))

def cubicCubeLabel (Q : CubicQuadData) (o z : Fin 8) (v : CubeVertex) : Fin 8 :=
  if v.1=0 then ![o,Q.rootOpposite o 0,Q.rootOpposite o 1,Q.rootOpposite o 2] v.2
  else ![z,Q.rootNeighbor o 2,Q.rootNeighbor o 0,Q.rootNeighbor o 1] v.2

theorem cubicCubeLabel_injective (Q : CubicQuadData) (o z : Fin 8)
    (hz : ∀ j, Q.rootSeven o j≠z) : Function.Injective (cubicCubeLabel Q o z) := by
  have hz0 : o≠z := hz 0
  have hza (i : Fin 3) : Q.rootNeighbor o i≠z := by
    obtain ⟨j,hj⟩ := Q.rootSeven_contains_neighbor o i
    exact fun h => hz j (hj.trans h)
  have hzx (i : Fin 3) : Q.rootOpposite o i≠z := by
    obtain ⟨j,hj⟩ := Q.rootSeven_contains_opposite o i
    exact fun h => hz j (hj.trans h)
  rintro ⟨i,j⟩ ⟨k,l⟩ hij
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals try rfl
  all_goals dsimp [cubicCubeLabel] at hij
  all_goals first
    | exact (hz0 hij).elim
    | exact (hz0 hij.symm).elim
    | exact ((hza _) hij).elim
    | exact ((hza _) hij.symm).elim
    | exact ((hzx _) hij).elim
    | exact ((hzx _) hij.symm).elim
    | exact ((Q.rootNeighbor_ne_root o _) hij).elim
    | exact ((Q.rootNeighbor_ne_root o _) hij.symm).elim
    | exact ((Q.rootOpposite_ne_root o _) hij).elim
    | exact ((Q.rootOpposite_ne_root o _) hij.symm).elim
    | exact ((Q.rootOpposite_ne_neighbor o _ _) hij).elim
    | exact ((Q.rootOpposite_ne_neighbor o _ _) hij.symm).elim
    | have hh := Q.rootNeighbor_injective o hij; have hn := congrArg Fin.val hh; norm_num at hn
    | have hh := Q.rootOpposite_injective o hij; have hn := congrArg Fin.val hh; norm_num at hn

theorem cubicCubeLabel_contacts (Q : CubicQuadData) (o z : Fin 8)
    (hz : ∀ i, Q.graph.Adj z (Q.rootOpposite o i)) :
    ∀ i j : Fin 4, i≠j → Q.graph.Adj (cubicCubeLabel Q o z (0,i)) (cubicCubeLabel Q o z (1,j)) := by
  have h0 := cubic_quads_root_faces Q o 0
  have h1 := cubic_quads_root_faces Q o 1
  have h2 := cubic_quads_root_faces Q o 2
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  all_goals dsimp [cubicCubeLabel]
  all_goals first
    | exact h0.1
    | exact h1.1
    | exact h2.1
    | exact h0.2.1.symm
    | exact h1.2.1.symm
    | exact h2.2.1.symm
    | exact h0.2.2.1
    | exact h1.2.2.1
    | exact h2.2.2.1
    | exact (hz 0).symm
    | exact (hz 1).symm
    | exact (hz 2).symm

theorem cubic_quads_cube_labeling (Q : CubicQuadData) : HasSpanningCube Q.graph := by
  obtain ⟨z,hz,hneighbors⟩ := cubic_quads_eighth_vertex Q 0
  have hzadj (i : Fin 3) : Q.graph.Adj z (Q.rootOpposite 0 i) := by
    apply (Q.graph.mem_neighborFinset _ _).mp
    rw [hneighbors]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let e : CubeVertex ≃ Fin 8 := Equiv.ofBijective (cubicCubeLabel Q 0 z)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨cubicCubeLabel_injective Q 0 z hz,by decide⟩)
  exact ⟨e,cubicCubeLabel_contacts Q 0 z hzadj⟩

#print axioms cubicCubeLabel_injective
#print axioms cubicCubeLabel_contacts
#print axioms cubic_quads_cube_labeling
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cubic_quads.N_assemble =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cubic_spanningCube_exact (G : SimpleGraph (Fin 8)) (hdegree : ∀ v, G.degree v=3)
    (e : CubeVertex ≃ Fin 8)
    (hcontact : ∀ i j : Fin 4, i≠j → G.Adj (e (0,i)) (e (1,j))) :
    ∀ u v : CubeVertex, G.Adj (e u) (e v) ↔ u.1≠v.1 ∧ u.2≠v.2 := by
  rintro ⟨t,i⟩ ⟨t',i'⟩
  let S := (Finset.univ.erase i).image (fun j => e (t+1,j))
  have hinj : Function.Injective (fun j : Fin 4 => e (t+1,j)) :=
    fun j k h => congrArg Prod.snd (e.injective h)
  have hScard : S.card=3 := by
    rw [Finset.card_image_of_injective _ hinj,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
  have hSsub : S ⊆ G.neighborFinset (e (t,i)) := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    have hji : j≠i := (Finset.mem_erase.mp hj).1
    apply (G.mem_neighborFinset _ _).mpr
    fin_cases t
    · exact hcontact i j hji.symm
    · exact (hcontact j i hji).symm
  have hneighbors : G.neighborFinset (e (t,i))=S := by
    symm
    apply Finset.eq_of_subset_of_card_le hSsub
    rw [G.card_neighborFinset_eq_degree,hdegree,hScard]
  constructor
  · intro hadj
    have hm := (G.mem_neighborFinset _ _).mpr hadj
    rw [hneighbors] at hm
    obtain ⟨j,hj,hjv⟩ := Finset.mem_image.mp hm
    have he := e.injective hjv
    have hfirst : t+1=t' := congrArg Prod.fst he
    have hsecond : j=i' := congrArg Prod.snd he
    have hji : j≠i := (Finset.mem_erase.mp hj).1
    refine ⟨?_,fun hii => hji (hsecond.trans hii.symm)⟩
    intro htt
    have hh : t+1=t := hfirst.trans htt.symm
    have hn : ∀ t : Fin 2, t+1≠t := by decide
    exact hn t hh
  · rintro ⟨htt,hii⟩
    fin_cases t <;> fin_cases t'
    · exact (htt rfl).elim
    · exact hcontact i i' hii
    · exact (hcontact i' i hii.symm).symm
    · exact (htt rfl).elim

theorem cubic_quads_assemble (Q : CubicQuadData) :
    ∃ e : CubeVertex ≃ Fin 8, ∀ u v : CubeVertex,
      Q.graph.Adj (e u) (e v) ↔ u.1≠v.1 ∧ u.2≠v.2 := by
  obtain ⟨e,he⟩ := cubic_quads_cube_labeling Q
  exact ⟨e,cubic_spanningCube_exact Q.graph Q.degree e he⟩

#print axioms cubic_spanningCube_exact
#print axioms cubic_quads_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k08.N_all_equal =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def actualContactGraph (Y : Fin 8 → Point) (c : ℝ) : SimpleGraph (Fin 8) where
  Adj := ContactAdj Y c
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem cube_k08_all_equal (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=0) :
    ∀ v, Fintype.card (ContactNeighbor Y c v)=4 ∧
      faceCornerCount (boundaryArray Y c hY hc 3) v=3 := by
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (v : Fin 8) : Fintype.card (ContactNeighbor Y c v)=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound v (ha v)
    rw [←contactNeighbor_card_eq] at hh
    have hnot : Fintype.card (ContactNeighbor Y c v)≠3 := by
      intro h3
      have hm : v ∈ degreeThreeVertices Y c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩
      have hp := Finset.card_pos.mpr ⟨v,hm⟩
      omega
    omega
  have hsum := auxiliary_graphs_incidence_identity Y c hY hc hcupper hirr hbound hne hsupport
  have hH : (Finset.univ.filter (fun w => Fintype.card (ContactNeighbor Y c w)=3 ∧
      faceCornerCount (boundaryArray Y c hY hc 3) w=1)).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h3 := (Finset.mem_filter.mp hw).2.1
    have h4 := hd w
    omega
  change (∑ w, if Fintype.card (ContactNeighbor Y c w)=4 then
      3-faceCornerCount (boundaryArray Y c hY hc 3) w else 0)=_ at hsum
  rw [hH] at hsum
  intro v
  refine ⟨hd v,?_⟩
  have hle := Finset.single_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin 8))) =>
    Nat.zero_le (if Fintype.card (ContactNeighbor Y c w)=4 then
      3-faceCornerCount (boundaryArray Y c hY hc 3) w else 0)) (Finset.mem_univ v)
  rw [hsum,if_pos (hd v)] at hle
  have ht : faceCornerCount (boundaryArray Y c hY hc 3) v≤3 :=
    ((rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).1 v).2 (hd v)
  omega

theorem cube_k08_zero_height (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=0) : c=aInf := by
  let D := tiling_data_construct_existing_data Y c hY hc hcupper hirr hbound hne hsupport
  have heuler := sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport
  have hQ : D.quadCount=2 := by
    have hh := heuler.2.2.2.1
    rw [hk] at hh
    change 2*D.quadCount=4+0 at hh
    omega
  let f : Fin D.quadCount := ⟨0,by omega⟩
  have hE := cube_k08_all_equal Y c hY hc hcupper hirr hbound hne hsupport hk
  have hang (j : Fin 4) : D.angle f j=D.beta :=
    ((rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).2 f j).1
      (hE (D.quad f j)).1 (hE (D.quad f j)).2
  have htan := (rhombus_angles_alternating D hY hc f).2.2
  rw [hang 0,hang 1,←pow_two] at htan
  have hα := equilateral_angle_Ioo c hc
  have hcorner := (D.corner_geometry hY hc f 0).1
  rw [hang 0] at hcorner
  have hβ : D.beta ∈ Set.Ioo (0:ℝ) Real.pi := by
    change 0<D.alpha ∧ D.alpha<Real.pi/2 at hα
    constructor <;> linarith [Real.pi_pos,hα.1,hα.2,hcorner.1,hcorner.2]
  have hratio0 : 0<c/(1+c) := div_pos hc.1 (by linarith [hc.1])
  have hratio1 : c/(1+c)<1 := (div_lt_one (by linarith [hc.1])).mpr (by linarith)
  have hcos : Real.cos D.alpha=c/(1+c) := Real.cos_arccos (by linarith) hratio1.le
  have hid := packing_tan_polynomial_identity c D.alpha D.beta hc hcos rfl hβ
  rw [htan] at hid
  have hcne : c≠0 := hc.1.ne'
  have hden : (1-c)^2*(1+2*c)≠0 := by
    have h1 : 0<1-c := by linarith [hc.2]
    have h2 : 0<1+2*c := by linarith [hc.1]
    exact mul_ne_zero (pow_ne_zero 2 h1.ne') h2.ne' 
  have hpoly : 7*c^2+2*c-1=0 := by
    have hz : (1+c)*(7*c^2+2*c-1)=0 := by
      have hh : (1+c)*(7*c^2+2*c-1)/((1-c)^2*(1+2*c))=0 := by
        rw [←hid]
        field_simp [hcne]
        ring
      exact (div_eq_zero_iff.mp hh).resolve_right hden
    rcases mul_eq_zero.mp hz with h | h
    · linarith [hc.1]
    · exact h
  have ha := aInf_quadratic
  have hap := aInf_mem_Ioo.1
  have hfactor : (c-aInf)*(7*(c+aInf)+2)=0 := by nlinarith
  rcases mul_eq_zero.mp hfactor with h | h
  · exact sub_eq_zero.mp h
  · linarith [hc.1]

theorem cube_k08_zero_rigid (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=0) : SquareAntiprismVerification.Congruent Y P := by
  have heq := cube_k08_zero_height Y c hY hc hcupper hirr hbound hne hsupport hk
  subst c
  exact contact_tiling_rigidity Y hY hbound
    (tiling_data_construct_existing_data Y aInf hY hc hcupper hirr hbound hne hsupport)
    (tiling_data_boundary_adjacency Y aInf hY hc hcupper hirr hbound hne hsupport)

#print axioms cube_k08_all_equal
#print axioms cube_k08_zero_height
#print axioms cube_k08_zero_rigid
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k08.N_delete_matching =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def packingCubeIndex (v : CubeVertex) : Fin 8 :=
  if v.1=0 then ![0,2,4,6] v.2 else ![5,7,3,1] v.2

def packingCubeEquiv : CubeVertex ≃ Fin 8 :=
  Equiv.ofBijective packingCubeIndex (by decide)

theorem packingCube_contacts (i j : Fin 4) (hij : i≠j) :
    inner ℝ (P (packingCubeIndex (0,i))) (P (packingCubeIndex (1,j)))=aInf := by
  unfold P
  rw [X_eq_Xc]
  have hs2 : Real.sqrt (2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have hra : Real.sqrt (1-aInf)^2=1-aInf := Real.sq_sqrt (by linarith [aInf_mem_Ioo.2])
  have hha : Real.sqrt aInf^2=aInf := Real.sq_sqrt aInf_mem_Ioo.1.le
  have hrel : (1-aInf)*Real.sqrt 2=4*aInf := by
    unfold aInf
    nlinarith
  have hrr : Real.sqrt (1-aInf)^2*Real.sqrt 2=4*aInf := by rw [hra,hrel]
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  all_goals simp [packingCubeIndex,Xc,inner_vec3,r,h]
  all_goals nlinarith [hs2,hra,hha,hrel,hrr]

theorem congruent_packing_has_cube (Y : Fin 8 → Point)
    (h : SquareAntiprismVerification.Congruent Y P) :
    HasSpanningCube (actualContactGraph Y aInf) := by
  obtain ⟨U,σ,hσ⟩ := h
  let e : CubeVertex ≃ Fin 8 := packingCubeEquiv.trans σ
  refine ⟨e,?_⟩
  intro i j hij
  constructor
  · intro he
    have hp := e.injective he
    have h01 := congrArg Prod.fst hp
    norm_num at h01
  · have hinner := U.inner_map_map (Y (e (0,i))) (Y (e (1,j)))
    have hi : P (packingCubeIndex (0,i))=U (Y (e (0,i))) := hσ _
    have hj : P (packingCubeIndex (1,j))=U (Y (e (1,j))) := hσ _
    calc
      inner ℝ (Y (e (0,i))) (Y (e (1,j))) =
          inner ℝ (U (Y (e (0,i)))) (U (Y (e (1,j)))) := hinner.symm
      _ = inner ℝ (P (packingCubeIndex (0,i))) (P (packingCubeIndex (1,j))) :=
        congrArg₂ (inner ℝ) hi.symm hj.symm
      _ = aInf := packingCube_contacts i j hij

theorem cube_k08_delete_matching (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=0) :
    HasSpanningCube (actualContactGraph Y c) := by
  have hr := cube_k08_zero_rigid Y c hY hc hcupper hirr hbound hne hsupport hk
  have heq := cube_k08_zero_height Y c hY hc hcupper hirr hbound hne hsupport hk
  subst c
  exact congruent_packing_has_cube Y hr

#print axioms packingCube_contacts
#print axioms congruent_packing_has_cube
#print axioms cube_k08_delete_matching
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k08.N_all_cubic =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def actualNeighborEquiv (Y : Fin 8 → Point) (c : ℝ) (v : Fin 8) :
    ContactNeighbor Y c v ≃ (actualContactGraph Y c).neighborSet v where
  toFun q := ⟨q.val,q.property.1.symm,q.property.2⟩
  invFun q := ⟨q.val,q.property.1.symm,q.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def actualDartEquiv (Y : Fin 8 → Point) (c : ℝ) :
    ContactDart Y c ≃ (actualContactGraph Y c).Dart where
  toFun d := (actualContactGraph Y c).dartOfNeighborSet d.1 (actualNeighborEquiv Y c d.1 d.2)
  invFun d := ⟨d.fst,⟨d.snd,d.adj.1.symm,d.adj.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def actualCubicRotation (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hd : ∀ v, Fintype.card (ContactNeighbor Y c v)=3) :
    CubicRotationData where
  graph := actualContactGraph Y c
  order v := (Classical.choose (contactRotateAt_fin_cycle hY hc v 3 (hd v))).trans
    (actualNeighborEquiv Y c v)

theorem actualCubicRotation_rotate (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hd : ∀ v, Fintype.card (ContactNeighbor Y c v)=3)
    (v : Fin 8) (q : ContactNeighbor Y c v) :
    (actualCubicRotation Y c hY hc hd).rotateAt v (actualNeighborEquiv Y c v q)=
      actualNeighborEquiv Y c v (contactRotateAt Y c hY hc v q) := by
  let e := Classical.choose (contactRotateAt_fin_cycle hY hc v 3 (hd v))
  obtain ⟨i,rfl⟩ := e.surjective q
  have he := Classical.choose_spec (contactRotateAt_fin_cycle hY hc v 3 (hd v)) i
  change (actualCubicRotation Y c hY hc hd).rotateAt v
    ((actualCubicRotation Y c hY hc hd).order v i)=_
  rw [CubicRotationData.rotateAt_order]
  exact congrArg (actualNeighborEquiv Y c v) he.symm

theorem actualCubicRotation_rotate_inverse (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hd : ∀ v, Fintype.card (ContactNeighbor Y c v)=3)
    (v : Fin 8) (q : ContactNeighbor Y c v) :
    ((actualCubicRotation Y c hY hc hd).rotateAt v).symm (actualNeighborEquiv Y c v q)=
      actualNeighborEquiv Y c v ((contactRotateAt Y c hY hc v).symm q) := by
  apply ((actualCubicRotation Y c hY hc hd).rotateAt v).injective
  exact ((actualCubicRotation Y c hY hc hd).rotateAt v).apply_symm_apply _ |>.trans
    ((actualCubicRotation_rotate Y c hY hc hd v ((contactRotateAt Y c hY hc v).symm q)).trans
      (congrArg (actualNeighborEquiv Y c v) ((contactRotateAt Y c hY hc v).apply_symm_apply q))).symm

theorem actualCubicRotation_next (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hd : ∀ v, Fintype.card (ContactNeighbor Y c v)=3)
    (d : ContactDart Y c) :
    (actualCubicRotation Y c hY hc hd).faceNext (actualDartEquiv Y c d)=
      actualDartEquiv Y c (contactFaceNext Y c hY hc d) := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · rfl
  · let q : ContactNeighbor Y c d.2.val :=
      ⟨d.1,d.2.property.1.symm,(real_inner_comm _ _).trans d.2.property.2⟩
    exact congrArg Subtype.val (actualCubicRotation_rotate_inverse Y c hY hc hd d.2.val q)

theorem quadFaceDart_next {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) :
    contactFaceNext Y c hY hc (quadFaceDart f i)=quadFaceDart f (i+1) := by
  let C := boundaryOrbitCycle Y c hY hc f.val
  change contactFaceNext Y c hY hc (C.point (Fin.cast f.property.symm i))=
    C.point (Fin.cast f.property.symm (i+1))
  rw [fin_cast_add_one]
  exact C.step _

theorem cube_k08_degree_three (Y : Fin 8 → Point) (c : ℝ)
    (hk : (degreeThreeVertices Y c).card=8) :
    ∀ v, Fintype.card (ContactNeighbor Y c v)=3 := by
  have hfull : degreeThreeVertices Y c=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hk.ge)
  intro v
  have hm : v ∈ degreeThreeVertices Y c := hfull ▸ Finset.mem_univ v
  exact (Finset.mem_filter.mp hm).2

theorem cube_k08_all_faces_four (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=8) :
    ∀ f : ContactBoundaryOrbit Y c hY hc, (boundaryOrbitCycle Y c hY hc f).size+1=4 := by
  have heuler := sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport
  have hT : Fintype.card (BoundaryOfLength Y c hY hc 3)=0 := by
    have hh := heuler.2.2.1
    rw [hk] at hh
    exact hh
  intro f
  rcases face_lengths_length_three_four (boundaryOrbitCycle Y c hY hc f) hirr hcupper
    (hsupport _) with h3 | h4
  · have hpos : 0 < Fintype.card (BoundaryOfLength Y c hY hc 3) :=
      Fintype.card_pos_iff.mpr ⟨⟨f,h3⟩⟩
    omega
  · exact h4

theorem every_contactDart_quad {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (hall : ∀ f : ContactBoundaryOrbit Y c hY hc, (boundaryOrbitCycle Y c hY hc f).size+1=4)
    (d : ContactDart Y c) : ∃ f : QuadFace Y c hY hc, ∃ i : Fin 4, quadFaceDart f i=d := by
  obtain ⟨⟨g,j⟩,heq⟩ := (cyclePartitionMap_bijective (contactFaceNext Y c hY hc)).2 d
  let f : QuadFace Y c hY hc := ⟨g,hall g⟩
  refine ⟨f,Fin.cast (hall g) j,?_⟩
  change (boundaryOrbitCycle Y c hY hc g).point (Fin.cast (hall g).symm (Fin.cast (hall g) j))=d
  have hcast : Fin.cast (hall g).symm (Fin.cast (hall g) j)=j := Fin.ext rfl
  rw [hcast]
  exact heq

def actualCubicQuad (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hd : ∀ v, Fintype.card (ContactNeighbor Y c v)=3)
    (hall : ∀ f : ContactBoundaryOrbit Y c hY hc, (boundaryOrbitCycle Y c hY hc f).size+1=4) :
    CubicQuadData where
  toCubicRotationData := actualCubicRotation Y c hY hc hd
  face_four := by
    intro d
    obtain ⟨d,rfl⟩ := (actualDartEquiv Y c).surjective d
    obtain ⟨f,i,rfl⟩ := every_contactDart_quad hY hc hall d
    rw [actualCubicRotation_next,quadFaceDart_next,actualCubicRotation_next,quadFaceDart_next,
      actualCubicRotation_next,quadFaceDart_next,actualCubicRotation_next,quadFaceDart_next]
    congr 2
    fin_cases i <;> decide
  opposite_distinct := by
    intro d
    obtain ⟨d,rfl⟩ := (actualDartEquiv Y c).surjective d
    obtain ⟨f,i,rfl⟩ := every_contactDart_quad hY hc hall d
    rw [actualCubicRotation_next,quadFaceDart_next]
    change (quadFaceDart f i).1≠(quadFaceDart f (i+1)).2.val
    rw [quadFaceDart_fst,quadFaceDart_tip]
    intro he
    have hh := quadFaceVertex_injective f hsupport he
    have hn : ∀ i : Fin 4, i≠i+1+1 := by decide
    exact hn i hh
  opposite_nonadjacent := by
    intro d
    obtain ⟨d,rfl⟩ := (actualDartEquiv Y c).surjective d
    obtain ⟨f,i,rfl⟩ := every_contactDart_quad hY hc hall d
    rw [actualCubicRotation_next,quadFaceDart_next]
    change ¬ContactAdj Y c (quadFaceDart f i).1 (quadFaceDart f (i+1)).2.val
    rw [quadFaceDart_fst,quadFaceDart_tip]
    intro h
    have hlt := auxiliary_graphs_diagonal_noncontact f hirr hbound hsupport i
    rw [show i+1+1=i+2 by fin_cases i <;> decide] at h
    exact hlt.ne h.2

theorem cube_k08_all_cubic (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=8) :
    HasSpanningCube (actualContactGraph Y c) := by
  let Q := actualCubicQuad Y c hY hc hirr hbound hsupport (cube_k08_degree_three Y c hk)
    (cube_k08_all_faces_four Y c hY hc hcupper hirr hbound hne hsupport hk)
  exact cubic_quads_cube_labeling Q















#print axioms cube_k08_all_cubic
#print axioms actualCubicRotation_next
#print axioms quadFaceDart_next
#print axioms cube_k08_degree_three
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k08.N_assemble =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cube_k08_assemble (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=8 ∨ (degreeThreeVertices Y c).card=0) :
    HasSpanningCube (actualContactGraph Y c) := by
  rcases hk with h8 | h0
  · exact cube_k08_all_cubic Y c hY hc hcupper hirr hbound hne hsupport h8
  · exact cube_k08_delete_matching Y c hY hc hcupper hirr hbound hne hsupport h0

#print axioms cube_k08_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4.N_types_fixed =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem four_four_triangle_types (d t : Fin 8 → ℕ)
    (hd : ∀ v,d v=3 ∨ d v=4)
    (hk : (Finset.univ.filter (fun v => d v=3)).card=4)
    (ht3 : ∀ v,d v=3 → t v≤1) (ht4 : ∀ v,d v=4 → t v≤2)
    (hbalance : (∑ v, if d v=4 then 3-t v else 0)=
      (Finset.univ.filter (fun v => d v=3 ∧ t v=1)).card) :
    ∀ v,(d v=3 → t v=1) ∧ (d v=4 → t v=2) := by
  have hc4 : (Finset.univ.filter (fun v => d v=4)).card=4 := by
    have hv (v : Fin 8) : (if d v=3 then 1 else 0)+(if d v=4 then 1 else 0)=(1:ℕ) := by
      rcases hd v with h | h <;> simp [h]
    have hh := congrArg (fun f : Fin 8 → ℕ => ∑ v,f v) (funext hv)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one] at hh
    simp only [Finset.card_filter] at hk ⊢
    omega
  have hH : (Finset.univ.filter (fun v => d v=3 ∧ t v=1)).card≤4 := by
    rw [←hk]
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2.1⟩
  have hdef (v : Fin 8) : (if d v=4 then 1 else 0)≤(if d v=4 then 3-t v else 0) := by
    by_cases hv : d v=4
    · have hh := ht4 v hv
      simp only [hv,↓reduceIte]
      omega
    · simp [hv]
  have hsum : (∑ v, if d v=4 then 3-t v else 0)=4 := by
    have hh := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin 8))) => hdef v)
    have hcard : (∑ v : Fin 8, if d v=4 then 1 else 0)=4 := by
      simpa only [Finset.card_filter] using hc4
    omega
  have hHfull : (Finset.univ.filter (fun v => d v=3 ∧ t v=1))=
      (Finset.univ.filter (fun v => d v=3)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2.1⟩
    · omega
  have heq : ∀ v : Fin 8,(if d v=4 then 1 else 0)=(if d v=4 then 3-t v else 0) := by
    intro v
    apply (Finset.sum_eq_sum_iff_of_le (fun v (_ : v ∈ (Finset.univ : Finset (Fin 8))) => hdef v)).mp ?_ v (Finset.mem_univ _)
    simpa only [Finset.card_filter] using hc4.trans hsum.symm
  intro v
  constructor
  · intro hv
    have hm : v ∈ Finset.univ.filter (fun v => d v=3) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
    rw [←hHfull] at hm
    exact (Finset.mem_filter.mp hm).2.2
  · intro hv
    have hh := heq v
    have ht := ht4 v hv
    simp only [hv,↓reduceIte] at hh
    omega

theorem cube_k4_types_fixed (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4)
    (hnoE : ∀ v,Fintype.card (ContactNeighbor Y c v)=4 →
      faceCornerCount (boundaryArray Y c hY hc 3) v≠3) :
    ∀ v,(Fintype.card (ContactNeighbor Y c v)=3 → faceCornerCount (boundaryArray Y c hY hc 3) v=1) ∧
      (Fintype.card (ContactNeighbor Y c v)=4 → faceCornerCount (boundaryArray Y c hY hc 3) v=2) := by
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (v : Fin 8) : Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound v (ha v)
    rw [←contactNeighbor_card_eq] at hh
    omega
  have ht := (rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).1
  apply four_four_triangle_types (fun v => Fintype.card (ContactNeighbor Y c v))
    (faceCornerCount (boundaryArray Y c hY hc 3)) hd hk (fun v => (ht v).1)
  · intro v hv
    have hh := (ht v).2 hv
    change faceCornerCount (boundaryArray Y c hY hc 3) v≤3 at hh
    have hn := hnoE v hv
    omega
  · exact auxiliary_graphs_incidence_identity Y c hY hc hcupper hirr hbound hne hsupport

#print axioms four_four_triangle_types
#print axioms cube_k4_types_fixed
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4.N_quads_alternate =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem degree_three_four_count (d : Fin 8 → ℕ) (hd : ∀ v,d v=3 ∨ d v=4) :
    (Finset.univ.filter (fun v => d v=3)).card+(Finset.univ.filter (fun v => d v=4)).card=8 := by
  have hv (v : Fin 8) : (if d v=3 then 1 else 0)+(if d v=4 then 1 else 0)=(1:ℕ) := by
    rcases hd v with h | h <;> simp [h]
  have hh := congrArg (fun f : Fin 8 → ℕ => ∑ v,f v) (funext hv)
  simpa only [Finset.card_filter,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] using hh

theorem quad_not_in_four_vertex_diagonal_class (D G : SimpleGraph (Fin 8))
    (C : Finset (Fin 8)) (hC : C.card=4) (v : Fin 4 → Fin 8)
    (hinj : Function.Injective v) (hside : ∀ i,G.Adj (v i) (v (i+1)))
    (hdisjoint : ∀ a b,D.Adj a b → ¬G.Adj a b)
    (hclosed : ∀ a∈C,∀ b,D.Adj a b → b∈C)
    (hdegree : D.degree (v 0)=2) : ¬∀ i,v i∈C := by
  intro hall
  have himage : Finset.univ.image v=C := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact hall i
    · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin,hC]
  have hsub : D.neighborFinset (v 0)⊆{v 2} := by
    intro a ha
    have hadj := (D.mem_neighborFinset _ _).mp ha
    have hac := hclosed (v 0) (hall 0) a hadj
    rw [←himage] at hac
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hac
    fin_cases i
    · exact (D.irrefl hadj).elim
    · exact (hdisjoint _ _ hadj (hside 0)).elim
    · exact Finset.mem_singleton.mpr rfl
    · exact (hdisjoint _ _ hadj (G.adj_symm (hside 3))).elim
  have hh := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree,hdegree,Finset.card_singleton] at hh
  omega

theorem cube_k4_quads_alternate (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4)
    (hnoE : ∀ v,Fintype.card (ContactNeighbor Y c v)=4 →
      faceCornerCount (boundaryArray Y c hY hc 3) v≠3)
    (f : QuadFace Y c hY hc) :
    let d := fun v => Fintype.card (ContactNeighbor Y c v)
    ∀ i, d (quadFaceVertex f i)≠d (quadFaceVertex f (i+1)) ∧
      d (quadFaceVertex f i)=d (quadFaceVertex f (i+2)) := by
  let d := fun v => Fintype.card (ContactNeighbor Y c v)
  let t := faceCornerCount (boundaryArray Y c hY hc 3)
  let D := diagonalGraph hsupport
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (v : Fin 8) : d v=3 ∨ d v=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound v (ha v)
    rw [←contactNeighbor_card_eq] at hh
    change Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4
    omega
  have ht := cube_k4_types_fixed Y c hY hc hcupper hirr hbound hne hsupport hk hnoE
  have hpres (v w : Fin 8) (hadj : D.Adj v w) : d v=d w := by
    have hnot := (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport v w hadj).2.2
    have hrev := (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport w v
      (D.adj_symm hadj)).2.2
    rcases hd v with hv | hv <;> rcases hd w with hw | hw
    · exact hv.trans hw.symm
    · exact (hrev ⟨hw,((ht w).2 hw).le,hv,(ht v).1 hv⟩).elim
    · exact (hnot ⟨hv,((ht v).2 hv).le,hw,(ht w).1 hw⟩).elim
    · exact hv.trans hw.symm
  have hdeg (v : Fin 8) : D.degree v=2 := by
    have hh := auxiliary_graphs_diagonal_degrees Y c hY hc hcupper hirr hsupport v
    change D.degree v+faceCornerCount (boundaryArray Y c hY hc 3) v=
      Fintype.card (ContactNeighbor Y c v) at hh
    rcases hd v with hv | hv
    · have htt := (ht v).1 hv
      change Fintype.card (ContactNeighbor Y c v)=3 at hv
      rw [htt,hv] at hh
      omega
    · have htt := (ht v).2 hv
      change Fintype.card (ContactNeighbor Y c v)=4 at hv
      rw [htt,hv] at hh
      omega
  let v := quadFaceVertex f
  have hopp (i : Fin 4) : d (v i)=d (v (i+2)) := hpres _ _ ⟨f,i,rfl,rfl⟩
  have hclass : (Finset.univ.filter (fun a => d a=d (v 0))).card=4 := by
    have hc34 := degree_three_four_count d hd
    have hc3 : (Finset.univ.filter (fun a => d a=3)).card=4 := hk
    rcases hd (v 0) with hh | hh
    · rw [hh]
      exact hc3
    · rw [hh]
      omega
  have hnot : ¬∀ i,d (v i)=d (v 0) := by
    intro hall
    apply quad_not_in_four_vertex_diagonal_class D (actualContactGraph Y c)
      (Finset.univ.filter (fun a => d a=d (v 0))) hclass v
      (quadFaceVertex_injective f hsupport)
      (fun i => ⟨fun he => (show i≠i+1 by fin_cases i <;> decide)
        (quadFaceVertex_injective f hsupport he),quadFaceVertex_side f i⟩)
      (fun a b hab hcontact => (diagonalGraph_noncontact hirr hbound hsupport a b hab).ne hcontact.2)
      (fun a ha b hab => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hpres a b hab).symm.trans (Finset.mem_filter.mp ha).2⟩) (hdeg (v 0))
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hall i⟩
  have h01 : d (v 0)≠d (v 1) := by
    intro he
    apply hnot
    intro i
    fin_cases i
    · rfl
    · exact he.symm
    · exact (hopp 0).symm
    · exact (hopp 1).symm.trans he.symm
  have h02 := hopp 0
  have h13 := hopp 1
  change d (v 0)=d (v 2) at h02
  change d (v 1)=d (v 3) at h13
  change ∀ i,d (v i)≠d (v (i+1)) ∧ d (v i)=d (v (i+2))
  intro i
  refine ⟨?_,hopp i⟩
  fin_cases i
  · exact h01
  · exact fun h => h01 (h02.trans h.symm)
  · exact fun h => h01 (h02.trans (h.trans h13.symm))
  · exact fun h => h01 (h13.trans h).symm

#print axioms cube_k4_quads_alternate
#print axioms quad_not_in_four_vertex_diagonal_class
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4.N_matching_s =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem nontriangle_contactDart_quad {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (d : ContactDart Y c) (hflag : contactTriangleFlag hY hc d≠true) :
    ∃ f : QuadFace Y c hY hc, ∃ i : Fin 4,quadFaceDart f i=d := by
  obtain ⟨⟨g,j⟩,heq⟩ := (cyclePartitionMap_bijective (contactFaceNext Y c hY hc)).2 d
  let C := boundaryOrbitCycle Y c hY hc g
  have hp : C.point j=d := heq
  have hlen : C.size+1=4 := by
    rcases face_lengths_length_three_four C hirr hcupper (hsupport _) with h3 | h4
    · have hh := contactTriangleFlag_orbit_point hY hc g j
      rw [hp] at hh
      change contactTriangleFlag hY hc d=decide (C.size+1=3) at hh
      rw [h3] at hh
      exact (hflag hh).elim
    · exact h4
  let f : QuadFace Y c hY hc := ⟨g,hlen⟩
  refine ⟨f,Fin.cast hlen j,?_⟩
  change C.point (Fin.cast hlen.symm (Fin.cast hlen j))=d
  have hcast : Fin.cast hlen.symm (Fin.cast hlen j)=j := Fin.ext rfl
  rw [hcast]
  exact hp

theorem equal_degree_contact_shared {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (halt : ∀ f : QuadFace Y c hY hc,∀ i,
      Fintype.card (ContactNeighbor Y c (quadFaceVertex f i))≠
        Fintype.card (ContactNeighbor Y c (quadFaceVertex f (i+1))))
    (v w : Fin 8) (hadj : ContactAdj Y c v w)
    (heq : Fintype.card (ContactNeighbor Y c v)=Fintype.card (ContactNeighbor Y c w)) :
    (sharedTriangleGraph hY hc).Adj v w := by
  have htrue (d : ContactDart Y c)
      (hh : Fintype.card (ContactNeighbor Y c d.1)=Fintype.card (ContactNeighbor Y c d.2.val)) :
      contactTriangleFlag hY hc d=true := by
    by_contra hn
    obtain ⟨f,i,rfl⟩ := nontriangle_contactDart_quad hY hc hcupper hirr hsupport d hn
    change Fintype.card (ContactNeighbor Y c (quadFaceVertex f i))=
      Fintype.card (ContactNeighbor Y c (quadFaceDart f i).2.val) at hh
    rw [quadFaceDart_tip] at hh
    exact halt f i hh
  let q : ContactNeighbor Y c v := ⟨w,hadj.1.symm,hadj.2⟩
  exact ⟨q,rfl,htrue ⟨v,q⟩ heq,htrue (contactReverse Y c ⟨v,q⟩) heq.symm⟩

theorem triangle_flag_exists {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8)
    (ht : 0 < faceCornerCount (boundaryArray Y c hY hc 3) v) :
    ∃ q : ContactNeighbor Y c v,contactTriangleFlag hY hc ⟨v,q⟩=true := by
  by_contra hn
  push_neg at hn
  have hh := contactTriangleFlag_vertex_count hY hc v
  have hz : (∑ q : ContactNeighbor Y c v,if contactTriangleFlag hY hc ⟨v,q⟩ then 1 else 0)=(0:ℕ) := by
    apply Finset.sum_eq_zero
    intro q _
    simp [hn q]
  omega

theorem cube_k4_matching_s (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4)
    (hnoE : ∀ v,Fintype.card (ContactNeighbor Y c v)=4 →
      faceCornerCount (boundaryArray Y c hY hc 3) v≠3) :
    (∀ v w,Fintype.card (ContactNeighbor Y c v)=3 → Fintype.card (ContactNeighbor Y c w)=3 →
      ¬ContactAdj Y c v w) ∧
    (∀ v,Fintype.card (ContactNeighbor Y c v)=4 → (sharedTriangleGraph hY hc).degree v=1) ∧
    (∀ v,Fintype.card (ContactNeighbor Y c v)=3 → (sharedTriangleGraph hY hc).degree v=0) := by
  let d := fun v => Fintype.card (ContactNeighbor Y c v)
  let S := sharedTriangleGraph hY hc
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (v : Fin 8) : d v=3 ∨ d v=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound v (ha v)
    rw [←contactNeighbor_card_eq] at hh
    change Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4
    omega
  have ht := cube_k4_types_fixed Y c hY hc hcupper hirr hbound hne hsupport hk hnoE
  have hs := auxiliary_graphs_shared_triangle_degrees Y c hY hc hcupper hirr hbound hne hsupport
  have hequal (v w : Fin 8) (hadj : ContactAdj Y c v w) (heq : d v=d w) : S.Adj v w :=
    equal_degree_contact_shared hY hc hcupper hirr hsupport
      (fun f i => (cube_k4_quads_alternate Y c hY hc hcupper hirr hbound hne hsupport hk hnoE f i).1)
      v w hadj heq
  have hHH (v w : Fin 8) (hv : d v=3) (hw : d w=3) : ¬ContactAdj Y c v w := by
    intro hadj
    have hh := (hs.2.1 v w (hequal v w hadj (hv.trans hw.symm))).1
    change d v=4 at hh
    omega
  refine ⟨hHH,?_,fun v hv => (hs.1 v).2.2 hv⟩
  intro v hv
  have htt := (ht v).2 hv
  obtain ⟨q,hq⟩ := triangle_flag_exists hY hc v (by omega)
  let e := contactFaceNext Y c hY hc ⟨v,q⟩
  have hqr : ContactAdj Y c q.val e.2.val := ⟨e.2.property.1.symm,e.2.property.2⟩
  have hvr : ContactAdj Y c v e.2.val :=
    ⟨(contactFaceNext_no_backtrack Y c hY hc hirr ⟨v,q⟩).symm,
      contactTriangleFlag_closing_contact hY hc hirr ⟨v,q⟩ hq⟩
  have hex : ∃ w,S.Adj v w := by
    rcases hd q.val with hq3 | hq4
    · rcases hd e.2.val with hr3 | hr4
      · exact (hHH q.val e.2.val hq3 hr3 hqr).elim
      · exact ⟨e.2.val,hequal v e.2.val hvr (hv.trans hr4.symm)⟩
    · exact ⟨q.val,hequal v q.val ⟨q.property.1.symm,q.property.2⟩ (hv.trans hq4.symm)⟩
  have hp := (S.degree_pos_iff_exists_adj v).mpr hex
  have hb := (hs.1 v).1
  change S.degree v≤2 at hb
  have hn : S.degree v≠2 := by
    intro hh
    exact hnoE v hv ((hs.1 v).2.1.mp hh).2
  change S.degree v=1
  omega

#print axioms nontriangle_contactDart_quad
#print axioms equal_degree_contact_shared
#print axioms cube_k4_matching_s
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_auxiliary_graphs.N_assemble =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

abbrev TriFace (Y : Fin 8 → Point) (c : ℝ) (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) := BoundaryOfLength Y c hY hc 3

def triFaceVertex {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) (i : Fin 3) : Fin 8 :=
  (boundaryOrbitCycle Y c hY hc f.val).reindex f.property i

def triFaceDart {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) (i : Fin 3) : ContactDart Y c :=
  (boundaryOrbitCycle Y c hY hc f.val).point (Fin.cast f.property.symm i)

theorem triFaceVertex_injective {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport) :
    Function.Injective (triFaceVertex f) :=
  (boundaryOrbitCycle Y c hY hc f.val).reindex_injective f.property (hsupport _)

theorem triFaceVertex_contact {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) (i j : Fin 3) (hij : i≠j) :
    inner ℝ (Y (triFaceVertex f i)) (Y (triFaceVertex f j))=c :=
  (boundaryOrbitCycle Y c hY hc f.val).reindex_triangle_contacts f.property i j hij

theorem triFaceDart_tip {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) (i : Fin 3) :
    (triFaceDart f i).2.val=triFaceVertex f (i+1) := by
  let C := boundaryOrbitCycle Y c hY hc f.val
  change (C.point (Fin.cast f.property.symm i)).2.val=C.vertex (Fin.cast f.property.symm (i+1))
  rw [fin_cast_add_one]
  exact (C.vertex_next _).symm

theorem triFaceDart_class {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) (i : Fin 3) :
    contactFaceKey hY hc (triFaceDart f i)=f.val :=
  orbitPermutationCycle_class (contactFaceNext Y c hY hc) f.val (Fin.cast f.property.symm i)

theorem triFaceVertex_turn {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) (hirr : PackingIrreducible c Y)
    (i : Fin 3) : 0 < inner ℝ (crossVec (Y (triFaceVertex f i)) (Y (triFaceVertex f (i+1))))
      (Y (triFaceVertex f (i+2))) := by
  let C := boundaryOrbitCycle Y c hY hc f.val
  have hh := C.strict_turn hirr (Fin.cast f.property.symm i)
  change 0 < inner ℝ (crossVec (Y (C.vertex (Fin.cast f.property.symm i)))
    (Y (C.vertex (Fin.cast f.property.symm (i+1))))) (Y (C.vertex (Fin.cast f.property.symm (i+2))))
  rw [fin_cast_add_one,show i+2=i+1+1 by fin_cases i <;> decide,fin_cast_add_one,fin_cast_add_one]
  exact hh

def triFaceVertices {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) : Finset (Fin 8) :=
  Finset.univ.image (triFaceVertex f)

theorem triFaceVertices_card {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport) :
    (triFaceVertices f).card=3 := by
  rw [triFaceVertices,Finset.card_image_of_injective _ (triFaceVertex_injective f hsupport),
    Finset.card_univ,Fintype.card_fin]

theorem triFace_oriented_edge_unique {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f g : TriFace Y c hY hc) (i j : Fin 3)
    (h0 : triFaceVertex f i=triFaceVertex g j)
    (h1 : triFaceVertex f (i+1)=triFaceVertex g (j+1)) : f=g := by
  have he : triFaceDart f i=triFaceDart g j := actual_contactDart_ext _ _ h0
    ((triFaceDart_tip f i).trans (h1.trans (triFaceDart_tip g j).symm))
  exact Subtype.ext ((triFaceDart_class f i).symm.trans
    ((congrArg (contactFaceKey hY hc) he).trans (triFaceDart_class g j)))

theorem triFaceVertices_injective {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport) :
    Function.Injective (triFaceVertices (Y:=Y) (c:=c) (hY:=hY) (hc:=hc)) := by
  intro f g heq
  have hex (i : Fin 3) : ∃ j : Fin 3,triFaceVertex g j=triFaceVertex f i := by
    have hm : triFaceVertex f i ∈ triFaceVertices g := heq ▸ Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    exact ⟨j,hj⟩
  obtain ⟨j,hj⟩ := hex 0
  obtain ⟨k,hk⟩ := hex 1
  obtain ⟨l,hl⟩ := hex 2
  have hjk : j≠k := fun h => (by decide : (0:Fin 3)≠1)
    (triFaceVertex_injective f hsupport (hj.symm.trans ((congrArg (triFaceVertex g) h).trans hk)))
  have hjl : j≠l := fun h => (by decide : (0:Fin 3)≠2)
    (triFaceVertex_injective f hsupport (hj.symm.trans ((congrArg (triFaceVertex g) h).trans hl)))
  have hkl : k≠l := fun h => (by decide : (1:Fin 3)≠2)
    (triFaceVertex_injective f hsupport (hk.symm.trans ((congrArg (triFaceVertex g) h).trans hl)))
  have hcases : (k=j+1 ∧ l=j+2) ∨ (k=j+2 ∧ l=j+1) := by
    have hh : ∀ j k l : Fin 3,j≠k → j≠l → k≠l →
      ((k=j+1 ∧ l=j+2) ∨ (k=j+2 ∧ l=j+1)) := by decide
    exact hh j k l hjk hjl hkl
  rcases hcases with ⟨hkpos,hlpos⟩ | ⟨hkneg,hlneg⟩
  · apply triFace_oriented_edge_unique f g 0 j hj.symm
    rw [←hkpos]
    exact hk.symm
  · have hf := triFaceVertex_turn f hirr 0
    have hg := triFaceVertex_turn g hirr j
    change 0 < inner ℝ (crossVec (Y (triFaceVertex f 0)) (Y (triFaceVertex f 1)))
      (Y (triFaceVertex f 2)) at hf
    rw [←hj,←hk,←hl,hkneg,hlneg,triple_swap_last] at hf
    linarith

def triFacesAt {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (v : Fin 8) : Finset (TriFace Y c hY hc) :=
  Finset.univ.filter (fun f => ∃ i,triFaceVertex f i=v)

def triFaceCornersAt {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (v : Fin 8) : Finset (TriFace Y c hY hc × Fin 3) :=
  Finset.univ.filter (fun p => triFaceVertex p.1 p.2=v)

theorem triFaceCornersAt_card {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (v : Fin 8) :
    (triFaceCornersAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) v).card=
      faceCornerCount (boundaryArray Y c hY hc 3) v := by
  simp only [triFaceCornersAt,faceCornerCount,faceCornersAt,Finset.card_filter,Fintype.sum_prod_type]
  exact (Equiv.sum_comp (Fintype.equivFin (TriFace Y c hY hc)).symm
    (fun f => ∑ j : Fin 3,if triFaceVertex f j=v then (1:ℕ) else 0)).symm

theorem triFaceCornersAt_image_fst {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (v : Fin 8) :
    (triFaceCornersAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) v).image Prod.fst=triFacesAt v := by
  apply Finset.ext
  intro f
  simp only [Finset.mem_image,triFaceCornersAt,triFacesAt,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨g,i⟩,hi,hgf⟩
    exact ⟨i,hgf ▸ hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨(f,i),hi,rfl⟩

theorem triFacesAt_card {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1}
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport) (v : Fin 8) :
    (triFacesAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) v).card=
      faceCornerCount (boundaryArray Y c hY hc 3) v := by
  rw [←triFaceCornersAt_image_fst,←triFaceCornersAt_card]
  apply Finset.card_image_of_injOn
  rintro ⟨f,i⟩ hi ⟨g,j⟩ hj hfg
  change f=g at hfg
  subst g
  have hvi := (Finset.mem_filter.mp hi).2
  have hvj := (Finset.mem_filter.mp hj).2
  exact Prod.ext rfl (triFaceVertex_injective f hsupport (hvi.trans hvj.symm))

theorem triangle_incidence_indicator {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1}
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport) (v : Fin 8) :
    faceCornerCount (boundaryArray Y c hY hc 3) v=
      ∑ f : TriFace Y c hY hc,if v∈triFaceVertices f then 1 else 0 := by
  rw [←triFacesAt_card hsupport v]
  simp only [triFacesAt,Finset.card_filter,triFaceVertices,Finset.mem_image,Finset.mem_univ,true_and]

#print axioms triFacesAt_card
#print axioms triangle_incidence_indicator
#print axioms triFaceVertices_injective
#print axioms triFaceVertex_turn
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k6.N_symmetry =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def sameTriangleIndex (i j : Fin 8) : Prop := i.val<6 ∧ j.val<6 ∧ i.val/3=j.val/3
instance (i j : Fin 8) : Decidable (sameTriangleIndex i j) := inferInstanceAs
  (Decidable (i.val<6 ∧ j.val<6 ∧ i.val/3=j.val/3))

/-- Four relative positions of an unordered pair with respect to two disjoint triples. -/
theorem triangle_pair_normalization (x y : Fin 8) (hxy : x≠y) :
    ∃ (e : Equiv.Perm (Fin 8)) (a b : Fin 8),
      ((a=0 ∧ b=1) ∨ (a=0 ∧ b=3) ∨ (a=0 ∧ b=6) ∨ (a=6 ∧ b=7)) ∧
      (∀i,(e i=x ∨ e i=y) ↔ (i=a ∨ i=b)) ∧
      (∀i,(e i).val<6 ↔ i.val<6) ∧
      (∀i j,sameTriangleIndex (e i) (e j) ↔ sameTriangleIndex i j) := by
  fin_cases x <;> fin_cases y
  · exact (hxy rfl).elim
  · refine ⟨Equiv.ofBijective (![0,1,2,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![0,2,1,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![0,1,2,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![0,1,2,4,3,5,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![0,1,2,5,3,4,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![0,1,2,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![0,1,2,3,4,5,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![1,0,2,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · exact (hxy rfl).elim
  · refine ⟨Equiv.ofBijective (![1,2,0,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![1,0,2,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![1,0,2,4,3,5,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![1,0,2,5,3,4,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![1,0,2,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![1,0,2,3,4,5,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![2,0,1,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![2,1,0,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · exact (hxy rfl).elim
  · refine ⟨Equiv.ofBijective (![2,0,1,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![2,0,1,4,3,5,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![2,0,1,5,3,4,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![2,0,1,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![2,0,1,3,4,5,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![3,4,5,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![3,4,5,1,0,2,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![3,4,5,2,0,1,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · exact (hxy rfl).elim
  · refine ⟨Equiv.ofBijective (![3,4,5,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![3,5,4,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![3,4,5,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![3,4,5,0,1,2,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![4,3,5,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![4,3,5,1,0,2,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![4,3,5,2,0,1,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![4,3,5,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · exact (hxy rfl).elim
  · refine ⟨Equiv.ofBijective (![4,5,3,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![4,3,5,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![4,3,5,0,1,2,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![5,3,4,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![5,3,4,1,0,2,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![5,3,4,2,0,1,6,7] : Fin 8 → Fin 8) (by decide),0,3,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![5,3,4,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![5,4,3,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,1,?_⟩
    decide
  · exact (hxy rfl).elim
  · refine ⟨Equiv.ofBijective (![5,3,4,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![5,3,4,0,1,2,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![0,1,2,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![1,0,2,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![2,0,1,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![3,4,5,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![4,3,5,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![5,3,4,0,1,2,6,7] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · exact (hxy rfl).elim
  · refine ⟨Equiv.ofBijective (![0,1,2,3,4,5,6,7] : Fin 8 → Fin 8) (by decide),6,7,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![0,1,2,3,4,5,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![1,0,2,3,4,5,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![2,0,1,3,4,5,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![3,4,5,0,1,2,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![4,3,5,0,1,2,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![5,3,4,0,1,2,7,6] : Fin 8 → Fin 8) (by decide),0,6,?_⟩
    decide
  · refine ⟨Equiv.ofBijective (![0,1,2,3,4,5,7,6] : Fin 8 → Fin 8) (by decide),6,7,?_⟩
    decide
  · exact (hxy rfl).elim

#print axioms triangle_pair_normalization
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k6.N_disjoint_arithmetic =====================
section


set_option maxHeartbeats 30000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

/-- Exact finite linear incidence contradiction for the two disjoint triangles.
The two degree-four vertices are x,y; labels0..2 and3..5 are the triangles.
The matrices are zero-one adjacency indicators, with no graph enumeration. -/
theorem disjoint_triangles_incidence_normalized_impossible (g d : Fin 8 → Fin 8 → ℕ)
    (x y : Fin 8) (hcase : (x=0 ∧ y=1) ∨ (x=0 ∧ y=3) ∨ (x=0 ∧ y=6) ∨ (x=6 ∧ y=7))
    (hgdiag : ∀i,g i i=0) (hddiag : ∀i,d i i=0)
    (hgsymm : ∀i j,g i j=g j i) (hdsymm : ∀i j,d i j=d j i)
    (hdisjoint : ∀i j,g i j+d i j≤1)
    (hgdegree : ∀i,(∑j,g i j)=if i=x ∨ i=y then 4 else 3)
    (hddegree : ∀i,(∑j,d i j)=if i=x ∨ i=y then (if i.val<6 then 3 else 4)
      else (if i.val<6 then 2 else 3))
    (htri : g 0 1=1 ∧ g 0 2=1 ∧ g 1 2=1 ∧ g 3 4=1 ∧ g 3 5=1 ∧ g 4 5=1)
    (hmixed : ∀i j,(i=x ∨ i=y) → j≠x → j≠y → j.val<6 → d i j=0) : False := by
  obtain ⟨h01,h02,h12,h34,h35,h45⟩ := htri
  have hgdiag0 := hgdiag 0
  have hddiag0 := hddiag 0
  have hgr0 := hgdegree 0
  have hdr0 := hddegree 0
  have hgdiag1 := hgdiag 1
  have hddiag1 := hddiag 1
  have hgr1 := hgdegree 1
  have hdr1 := hddegree 1
  have hgdiag2 := hgdiag 2
  have hddiag2 := hddiag 2
  have hgr2 := hgdegree 2
  have hdr2 := hddegree 2
  have hgdiag3 := hgdiag 3
  have hddiag3 := hddiag 3
  have hgr3 := hgdegree 3
  have hdr3 := hddegree 3
  have hgdiag4 := hgdiag 4
  have hddiag4 := hddiag 4
  have hgr4 := hgdegree 4
  have hdr4 := hddegree 4
  have hgdiag5 := hgdiag 5
  have hddiag5 := hddiag 5
  have hgr5 := hgdegree 5
  have hdr5 := hddegree 5
  have hgdiag6 := hgdiag 6
  have hddiag6 := hddiag 6
  have hgr6 := hgdegree 6
  have hdr6 := hddegree 6
  have hgdiag7 := hgdiag 7
  have hddiag7 := hddiag 7
  have hgr7 := hgdegree 7
  have hdr7 := hddegree 7
  have hgs01 := hgsymm 0 1
  have hds01 := hdsymm 0 1
  have hgd01 := hdisjoint 0 1
  have hgs02 := hgsymm 0 2
  have hds02 := hdsymm 0 2
  have hgd02 := hdisjoint 0 2
  have hgs03 := hgsymm 0 3
  have hds03 := hdsymm 0 3
  have hgd03 := hdisjoint 0 3
  have hgs04 := hgsymm 0 4
  have hds04 := hdsymm 0 4
  have hgd04 := hdisjoint 0 4
  have hgs05 := hgsymm 0 5
  have hds05 := hdsymm 0 5
  have hgd05 := hdisjoint 0 5
  have hgs06 := hgsymm 0 6
  have hds06 := hdsymm 0 6
  have hgd06 := hdisjoint 0 6
  have hgs07 := hgsymm 0 7
  have hds07 := hdsymm 0 7
  have hgd07 := hdisjoint 0 7
  have hgs12 := hgsymm 1 2
  have hds12 := hdsymm 1 2
  have hgd12 := hdisjoint 1 2
  have hgs13 := hgsymm 1 3
  have hds13 := hdsymm 1 3
  have hgd13 := hdisjoint 1 3
  have hgs14 := hgsymm 1 4
  have hds14 := hdsymm 1 4
  have hgd14 := hdisjoint 1 4
  have hgs15 := hgsymm 1 5
  have hds15 := hdsymm 1 5
  have hgd15 := hdisjoint 1 5
  have hgs16 := hgsymm 1 6
  have hds16 := hdsymm 1 6
  have hgd16 := hdisjoint 1 6
  have hgs17 := hgsymm 1 7
  have hds17 := hdsymm 1 7
  have hgd17 := hdisjoint 1 7
  have hgs23 := hgsymm 2 3
  have hds23 := hdsymm 2 3
  have hgd23 := hdisjoint 2 3
  have hgs24 := hgsymm 2 4
  have hds24 := hdsymm 2 4
  have hgd24 := hdisjoint 2 4
  have hgs25 := hgsymm 2 5
  have hds25 := hdsymm 2 5
  have hgd25 := hdisjoint 2 5
  have hgs26 := hgsymm 2 6
  have hds26 := hdsymm 2 6
  have hgd26 := hdisjoint 2 6
  have hgs27 := hgsymm 2 7
  have hds27 := hdsymm 2 7
  have hgd27 := hdisjoint 2 7
  have hgs34 := hgsymm 3 4
  have hds34 := hdsymm 3 4
  have hgd34 := hdisjoint 3 4
  have hgs35 := hgsymm 3 5
  have hds35 := hdsymm 3 5
  have hgd35 := hdisjoint 3 5
  have hgs36 := hgsymm 3 6
  have hds36 := hdsymm 3 6
  have hgd36 := hdisjoint 3 6
  have hgs37 := hgsymm 3 7
  have hds37 := hdsymm 3 7
  have hgd37 := hdisjoint 3 7
  have hgs45 := hgsymm 4 5
  have hds45 := hdsymm 4 5
  have hgd45 := hdisjoint 4 5
  have hgs46 := hgsymm 4 6
  have hds46 := hdsymm 4 6
  have hgd46 := hdisjoint 4 6
  have hgs47 := hgsymm 4 7
  have hds47 := hdsymm 4 7
  have hgd47 := hdisjoint 4 7
  have hgs56 := hgsymm 5 6
  have hds56 := hdsymm 5 6
  have hgd56 := hdisjoint 5 6
  have hgs57 := hgsymm 5 7
  have hds57 := hdsymm 5 7
  have hgd57 := hdisjoint 5 7
  have hgs67 := hgsymm 6 7
  have hds67 := hdsymm 6 7
  have hgd67 := hdisjoint 6 7
  have hm01 := hmixed 0 1
  have hm02 := hmixed 0 2
  have hm03 := hmixed 0 3
  have hm04 := hmixed 0 4
  have hm05 := hmixed 0 5
  have hm10 := hmixed 1 0
  have hm12 := hmixed 1 2
  have hm13 := hmixed 1 3
  have hm14 := hmixed 1 4
  have hm15 := hmixed 1 5
  have hm20 := hmixed 2 0
  have hm21 := hmixed 2 1
  have hm23 := hmixed 2 3
  have hm24 := hmixed 2 4
  have hm25 := hmixed 2 5
  have hm30 := hmixed 3 0
  have hm31 := hmixed 3 1
  have hm32 := hmixed 3 2
  have hm34 := hmixed 3 4
  have hm35 := hmixed 3 5
  have hm40 := hmixed 4 0
  have hm41 := hmixed 4 1
  have hm42 := hmixed 4 2
  have hm43 := hmixed 4 3
  have hm45 := hmixed 4 5
  have hm50 := hmixed 5 0
  have hm51 := hmixed 5 1
  have hm52 := hmixed 5 2
  have hm53 := hmixed 5 3
  have hm54 := hmixed 5 4
  have hm60 := hmixed 6 0
  have hm61 := hmixed 6 1
  have hm62 := hmixed 6 2
  have hm63 := hmixed 6 3
  have hm64 := hmixed 6 4
  have hm65 := hmixed 6 5
  have hm70 := hmixed 7 0
  have hm71 := hmixed 7 1
  have hm72 := hmixed 7 2
  have hm73 := hmixed 7 3
  have hm74 := hmixed 7 4
  have hm75 := hmixed 7 5
  clear hgdiag hddiag hgsymm hdsymm hdisjoint hgdegree hddegree hmixed
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
    clear hgdiag0 hgr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgs02 hds02 hgd02 hgs03 hds03 hgd03 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hds06 hgs07 hds07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm01 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h02 h12 h34 h35 h45
    norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
    omega
  ·
    have hD0 : d 0 3=1 ∧ d 0 6=1 ∧ d 0 7=1 := by
      clear hgdiag0 hgr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hgs02 hds02 hgd02 hgs03 hds03 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hds06 hgs07 hds07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm03 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 h45
      norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
      omega
    have hD3 : d 3 0=1 ∧ d 3 6=1 ∧ d 3 7=1 := by
      clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hgr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hgs02 hds02 hgd02 hgs03 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hds06 hgd06 hgs07 hds07 hgd07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgs37 hds37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 h45 hD0
      norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
      omega
    have hG0 : g 0 3=0 ∧ g 0 6=0 ∧ g 0 7=0 := by
      clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hgs02 hds02 hgd02 hgs03 hds03 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hds06 hgs07 hds07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 h45 hD3
      norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
      omega
    have hG3 : g 3 0=0 ∧ g 3 6=0 ∧ g 3 7=0 := by
      clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hgs02 hds02 hgd02 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hds06 hgd06 hgs07 hds07 hgd07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgs37 hds37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 h45 hD0 hG0
      norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
      omega
    have hA0 : g 0 1=1 ∧ g 0 2=1 ∧ g 0 4=1 ∧ g 0 5=1 := by
      clear hddiag0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgs02 hds02 hgs03 hds03 hgd03 hgs04 hds04 hgs05 hds05 hgs06 hds06 hgd06 hgs07 hds07 hgd07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 h45 hD0 hD3 hG3
      norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
      omega
    have hA3 : g 3 1=1 ∧ g 3 2=1 ∧ g 3 4=1 ∧ g 3 5=1 := by
      clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hddiag3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hgs02 hds02 hgd02 hgs03 hds03 hgd03 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hds06 hgd06 hgs07 hds07 hgd07 hgs12 hds12 hgd12 hds13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hds23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgs35 hds35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 h45 hD0 hD3 hG0 hA0
      norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
      omega
    have hH1 : g 1 6=0 ∧ g 1 7=0 := by
      clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hds01 hgd01 hgs02 hds02 hgd02 hgs03 hds03 hgd03 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hds06 hgd06 hgs07 hds07 hgd07 hgs12 hds12 hgd12 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h34 h35 h45 hD0 hD3 hG0 hG3
      norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
      omega
    have hH2 : g 2 6=0 ∧ g 2 7=0 := by
      clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hds02 hgd02 hgs03 hds03 hgd03 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hds06 hgd06 hgs07 hds07 hgd07 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h34 h35 h45 hD0 hD3 hG0 hG3 hH1
      norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
      omega
    have hH4 : g 4 6=0 ∧ g 4 7=0 := by
      clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hgs02 hds02 hgd02 hgs03 hds03 hgd03 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hds06 hgd06 hgs07 hds07 hgd07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 hD0 hD3 hG0 hG3 hH1 hH2
      norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
      omega
    have hH5 : g 5 6=0 ∧ g 5 7=0 := by
      clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hdr5 hgdiag6 hddiag6 hgr6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hgs02 hds02 hgd02 hgs03 hds03 hgd03 hgs04 hds04 hgd04 hds05 hgd05 hgs06 hds06 hgd06 hgs07 hds07 hgd07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hds35 hgd35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hgd67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 hD0 hD3 hG0 hG3 hH1 hH2 hH4
      norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
      omega
    clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hddiag6 hdr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hgs02 hds02 hgd02 hgs03 hds03 hgd03 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hds06 hgd06 hgs07 hds07 hgd07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hds46 hgd46 hgs47 hds47 hgd47 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm61 hm62 hm63 hm64 hm65 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 h45 hD0 hD3 hA0 hA3
    norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
    omega
  ·
    clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hgr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hgs02 hds02 hgd02 hgs03 hds03 hgd03 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hgs07 hds07 hgd07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm60 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 h45
    norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
    omega
  ·
    clear hgdiag0 hddiag0 hgr0 hdr0 hgdiag1 hddiag1 hgr1 hdr1 hgdiag2 hddiag2 hgr2 hdr2 hgdiag3 hddiag3 hgr3 hdr3 hgdiag4 hddiag4 hgr4 hdr4 hgdiag5 hddiag5 hgr5 hdr5 hgdiag6 hgr6 hgdiag7 hddiag7 hgr7 hdr7 hgs01 hds01 hgd01 hgs02 hds02 hgd02 hgs03 hds03 hgd03 hgs04 hds04 hgd04 hgs05 hds05 hgd05 hgs06 hds06 hgd06 hgs07 hds07 hgd07 hgs12 hds12 hgd12 hgs13 hds13 hgd13 hgs14 hds14 hgd14 hgs15 hds15 hgd15 hgs16 hds16 hgd16 hgs17 hds17 hgd17 hgs23 hds23 hgd23 hgs24 hds24 hgd24 hgs25 hds25 hgd25 hgs26 hds26 hgd26 hgs27 hds27 hgd27 hgs34 hds34 hgd34 hgs35 hds35 hgd35 hgs36 hds36 hgd36 hgs37 hds37 hgd37 hgs45 hds45 hgd45 hgs46 hds46 hgd46 hgs47 hds47 hgd47 hgs56 hds56 hgd56 hgs57 hds57 hgd57 hgs67 hds67 hm01 hm02 hm03 hm04 hm05 hm10 hm12 hm13 hm14 hm15 hm20 hm21 hm23 hm24 hm25 hm30 hm31 hm32 hm34 hm35 hm40 hm41 hm42 hm43 hm45 hm50 hm51 hm52 hm53 hm54 hm70 hm71 hm72 hm73 hm74 hm75 h01 h02 h12 h34 h35 h45
    norm_num [Fin.sum_univ_eight,Fin.ext_iff] at *
    omega

theorem disjoint_triangles_incidence_impossible (g d : Fin 8 → Fin 8 → ℕ)
    (x y : Fin 8) (hxy : x≠y)
    (hgdiag : ∀i,g i i=0) (hddiag : ∀i,d i i=0)
    (hgsymm : ∀i j,g i j=g j i) (hdsymm : ∀i j,d i j=d j i)
    (hdisjoint : ∀i j,g i j+d i j≤1)
    (hgdegree : ∀i,(∑j,g i j)=if i=x ∨ i=y then 4 else 3)
    (hddegree : ∀i,(∑j,d i j)=if i=x ∨ i=y then (if i.val<6 then 3 else 4)
      else (if i.val<6 then 2 else 3))
    (htri : ∀i j,i≠j → sameTriangleIndex i j → g i j=1)
    (hmixed : ∀i j,(i=x ∨ i=y) → j≠x → j≠y → j.val<6 → d i j=0) : False := by
  obtain ⟨e,a,b,hcase,hL,hI,hT⟩ := triangle_pair_normalization x y hxy
  apply disjoint_triangles_incidence_normalized_impossible
    (fun i j => g (e i) (e j)) (fun i j => d (e i) (e j)) a b hcase
    (fun i => hgdiag (e i)) (fun i => hddiag (e i))
    (fun i j => hgsymm (e i) (e j)) (fun i j => hdsymm (e i) (e j))
    (fun i j => hdisjoint (e i) (e j))
  · intro i
    rw [Equiv.sum_comp e (g (e i)),hgdegree]
    exact if_congr (hL i) rfl rfl
  · intro i
    rw [Equiv.sum_comp e (d (e i)),hddegree]
    simp only [hL i,hI i]
  · have he (i j : Fin 8) (hij : i≠j) (ht : sameTriangleIndex i j) : g (e i) (e j)=1 :=
      htri (e i) (e j) (e.injective.ne hij) ((hT i j).mpr ht)
    exact ⟨he 0 1 (by decide) (by decide),he 0 2 (by decide) (by decide),
      he 1 2 (by decide) (by decide),he 3 4 (by decide) (by decide),
      he 3 5 (by decide) (by decide),he 4 5 (by decide) (by decide)⟩
  · intro i j hi hja hjb hj
    have hn : ¬(e j=x ∨ e j=y) := fun h => ((hL j).mp h).elim hja hjb
    exact hmixed (e i) (e j) ((hL i).mpr hi) (fun h => hn (Or.inl h))
      (fun h => hn (Or.inr h)) ((hI j).mpr hj)

#print axioms disjoint_triangles_incidence_impossible
#print axioms disjoint_triangles_incidence_normalized_impossible
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k6.N_triangle_face_pair =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def triplePairLabels (a b : Fin 3 → Fin 8) : Fin 6 → Fin 8 :=
  ![a 0,a 1,a 2,b 0,b 1,b 2]

theorem triplePairLabels_injective (a b : Fin 3 → Fin 8)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j,a i≠b j) :
    Function.Injective (triplePairLabels a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals dsimp [triplePairLabels] at hij
  all_goals first
    | exact (hab _ _ hij).elim
    | exact (hab _ _ hij.symm).elim
    | have hh := ha hij; have hn := congrArg Fin.val hh; norm_num at hn
    | have hh := hb hij; have hn := congrArg Fin.val hh; norm_num at hn

theorem disjoint_triangles_labeling {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f g : TriFace Y c hY hc)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hdis : Disjoint (triFaceVertices f) (triFaceVertices g)) :
    ∃ e : Equiv.Perm (Fin 8),e 0=triFaceVertex f 0 ∧ e 1=triFaceVertex f 1 ∧
      e 2=triFaceVertex f 2 ∧ e 3=triFaceVertex g 0 ∧ e 4=triFaceVertex g 1 ∧ e 5=triFaceVertex g 2 := by
  have hab (i j : Fin 3) : triFaceVertex f i≠triFaceVertex g j := by
    intro he
    exact Finset.disjoint_left.mp hdis
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩)
  let inc : Fin 6 → Fin 8 := fun i => ⟨i.val,lt_trans i.isLt (by decide)⟩
  have hi : Function.Injective inc := by
    intro i j hij
    exact Fin.ext (congrArg (fun k : Fin 8 => k.val) hij)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair inc
    (triplePairLabels (triFaceVertex f) (triFaceVertex g)) hi
    (triplePairLabels_injective _ _ (triFaceVertex_injective f hsupport)
      (triFaceVertex_injective g hsupport) hab)
  exact ⟨e,he 0,he 1,he 2,he 3,he 4,he 5⟩

theorem triFace_pair_indicator {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f g : TriFace Y c hY hc) (hfg : f≠g)
    (hfaces : ∀ h : TriFace Y c hY hc,h=f ∨ h=g)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport) (v : Fin 8) :
    faceCornerCount (boundaryArray Y c hY hc 3) v=
      (if v∈triFaceVertices f then 1 else 0)+(if v∈triFaceVertices g then 1 else 0) := by
  rw [triangle_incidence_indicator hsupport v]
  have huniv : (Finset.univ : Finset (TriFace Y c hY hc))={f,g} := by
    apply Finset.ext
    intro h
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact hfaces h
  rw [huniv,Finset.sum_pair hfg]

theorem two_triangles_exhaust (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=6) :
    ∃ f g : TriFace Y c hY hc,f≠g ∧ ∀ h : TriFace Y c hY hc,h=f ∨ h=g := by
  have he := sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport
  have hT : Fintype.card (TriFace Y c hY hc)=2 := by
    have hh := he.2.2.1
    rw [hk] at hh
    exact hh
  have huniv : (Finset.univ : Finset (TriFace Y c hY hc)).card=2 := by simpa using hT
  obtain ⟨f,g,hfg,hpair⟩ := Finset.card_eq_two.mp huniv
  refine ⟨f,g,hfg,?_⟩
  intro h
  have hm : h∈({f,g} : Finset (TriFace Y c hY hc)) := hpair ▸ Finset.mem_univ h
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hm

#print axioms disjoint_triangles_labeling
#print axioms triFace_pair_indicator
#print axioms two_triangles_exhaust
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k6.N_disjoint_geometry =====================
section


set_option maxHeartbeats 3000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem actualContactGraph_degree (Y : Fin 8 → Point) (c : ℝ) (v : Fin 8) :
    (actualContactGraph Y c).degree v=Fintype.card (ContactNeighbor Y c v) := by
  have hh := Fintype.card_congr (actualNeighborEquiv Y c v)
  exact ((actualContactGraph Y c).card_neighborSet_eq_degree v).symm.trans hh.symm

theorem adjacencyMatrix_row_degree (G : SimpleGraph (Fin 8)) (v : Fin 8) :
    (∑ j,G.adjMatrix ℕ v j)=G.degree v := by
  simp only [SimpleGraph.adjMatrix_apply,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]

theorem cube_k6_disjoint_given_label (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=6) (e : Equiv.Perm (Fin 8))
    (htLabel : ∀i,faceCornerCount (boundaryArray Y c hY hc 3) (e i)=if i.val<6 then 1 else 0)
    (htriLabel : ∀i j,i≠j → sameTriangleIndex i j → inner ℝ (Y (e i)) (Y (e j))=c) : False := by
  let d := fun i => Fintype.card (ContactNeighbor Y c (e i))
  let G := actualContactGraph Y c
  let D := diagonalGraph hsupport
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (v : Fin 8) : Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound v (ha v)
    rw [←contactNeighbor_card_eq] at hh
    omega
  have hcard4 : (Finset.univ.filter (fun i => d i=4)).card=2 := by
    have hh := degree_three_four_count (fun v => Fintype.card (ContactNeighbor Y c v)) hd
    have h3 : (Finset.univ.filter (fun v => Fintype.card (ContactNeighbor Y c v)=3)).card=6 := hk
    have hr := Equiv.sum_comp e (fun v => if Fintype.card (ContactNeighbor Y c v)=4 then (1:ℕ) else 0)
    simp only [Finset.card_filter] at hh h3 ⊢
    change (∑ i,if Fintype.card (ContactNeighbor Y c (e i))=4 then 1 else 0)=2
    omega
  obtain ⟨x,y,hxy,hpair⟩ := Finset.card_eq_two.mp hcard4
  have hfour (i : Fin 8) : d i=4 ↔ i=x ∨ i=y := by
    have hm : i∈Finset.univ.filter (fun i => d i=4) ↔ i∈({x,y} : Finset (Fin 8)) := by rw [hpair]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using hm
  have hdval (i : Fin 8) : d i=if i=x ∨ i=y then 4 else 3 := by
    rcases hd (e i) with h3 | h4
    · have hn : ¬(i=x ∨ i=y) := by intro h;have hh := (hfour i).mpr h;change Fintype.card (ContactNeighbor Y c (e i))=4 at hh;omega
      simp only [if_neg hn]
      exact h3
    · rw [if_pos ((hfour i).mp h4)]
      exact h4
  have hDval (i : Fin 8) : D.degree (e i)=if i=x ∨ i=y then (if i.val<6 then 3 else 4)
      else (if i.val<6 then 2 else 3) := by
    have hh := auxiliary_graphs_diagonal_degrees Y c hY hc hcupper hirr hsupport (e i)
    change D.degree (e i)+faceCornerCount (boundaryArray Y c hY hc 3) (e i)=d i at hh
    rw [htLabel i,hdval i] at hh
    split_ifs at hh ⊢ <;> omega
  apply disjoint_triangles_incidence_impossible
    (fun i j => G.adjMatrix ℕ (e i) (e j)) (fun i j => D.adjMatrix ℕ (e i) (e j)) x y hxy
  · intro i;simp
  · intro i;simp
  · intro i j;simp [SimpleGraph.adj_comm]
  · intro i j;simp [SimpleGraph.adj_comm]
  · intro i j
    by_cases hg : G.Adj (e i) (e j)
    · have hn : ¬D.Adj (e i) (e j) := fun h =>
        (diagonalGraph_noncontact hirr hbound hsupport _ _ h).ne hg.2
      simp [SimpleGraph.adjMatrix_apply,hg,hn]
    · simp only [SimpleGraph.adjMatrix_apply,if_neg hg,zero_add]
      split_ifs <;> omega
  · intro i
    rw [Equiv.sum_comp e (G.adjMatrix ℕ (e i)),adjacencyMatrix_row_degree]
    exact (actualContactGraph_degree Y c (e i)).trans (hdval i)
  · intro i
    rw [Equiv.sum_comp e (D.adjMatrix ℕ (e i)),adjacencyMatrix_row_degree]
    exact hDval i
  · intro i j hij ht
    have hadj : G.Adj (e i) (e j) := ⟨e.injective.ne hij,htriLabel i j hij ht⟩
    simp [SimpleGraph.adjMatrix_apply,hadj]
  · intro i j hi hjx hjy hj
    have hi4 := (hfour i).mpr hi
    have hj3 : d j=3 := by rw [hdval j,if_neg (fun h => h.elim hjx hjy)]
    have hti : faceCornerCount (boundaryArray Y c hY hc 3) (e i)≤2 := by rw [htLabel];split_ifs <;> omega
    have htj : faceCornerCount (boundaryArray Y c hY hc 3) (e j)=1 := by rw [htLabel,if_pos hj]
    have hn : ¬D.Adj (e i) (e j) := by
      intro h
      exact (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport (e i) (e j) h).2.2
        ⟨hi4,hti,hj3,htj⟩
    simp [SimpleGraph.adjMatrix_apply,hn]

theorem cube_k6_disjoint_triangles_impossible (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=6) (f g : TriFace Y c hY hc)
    (hfg : f≠g) : ¬Disjoint (triFaceVertices f) (triFaceVertices g) := by
  intro hdis
  obtain ⟨e,h0,h1,h2,h3,h4,h5⟩ := disjoint_triangles_labeling f g hsupport hdis
  have he := sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport
  have hT : Fintype.card (TriFace Y c hY hc)=2 := by
    have hh := he.2.2.1
    rw [hk] at hh
    exact hh
  have hpair : ({f,g} : Finset (TriFace Y c hY hc))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hT,Finset.card_pair hfg]
  have hfaces (h : TriFace Y c hY hc) : h=f ∨ h=g := by
    have hm : h∈({f,g} : Finset (TriFace Y c hY hc)) := hpair ▸ Finset.mem_univ h
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hfset : triFaceVertices f={e 0,e 1,e 2} := by
    rw [triFaceVertices,show (Finset.univ : Finset (Fin 3))={0,1,2} by decide]
    simp only [Finset.image_insert,Finset.image_singleton,h0,h1,h2]
  have hgset : triFaceVertices g={e 3,e 4,e 5} := by
    rw [triFaceVertices,show (Finset.univ : Finset (Fin 3))={0,1,2} by decide]
    simp only [Finset.image_insert,Finset.image_singleton,h3,h4,h5]
  have hfmem (i : Fin 8) : e i∈triFaceVertices f ↔ i.val<3 := by
    rw [hfset]
    simp only [Finset.mem_insert,Finset.mem_singleton,e.injective.eq_iff]
    fin_cases i <;> decide
  have hgmem (i : Fin 8) : e i∈triFaceVertices g ↔ (3 : ℕ) ≤ i.val ∧ i.val < 6 := by
    rw [hgset]
    simp only [Finset.mem_insert,Finset.mem_singleton,e.injective.eq_iff]
    fin_cases i <;> decide
  apply cube_k6_disjoint_given_label Y c hY hc hcupper hirr hbound hne hsupport hk e
  · intro i
    rw [triFace_pair_indicator f g hfg hfaces hsupport (e i)]
    simp only [hfmem i,hgmem i]
    fin_cases i <;> norm_num
  · intro i j hij ht
    fin_cases i <;> fin_cases j
    all_goals try norm_num [Fin.ext_iff] at hij
    all_goals try norm_num [sameTriangleIndex,Fin.ext_iff] at ht
    all_goals first
      | (convert (triFaceVertex_contact f 0 1 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact f 0 2 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact f 1 0 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact f 1 2 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact f 2 0 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact f 2 1 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact g 0 1 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact g 0 2 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact g 1 0 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact g 1 2 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact g 2 0 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)
      | (convert (triFaceVertex_contact g 2 1 (by decide)) using 1 <;> simp only [←h0,←h1,←h2,←h3,←h4,←h5] <;> congr 2 <;> decide)

#print axioms cube_k6_disjoint_triangles_impossible
#print axioms cube_k6_disjoint_given_label
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k6.N_single_vertex_labeling =====================
section


set_option maxHeartbeats 300000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def singleVertexPairLabels (a b : Fin 3 → Fin 8) : Fin 5 → Fin 8 :=
  ![a 0,a 1,a 2,b 1,b 2]

theorem singleVertexPairLabels_injective (a b : Fin 3 → Fin 8)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀i j,a i=b j → i=0 ∧ j=0) :
    Function.Injective (singleVertexPairLabels a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals dsimp [singleVertexPairLabels] at hij
  all_goals first
    | have hh := ha hij; have hn := congrArg Fin.val hh; norm_num at hn
    | have hh := hb hij; have hn := congrArg Fin.val hh; norm_num at hn
    | have hh := hab _ _ hij; norm_num [Fin.ext_iff] at hh
    | have hh := hab _ _ hij.symm; norm_num [Fin.ext_iff] at hh

theorem single_vertex_triangles_labeling {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f g : TriFace Y c hY hc)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (v : Fin 8) (hinter : triFaceVertices f∩triFaceVertices g={v}) :
    ∃ e : Equiv.Perm (Fin 8),triFaceVertices f={e 0,e 1,e 2} ∧
      triFaceVertices g={e 0,e 3,e 4} ∧
      (∀i,i≠0 → i.val<5 → inner ℝ (Y (e 0)) (Y (e i))=c) := by
  have hv : v∈triFaceVertices f∩triFaceVertices g := by rw [hinter];exact Finset.mem_singleton_self _
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
  let a := fun k : Fin 3 => triFaceVertex f (k+i)
  let b := fun k : Fin 3 => triFaceVertex g (k+j)
  have ha : Function.Injective a := by
    intro p q hpq
    exact add_right_cancel (triFaceVertex_injective f hsupport hpq)
  have hb : Function.Injective b := by
    intro p q hpq
    exact add_right_cancel (triFaceVertex_injective g hsupport hpq)
  have ha0 : a 0=v := by simpa only [a,zero_add] using hi
  have hb0 : b 0=v := by simpa only [b,zero_add] using hj
  have hab (p q : Fin 3) (he : a p=b q) : p=0 ∧ q=0 := by
    have hm : a p∈triFaceVertices f∩triFaceVertices g := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨p+i,Finset.mem_univ _,rfl⟩,?_⟩
      exact Finset.mem_image.mpr ⟨q+j,Finset.mem_univ _,he.symm⟩
    rw [hinter,Finset.mem_singleton] at hm
    exact ⟨ha (hm.trans ha0.symm),hb (he.symm.trans (hm.trans hb0.symm))⟩
  let inc : Fin 5 → Fin 8 := fun i => ⟨i.val,lt_trans i.isLt (by decide)⟩
  have hiinc : Function.Injective inc := by
    intro p q hpq
    exact Fin.ext (congrArg (fun k : Fin 8 => k.val) hpq)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair inc (singleVertexPairLabels a b) hiinc
    (singleVertexPairLabels_injective a b ha hb hab)
  have h0 : e 0=a 0 := he 0
  have h1 : e 1=a 1 := he 1
  have h2 : e 2=a 2 := he 2
  have h3 : e 3=b 1 := he 3
  have h4 : e 4=b 2 := he 4
  have h0b : e 0=b 0 := h0.trans (ha0.trans hb0.symm)
  have haf : Finset.univ.image a=triFaceVertices f := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨p+i,Finset.mem_univ _,rfl⟩
    · rw [Finset.card_image_of_injective _ ha,Finset.card_univ,Fintype.card_fin,triFaceVertices_card f hsupport]
  have hbg : Finset.univ.image b=triFaceVertices g := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨p+j,Finset.mem_univ _,rfl⟩
    · rw [Finset.card_image_of_injective _ hb,Finset.card_univ,Fintype.card_fin,triFaceVertices_card g hsupport]
  refine ⟨e,?_,?_,?_⟩
  · rw [←haf,show (Finset.univ : Finset (Fin 3))={0,1,2} by decide]
    simp only [Finset.image_insert,Finset.image_singleton,h0,h1,h2]
  · rw [←hbg,show (Finset.univ : Finset (Fin 3))={0,1,2} by decide]
    simp only [Finset.image_insert,Finset.image_singleton,h0b,h3,h4]
  · intro k hk0 hk5
    have hcontacta (p : Fin 3) (hp : p≠0) : inner ℝ (Y (a 0)) (Y (a p))=c := by
      apply triFaceVertex_contact f
      intro hh
      have heq : (0:Fin 3)=p := add_right_cancel hh
      exact hp heq.symm
    have hcontactb (p : Fin 3) (hp : p≠0) : inner ℝ (Y (b 0)) (Y (b p))=c := by
      apply triFaceVertex_contact g
      intro hh
      have heq : (0:Fin 3)=p := add_right_cancel hh
      exact hp heq.symm
    fin_cases k
    all_goals try norm_num [Fin.ext_iff] at hk0
    all_goals try norm_num [Fin.ext_iff] at hk5
    all_goals first
      | (convert hcontacta 1 (by decide) using 1 <;> simp only [←h0,←h1] <;> congr 2 <;> decide)
      | (convert hcontacta 2 (by decide) using 1 <;> simp only [←h0,←h2] <;> congr 2 <;> decide)
      | (convert hcontactb 1 (by decide) using 1 <;> simp only [←h0b,←h3] <;> congr 2 <;> decide)
      | (convert hcontactb 2 (by decide) using 1 <;> simp only [←h0b,←h4] <;> congr 2 <;> decide)

#print axioms single_vertex_triangles_labeling
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k6.N_single_vertex_geometry =====================
section


set_option maxHeartbeats 300000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem two_degree_four_labels (d : Fin 8 → ℕ)
    (hc : (Finset.univ.filter (fun i => d i=4)).card=2) (hzero : d 0=4) :
    ∃ y : Fin 8,y≠0 ∧ ∀i,d i=4 ↔ i=0 ∨ i=y := by
  obtain ⟨x,y,hxy,hpair⟩ := Finset.card_eq_two.mp hc
  have hm (i : Fin 8) : d i=4 ↔ i=x ∨ i=y := by
    have hh : i∈Finset.univ.filter (fun i => d i=4) ↔ i∈({x,y} : Finset (Fin 8)) := by rw [hpair]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using hh
  rcases (hm 0).mp hzero with h | h
  · subst x
    exact ⟨y,hxy.symm,hm⟩
  · subst y
    refine ⟨x,hxy,fun i => ?_⟩
    exact (hm i).trans or_comm

theorem contact_with_no_shared_edge_has_quad {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (v w : Fin 8) (hadj : ContactAdj Y c v w)
    (hszero : (sharedTriangleGraph hY hc).degree w=0) :
    ∃ f : QuadFace Y c hY hc, ∃ i : Fin 4,
      quadFaceVertex f i=v ∧ (quadFaceVertex f (i+1)=w ∨ quadFaceVertex f (i+3)=w) := by
  let q : ContactNeighbor Y c v := ⟨w,hadj.1.symm,hadj.2⟩
  let d : ContactDart Y c := ⟨v,q⟩
  have hnot : ¬ (contactTriangleFlag hY hc d=true ∧
      contactTriangleFlag hY hc (contactReverse Y c d)=true) := by
    rintro ⟨h1,h2⟩
    have hs : (sharedTriangleGraph hY hc).Adj v w := ⟨q,rfl,h1,h2⟩
    have hp := ((sharedTriangleGraph hY hc).degree_pos_iff_exists_adj w).mpr
      ⟨v,(sharedTriangleGraph hY hc).adj_symm hs⟩
    omega
  by_cases h1 : contactTriangleFlag hY hc d=true
  · have h2 : contactTriangleFlag hY hc (contactReverse Y c d)≠true := fun h => hnot ⟨h1,h⟩
    obtain ⟨f,j,hj⟩ := nontriangle_contactDart_quad hY hc hcupper hirr hsupport _ h2
    have hb : quadFaceVertex f j=w := congrArg Sigma.fst hj
    have ht : quadFaceVertex f (j+1)=v := by
      rw [←quadFaceDart_tip]
      exact congrArg (fun e : ContactDart Y c => e.2.val) hj
    refine ⟨f,j+1,ht,Or.inr ?_⟩
    simpa only [show j+1+3=j by fin_cases j <;> decide] using hb
  · obtain ⟨f,j,hj⟩ := nontriangle_contactDart_quad hY hc hcupper hirr hsupport d h1
    refine ⟨f,j,congrArg Sigma.fst hj,Or.inl ?_⟩
    rw [←quadFaceDart_tip]
    exact congrArg (fun e : ContactDart Y c => e.2.val) hj

theorem no_shared_low_high_quad_at_center (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (v w : Fin 8) (hadj : ContactAdj Y c v w)
    (hw4 : Fintype.card (ContactNeighbor Y c w)=4)
    (htw : faceCornerCount (boundaryArray Y c hY hc 3) w≤1)
    (hothers : ∀ z,ContactAdj Y c v z → z≠w →
      Fintype.card (ContactNeighbor Y c z)=3 ∧ faceCornerCount (boundaryArray Y c hY hc 3) z=1) : False := by
  have hs0 := (sharedTriangleGraph_degree_four_cases hY hc w hw4 (by omega)).2.2 htw
  obtain ⟨f,i,hv,hw⟩ := contact_with_no_shared_edge_has_quad hY hc hcupper hirr hsupport v w hadj hs0
  have hinj := quadFaceVertex_injective f hsupport
  rcases hw with hw | hw
  · let z := quadFaceVertex f (i+3)
    have hzcontact : ContactAdj Y c v z := by
      refine ⟨?_,?_⟩
      · intro hz
        have hi := hinj (hv.trans hz)
        exact (show i≠i+3 by fin_cases i <;> decide) hi
      · rw [←hv,real_inner_comm]
        simpa only [show i+3+1=i by fin_cases i <;> decide] using quadFaceVertex_side f (i+3)
    have hzw : z≠w := by
      intro hz
      have hi := hinj (hz.trans hw.symm)
      exact (show i+3≠i+1 by fin_cases i <;> decide) hi
    have hz := hothers z hzcontact hzw
    have hD : (diagonalGraph hsupport).Adj w z := by
      refine ⟨f,i+1,hw,?_⟩
      congr 1
      fin_cases i <;> decide
    exact (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport w z hD).2.2
      ⟨hw4,by omega,hz.1,hz.2⟩
  · let z := quadFaceVertex f (i+1)
    have hzcontact : ContactAdj Y c v z := by
      refine ⟨?_,?_⟩
      · intro hz
        have hi := hinj (hv.trans hz)
        exact (show i≠i+1 by fin_cases i <;> decide) hi
      · rw [←hv]
        exact quadFaceVertex_side f i
    have hzw : z≠w := by
      intro hz
      have hi := hinj (hz.trans hw.symm)
      exact (show i+1≠i+3 by fin_cases i <;> decide) hi
    have hz := hothers z hzcontact hzw
    have hD : (diagonalGraph hsupport).Adj w z := by
      refine ⟨f,i+3,hw,?_⟩
      congr 1
      fin_cases i <;> decide
    exact (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport w z hD).2.2
      ⟨hw4,by omega,hz.1,hz.2⟩

theorem cube_k6_single_vertex_given_label (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=6) (e : Equiv.Perm (Fin 8))
    (htLabel : ∀i,faceCornerCount (boundaryArray Y c hY hc 3) (e i)=
      if i=0 then 2 else if i.val<5 then 1 else 0)
    (htriLabel : ∀i,i≠0 → i.val<5 → inner ℝ (Y (e 0)) (Y (e i))=c) : False := by
  let d := fun i => Fintype.card (ContactNeighbor Y c (e i))
  let D := diagonalGraph hsupport
  let G := actualContactGraph Y c
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (v : Fin 8) : Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound v (ha v)
    rw [←contactNeighbor_card_eq] at hh
    omega
  have hcard4 : (Finset.univ.filter (fun i => d i=4)).card=2 := by
    have hh := degree_three_four_count (fun v => Fintype.card (ContactNeighbor Y c v)) hd
    have h3 : (Finset.univ.filter (fun v => Fintype.card (ContactNeighbor Y c v)=3)).card=6 := hk
    have hr := Equiv.sum_comp e (fun v => if Fintype.card (ContactNeighbor Y c v)=4 then (1:ℕ) else 0)
    simp only [Finset.card_filter] at hh h3 ⊢
    change (∑ i,if Fintype.card (ContactNeighbor Y c (e i))=4 then 1 else 0)=2
    omega
  have hd0 : d 0=4 := by
    rcases hd (e 0) with h3 | h4
    · have hh := ((rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).1 (e 0)).1 h3
      change faceCornerCount (boundaryArray Y c hY hc 3) (e 0)≤1 at hh
      rw [htLabel] at hh
      norm_num at hh
    · exact h4
  obtain ⟨y,hy0,hfour⟩ := two_degree_four_labels d hcard4 hd0
  have hdy : d y=4 := (hfour y).mpr (Or.inr rfl)
  have hthree (i : Fin 8) (hi0 : i≠0) (hiy : i≠y) : d i=3 := by
    rcases hd (e i) with h3 | h4
    · exact h3
    · exact (((hfour i).mp h4).elim hi0 hiy).elim
  have hylt : y.val<5 := by
    by_contra hnot
    have hyge : (5 : ℕ) ≤ y.val := by omega
    have hty : faceCornerCount (boundaryArray Y c hY hc 3) (e y)=0 := by
      rw [htLabel,if_neg hy0,if_neg hnot]
    have hD4 : D.degree (e y)=4 := by
      have hh := auxiliary_graphs_diagonal_degrees Y c hY hc hcupper hirr hsupport (e y)
      change D.degree (e y)+faceCornerCount (boundaryArray Y c hY hc 3) (e y)=d y at hh
      omega
    let B : Finset (Fin 8) := (Finset.univ.filter (fun i : Fin 8 => i=0 ∨ (5 : ℕ) ≤ i.val)).erase y
    have hB : B.card=3 := by
      have hfil : (Finset.univ.filter (fun i : Fin 8 => i=0 ∨ (5 : ℕ) ≤ i.val))={0,5,6,7} := by
        apply Finset.ext
        intro i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
        fin_cases i <;> decide
      change ((Finset.univ.filter (fun i : Fin 8 => i=0 ∨ (5 : ℕ) ≤ i.val)).erase y).card=3
      rw [hfil]
      fin_cases y
      all_goals try norm_num [Fin.ext_iff] at hyge
      all_goals norm_num [Fin.ext_iff]
    have hsub : D.neighborFinset (e y)⊆B.image e := by
      intro z hz
      have hadj := (D.mem_neighborFinset _ _).mp hz
      let i := e.symm z
      have hiz : e i=z := e.apply_symm_apply z
      have hiy : i≠y := by
        intro hh
        have he : z=e y := hiz.symm.trans (congrArg e hh)
        exact D.irrefl (he ▸ hadj)
      have hi : i=0 ∨ (5 : ℕ) ≤ i.val := by
        by_cases hi0 : i=0
        · exact Or.inl hi0
        · by_contra hn
          have hilt : i.val<5 := by omega
          have hi3 := hthree i hi0 hiy
          have hit : faceCornerCount (boundaryArray Y c hY hc 3) (e i)=1 := by
            rw [htLabel,if_neg hi0,if_pos hilt]
          have hdadj : D.Adj (e y) (e i) := hiz.symm ▸ hadj
          exact (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport (e y) (e i) hdadj).2.2
            ⟨hdy,by omega,hi3,hit⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨hiy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,hiz⟩
    have hh := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,hD4,Finset.card_image_of_injective _ e.injective,hB] at hh
    omega
  have hstar : G.neighborFinset (e 0)={e 1,e 2,e 3,e 4} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      have hz' : z=e 1 ∨ z=e 2 ∨ z=e 3 ∨ z=e 4 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hz
      rcases hz' with rfl | rfl | rfl | rfl
      all_goals apply (G.mem_neighborFinset _ _).mpr
      all_goals exact ⟨e.injective.ne (by decide),htriLabel _ (by decide) (by decide)⟩
    · rw [SimpleGraph.card_neighborFinset_eq_degree,actualContactGraph_degree]
      change d 0≤_
      rw [hd0]
      norm_num [e.injective.eq_iff,Fin.ext_iff]
  have hycontact : ContactAdj Y c (e 0) (e y) := ⟨e.injective.ne hy0.symm,htriLabel y hy0 hylt⟩
  have hty : faceCornerCount (boundaryArray Y c hY hc 3) (e y)=1 := by
    rw [htLabel,if_neg hy0,if_pos hylt]
  apply no_shared_low_high_quad_at_center Y c hY hc hcupper hirr hbound hne hsupport (e 0) (e y) hycontact hdy (by omega)
  intro z hz hzy
  have hm := (G.mem_neighborFinset _ _).mpr hz
  rw [hstar] at hm
  have hm' : z=e 1 ∨ z=e 2 ∨ z=e 3 ∨ z=e 4 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  rcases hm' with rfl | rfl | rfl | rfl
  all_goals refine ⟨hthree _ (by decide) (fun hh => hzy (congrArg e hh)),?_⟩
  all_goals rw [htLabel];norm_num [Fin.ext_iff]

theorem cube_k6_one_shared_vertex_impossible (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=6) (f g : TriFace Y c hY hc)
    (hfg : f≠g) (v : Fin 8) : triFaceVertices f∩triFaceVertices g≠{v} := by
  intro hinter
  obtain ⟨e,hfset,hgset,hcontacts⟩ := single_vertex_triangles_labeling f g hsupport v hinter
  have he := sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport
  have hT : Fintype.card (TriFace Y c hY hc)=2 := by
    have hh := he.2.2.1
    rw [hk] at hh
    exact hh
  have hpair : ({f,g} : Finset (TriFace Y c hY hc))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hT,Finset.card_pair hfg]
  have hfaces (h : TriFace Y c hY hc) : h=f ∨ h=g := by
    have hm : h∈({f,g} : Finset (TriFace Y c hY hc)) := hpair ▸ Finset.mem_univ h
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  apply cube_k6_single_vertex_given_label Y c hY hc hcupper hirr hbound hne hsupport hk e _ hcontacts
  intro i
  rw [triFace_pair_indicator f g hfg hfaces hsupport (e i),hfset,hgset]
  simp only [Finset.mem_insert,Finset.mem_singleton,e.injective.eq_iff]
  fin_cases i <;> norm_num [Fin.ext_iff]

#print axioms cube_k6_one_shared_vertex_impossible

#print axioms cube_k6_single_vertex_given_label

#print axioms no_shared_low_high_quad_at_center

#print axioms two_degree_four_labels
#print axioms contact_with_no_shared_edge_has_quad
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k6.N_shared_edge_geometry =====================
section


set_option maxHeartbeats 300000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_k6_shared_edge (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=6) (f g : TriFace Y c hY hc) (hfg : f≠g) :
    ∃ v w : Fin 8,v≠w ∧ triFaceVertices f∩triFaceVertices g={v,w} ∧ ContactAdj Y c v w := by
  let A := triFaceVertices f
  let B := triFaceVertices g
  have hA : A.card=3 := triFaceVertices_card f hsupport
  have hB : B.card=3 := triFaceVertices_card g hsupport
  have hle : (A∩B).card≤3 := by
    have hh := Finset.card_le_card (Finset.inter_subset_left (s₁:=A) (s₂:=B))
    omega
  have hne0 : (A∩B).card≠0 := by
    intro hh
    have he := Finset.card_eq_zero.mp hh
    have hd : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr he
    exact cube_k6_disjoint_triangles_impossible Y c hY hc hcupper hirr hbound hne hsupport hk f g hfg hd
  have hne1 : (A∩B).card≠1 := by
    intro hh
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hh
    exact cube_k6_one_shared_vertex_impossible Y c hY hc hcupper hirr hbound hne hsupport hk f g hfg v hv
  have hne3 : (A∩B).card≠3 := by
    intro hh
    have hIA : A∩B=A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hIB : A∩B=B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hfg (triFaceVertices_injective hirr hsupport (hIA.symm.trans hIB))
  have htwo : (A∩B).card=2 := by omega
  obtain ⟨v,w,hvw,hset⟩ := Finset.card_eq_two.mp htwo
  refine ⟨v,w,hvw,hset,?_⟩
  have hv : v∈A := Finset.mem_of_mem_inter_left (hset ▸ Finset.mem_insert_self _ _)
  have hw : w∈A := Finset.mem_of_mem_inter_left (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
  refine ⟨hvw,?_⟩
  have hij : i≠j := by intro h;exact hvw (hi.symm.trans ((congrArg (triFaceVertex f) h).trans hj))
  exact (congrArg₂ (fun a b => inner ℝ (Y a) (Y b)) hi hj).symm.trans (triFaceVertex_contact f i j hij)

#print axioms cube_k6_shared_edge
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_matching_delete.N_cyclic_order =====================
section


set_option maxHeartbeats 300000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

/-- List the three positions after the removed position in a cyclic four-list. -/
def afterRemoved (k : Fin 4) (i : Fin 3) : Fin 4 := k+⟨i.val+1,by omega⟩

theorem afterRemoved_ne (k : Fin 4) (i : Fin 3) : afterRemoved k i≠k := by
  fin_cases k <;> fin_cases i <;> decide

theorem afterRemoved_injective (k : Fin 4) : Function.Injective (afterRemoved k) := by
  intro i j hij
  have hh := add_left_cancel hij
  exact Fin.ext (by have hn := congrArg Fin.val hh;dsimp at hn;omega)

def afterRemovedEquiv (k : Fin 4) : Fin 3 ≃ {j : Fin 4 // j≠k} :=
  Equiv.ofBijective (fun i => ⟨afterRemoved k i,afterRemoved_ne k i⟩) ⟨
    fun i j h => afterRemoved_injective k (congrArg Subtype.val h),by
      rintro ⟨j,hj⟩
      fin_cases k <;> fin_cases j
      all_goals try exact (hj rfl).elim
      all_goals first
        | exact ⟨0,Subtype.ext (by rfl)⟩
        | exact ⟨1,Subtype.ext (by rfl)⟩
        | exact ⟨2,Subtype.ext (by rfl)⟩⟩





theorem afterRemoved_previous (k : Fin 4) (i : Fin 3) :
    afterRemoved k (i+2)=if afterRemoved k i+3=k then k+3 else afterRemoved k i+3 := by
  fin_cases k <;> fin_cases i <;> decide

def eraseCyclicOrder {α : Type*} (e : Fin 4 ≃ α) (q : α) : Fin 3 ≃ {a : α // a≠q} :=
  (afterRemovedEquiv (e.symm q)).trans {
    toFun := fun a => ⟨e a.val,fun he => a.property (by simpa only [Equiv.symm_apply_apply] using congrArg e.symm he)⟩
    invFun := fun a => ⟨e.symm a.val,fun he => a.property (by simpa only [Equiv.apply_symm_apply] using congrArg e he)⟩
    left_inv := by intro a;apply Subtype.ext;exact e.symm_apply_apply a.val
    right_inv := by intro a;apply Subtype.ext;exact e.apply_symm_apply a.val }

@[simp] theorem eraseCyclicOrder_val {α : Type*} (e : Fin 4 ≃ α) (q : α) (i : Fin 3) :
    (eraseCyclicOrder e q i).val=e (afterRemoved (e.symm q) i) := rfl

theorem eraseCyclicOrder_previous {α : Type*} (e : Fin 4 ≃ α) (q : α) (i : Fin 3) :
    (eraseCyclicOrder e q (i+2)).val=
      if e (e.symm (eraseCyclicOrder e q i).val+3)=q then e (e.symm q+3)
      else e (e.symm (eraseCyclicOrder e q i).val+3) := by
  simp only [eraseCyclicOrder_val,Equiv.symm_apply_apply]
  rw [afterRemoved_previous]
  have hh (j : Fin 4) : e j=q ↔ j=e.symm q := by
    constructor
    · intro h;exact e.injective (h.trans (e.apply_symm_apply q).symm)
    · intro h;rw [h,e.apply_symm_apply]
  rw [hh]
  split_ifs <;> rfl

#print axioms eraseCyclicOrder_previous
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_matching_delete.N_graph =====================
section


set_option maxHeartbeats 300000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def graphWithout (G M : SimpleGraph (Fin 8)) : SimpleGraph (Fin 8) where
  Adj v w := G.Adj v w ∧ ¬M.Adj v w
  symm := ⟨fun v w h => ⟨G.adj_symm h.1,fun hm => h.2 (M.adj_symm hm)⟩⟩
  loopless := ⟨fun v h => G.irrefl h.1⟩
















def deletedNeighborEquiv (G M : SimpleGraph (Fin 8)) (v : Fin 8) :
    (graphWithout G M).neighborSet v ≃ {q : G.neighborSet v // ¬M.Adj v q.val} where
  toFun q := ⟨⟨q.val,q.property.1⟩,q.property.2⟩
  invFun q := ⟨q.val.val,q.val.property,q.property⟩
  left_inv q := rfl
  right_inv q := rfl

def retainedNeighborEquivOfZero (G M : SimpleGraph (Fin 8)) (v : Fin 8)
    (hzero : M.degree v=0) : G.neighborSet v ≃ (graphWithout G M).neighborSet v where
  toFun q := ⟨q.val,q.property,fun hm => by
    have hh := (M.degree_pos_iff_exists_adj v).mpr ⟨q.val,hm⟩
    omega⟩
  invFun q := ⟨q.val,q.property.1⟩
  left_inv q := rfl
  right_inv q := rfl

def retainedNeighborEquivOfOne (G M : SimpleGraph (Fin 8)) (v : Fin 8)
    (q : G.neighborSet v) (honly : ∀ w,M.Adj v w ↔ w=q.val) :
    {r : G.neighborSet v // r≠q} ≃ (graphWithout G M).neighborSet v where
  toFun r := ⟨r.val.val,r.val.property,fun hm => r.property (Subtype.ext ((honly _).mp hm))⟩
  invFun r := ⟨⟨r.val,r.property.1⟩,fun he => r.property.2 ((honly _).mpr (congrArg Subtype.val he))⟩
  left_inv r := rfl
  right_inv r := rfl

theorem degree_one_unique_neighbor (G M : SimpleGraph (Fin 8)) (hM : M≤G)
    (v : Fin 8) (hone : M.degree v=1) :
    ∃ q : G.neighborSet v,∀w,M.Adj v w ↔ w=q.val := by
  have hc : (M.neighborFinset v).card=1 := hone
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
  have hadj : M.Adj v w := (M.mem_neighborFinset _ _).mp (hw ▸ Finset.mem_singleton_self w)
  refine ⟨⟨w,hM hadj⟩,fun x => ?_⟩
  rw [←M.mem_neighborFinset,hw,Finset.mem_singleton]


#print axioms degree_one_unique_neighbor
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_matching_delete.N_rotation =====================
section


set_option maxHeartbeats 500000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cyclicOrder_previous_three {α : Type*} (p : Equiv.Perm α) (e : Fin 3 ≃ α)
    (he : ∀i,p (e i)=e (i+1)) (i : Fin 3) : p.symm (e i)=e (i+2) := by
  apply p.injective
  rw [Equiv.apply_symm_apply,he]
  congr 1
  fin_cases i <;> decide

theorem cyclicOrder_previous_four {α : Type*} (p : Equiv.Perm α) (e : Fin 4 ≃ α)
    (he : ∀i,p (e i)=e (i+1)) (i : Fin 4) : p.symm (e i)=e (i+3) := by
  apply p.injective
  rw [Equiv.apply_symm_apply,he]
  congr 1
  fin_cases i <;> decide

def retainedToOriginal (G M : SimpleGraph (Fin 8)) (v : Fin 8)
    (q : (graphWithout G M).neighborSet v) : G.neighborSet v := ⟨q.val,q.property.1⟩

theorem eraseCyclicOrder_previous_perm {α : Type*} (p : Equiv.Perm α) (e : Fin 4 ≃ α)
    (he : ∀i,p (e i)=e (i+1)) (q : α) (i : Fin 3) :
    (eraseCyclicOrder e q (i+2)).val=
      if p.symm (eraseCyclicOrder e q i).val=q then p.symm q
      else p.symm (eraseCyclicOrder e q i).val := by
  have hp (a : α) : p.symm a=e (e.symm a+3) := by
    simpa only [Equiv.apply_symm_apply] using cyclicOrder_previous_four p e he (e.symm a)
  simpa only [hp] using eraseCyclicOrder_previous e q i

theorem deleted_order_three (G M : SimpleGraph (Fin 8)) (v : Fin 8)
    (hMzero : M.degree v=0) (p : Equiv.Perm (G.neighborSet v)) (e : Fin 3 ≃ G.neighborSet v)
    (he : ∀i,p (e i)=e (i+1)) :
    ∃ e' : Fin 3 ≃ (graphWithout G M).neighborSet v,∀i,
      (e' (i+2)).val=
        if M.Adj v (p.symm (retainedToOriginal G M v (e' i))).val then
          (p.symm (p.symm (retainedToOriginal G M v (e' i)))).val
        else (p.symm (retainedToOriginal G M v (e' i))).val := by
  let e' := e.trans (retainedNeighborEquivOfZero G M v hMzero)
  refine ⟨e',fun i => ?_⟩
  have hn (r : G.neighborSet v) : ¬M.Adj v r.val := by
    intro hm
    have hh := (M.degree_pos_iff_exists_adj v).mpr ⟨r.val,hm⟩
    omega
  rw [if_neg (hn _)]
  change (e (i+2)).val=(p.symm (e i)).val
  rw [cyclicOrder_previous_three p e he]

theorem deleted_order_four (G M : SimpleGraph (Fin 8)) (hM : M≤G) (v : Fin 8)
    (hMone : M.degree v=1) (p : Equiv.Perm (G.neighborSet v)) (e : Fin 4 ≃ G.neighborSet v)
    (he : ∀i,p (e i)=e (i+1)) :
    ∃ e' : Fin 3 ≃ (graphWithout G M).neighborSet v,∀i,
      (e' (i+2)).val=
        if M.Adj v (p.symm (retainedToOriginal G M v (e' i))).val then
          (p.symm (p.symm (retainedToOriginal G M v (e' i)))).val
        else (p.symm (retainedToOriginal G M v (e' i))).val := by
  obtain ⟨q,hq⟩ := degree_one_unique_neighbor G M hM v hMone
  let e' := (eraseCyclicOrder e q).trans (retainedNeighborEquivOfOne G M v q hq)
  refine ⟨e',fun i => ?_⟩
  change (eraseCyclicOrder e q (i+2)).val.val=
    if M.Adj v (p.symm (eraseCyclicOrder e q i).val).val then
      (p.symm (p.symm (eraseCyclicOrder e q i).val)).val
    else (p.symm (eraseCyclicOrder e q i).val).val
  rw [eraseCyclicOrder_previous_perm p e he]
  have hh (r : G.neighborSet v) : M.Adj v r.val ↔ r=q := by
    exact (hq r.val).trans ⟨Subtype.ext,congrArg Subtype.val⟩
  rw [hh]
  split_ifs with h
  · rw [h]
  · rfl

#print axioms deleted_order_three
#print axioms deleted_order_four
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_matching_delete.N_actual_rotation =====================
section


set_option maxHeartbeats 500000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def contactGraphRotation {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8) :
    Equiv.Perm ((actualContactGraph Y c).neighborSet v) :=
  ((actualNeighborEquiv Y c v).symm.trans (contactRotateAt Y c hY hc v)).trans
    (actualNeighborEquiv Y c v)

theorem contactGraphRotation_cyclic {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (v : Fin 8) (n : ℕ) [NeZero n]
    (hn : Fintype.card (ContactNeighbor Y c v)=n) :
    ∃ e : Fin n ≃ (actualContactGraph Y c).neighborSet v,
      ∀i,contactGraphRotation hY hc v (e i)=e (i+1) := by
  obtain ⟨e,he⟩ := contactRotateAt_fin_cycle hY hc v n hn
  refine ⟨e.trans (actualNeighborEquiv Y c v),fun i => ?_⟩
  change actualNeighborEquiv Y c v (contactRotateAt Y c hY hc v (e i))=
    actualNeighborEquiv Y c v (e (i+1))
  exact congrArg (actualNeighborEquiv Y c v) (he i)

theorem deleted_actual_order_exists {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (M : SimpleGraph (Fin 8)) (hM : M≤actualContactGraph Y c)
    (hd : ∀v,Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4)
    (hMdegree : ∀v,M.degree v+3=Fintype.card (ContactNeighbor Y c v)) (v : Fin 8) :
    ∃ e : Fin 3 ≃ (graphWithout (actualContactGraph Y c) M).neighborSet v,∀i,
      (e (i+2)).val=
        if M.Adj v ((contactGraphRotation hY hc v).symm
            (retainedToOriginal (actualContactGraph Y c) M v (e i))).val then
          ((contactGraphRotation hY hc v).symm ((contactGraphRotation hY hc v).symm
            (retainedToOriginal (actualContactGraph Y c) M v (e i)))).val
        else ((contactGraphRotation hY hc v).symm
            (retainedToOriginal (actualContactGraph Y c) M v (e i))).val := by
  have hm := hMdegree v
  rcases hd v with h3 | h4
  · obtain ⟨e,he⟩ := contactGraphRotation_cyclic hY hc v 3 h3
    exact deleted_order_three _ _ v (by omega) (contactGraphRotation hY hc v) e he
  · obtain ⟨e,he⟩ := contactGraphRotation_cyclic hY hc v 4 h4
    exact deleted_order_four _ _ hM v (by omega) (contactGraphRotation hY hc v) e he

def deletedActualRotation {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (M : SimpleGraph (Fin 8)) (hM : M≤actualContactGraph Y c)
    (hd : ∀v,Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4)
    (hMdegree : ∀v,M.degree v+3=Fintype.card (ContactNeighbor Y c v)) : CubicRotationData where
  graph := graphWithout (actualContactGraph Y c) M
  order v := Classical.choose (deleted_actual_order_exists hY hc M hM hd hMdegree v)

theorem CubicRotationData.rotateAt_symm_order (R : CubicRotationData) (v : Fin 8) (i : Fin 3) :
    (R.rotateAt v).symm (R.order v i)=R.order v (i+2) := by
  apply (R.rotateAt v).injective
  rw [Equiv.apply_symm_apply,R.rotateAt_order]
  congr 1
  fin_cases i <;> decide

theorem deletedActualRotation_previous {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (M : SimpleGraph (Fin 8)) (hM : M≤actualContactGraph Y c)
    (hd : ∀v,Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4)
    (hMdegree : ∀v,M.degree v+3=Fintype.card (ContactNeighbor Y c v))
    (v : Fin 8) (q : (graphWithout (actualContactGraph Y c) M).neighborSet v) :
    (((deletedActualRotation hY hc M hM hd hMdegree).rotateAt v).symm q).val=
      if M.Adj v ((contactGraphRotation hY hc v).symm
          (retainedToOriginal (actualContactGraph Y c) M v q)).val then
        ((contactGraphRotation hY hc v).symm ((contactGraphRotation hY hc v).symm
          (retainedToOriginal (actualContactGraph Y c) M v q))).val
      else ((contactGraphRotation hY hc v).symm
          (retainedToOriginal (actualContactGraph Y c) M v q)).val := by
  let R := deletedActualRotation hY hc M hM hd hMdegree
  obtain ⟨i,rfl⟩ := (R.order v).surjective q
  rw [CubicRotationData.rotateAt_symm_order]
  exact Classical.choose_spec (deleted_actual_order_exists hY hc M hM hd hMdegree v) i

def retainedDartToContact {Y : Fin 8 → Point} {c : ℝ} (M : SimpleGraph (Fin 8))
    (d : (graphWithout (actualContactGraph Y c) M).Dart) : ContactDart Y c :=
  ⟨d.fst,⟨d.snd,d.adj.1.1.symm,d.adj.1.2⟩⟩

theorem retainedDartToContact_injective {Y : Fin 8 → Point} {c : ℝ} (M : SimpleGraph (Fin 8)) :
    Function.Injective (retainedDartToContact (Y:=Y) (c:=c) M) := by
  intro d e he
  apply SimpleGraph.Dart.ext
  exact Prod.ext (congrArg Sigma.fst he) (congrArg (fun r : ContactDart Y c => r.2.val) he)

theorem deletedActualRotation_next {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (M : SimpleGraph (Fin 8)) (hM : M≤actualContactGraph Y c)
    (hd : ∀v,Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4)
    (hMdegree : ∀v,M.degree v+3=Fintype.card (ContactNeighbor Y c v))
    (d : (graphWithout (actualContactGraph Y c) M).Dart) :
    let F := contactFaceNext Y c hY hc
    let r := F (retainedDartToContact M d)
    retainedDartToContact M ((deletedActualRotation hY hc M hM hd hMdegree).faceNext d)=
      if M.Adj r.1 r.2.val then F (contactReverse Y c r) else r := by
  dsimp only
  have hh := deletedActualRotation_previous hY hc M hM hd hMdegree d.snd
    ⟨d.fst,(graphWithout (actualContactGraph Y c) M).adj_symm d.adj⟩
  change (retainedDartToContact M ((deletedActualRotation hY hc M hM hd hMdegree).faceNext d)).2.val=
    if M.Adj (contactFaceNext Y c hY hc (retainedDartToContact M d)).1
        (contactFaceNext Y c hY hc (retainedDartToContact M d)).2.val then
      (contactFaceNext Y c hY hc (contactReverse Y c (contactFaceNext Y c hY hc (retainedDartToContact M d)))).2.val
    else (contactFaceNext Y c hY hc (retainedDartToContact M d)).2.val at hh
  by_cases hm : M.Adj (contactFaceNext Y c hY hc (retainedDartToContact M d)).1
      (contactFaceNext Y c hY hc (retainedDartToContact M d)).2.val
  · rw [if_pos hm] at hh ⊢
    exact contactDart_ext rfl hh
  · rw [if_neg hm] at hh ⊢
    exact contactDart_ext rfl hh

#print axioms deletedActualRotation_next
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_matching_delete.N_face_data =====================
section


set_option maxHeartbeats 500000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem triFaceDart_next {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) (i : Fin 3) :
    contactFaceNext Y c hY hc (triFaceDart f i)=triFaceDart f (i+1) := by
  let C := boundaryOrbitCycle Y c hY hc f.val
  change contactFaceNext Y c hY hc (C.point (Fin.cast f.property.symm i))=
    C.point (Fin.cast f.property.symm (i+1))
  rw [fin_cast_add_one]
  exact C.step _

theorem triangle_contactDart_face {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (d : ContactDart Y c)
    (hflag : contactTriangleFlag hY hc d=true) :
    ∃ f : TriFace Y c hY hc, ∃ i : Fin 3,triFaceDart f i=d := by
  obtain ⟨⟨g,j⟩,heq⟩ := (cyclePartitionMap_bijective (contactFaceNext Y c hY hc)).2 d
  let C := boundaryOrbitCycle Y c hY hc g
  have hp : C.point j=d := heq
  have hlen : C.size+1=3 := by
    have hh := contactTriangleFlag_orbit_point hY hc g j
    rw [hp,hflag] at hh
    exact of_decide_eq_true hh.symm
  let f : TriFace Y c hY hc := ⟨g,hlen⟩
  refine ⟨f,Fin.cast hlen j,?_⟩
  change C.point (Fin.cast hlen.symm (Fin.cast hlen j))=d
  have hcast : Fin.cast hlen.symm (Fin.cast hlen j)=j := Fin.ext rfl
  rw [hcast]
  exact hp

theorem contactTriangleFlag_three {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (d : ContactDart Y c)
    (hflag : contactTriangleFlag hY hc d=true) :
    let F := contactFaceNext Y c hY hc
    F (F (F d))=d := by
  obtain ⟨f,i,rfl⟩ := triangle_contactDart_face hY hc d hflag
  dsimp only
  rw [triFaceDart_next,triFaceDart_next,triFaceDart_next]
  congr 1
  fin_cases i <;> decide

theorem contactTriangleFlag_turn {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y) (d : ContactDart Y c)
    (hflag : contactTriangleFlag hY hc d=true) :
    0 < inner ℝ (crossVec (Y d.1) (Y d.2.val)) (Y (contactFaceNext Y c hY hc d).2.val) := by
  obtain ⟨f,i,rfl⟩ := triangle_contactDart_face hY hc d hflag
  rw [triFaceDart_next,triFaceDart_tip,triFaceDart_tip]
  change 0 < inner ℝ (crossVec (Y (triFaceVertex f i)) (Y (triFaceVertex f (i+1))))
    (Y (triFaceVertex f (i+1+1)))
  simpa only [show i+1+1=i+2 by fin_cases i <;> decide] using triFaceVertex_turn f hirr i

theorem sharedTriangle_thirds_distinct {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y) (d : ContactDart Y c)
    (hflag : contactTriangleFlag hY hc d=true)
    (hrev : contactTriangleFlag hY hc (contactReverse Y c d)=true) :
    (contactFaceNext Y c hY hc d).2.val≠
      (contactFaceNext Y c hY hc (contactReverse Y c d)).2.val := by
  intro hh
  have hp := contactTriangleFlag_turn hY hc hirr d hflag
  have hn := contactTriangleFlag_turn hY hc hirr (contactReverse Y c d) hrev
  change 0 < inner ℝ (crossVec (Y d.2.val) (Y d.1))
    (Y (contactFaceNext Y c hY hc (contactReverse Y c d)).2.val) at hn
  rw [←hh,crossVec_swap,inner_neg_left] at hn
  linarith

theorem contactTriangleFlag_second_tip {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (d : ContactDart Y c)
    (hflag : contactTriangleFlag hY hc d=true) :
    (contactFaceNext Y c hY hc (contactFaceNext Y c hY hc d)).2.val=d.1 :=
  congrArg Sigma.fst (contactTriangleFlag_three hY hc d hflag)

theorem sharedTriangle_thirds_noncontact {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (d : ContactDart Y c) (hflag : contactTriangleFlag hY hc d=true)
    (hrev : contactTriangleFlag hY hc (contactReverse Y c d)=true) :
    inner ℝ (Y (contactFaceNext Y c hY hc d).2.val)
      (Y (contactFaceNext Y c hY hc (contactReverse Y c d)).2.val)≠c := by
  intro hxy
  let u := d.1
  let v := d.2.val
  let x := (contactFaceNext Y c hY hc d).2.val
  let y := (contactFaceNext Y c hY hc (contactReverse Y c d)).2.val
  have huv : inner ℝ (Y u) (Y v)=c := d.2.property.2
  have hvx : inner ℝ (Y v) (Y x)=c := (contactFaceNext Y c hY hc d).2.property.2
  have huy : inner ℝ (Y u) (Y y)=c := (contactFaceNext Y c hY hc (contactReverse Y c d)).2.property.2
  have hux : inner ℝ (Y u) (Y x)=c := contactTriangleFlag_closing_contact hY hc hirr d hflag
  have hvy : inner ℝ (Y v) (Y y)=c := contactTriangleFlag_closing_contact hY hc hirr (contactReverse Y c d) hrev
  apply no_four_contact_clique_of_card (by simp) (fun i : Fin 4 => Y (![u,v,x,y] i)) c
    (fun i => hY.1 _) hc.1.le (by linarith)
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try norm_num [Fin.ext_iff] at hij
  all_goals dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  all_goals first
    | exact huv | exact hvx | exact huy | exact hux | exact hvy | exact hxy
    | exact (real_inner_comm _ _).trans huv | exact (real_inner_comm _ _).trans hvx
    | exact (real_inner_comm _ _).trans huy | exact (real_inner_comm _ _).trans hux
    | exact (real_inner_comm _ _).trans hvy | exact (real_inner_comm _ _).trans hxy

#print axioms sharedTriangle_thirds_noncontact

#print axioms contactTriangleFlag_three
#print axioms sharedTriangle_thirds_distinct
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_matching_delete.N_merged_faces =====================
section


set_option maxHeartbeats 600000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem degree_le_one_neighbor_unique (M : SimpleGraph (Fin 8)) (hd : ∀v,M.degree v≤1)
    (v w z : Fin 8) (hw : M.Adj v w) (hz : M.Adj v z) : w=z := by
  have hh : (M.neighborFinset v).card≤1 := hd v
  exact Finset.card_le_one.mp hh w ((M.mem_neighborFinset _ _).mpr hw) z ((M.mem_neighborFinset _ _).mpr hz)

theorem removed_triangle_next_retained {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (M : SimpleGraph (Fin 8)) (hdeg : ∀v,M.degree v≤1) (r : ContactDart Y c)
    (hr : M.Adj r.1 r.2.val) :
    ¬M.Adj (contactFaceNext Y c hY hc r).1 (contactFaceNext Y c hY hc r).2.val := by
  intro hm
  have hh := degree_le_one_neighbor_unique M hdeg r.2.val (contactFaceNext Y c hY hc r).2.val r.1 hm (M.adj_symm hr)
  exact contactFaceNext_no_backtrack Y c hY hc hirr r hh

theorem removed_triangle_second_retained {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (M : SimpleGraph (Fin 8)) (hdeg : ∀v,M.degree v≤1)
    (r : ContactDart Y c) (hr : M.Adj r.1 r.2.val) (hflag : contactTriangleFlag hY hc r=true) :
    ¬M.Adj (contactFaceNext Y c hY hc (contactFaceNext Y c hY hc r)).1
      (contactFaceNext Y c hY hc (contactFaceNext Y c hY hc r)).2.val := by
  intro hm
  change M.Adj (contactFaceNext Y c hY hc r).2.val (contactFaceNext Y c hY hc (contactFaceNext Y c hY hc r)).2.val at hm
  rw [contactTriangleFlag_second_tip hY hc r hflag] at hm
  have hh := degree_le_one_neighbor_unique M hdeg r.1 (contactFaceNext Y c hY hc r).2.val r.2.val (M.adj_symm hm) hr
  exact (contactFaceNext Y c hY hc r).2.property.1 hh

def mergedTriangleDart {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (r : ContactDart Y c) : Fin 4 → ContactDart Y c :=
  let F := contactFaceNext Y c hY hc
  ![F r,F (F r),F (contactReverse Y c r),F (F (contactReverse Y c r))]

theorem mergedTriangleDart_retained {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (M : SimpleGraph (Fin 8)) (hdeg : ∀v,M.degree v≤1) (r : ContactDart Y c)
    (hr : M.Adj r.1 r.2.val) (hflag : contactTriangleFlag hY hc r=true)
    (hrev : contactTriangleFlag hY hc (contactReverse Y c r)=true) (i : Fin 4) :
    ¬M.Adj (mergedTriangleDart hY hc r i).1 (mergedTriangleDart hY hc r i).2.val := by
  fin_cases i
  · exact removed_triangle_next_retained hY hc hirr M hdeg r hr
  · exact removed_triangle_second_retained hY hc M hdeg r hr hflag
  · exact removed_triangle_next_retained hY hc hirr M hdeg (contactReverse Y c r) (M.adj_symm hr)
  · exact removed_triangle_second_retained hY hc M hdeg (contactReverse Y c r) (M.adj_symm hr) hrev

def retainedDartOfContact {Y : Fin 8 → Point} {c : ℝ} (M : SimpleGraph (Fin 8))
    (r : ContactDart Y c) (hkeep : ¬M.Adj r.1 r.2.val) :
    (graphWithout (actualContactGraph Y c) M).Dart :=
  (graphWithout (actualContactGraph Y c) M).dartOfNeighborSet r.1
    ⟨r.2.val,⟨r.2.property.1.symm,r.2.property.2⟩,hkeep⟩

@[simp] theorem retainedDartOfContact_toContact {Y : Fin 8 → Point} {c : ℝ}
    (M : SimpleGraph (Fin 8)) (r : ContactDart Y c) (hkeep : ¬M.Adj r.1 r.2.val) :
    retainedDartToContact M (retainedDartOfContact M r hkeep)=r := rfl

theorem mergedTriangleDart_splice {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (M : SimpleGraph (Fin 8)) (hdeg : ∀v,M.degree v≤1) (r : ContactDart Y c)
    (hr : M.Adj r.1 r.2.val) (hflag : contactTriangleFlag hY hc r=true)
    (hrev : contactTriangleFlag hY hc (contactReverse Y c r)=true) (i : Fin 4) :
    let F := contactFaceNext Y c hY hc
    let d := F (mergedTriangleDart hY hc r i)
    (if M.Adj d.1 d.2.val then F (contactReverse Y c d) else d)=mergedTriangleDart hY hc r (i+1) := by
  let F := contactFaceNext Y c hY hc
  let t := contactReverse Y c
  have h3 : F (F (F r))=r := contactTriangleFlag_three hY hc r hflag
  have h3rev : F (F (F (t r)))=t r := contactTriangleFlag_three hY hc (t r) hrev
  have hrrev : M.Adj (t r).1 (t r).2.val := M.adj_symm hr
  dsimp only
  fin_cases i
  · change (if M.Adj (F (F r)).1 (F (F r)).2.val then F (t (F (F r))) else F (F r))=F (F r)
    rw [if_neg (removed_triangle_second_retained hY hc M hdeg r hr hflag)]
  · change (if M.Adj (F (F (F r))).1 (F (F (F r))).2.val then F (t (F (F (F r)))) else F (F (F r)))=F (t r)
    rw [h3,if_pos hr]
  · change (if M.Adj (F (F (t r))).1 (F (F (t r))).2.val then F (t (F (F (t r)))) else F (F (t r)))=F (F (t r))
    rw [if_neg (removed_triangle_second_retained hY hc M hdeg (t r) hrrev hrev)]
  · change (if M.Adj (F (F (F (t r)))).1 (F (F (F (t r)))).2.val then F (t (F (F (F (t r))))) else F (F (F (t r))))=F r
    rw [h3rev,if_pos hrrev]
    rfl

theorem mergedTriangleDart_opposite {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (M : SimpleGraph (Fin 8)) (r : ContactDart Y c) (hr : M.Adj r.1 r.2.val)
    (hflag : contactTriangleFlag hY hc r=true)
    (hrev : contactTriangleFlag hY hc (contactReverse Y c r)=true) (i : Fin 4) :
    (mergedTriangleDart hY hc r i).1≠(mergedTriangleDart hY hc r (i+1)).2.val ∧
      ¬(graphWithout (actualContactGraph Y c) M).Adj (mergedTriangleDart hY hc r i).1
        (mergedTriangleDart hY hc r (i+1)).2.val := by
  let F := contactFaceNext Y c hY hc
  let t := contactReverse Y c
  have hx := sharedTriangle_thirds_distinct hY hc hirr r hflag hrev
  have hn := sharedTriangle_thirds_noncontact hY hc hcupper hirr r hflag hrev
  have hs := contactTriangleFlag_second_tip hY hc r hflag
  have hsrev := contactTriangleFlag_second_tip hY hc (t r) hrev
  fin_cases i
  · change r.2.val≠(F (F r)).2.val ∧ ¬(graphWithout (actualContactGraph Y c) M).Adj r.2.val (F (F r)).2.val
    rw [hs]
    exact ⟨r.2.property.1,fun h => h.2 (M.adj_symm hr)⟩
  · change (F r).2.val≠(F (t r)).2.val ∧ ¬(graphWithout (actualContactGraph Y c) M).Adj (F r).2.val (F (t r)).2.val
    exact ⟨hx,fun h => hn h.1.2⟩
  · change r.1≠(F (F (t r))).2.val ∧ ¬(graphWithout (actualContactGraph Y c) M).Adj r.1 (F (F (t r))).2.val
    rw [hsrev]
    exact ⟨r.2.property.1.symm,fun h => h.2 hr⟩
  · change (F (t r)).2.val≠(F r).2.val ∧ ¬(graphWithout (actualContactGraph Y c) M).Adj (F (t r)).2.val (F r).2.val
    exact ⟨hx.symm,fun h => hn ((real_inner_comm _ _).trans h.1.2)⟩

def mergedRetainedDart {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (M : SimpleGraph (Fin 8)) (hdeg : ∀v,M.degree v≤1) (r : ContactDart Y c)
    (hr : M.Adj r.1 r.2.val) (hflag : contactTriangleFlag hY hc r=true)
    (hrev : contactTriangleFlag hY hc (contactReverse Y c r)=true) :
    Fin 4 → (graphWithout (actualContactGraph Y c) M).Dart :=
  fun i => retainedDartOfContact M (mergedTriangleDart hY hc r i)
    (mergedTriangleDart_retained hY hc hirr M hdeg r hr hflag hrev i)

theorem mergedRetainedDart_step {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (M : SimpleGraph (Fin 8)) (hM : M≤actualContactGraph Y c)
    (hd : ∀v,Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4)
    (hMdegree : ∀v,M.degree v+3=Fintype.card (ContactNeighbor Y c v))
    (hdeg : ∀v,M.degree v≤1) (r : ContactDart Y c)
    (hr : M.Adj r.1 r.2.val) (hflag : contactTriangleFlag hY hc r=true)
    (hrev : contactTriangleFlag hY hc (contactReverse Y c r)=true) (i : Fin 4) :
    (deletedActualRotation hY hc M hM hd hMdegree).faceNext (mergedRetainedDart hY hc hirr M hdeg r hr hflag hrev i)=
      mergedRetainedDart hY hc hirr M hdeg r hr hflag hrev (i+1) := by
  apply retainedDartToContact_injective M
  rw [deletedActualRotation_next]
  exact mergedTriangleDart_splice hY hc hirr M hdeg r hr hflag hrev i

#print axioms mergedTriangleDart_opposite
#print axioms mergedRetainedDart_step

#print axioms mergedTriangleDart_splice
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_matching_delete.N_unchanged_faces =====================
section


set_option maxHeartbeats 500000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem quadFaceDart_flag_false {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) :
    contactTriangleFlag hY hc (quadFaceDart f i)=false := by
  have hh := contactTriangleFlag_orbit_point hY hc f.val (Fin.cast f.property.symm i)
  have hn : decide ((boundaryOrbitCycle Y c hY hc f.val).size+1=3)=false := by
    rw [f.property]
    rfl
  exact hh.trans hn

theorem quadFaceDart_retained {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (M : SimpleGraph (Fin 8))
    (hMtri : ∀d : ContactDart Y c,M.Adj d.1 d.2.val → contactTriangleFlag hY hc d=true)
    (f : QuadFace Y c hY hc) (i : Fin 4) :
    ¬M.Adj (quadFaceDart f i).1 (quadFaceDart f i).2.val := by
  intro hm
  have hh := hMtri (quadFaceDart f i) hm
  rw [quadFaceDart_flag_false] at hh
  cases hh

def quadRetainedDart {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (M : SimpleGraph (Fin 8))
    (hMtri : ∀d : ContactDart Y c,M.Adj d.1 d.2.val → contactTriangleFlag hY hc d=true)
    (f : QuadFace Y c hY hc) : Fin 4 → (graphWithout (actualContactGraph Y c) M).Dart :=
  fun i => retainedDartOfContact M (quadFaceDart f i) (quadFaceDart_retained M hMtri f i)

theorem quadRetainedDart_step {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (M : SimpleGraph (Fin 8)) (hM : M≤actualContactGraph Y c)
    (hd : ∀v,Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4)
    (hMdegree : ∀v,M.degree v+3=Fintype.card (ContactNeighbor Y c v))
    (hMtri : ∀d : ContactDart Y c,M.Adj d.1 d.2.val → contactTriangleFlag hY hc d=true)
    (f : QuadFace Y c hY hc) (i : Fin 4) :
    (deletedActualRotation hY hc M hM hd hMdegree).faceNext (quadRetainedDart M hMtri f i)=
      quadRetainedDart M hMtri f (i+1) := by
  apply retainedDartToContact_injective M
  rw [deletedActualRotation_next]
  change (if M.Adj (contactFaceNext Y c hY hc (quadFaceDart f i)).1
      (contactFaceNext Y c hY hc (quadFaceDart f i)).2.val then _ else _)=quadFaceDart f (i+1)
  rw [quadFaceDart_next,if_neg (quadFaceDart_retained M hMtri f (i+1))]
  exact quadFaceDart_next f i

theorem quadRetainedDart_opposite {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hsupport : ∀C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (M : SimpleGraph (Fin 8))
    (hMtri : ∀d : ContactDart Y c,M.Adj d.1 d.2.val → contactTriangleFlag hY hc d=true)
    (f : QuadFace Y c hY hc) (i : Fin 4) :
    (quadRetainedDart M hMtri f i).fst≠(quadRetainedDart M hMtri f (i+1)).snd ∧
      ¬(graphWithout (actualContactGraph Y c) M).Adj (quadRetainedDart M hMtri f i).fst
        (quadRetainedDart M hMtri f (i+1)).snd := by
  change (quadFaceDart f i).1≠(quadFaceDart f (i+1)).2.val ∧
    ¬(graphWithout (actualContactGraph Y c) M).Adj (quadFaceDart f i).1 (quadFaceDart f (i+1)).2.val
  rw [quadFaceDart_fst,quadFaceDart_tip,show i+1+1=i+2 by fin_cases i <;> decide]
  constructor
  · intro hh
    have hi := quadFaceVertex_injective f hsupport hh
    exact (show i≠i+2 by fin_cases i <;> decide) hi
  · intro h
    exact (auxiliary_graphs_diagonal_noncontact f hirr hbound hsupport i).ne h.1.2

#print axioms quadRetainedDart_step
#print axioms quadRetainedDart_opposite
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_matching_delete.N_quad_assembly =====================
section


set_option maxHeartbeats 600000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def cubicQuadOfFourCycles (R : CubicRotationData)
    (hfaces : ∀d : R.graph.Dart,∃A : Fin 4 → R.graph.Dart,∃i : Fin 4,
      A i=d ∧ (∀j,R.faceNext (A j)=A (j+1)) ∧
      ∀j,(A j).fst≠(A (j+1)).snd ∧ ¬R.graph.Adj (A j).fst (A (j+1)).snd) : CubicQuadData where
  toCubicRotationData := R
  face_four d := by
    obtain ⟨A,i,hi,hs,ho⟩ := hfaces d
    rw [←hi,hs,hs,hs,hs]
    congr 1
    fin_cases i <;> decide
  opposite_distinct d := by
    obtain ⟨A,i,hi,hs,ho⟩ := hfaces d
    rw [←hi,hs]
    exact (ho i).1
  opposite_nonadjacent d := by
    obtain ⟨A,i,hi,hs,ho⟩ := hfaces d
    rw [←hi,hs]
    exact (ho i).2

theorem deletedActualFourFaces {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y)
    (hsupport : ∀C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (M : SimpleGraph (Fin 8)) (hM : M≤actualContactGraph Y c)
    (hd : ∀v,Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4)
    (hMdegree : ∀v,M.degree v+3=Fintype.card (ContactNeighbor Y c v))
    (hMtri : ∀d : ContactDart Y c,M.Adj d.1 d.2.val → contactTriangleFlag hY hc d=true)
    (hdelete : ∀d : ContactDart Y c,contactTriangleFlag hY hc d=true →
      let F := contactFaceNext Y c hY hc
      M.Adj d.1 d.2.val ∨ M.Adj (F d).1 (F d).2.val ∨ M.Adj (F (F d)).1 (F (F d)).2.val) :
    let R := deletedActualRotation hY hc M hM hd hMdegree
    ∀d : R.graph.Dart,∃A : Fin 4 → R.graph.Dart,∃i : Fin 4,
      A i=d ∧ (∀j,R.faceNext (A j)=A (j+1)) ∧
      ∀j,(A j).fst≠(A (j+1)).snd ∧ ¬R.graph.Adj (A j).fst (A (j+1)).snd := by
  let F := contactFaceNext Y c hY hc
  let t := contactReverse Y c
  let R := deletedActualRotation hY hc M hM hd hMdegree
  have hdeg (v : Fin 8) : M.degree v≤1 := by
    have hm := hMdegree v
    rcases hd v with h | h <;> omega
  dsimp only
  intro d
  let r := retainedDartToContact M d
  have merged (s : ContactDart Y c) (hs : M.Adj s.1 s.2.val) (i : Fin 4)
      (heq : mergedTriangleDart hY hc s i=r) :
      ∃A : Fin 4 → R.graph.Dart,∃i : Fin 4,
        A i=d ∧ (∀j,R.faceNext (A j)=A (j+1)) ∧
        ∀j,(A j).fst≠(A (j+1)).snd ∧ ¬R.graph.Adj (A j).fst (A (j+1)).snd := by
    have hf := hMtri s hs
    have ht := hMtri (t s) (M.adj_symm hs)
    let A := mergedRetainedDart hY hc hirr M hdeg s hs hf ht
    refine ⟨A,i,?_,?_,?_⟩
    · apply retainedDartToContact_injective M
      exact heq
    · intro j
      exact mergedRetainedDart_step hY hc hirr M hM hd hMdegree hdeg s hs hf ht j
    · intro j
      exact mergedTriangleDart_opposite hY hc hcupper hirr M s hs hf ht j
  by_cases hflag : contactTriangleFlag hY hc r=true
  · have h3 : F (F (F r))=r := contactTriangleFlag_three hY hc r hflag
    rcases hdelete r hflag with h | h | h
    · exact (d.adj.2 h).elim
    · apply merged (F r) h 1
      exact h3
    · apply merged (F (F r)) h 0
      exact h3
  · obtain ⟨f,i,hi⟩ := nontriangle_contactDart_quad hY hc hcupper hirr hsupport r hflag
    refine ⟨quadRetainedDart M hMtri f,i,?_,?_,?_⟩
    · apply retainedDartToContact_injective M
      exact hi
    · intro j
      exact quadRetainedDart_step hY hc M hM hd hMdegree hMtri f j
    · intro j
      exact quadRetainedDart_opposite hY hc hirr hbound hsupport M hMtri f j

def matchingDeletedQuad {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y)
    (hsupport : ∀C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (M : SimpleGraph (Fin 8)) (hM : M≤actualContactGraph Y c)
    (hd : ∀v,Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4)
    (hMdegree : ∀v,M.degree v+3=Fintype.card (ContactNeighbor Y c v))
    (hMtri : ∀d : ContactDart Y c,M.Adj d.1 d.2.val → contactTriangleFlag hY hc d=true)
    (hdelete : ∀d : ContactDart Y c,contactTriangleFlag hY hc d=true →
      let F := contactFaceNext Y c hY hc
      M.Adj d.1 d.2.val ∨ M.Adj (F d).1 (F d).2.val ∨ M.Adj (F (F d)).1 (F (F d)).2.val) :
    CubicQuadData :=
  cubicQuadOfFourCycles (deletedActualRotation hY hc M hM hd hMdegree)
    (deletedActualFourFaces hY hc hcupper hirr hbound hsupport M hM hd hMdegree hMtri hdelete)

theorem matching_delete_spanning_cube {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10) (hirr : PackingIrreducible c Y)
    (hbound : PackingInnerBound c Y)
    (hsupport : ∀C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (M : SimpleGraph (Fin 8)) (hM : M≤actualContactGraph Y c)
    (hd : ∀v,Fintype.card (ContactNeighbor Y c v)=3 ∨ Fintype.card (ContactNeighbor Y c v)=4)
    (hMdegree : ∀v,M.degree v+3=Fintype.card (ContactNeighbor Y c v))
    (hMtri : ∀d : ContactDart Y c,M.Adj d.1 d.2.val → contactTriangleFlag hY hc d=true)
    (hdelete : ∀d : ContactDart Y c,contactTriangleFlag hY hc d=true →
      let F := contactFaceNext Y c hY hc
      M.Adj d.1 d.2.val ∨ M.Adj (F d).1 (F d).2.val ∨ M.Adj (F (F d)).1 (F (F d)).2.val) :
    HasSpanningCube (actualContactGraph Y c) := by
  let Q := matchingDeletedQuad hY hc hcupper hirr hbound hsupport M hM hd hMdegree hMtri hdelete
  obtain ⟨e,he⟩ := cubic_quads_cube_labeling Q
  exact ⟨e,fun i j hij => (he i j hij).1⟩

#print axioms deletedActualFourFaces
#print axioms matching_delete_spanning_cube
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_matching_delete.N_shared_edges =====================
section


set_option maxHeartbeats 500000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem triFaceDart_flag_true {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) (i : Fin 3) :
    contactTriangleFlag hY hc (triFaceDart f i)=true := by
  have hh := contactTriangleFlag_orbit_point hY hc f.val (Fin.cast f.property.symm i)
  have hn : decide ((boundaryOrbitCycle Y c hY hc f.val).size+1=3)=true := by
    rw [f.property]
    rfl
  exact hh.trans hn

theorem triFace_oriented_index {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) (v w : Fin 8) (hvw : v≠w)
    (hv : v∈triFaceVertices f) (hw : w∈triFaceVertices f) :
    (∃i : Fin 3,triFaceVertex f i=v ∧ triFaceVertex f (i+1)=w) ∨
    (∃i : Fin 3,triFaceVertex f i=w ∧ triFaceVertex f (i+1)=v) := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
  have hij : i≠j := fun h => hvw (hi.symm.trans ((congrArg (triFaceVertex f) h).trans hj))
  have hcases : ∀i j : Fin 3,i≠j → j=i+1 ∨ i=j+1 := by decide
  rcases hcases i j hij with h | h
  · exact Or.inl ⟨i,hi,h ▸ hj⟩
  · exact Or.inr ⟨j,hj,h ▸ hi⟩

theorem triFaces_common_edge_shared {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f g : TriFace Y c hY hc) (hfg : f≠g)
    (v w : Fin 8) (hadj : ContactAdj Y c v w)
    (hvf : v∈triFaceVertices f) (hwf : w∈triFaceVertices f)
    (hvg : v∈triFaceVertices g) (hwg : w∈triFaceVertices g) :
    (sharedTriangleGraph hY hc).Adj v w := by
  have build (f g : TriFace Y c hY hc) (i j : Fin 3)
      (hfi : triFaceVertex f i=v) (hfn : triFaceVertex f (i+1)=w)
      (hgj : triFaceVertex g j=w) (hgn : triFaceVertex g (j+1)=v) :
      (sharedTriangleGraph hY hc).Adj v w := by
    let q : ContactNeighbor Y c v := ⟨w,hadj.1.symm,hadj.2⟩
    have hf : triFaceDart f i=⟨v,q⟩ := contactDart_ext hfi ((triFaceDart_tip f i).trans hfn)
    have hg : triFaceDart g j=contactReverse Y c ⟨v,q⟩ := contactDart_ext hgj ((triFaceDart_tip g j).trans hgn)
    refine ⟨q,rfl,?_,?_⟩
    · exact (congrArg (contactTriangleFlag hY hc) hf).symm.trans (triFaceDart_flag_true f i)
    · exact (congrArg (contactTriangleFlag hY hc) hg).symm.trans (triFaceDart_flag_true g j)
  rcases triFace_oriented_index f v w hadj.1 hvf hwf with ⟨i,hi,hi'⟩ | ⟨i,hi,hi'⟩
  · rcases triFace_oriented_index g v w hadj.1 hvg hwg with ⟨j,hj,hj'⟩ | ⟨j,hj,hj'⟩
    · exact (hfg (triFace_oriented_edge_unique f g i j (hi.trans hj.symm) (hi'.trans hj'.symm))).elim
    · exact build f g i j hi hi' hj hj'
  · rcases triFace_oriented_index g v w hadj.1 hvg hwg with ⟨j,hj,hj'⟩ | ⟨j,hj,hj'⟩
    · exact build g f j i hj hj' hi hi'
    · exact (hfg (triFace_oriented_edge_unique f g i j (hi.trans hj.symm) (hi'.trans hj'.symm))).elim

theorem sharedTriangleGraph_subgraph {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) : sharedTriangleGraph hY hc≤actualContactGraph Y c := by
  rintro v w ⟨q,rfl,_,_⟩
  exact ⟨q.property.1.symm,q.property.2⟩

theorem sharedTriangleGraph_flag {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (d : ContactDart Y c)
    (hadj : (sharedTriangleGraph hY hc).Adj d.1 d.2.val) : contactTriangleFlag hY hc d=true := by
  obtain ⟨q,hq,hf,hr⟩ := hadj
  have he : (⟨d.1,q⟩ : ContactDart Y c)=d := contactDart_ext rfl hq
  exact (congrArg (contactTriangleFlag hY hc) he).symm.trans hf

theorem triangle_deletion_from_face_sides {Y : Fin 8 → Point} {c : ℝ} (hY : IsConfiguration Y)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (M : SimpleGraph (Fin 8))
    (hside : ∀f : TriFace Y c hY hc,∃i : Fin 3,M.Adj (triFaceVertex f i) (triFaceVertex f (i+1)))
    (d : ContactDart Y c) (hflag : contactTriangleFlag hY hc d=true) :
    let F := contactFaceNext Y c hY hc
    M.Adj d.1 d.2.val ∨ M.Adj (F d).1 (F d).2.val ∨ M.Adj (F (F d)).1 (F (F d)).2.val := by
  obtain ⟨f,i,rfl⟩ := triangle_contactDart_face hY hc d hflag
  obtain ⟨j,hj⟩ := hside f
  have hjd : M.Adj (triFaceDart f j).1 (triFaceDart f j).2.val := by
    rw [triFaceDart_tip]
    exact hj
  have hcases : ∀i j : Fin 3,j=i ∨ j=i+1 ∨ j=i+2 := by decide
  dsimp only
  rcases hcases i j with h | h | h
  · exact Or.inl (h ▸ hjd)
  · refine Or.inr (Or.inl ?_)
    rw [triFaceDart_next]
    exact h ▸ hjd
  · refine Or.inr (Or.inr ?_)
    rw [triFaceDart_next,triFaceDart_next,show i+1+1=i+2 by fin_cases i <;> decide]
    exact h ▸ hjd

#print axioms triFaces_common_edge_shared
#print axioms triangle_deletion_from_face_sides
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4.N_cube_after_deletion =====================
section


set_option maxHeartbeats 700000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_k4_cube_after_deletion (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4)
    (hnoE : ∀ v,Fintype.card (ContactNeighbor Y c v)=4 →
      faceCornerCount (boundaryArray Y c hY hc 3) v≠3) :
    HasSpanningCube (actualContactGraph Y c) := by
  let S := sharedTriangleGraph hY hc
  let d := fun v => Fintype.card (ContactNeighbor Y c v)
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (z : Fin 8) : d z=3 ∨ d z=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound z (ha z)
    rw [←contactNeighbor_card_eq] at hh
    change Fintype.card (ContactNeighbor Y c z)=3 ∨ Fintype.card (ContactNeighbor Y c z)=4
    omega
  have hm := cube_k4_matching_s Y c hY hc hcupper hirr hbound hne hsupport hk hnoE
  have hSdegree (v : Fin 8) : S.degree v+3=d v := by
    rcases hd v with h3 | h4
    · have hz := hm.2.2 v h3
      change S.degree v=0 at hz
      omega
    · have hz := hm.2.1 v h4
      change S.degree v=1 at hz
      omega
  have hside (f : TriFace Y c hY hc) : ∃i : Fin 3,S.Adj (triFaceVertex f i) (triFaceVertex f (i+1)) := by
    have hadj (i j : Fin 3) (hij : i≠j) : ContactAdj Y c (triFaceVertex f i) (triFaceVertex f j) :=
      ⟨fun h => hij (triFaceVertex_injective f hsupport h),triFaceVertex_contact f i j hij⟩
    have heq (i j : Fin 3) (hij : i≠j) (hi : d (triFaceVertex f i)=4) (hj : d (triFaceVertex f j)=4) :
        S.Adj (triFaceVertex f i) (triFaceVertex f j) :=
      equal_degree_contact_shared hY hc hcupper hirr hsupport
        (fun g k => (cube_k4_quads_alternate Y c hY hc hcupper hirr hbound hne hsupport hk hnoE g k).1)
        _ _ (hadj i j hij) (hi.trans hj.symm)
    rcases hd (triFaceVertex f 0) with h03 | h04
    · rcases hd (triFaceVertex f 1) with h13 | h14
      · exact (hm.1 _ _ h03 h13 (hadj 0 1 (by decide))).elim
      · rcases hd (triFaceVertex f 2) with h23 | h24
        · exact (hm.1 _ _ h03 h23 (hadj 0 2 (by decide))).elim
        · exact ⟨1,heq 1 2 (by decide) h14 h24⟩
    · rcases hd (triFaceVertex f 1) with h13 | h14
      · rcases hd (triFaceVertex f 2) with h23 | h24
        · exact (hm.1 _ _ h13 h23 (hadj 1 2 (by decide))).elim
        · exact ⟨2,heq 2 0 (by decide) h24 h04⟩
      · exact ⟨0,heq 0 1 (by decide) h04 h14⟩
  exact matching_delete_spanning_cube hY hc hcupper hirr hbound hsupport S
    (sharedTriangleGraph_subgraph hY hc) hd hSdegree
    (sharedTriangleGraph_flag hY hc) (triangle_deletion_from_face_sides hY hc S hside)

#print axioms cube_k4_cube_after_deletion
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4.N_assemble =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cube_k4_assemble (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4)
    (hnoE : ∀ v,Fintype.card (ContactNeighbor Y c v)=4 →
      faceCornerCount (boundaryArray Y c hY hc 3) v≠3) :
    HasSpanningCube (actualContactGraph Y c) :=
  cube_k4_cube_after_deletion Y c hY hc hcupper hirr hbound hne hsupport hk hnoE

#print axioms cube_k4_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k6.N_shared_edge_delete =====================
section


set_option maxHeartbeats 700000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_k6_shared_edge_delete (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=6) :
    ∃ f g : TriFace Y c hY hc,∃u v : Fin 8,f≠g ∧ u≠v ∧
      triFaceVertices f∩triFaceVertices g={u,v} ∧
      (∀a b,(sharedTriangleGraph hY hc).Adj a b ↔ (a=u ∧ b=v) ∨ (a=v ∧ b=u)) ∧
      ∃ e : CubeVertex ≃ Fin 8,∀a b : CubeVertex,
        (graphWithout (actualContactGraph Y c) (sharedTriangleGraph hY hc)).Adj (e a) (e b) ↔
          a.1≠b.1 ∧ a.2≠b.2 := by
  let S := sharedTriangleGraph hY hc
  let d := fun v => Fintype.card (ContactNeighbor Y c v)
  obtain ⟨f,g,hfg,hfaces⟩ := two_triangles_exhaust Y c hY hc hcupper hirr hbound hne hsupport hk
  obtain ⟨u,v,huv,hinter,hcontact⟩ := cube_k6_shared_edge Y c hY hc hcupper hirr hbound hne hsupport hk f g hfg
  have hu : u∈triFaceVertices f∩triFaceVertices g := by rw [hinter];exact Finset.mem_insert_self _ _
  have hv : v∈triFaceVertices f∩triFaceVertices g := by rw [hinter];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hSuv : S.Adj u v := triFaces_common_edge_shared f g hfg u v hcontact
    (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (z : Fin 8) : d z=3 ∨ d z=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound z (ha z)
    rw [←contactNeighbor_card_eq] at hh
    change Fintype.card (ContactNeighbor Y c z)=3 ∨ Fintype.card (ContactNeighbor Y c z)=4
    omega
  have hs := auxiliary_graphs_shared_triangle_degrees Y c hY hc hcupper hirr hbound hne hsupport
  have hu4 : d u=4 := (hs.2.1 u v hSuv).1
  have hv4 : d v=4 := (hs.2.1 u v hSuv).2
  have hcard4 : (Finset.univ.filter (fun z => d z=4)).card=2 := by
    have hh := degree_three_four_count d hd
    have h3 : (Finset.univ.filter (fun z => d z=3)).card=6 := hk
    omega
  have hfourset : (Finset.univ.filter (fun z => d z=4))={u,v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      have hh : z=u ∨ z=v := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hz
      rcases hh with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu4⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv4⟩
    · rw [hcard4,Finset.card_pair huv]
  have hfour (z : Fin 8) (hz : d z=4) : z=u ∨ z=v := by
    have hm : z∈Finset.univ.filter (fun z => d z=4) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    rw [hfourset] at hm
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hSgraph (a b : Fin 8) : S.Adj a b ↔ (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
    constructor
    · intro hab
      have hh := hs.2.1 a b hab
      rcases hfour a hh.1 with rfl | rfl <;> rcases hfour b hh.2 with rfl | rfl
      · exact (S.irrefl hab).elim
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      · exact (S.irrefl hab).elim
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact hSuv
      · exact S.adj_symm hSuv
  have htbound (z : Fin 8) : faceCornerCount (boundaryArray Y c hY hc 3) z≤2 := by
    rw [triFace_pair_indicator f g hfg hfaces hsupport z]
    split_ifs <;> omega
  have hSle (z : Fin 8) : S.degree z≤1 := by
    rcases hd z with h3 | h4
    · have hh := (hs.1 z).2.2 h3
      change S.degree z=0 at hh
      omega
    · exact (sharedTriangleGraph_degree_four_cases hY hc z h4 (by have hh:=htbound z;omega)).2.1 (htbound z)
  have hSdegree (z : Fin 8) : S.degree z+3=d z := by
    rcases hd z with h3 | h4
    · have hh := (hs.1 z).2.2 h3
      change S.degree z=0 at hh
      omega
    · have hpos : 0<S.degree z := by
        rcases hfour z h4 with rfl | rfl
        · exact (S.degree_pos_iff_exists_adj _).mpr ⟨v,hSuv⟩
        · exact (S.degree_pos_iff_exists_adj _).mpr ⟨u,S.adj_symm hSuv⟩
      have hle := hSle z
      omega
  have hside (h : TriFace Y c hY hc) : ∃i : Fin 3,S.Adj (triFaceVertex h i) (triFaceVertex h (i+1)) := by
    have hhu : u∈triFaceVertices h := by
      rcases hfaces h with rfl | rfl
      · exact (Finset.mem_inter.mp hu).1
      · exact (Finset.mem_inter.mp hu).2
    have hhv : v∈triFaceVertices h := by
      rcases hfaces h with rfl | rfl
      · exact (Finset.mem_inter.mp hv).1
      · exact (Finset.mem_inter.mp hv).2
    rcases triFace_oriented_index h u v huv hhu hhv with ⟨i,hi,hi'⟩ | ⟨i,hi,hi'⟩
    · exact ⟨i,(congrArg₂ S.Adj hi hi').mpr hSuv⟩
    · exact ⟨i,(congrArg₂ S.Adj hi hi').mpr (S.adj_symm hSuv)⟩
  let Q := matchingDeletedQuad hY hc hcupper hirr hbound hsupport S (sharedTriangleGraph_subgraph hY hc)
    hd hSdegree (sharedTriangleGraph_flag hY hc) (triangle_deletion_from_face_sides hY hc S hside)
  exact ⟨f,g,u,v,hfg,huv,hinter,hSgraph,cubic_quads_assemble Q⟩

theorem cube_k6_has_spanning_cube (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=6) : HasSpanningCube (actualContactGraph Y c) := by
  obtain ⟨f,g,u,v,hfg,huv,hinter,hS,e,he⟩ := cube_k6_shared_edge_delete Y c hY hc hcupper hirr hbound hne hsupport hk
  refine ⟨e,fun i j hij => ?_⟩
  exact ((he (0,i) (1,j)).mpr ⟨by change (0:Fin 2)≠1;decide,hij⟩).1

#print axioms cube_k6_shared_edge_delete
#print axioms cube_k6_has_spanning_cube
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_FI.N_definitions.N_profile =====================
section


/-! Multiplicity and node-order interface for the exact confluent algorithm.
Source: Certificates/Finite/kernel/hermite.py (order=(0,2,1,3,4));
Paper/Thomson8_All_s.tex:430-455. -/
noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

namespace Profile
def Valid (D : ℕ) (m : Fin 5 → ℕ) : Prop :=
  (∑ i, m i) = D + 1 ∧ ∀ i, i ≠ 0 → 0 < m i ∧ Even (m i)
end Profile

def canonicalNodes (a : ℝ) : Fin 5 → ℝ :=
  ![-1, contacts a 3, contacts a 1, contacts a 2, contacts a 0]

def sourceNodes (a : ℝ) : Fin 5 → ℝ :=
  ![contacts a 0, contacts a 2, contacts a 1, contacts a 3, -1]

def sourceNodeOrder : Equiv.Perm (Fin 5) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

theorem profile_interior_ge_two {D : ℕ} {m : Fin 5 → ℕ} (hm : Profile.Valid D m) (i : Fin 5) (hi : i ≠ 0) : 2 ≤ m i := by
  obtain ⟨hp, k, hk⟩ := hm.2 i hi
  omega
#check profile_interior_ge_two
#print axioms profile_interior_ge_two

theorem sourceNodes_eq_canonical (a : ℝ) : sourceNodes a = fun i => canonicalNodes a (sourceNodeOrder i) := by
  funext i
  fin_cases i <;> rfl
#check sourceNodes_eq_canonical
#print axioms sourceNodes_eq_canonical






end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_definitions.N_tags =====================
section


/-! Exact invariant-tag ordering. Source layout:
Certificates/AnalyticFinite/analytic_layout.py:13-16 and
Certificates/SymmetricFinite/canonical.py:53-56. -/
noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

abbrev TagKey := ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))

def tagKey (t : Tag) : TagKey :=
  toLex (tagWeight t, toLex (t.1, toLex (t.2.1, t.2.2)))

def tagOfKey (x : TagKey) : Tag :=
  ((ofLex (ofLex x).2).1, (ofLex (ofLex (ofLex x).2).2).1,
    (ofLex (ofLex (ofLex x).2).2).2)

theorem tagOfKey_tagKey (t : Tag) : tagOfKey (tagKey t) = t := rfl

theorem tagKey_injective : Function.Injective tagKey := by
  intro t u h
  have := congrArg tagOfKey h
  simpa only [tagOfKey_tagKey] using this

def tagLE (t u : Tag) : Prop := tagKey t ≤ tagKey u

local instance : DecidableRel tagLE := fun t u =>
  inferInstanceAs (Decidable (tagKey t ≤ tagKey u))
local instance : IsTrans Tag tagLE := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
local instance : Std.Antisymm tagLE :=
  ⟨fun _ _ h₁ h₂ => tagKey_injective (le_antisymm h₁ h₂)⟩
local instance : Std.Total tagLE := ⟨fun t u => le_total (tagKey t) (tagKey u)⟩


def invariantTagList (D : ℕ) : List Tag := (InvariantTags D).sort tagLE

def retainedTagList (D : ℕ) : List Tag := (RetainedTags D).sort tagLE

def sourceInvariantTagSet (D : ℕ) : Finset Tag :=
  ((Finset.range (D+1)).product
    ((Finset.range (D/2+1)).product (Finset.range (D/3+1)))).filter
      (fun t => tagWeight t ≤ D)

def sourceInvariantTagList (D : ℕ) : List Tag := (sourceInvariantTagSet D).sort tagLE

theorem mem_InvariantTags {D : ℕ} {t : Tag} : t ∈ InvariantTags D ↔ tagWeight t ≤ D := by
  rcases t with ⟨i, j, k⟩
  simp only [InvariantTags, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, h⟩ <;> dsimp [tagWeight] at h <;> omega
#check mem_InvariantTags
#print axioms mem_InvariantTags













theorem mem_invariantTagList {D : ℕ} {t : Tag} : t ∈ invariantTagList D ↔ tagWeight t ≤ D := by
  simp only [invariantTagList, Finset.mem_sort, mem_InvariantTags]
#check mem_invariantTagList
#print axioms mem_invariantTagList

theorem invariantTagList_nodup (D : ℕ) : (invariantTagList D).Nodup := by
  exact Finset.sort_nodup _ _
#check invariantTagList_nodup
#print axioms invariantTagList_nodup






theorem mem_retainedTagList {D : ℕ} {t : Tag} : t ∈ retainedTagList D ↔ tagWeight t ≤ D ∧ t ≠ (0,0,0) ∧ t ≠ (2,0,0) := by
  simp only [retainedTagList, Finset.mem_sort, RetainedTags, Finset.mem_erase, mem_InvariantTags]
  tauto
#check mem_retainedTagList
#print axioms mem_retainedTagList

theorem retainedTagList_nodup (D : ℕ) : (retainedTagList D).Nodup := by
  exact Finset.sort_nodup _ _
#check retainedTagList_nodup
#print axioms retainedTagList_nodup












/-- Rank/unrank follows the actual sorted list, not an arbitrary enumeration. -/
def invariantTagEnum (D : ℕ) :
    Fin (invariantTagList D).length ≃ {t : Tag // t ∈ InvariantTags D} :=
  Equiv.ofBijective
    (fun i => ⟨(invariantTagList D).get i,
      mem_InvariantTags.mpr (mem_invariantTagList.mp (List.get_mem _ i))⟩)
    (by
      constructor
      · intro i j h
        exact (List.nodup_iff_injective_get.mp (invariantTagList_nodup D))
          (congrArg Subtype.val h)
      · intro t
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp
          (mem_invariantTagList.mpr (mem_InvariantTags.mp t.property))
        exact ⟨i, Subtype.ext hi⟩)

theorem invariantTagEnum_apply (D : ℕ) (i : Fin (invariantTagList D).length) :
    (invariantTagEnum D i).val = (invariantTagList D).get i := rfl

#print axioms invariantTagEnum
#print axioms invariantTagEnum_apply

end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_no_antipodes.N_antipodal_identity =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem no_antipodes_antipodal_identity (x z : Point) (hx : ‖x‖=1) (hz : ‖z‖=1)
    (h : inner ℝ x z = -1) : z = -x := by
  have hn : ‖x+z‖^2=0 := by rw [norm_add_sq_real,hx,hz,h]; norm_num
  have hv : x+z=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  exact eq_neg_of_add_eq_zero_right hv

theorem unit_inner_one_eq (x z : Point) (hx : ‖x‖=1) (hz : ‖z‖=1)
    (h : inner ℝ x z = 1) : x=z := by
  have hn : ‖x-z‖^2=0 := by rw [norm_sub_sq_real,hx,hz,h]; norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

#check no_antipodes_antipodal_identity
#print axioms no_antipodes_antipodal_identity
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_no_antipodes.N_third_vertex =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem no_antipodes_third_vertex (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (i j : Fin 8) (hij : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ (Y j = -Y i →
      inner ℝ (Y i) (Y k) ≠ 1 ∧ inner ℝ (Y i) (Y k) ≠ -1 ∧
      inner ℝ (Y j) (Y k) ≠ 1 ∧ inner ℝ (Y j) (Y k) ≠ -1) := by
  have hex : ∀ i j : Fin 8, ∃ k : Fin 8, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k,hki,hkj⟩ := hex i j
  refine ⟨k,hki,hkj,?_⟩
  intro hant
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    exact hki (hY.2 (unit_inner_one_eq (Y i) (Y k) (hY.1 i) (hY.1 k) h).symm)
  · intro h
    have hk := no_antipodes_antipodal_identity (Y i) (Y k) (hY.1 i) (hY.1 k) h
    exact hkj (hY.2 (hk.trans hant.symm))
  · intro h
    exact hkj (hY.2 (unit_inner_one_eq (Y j) (Y k) (hY.1 j) (hY.1 k) h).symm)
  · intro h
    have hk := no_antipodes_antipodal_identity (Y j) (Y k) (hY.1 j) (hY.1 k) h
    rw [hant,neg_neg] at hk
    exact hki (hY.2 hk)

#check no_antipodes_third_vertex
#print axioms no_antipodes_third_vertex
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_no_antipodes.N_exclude =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

def AllowedContacts (a : ℝ) (Y : Fin 8 → Point) : Prop :=
  ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) = -1 ∨
    inner ℝ (Y i) (Y j) ∈ Set.range (contacts a)

theorem no_antipodes_exclude (a : ℝ) (Y : Fin 8 → Point) (ha : physical a)
    (hY : IsConfiguration Y) (hallowed : AllowedContacts a Y) :
    ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) ∈ Set.range (contacts a) := by
  intro i j hij
  rcases hallowed i j hij with h | h
  · have hant := no_antipodes_antipodal_identity (Y i) (Y j) (hY.1 i) (hY.1 j) h
    obtain ⟨k,hki,hkj,hk⟩ := no_antipodes_third_vertex Y hY i j hij
    obtain ⟨_,hki1,_,hkj1⟩ := hk hant
    have hi := (hallowed i k hki.symm).resolve_left hki1
    have hj := (hallowed j k hkj.symm).resolve_left hkj1
    have hn := (contact_order_no_opposites a _ _ ha hi hj).2
    apply False.elim
    apply hn
    rw [hant,inner_neg_left]
    ring
  · exact h

#check no_antipodes_exclude
#print axioms no_antipodes_exclude
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_zero_tensors.N_norm_square_identity =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- Ordered coordinate tensor; every ordered coordinate tuple occurs once. -/
def oddMoment (r : ℕ) (Y : Fin 8 → Point) (α : Fin r → Fin 3) : ℝ :=
  ∑ i, ∏ j, (Y i) (α j)

theorem inner_pow_coordinates (r : ℕ) (x y : Point) :
    (inner ℝ x y)^r = ∑ α : Fin r → Fin 3, (∏ j, x (α j))*(∏ j, y (α j)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.prod_mul_distrib]
  ring

theorem oddMoment_contraction (r : ℕ) (Y : Fin 8 → Point) (x : Point) :
    ∑ i, (inner ℝ x (Y i))^r =
      ∑ α : Fin r → Fin 3, (∏ j, x (α j))*oddMoment r Y α := by
  simp_rw [inner_pow_coordinates]
  rw [Finset.sum_comm]
  simp [oddMoment, Finset.mul_sum]

theorem oddMoment_square_identity (r : ℕ) (Y : Fin 8 → Point) :
    ∑ i, ∑ j, (inner ℝ (Y i) (Y j))^r =
      ∑ α : Fin r → Fin 3, (oddMoment r Y α)^2 := by
  simp_rw [oddMoment_contraction]
  rw [Finset.sum_comm]
  simp [oddMoment, Finset.sum_mul, pow_two]

theorem oddMoment_multicontraction (r : ℕ) (Y : Fin 8 → Point) (x : Fin r → Point) :
    (∑ i, ∏ j, inner ℝ (x j) (Y i)) =
      ∑ α : Fin r → Fin 3, (∏ j, (x j) (α j))*oddMoment r Y α := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  simp_rw [Fintype.prod_sum,Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp [oddMoment,Finset.mul_sum,mul_comm]












end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_zero_tensors.N_equivalence =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

theorem oddMoment_one_iff (Y : Fin 8 → Point) :
    oddMoment 1 Y = 0 ↔ ∑ i, Y i = 0 := by
  constructor
  · intro h
    ext k
    have hk := congrFun h (fun _ => k)
    simpa [oddMoment, Fin.prod_univ_succ] using hk
  · intro h
    funext α
    have hk := congrArg (fun x : Point => x (α 0)) h
    simpa [oddMoment, Fin.prod_univ_succ] using hk

theorem oddMoment_zero_of_vertex (r : ℕ) (Y : Fin 8 → Point)
    (h : ∀ i, ∑ j, (inner ℝ (Y i) (Y j))^r = 0) : oddMoment r Y = 0 := by
  have hs : ∑ α : Fin r → Fin 3, (oddMoment r Y α)^2 = 0 := by
    rw [← oddMoment_square_identity]
    simp [h]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun α _ => sq_nonneg (oddMoment r Y α))).mp hs
  funext α
  exact (sq_eq_zero_iff).mp (hz α (Finset.mem_univ _))

theorem oddMoment_zero_contraction (r : ℕ) (Y : Fin 8 → Point)
    (h : oddMoment r Y = 0) (x : Point) : ∑ i, (inner ℝ x (Y i))^r = 0 := by
  rw [oddMoment_contraction, h]
  simp

theorem oddMoment_zero_multicontraction (r : ℕ) (Y : Fin 8 → Point)
    (h : oddMoment r Y=0) (x : Fin r → Point) : (∑ i, ∏ j, inner ℝ (x j) (Y i))=0 := by
  rw [oddMoment_multicontraction,h]
  simp

theorem oddMoment_three_mixed (Y : Fin 8 → Point) (h : oddMoment 3 Y=0) (u v w : Point) :
    (∑ i, inner ℝ u (Y i)*inner ℝ v (Y i)*inner ℝ w (Y i))=0 := by
  simpa [Fin.prod_univ_succ,mul_assoc] using
    oddMoment_zero_multicontraction 3 Y h ![u,v,w]

theorem zero_tensors_equivalence (Y : Fin 8 → Point) :
    (∀ i, (∑ j, inner ℝ (Y i) (Y j))=0 ∧
      (∑ j, (inner ℝ (Y i) (Y j))^3)=0) ↔
    (∑ i, Y i)=0 ∧ oddMoment 3 Y=0 := by
  constructor
  · intro h
    refine ⟨(oddMoment_one_iff Y).mp ?_, oddMoment_zero_of_vertex 3 Y (fun i => (h i).2)⟩
    apply oddMoment_zero_of_vertex 1 Y
    intro i
    simpa using (h i).1
  · rintro ⟨h1,h3⟩ i
    constructor
    · simpa using oddMoment_zero_contraction 1 Y ((oddMoment_one_iff Y).mpr h1) (Y i)
    · exact oddMoment_zero_contraction 3 Y h3 (Y i)

theorem zero_tensors_arbitrary_moments (Y : Fin 8 → Point)
    (h1 : (∑ i, Y i)=0) (h3 : oddMoment 3 Y=0) (x : Point) :
    (∑ j, inner ℝ x (Y j))=0 ∧ (∑ j, (inner ℝ x (Y j))^3)=0 := by
  exact ⟨by simpa using oddMoment_zero_contraction 1 Y ((oddMoment_one_iff Y).mpr h1) x,
    oddMoment_zero_contraction 3 Y h3 x⟩

#check zero_tensors_equivalence
#print axioms zero_tensors_equivalence
#print axioms zero_tensors_arbitrary_moments
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_GI.N_nearest_chart.N_orthogonal_slice =====================
section


noncomputable section
open SquareAntiprismVerification (crossVec inverseSphereChart)
namespace Blueprint.Thomson.Tail.Implementation

theorem cross_projection (p y : Point) : crossVec p (inverseSphereChart p y)=crossVec p y := by
  ext k
  fin_cases k <;> simp [crossVec,inverseSphereChart] <;> ring

theorem inverseCoordinates_mem_rotationSlice (Y : Fin 8 → Point)
    (halign : (∑ i, crossVec (packingReference i) (Y i))=0) : inverseCoordinates Y ∈ rotationSlice := by
  change rotationVector (inverseCoordinates Y)=0
  simpa only [rotationVector,inverseCoordinates_tangent,cross_projection] using halign

theorem nearest_chart_orthogonal_slice (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖=1)
    (hmin : IsChordAligned Y) : inverseCoordinates Y ∈ rotationSlice :=
  inverseCoordinates_mem_rotationSlice Y (chord_alignment_cross_zero Y hY hmin)

#check nearest_chart_orthogonal_slice
#print axioms nearest_chart_orthogonal_slice
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_nearest_chart.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def chordOrbitRadius (Y : Fin 8 → Point) : ℝ := Real.sqrt (chordOrbitSquare Y)

theorem chordOrbitRadius_sq (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖=1) :
    (chordOrbitRadius Y)^2=chordOrbitSquare Y := by
  obtain ⟨U,σ,hZ,he,hmin,hcross⟩ := chord_alignment_exists Y hY
  exact Real.sq_sqrt (he ▸ chordSquare_nonneg (fun i => U (Y (σ i))))

theorem nearest_chart_assemble (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖=1)
    (hr : chordOrbitRadius Y < 1) :
    ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 8)) (q : TangentCoordinates),
      q ∈ rotationSlice ∧ ‖q‖ < 1 ∧
      (∀ i, orthographicChart q i=U (Y (σ i))) ∧
      chordSquare (fun i => U (Y (σ i)))=(chordOrbitRadius Y)^2 ∧
      (chordOrbitRadius Y)^2-(chordOrbitRadius Y)^4/4 ≤ ‖q‖^2 ∧
      ‖q‖^2 ≤ (chordOrbitRadius Y)^2 := by
  obtain ⟨U,σ,hZ,he,hmin,hcross⟩ := chord_alignment_exists Y hY
  let Z : Fin 8 → Point := fun i => U (Y (σ i))
  have hrad := chordOrbitRadius_sq Y hY
  have hr0 : 0 ≤ chordOrbitRadius Y := Real.sqrt_nonneg _
  have hsmall : chordSquare Z < 1 := by
    change chordSquare (fun i => U (Y (σ i))) < 1
    rw [he,← hrad]
    nlinarith
  have hroots := nearest_chart_positive_roots Z hZ hsmall
  have hnorm := nearest_chart_norm_comparison Z hZ
  refine ⟨U,σ,inverseCoordinates Z,nearest_chart_orthogonal_slice Z hZ hmin,
    ?_,fun i => (hroots i).2,he.trans hrad.symm,?_,?_⟩
  · nlinarith [norm_nonneg (inverseCoordinates Z)]
  · have h4 : (chordOrbitRadius Y)^4=((chordOrbitRadius Y)^2)^2 := by ring
    rw [h4,hrad,← he]
    exact hnorm.1
  · rw [hrad,← he]
    exact hnorm.2

#check nearest_chart_assemble
#print axioms nearest_chart_assemble
end Blueprint.Thomson.Tail.Implementation
end
end
