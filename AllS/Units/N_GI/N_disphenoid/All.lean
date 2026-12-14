import AllS.Units.N_GI.N_continuous_annulus.All
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Simplex
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import AllS.Units.N_GI.N_contact_taylor.All
import AllS.Units.N_GI.N_matching_delete.All
import AllS.Units.N_GI.N_cube_k4_noE.All
import AllS.Units.N_FI.N_exclude_six.All
import AllS.Units.N_GI.N_product_gauge.All
import AllS.Units.N_AI.N_boundary_arithmetic.All
import ThomsonCompact.TailC.Boundary.Kernel
import ThomsonCompact.TailC.StageReal
import ThomsonCompact.TailC.Boundary.Leaf
import ThomsonCompact.TailC.Boundary.LeafTabs
import AllS.Units.N_FI.N_two_squares.All

/-! Amalgamation (`tools/pilot/merge.py`) of 52 modules, in this order:
  AllS.Units.N_GI.N_polar_tetrahedra.N_facet_independent
  AllS.Units.N_GI.N_polar_tetrahedra.N_matched_strict
  AllS.Units.N_GI.N_polar_tetrahedra.N_positive_relation
  AllS.Units.N_GI.N_polar_tetrahedra.N_coordinates
  AllS.Units.N_GI.N_polar_tetrahedra.N_facet_hull
  AllS.Units.N_GI.N_polar_tetrahedra.N_relative_interior
  AllS.Units.N_GI.N_disphenoid.N_facet_coordinates
  AllS.Units.N_GI.N_disphenoid.N_acute_triangle
  AllS.Units.N_GI.N_disphenoid.N_acute_angles
  AllS.Units.N_GI.N_disphenoid.N_acute_equal_circumradius
  AllS.Units.N_GI.N_disphenoid.N_sine_rule
  AllS.Units.N_GI.N_disphenoid.N_opposite_lengths
  AllS.Units.N_GI.N_disphenoid.N_centroid_zero
  AllS.Units.N_GI.N_disphenoid.N_hadamard_frame
  AllS.Units.N_GI.N_disphenoid.N_normalized_frame
  AllS.Units.N_GI.N_disphenoid.N_sign_coordinates
  AllS.Units.N_GI.N_disphenoid.N_coordinates
  AllS.Units.N_GI.N_cube_parameters.N_definitions
  AllS.Units.N_GI.N_cube_parameters.N_sign_products
  AllS.Units.N_GI.N_cube_parameters.N_model_inner
  AllS.Units.N_GI.N_cube_parameters.N_duality
  AllS.Units.N_GI.N_cube_parameters.N_all_pairs
  AllS.Units.N_GI.N_cube_parameters.N_extract_model
  AllS.Units.N_GI.N_cube_parameters.N_active_count
  AllS.Units.N_GI.N_cube_parameters.N_continuous_model
  AllS.Units.N_GI.N_cube_descent.N_definitions
  AllS.Units.N_GI.N_cube_descent.N_double_active
  AllS.Units.N_GI.N_cube_descent.N_value
  AllS.Units.N_GI.N_cube_descent.N_interior_descent
  AllS.Units.N_GI.N_cube_descent.N_upper_roots
  AllS.Units.N_GI.N_cube_descent.N_upper_model
  AllS.Units.N_GI.N_cube_descent.N_upper_branch
  AllS.Units.N_GI.N_cube_descent.N_lower_branch
  AllS.Units.N_GI.N_cube_descent.N_assemble
  AllS.Units.N_GI.N_cube_endgame.N_model_realization
  AllS.Units.N_GI.N_cube_endgame.N_local_descent
  AllS.Units.N_GI.N_exterior_irreducible.N_compact_minimum
  AllS.Units.N_GI.N_exterior_irreducible.N_contact_count_minimum
  AllS.Units.N_GI.N_exterior_irreducible.N_interior_and_push
  AllS.Units.N_GI.N_exterior_irreducible.N_assemble
  AllS.Units.N_GI.N_cube_endgame.N_only_double_active
  AllS.Units.N_GI.N_cube_endgame.N_axis_reindex
  AllS.Units.N_GI.N_cube_endgame.N_antiprism_radicals
  AllS.Units.N_FI.N_congruence.N_isometry
  AllS.Units.N_GI.N_cube_endgame.N_antiprism_coordinates
  AllS.Units.N_GI.N_cube_endgame.N_antiprism_congruence
  AllS.Units.N_GI.N_cube_endgame.N_assemble
  ThomsonCompact.TailC.Boundary.ContactData
  ThomsonCompact.TailC.Boundary.Sound
  AllS.Units.N_FI.N_congruence.N_upper_frame
  AllS.Units.N_FI.N_congruence.N_lower_diagonals
  AllS.Units.N_FI.N_congruence.N_relabel
-/

-- ===================== AllS.Units.N_GI.N_polar_tetrahedra.N_facet_independent =====================
section


set_option maxHeartbeats 600000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

/-- Three distinct unit vectors on a nonzero affine hyperplane are a linear basis. -/
theorem unit_plane_triple_independent (A : Fin 3 → Point) (n : Point) (c : ℝ)
    (hunit : ∀i,‖A i‖=1) (hinj : Function.Injective A) (hc : c≠0)
    (hplane : ∀i,inner ℝ n (A i)=c) : LinearIndependent ℝ A := by
  have hcos : EuclideanGeometry.Cospherical (Set.range A) := by
    refine ⟨0,1,?_⟩
    rintro p ⟨i,rfl⟩
    simpa only [dist_zero_right] using hunit i
  have haff := hcos.affineIndependent (Set.Subset.refl _) hinj
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have hsum : (∑j,w j)=0 := by
    have hh := congrArg (fun x : Point => inner ℝ n x) hw
    simp only [inner_sum,inner_smul_right,hplane,inner_zero_right,←Finset.sum_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right hc
  exact haff.eq_zero_of_sum_eq_zero hsum hw i (Finset.mem_univ _)

theorem polar_tetrahedra_facet_independent (A B : Fin 4 → Point) (c : ℝ)
    (hunit : ∀i,‖A i‖=1) (hinj : Function.Injective A) (hc : 0<c)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (f : Fin 3 → Fin 4) (hf : Function.Injective f) : LinearIndependent ℝ (A ∘ f) := by
  have hnot : ¬Function.Surjective f := by
    intro hh
    have hcard := Fintype.card_le_of_surjective f hh
    norm_num at hcard
  unfold Function.Surjective at hnot
  push Not at hnot
  obtain ⟨j,hj⟩ := hnot
  apply unit_plane_triple_independent (A ∘ f) (B j) c (fun i => hunit _) (hinj.comp hf) hc.ne'
  intro i
  exact (real_inner_comm _ _).trans (hcross _ _ (hj i))

#print axioms unit_plane_triple_independent
#print axioms polar_tetrahedra_facet_independent
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_polar_tetrahedra.N_matched_strict =====================
section


set_option maxHeartbeats 600000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem normal_eq_of_independent_triple (A : Fin 3 → Point) (hA : LinearIndependent ℝ A)
    (x y : Point) (hinner : ∀i,inner ℝ x (A i)=inner ℝ y (A i)) : x=y := by
  have hspan := hA.span_eq_top_of_card_eq_finrank (by simp [Point])
  have hmap : (innerSL ℝ x).toLinearMap=(innerSL ℝ y).toLinearMap :=
    LinearMap.ext_on_range hspan hinner
  apply (innerSL_inj (𝕜:=ℝ)).mp
  ext z
  exact LinearMap.congr_fun hmap z

theorem polar_tetrahedra_matched_strict (A B : Fin 4 → Point) (c : ℝ)
    (hunit : ∀i,‖A i‖=1) (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hc : 0<c) (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hmatched : ∀i,inner ℝ (A i) (B i)≤c) :
    ∀i,inner ℝ (A i) (B i)<c := by
  intro i
  apply lt_of_le_of_ne (hmatched i)
  intro heq
  have hfull (k : Fin 4) : inner ℝ (A k) (B i)=c := by
    by_cases hki : k=i
    · exact hki.symm ▸ heq
    · exact hcross k i hki
  let j : Fin 4 := i+1
  have hji : j≠i := (by decide : ∀i : Fin 4,i+1≠i) i
  have hLI := polar_tetrahedra_facet_independent A B c hunit hAinj hc hcross j.succAbove Fin.succAbove_right_injective
  have hnormals : B i=B j := by
    apply normal_eq_of_independent_triple (A ∘ j.succAbove) hLI
    intro k
    change inner ℝ (B i) (A (j.succAbove k))=inner ℝ (B j) (A (j.succAbove k))
    exact (real_inner_comm _ _).trans ((hfull _).trans
      ((hcross _ _ (Fin.succAbove_ne j k)).symm.trans (real_inner_comm _ _)))
  exact hji (hBinj hnormals).symm

#print axioms normal_eq_of_independent_triple
#print axioms polar_tetrahedra_matched_strict
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_polar_tetrahedra.N_positive_relation =====================
section


set_option maxHeartbeats 700000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_cross_inner_sum (A B : Fin 4 → Point) (c : ℝ)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c) (w : Fin 4 → ℝ) (j : Fin 4) :
    inner ℝ (∑i,w i • A i) (B j)=c*(∑i,w i)+(inner ℝ (A j) (B j)-c)*w j := by
  rw [sum_inner]
  simp only [inner_smul_left,conj_trivial]
  calc
    ∑i,w i*inner ℝ (A i) (B j) =
        ∑i,(c*w i+if i=j then (inner ℝ (A j) (B j)-c)*w j else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hij : i=j
      · subst i;simp only [eq_self_iff_true,ite_true];ring
      · rw [hcross i j hij,if_neg hij];ring
    _ = _ := by simp [Finset.sum_add_distrib,←Finset.mul_sum]

theorem cube_normalized_relation_unique (A B : Fin 4 → Point) (c : ℝ)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hstrict : ∀i,inner ℝ (A i) (B i)<c) (w : Fin 4 → ℝ)
    (hsum : ∑i,w i=1) (hzero : ∑i,w i • A i=0) :
    ∀i,w i=c/(c-inner ℝ (A i) (B i)) := by
  intro i
  have hh := cube_cross_inner_sum A B c hcross w i
  rw [hzero,inner_zero_left,hsum,mul_one] at hh
  apply (eq_div_iff (sub_pos.mpr (hstrict i)).ne').mpr
  nlinarith

theorem polar_tetrahedra_positive_relation (A B : Fin 4 → Point) (c : ℝ)
    (hunit : ∀i,‖A i‖=1) (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hc : 0<c) (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hmatched : ∀i,inner ℝ (A i) (B i)≤c) :
    ∃w : Fin 4 → ℝ,(∀i,0<w i) ∧ (∑i,w i=1) ∧ (∑i,w i • A i=0) ∧
      ∀i,w i=c/(c-inner ℝ (A i) (B i)) := by
  have hstrict := polar_tetrahedra_matched_strict A B c hunit hAinj hBinj hc hcross hmatched
  have hnot : ¬LinearIndependent ℝ A := by
    intro hLI
    have hh := hLI.fintype_card_le_finrank
    norm_num [Point] at hh
  obtain ⟨u,hu,j,huj⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let S := ∑i,u i
  have hS : S≠0 := by
    intro hzero
    have hh := cube_cross_inner_sum A B c hcross u j
    rw [hu,inner_zero_left] at hh
    change 0=c*S+(inner ℝ (A j) (B j)-c)*u j at hh
    rw [hzero,mul_zero,zero_add] at hh
    have hprod : (inner ℝ (A j) (B j)-c)*u j=0 := hh.symm
    exact huj ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (hstrict j).ne))
  let w : Fin 4 → ℝ := fun i => u i/S
  have hsum : ∑i,w i=1 := by
    change (∑i,u i/S)=1
    rw [←Finset.sum_div]
    exact div_self hS
  have hzero : ∑i,w i • A i=0 := by
    calc
      ∑i,w i • A i = ∑i,S⁻¹ • (u i • A i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [w,div_eq_mul_inv,smul_smul,mul_comm]
      _ = S⁻¹ • (∑i,u i • A i) := Finset.smul_sum.symm
      _ = 0 := by rw [hu,smul_zero]
  have hformula := cube_normalized_relation_unique A B c hcross hstrict w hsum hzero
  exact ⟨w,fun i => (hformula i).symm ▸ div_pos hc (sub_pos.mpr (hstrict i)),hsum,hzero,hformula⟩

#print axioms cube_cross_inner_sum
#print axioms cube_normalized_relation_unique
#print axioms polar_tetrahedra_positive_relation
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_polar_tetrahedra.N_coordinates =====================
section


set_option maxHeartbeats 700000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_affine_independent (A B : Fin 4 → Point) (c : ℝ)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hstrict : ∀i,inner ℝ (A i) (B i)<c) : AffineIndependent ℝ A := by
  apply (affineIndependent_iff_of_fintype ℝ A).mpr
  intro w hsum hzero i
  rw [Finset.univ.weightedVSub_eq_linear_combination hsum] at hzero
  have hh := cube_cross_inner_sum A B c hcross w i
  rw [hsum,hzero,inner_zero_left,mul_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr (hstrict i).ne)

theorem cube_affine_coordinates (A : Fin 4 → Point) (hA : AffineIndependent ℝ A)
    (x : Point) : ∃w : Fin 4 → ℝ,(∑i,w i=1) ∧ x=∑i,w i • A i := by
  have htop : affineSpan ℝ (Set.range A)=⊤ :=
    hA.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Point])
  obtain ⟨w,hw,hx⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
    (show x∈affineSpan ℝ (Set.range A) by rw [htop];trivial)
  exact ⟨w,hw,hx.trans (Finset.univ.affineCombination_eq_linear_combination A w hw)⟩

theorem cube_coordinate_halfspace (A B : Fin 4 → Point) (c : ℝ)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hstrict : ∀i,inner ℝ (A i) (B i)<c) (w : Fin 4 → ℝ)
    (hsum : ∑i,w i=1) (i : Fin 4) :
    inner ℝ (∑j,w j • A j) (B i)≤c ↔ 0≤w i := by
  rw [cube_cross_inner_sum A B c hcross w i,hsum,mul_one]
  have hi := hstrict i
  constructor <;> intro h <;> nlinarith

theorem cube_coordinate_plane (A B : Fin 4 → Point) (c : ℝ)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hstrict : ∀i,inner ℝ (A i) (B i)<c) (w : Fin 4 → ℝ)
    (hsum : ∑i,w i=1) (i : Fin 4) :
    inner ℝ (∑j,w j • A j) (B i)=c ↔ w i=0 := by
  rw [cube_cross_inner_sum A B c hcross w i,hsum,mul_one]
  have hi := hstrict i
  constructor <;> intro h <;> nlinarith

theorem cube_convex_hull_halfspaces (A B : Fin 4 → Point) (c : ℝ)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hstrict : ∀i,inner ℝ (A i) (B i)<c) :
    convexHull ℝ (Set.range A)={x | ∀i,inner ℝ x (B i)≤c} := by
  apply Set.Subset.antisymm
  · intro x hx i
    apply convexHull_min (t:={x | inner ℝ x (B i)≤c}) ?_ ?_ hx
    · rintro _ ⟨j,rfl⟩
      by_cases hji : j=i
      · subst j;exact (hstrict i).le
      · exact (hcross j i hji).le
    · intro u hu v hv a b ha hb hab
      simp only [Set.mem_setOf_eq,inner_add_left,inner_smul_left,conj_trivial] at *
      calc
        a*inner ℝ u (B i)+b*inner ℝ v (B i) ≤ a*c+b*c :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
        _ = c := by rw [←add_mul,hab,one_mul]
  · intro x hx
    obtain ⟨w,hw,hxw⟩ := cube_affine_coordinates A (cube_affine_independent A B c hcross hstrict) x
    have hnonneg : ∀i,0≤w i := fun i =>
      (cube_coordinate_halfspace A B c hcross hstrict w hw i).mp (hxw ▸ hx i)
    rw [hxw]
    exact mem_convexHull_of_exists_fintype w A hnonneg hw (fun i => ⟨i,rfl⟩) rfl

#print axioms cube_affine_independent
#print axioms cube_affine_coordinates
#print axioms cube_convex_hull_halfspaces
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_polar_tetrahedra.N_facet_hull =====================
section


set_option maxHeartbeats 700000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def cubeFacet (A : Fin 4 → Point) (i : Fin 4) : Set Point :=
  convexHull ℝ (Set.range (A ∘ i.succAbove))

theorem cube_facet_plane (A B : Fin 4 → Point) (c : ℝ)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c) (i : Fin 4)
    {x : Point} (hx : x∈cubeFacet A i) : inner ℝ x (B i)=c := by
  apply convexHull_min (t:={x | inner ℝ x (B i)=c}) ?_ ?_ hx
  · rintro _ ⟨j,rfl⟩
    exact hcross _ i (Fin.succAbove_ne i j)
  · intro u hu v hv a b _ _ hab
    simp only [Set.mem_setOf_eq,inner_add_left,inner_smul_left,conj_trivial] at *
    rw [hu,hv,←add_mul,hab,one_mul]

theorem cube_facet_subset_hull (A : Fin 4 → Point) (i : Fin 4) :
    cubeFacet A i ⊆ convexHull ℝ (Set.range A) :=
  convexHull_mono (by rintro _ ⟨j,rfl⟩;exact ⟨i.succAbove j,rfl⟩)

theorem cube_facet_halfspaces (A B : Fin 4 → Point) (c : ℝ)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hstrict : ∀i,inner ℝ (A i) (B i)<c) (i : Fin 4) :
    cubeFacet A i={x | inner ℝ x (B i)=c ∧ ∀j,inner ℝ x (B j)≤c} := by
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨cube_facet_plane A B c hcross i hx,?_⟩
    have hh := cube_facet_subset_hull A i hx
    rw [cube_convex_hull_halfspaces A B c hcross hstrict] at hh
    exact hh
  · rintro x ⟨hplane,hh⟩
    obtain ⟨w,hw,hx⟩ := cube_affine_coordinates A (cube_affine_independent A B c hcross hstrict) x
    have hnonneg : ∀j,0≤w j := fun j =>
      (cube_coordinate_halfspace A B c hcross hstrict w hw j).mp (hx ▸ hh j)
    have hi : w i=0 := (cube_coordinate_plane A B c hcross hstrict w hw i).mp (hx ▸ hplane)
    have hsum : ∑j : Fin 3,w (i.succAbove j)=1 := by
      rw [Fin.sum_univ_succAbove w i,hi,zero_add] at hw
      exact hw
    have hrepr : (∑j : Fin 3,w (i.succAbove j) • A (i.succAbove j))=x := by
      rw [Fin.sum_univ_succAbove (fun j => w j • A j) i,hi,zero_smul,zero_add] at hx
      exact hx.symm
    exact mem_convexHull_of_exists_fintype (fun j : Fin 3 => w (i.succAbove j))
      (A ∘ i.succAbove) (fun j => hnonneg _) hsum (fun j => ⟨j,rfl⟩) hrepr

theorem cube_facet_span_plane (A B : Fin 4 → Point) (c : ℝ)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c) (i : Fin 4)
    {x : Point} (hx : x∈affineSpan ℝ (cubeFacet A i)) : inner ℝ x (B i)=c := by
  refine affineSpan_induction (p:=fun x => inner ℝ x (B i)=c) hx ?_ ?_
  · intro x hx; exact cube_facet_plane A B c hcross i hx
  · intro a u v w hu hv hw
    simp only [vsub_eq_sub,vadd_eq_add,inner_add_left,inner_smul_left,inner_sub_left,
      conj_trivial,hu,hv,hw,sub_self,mul_zero,zero_add]

#print axioms cube_facet_halfspaces
#print axioms cube_facet_span_plane
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_polar_tetrahedra.N_relative_interior =====================
section


set_option maxHeartbeats 700000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable














theorem cube_projection_facet_interior (A B : Fin 4 → Point) (c : ℝ) (hc : 0<c)
    (hBunit : ∀i,‖B i‖=1) (hBinj : Function.Injective B)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hstrict : ∀i,inner ℝ (A i) (B i)<c) (i : Fin 4) :
    c • B i∈intrinsicInterior ℝ (cubeFacet A i) := by
  have hself : inner ℝ (c • B i) (B i)=c := by
    rw [inner_smul_left,conj_trivial,real_inner_self_eq_norm_sq,hBunit i]
    norm_num
  have hother : ∀j,j≠i → inner ℝ (c • B i) (B j)<c := by
    intro j hji
    have hh := (inner_lt_one_iff_real_of_norm_eq_one (hBunit i) (hBunit j)).mpr
      (fun h => hji (hBinj h).symm)
    rw [inner_smul_left,conj_trivial]
    exact (mul_lt_mul_of_pos_left hh hc).trans_eq (mul_one c)
  have hfacet : c • B i∈cubeFacet A i := by
    rw [cube_facet_halfspaces A B c hcross hstrict i]
    refine ⟨hself,fun j => ?_⟩
    by_cases hji : j=i
    · subst j;exact hself.le
    · exact (hother j hji).le
  let p : affineSpan ℝ (cubeFacet A i) := ⟨c • B i,subset_affineSpan ℝ _ hfacet⟩
  apply mem_intrinsicInterior.mpr
  refine ⟨p,?_,rfl⟩
  apply mem_interior.mpr
  refine ⟨⋂j : Fin 3,{x : affineSpan ℝ (cubeFacet A i) |
    inner ℝ (x : Point) (B (i.succAbove j))<c},?_,?_,?_⟩
  · intro x hx
    change (x : Point)∈cubeFacet A i
    apply (Set.ext_iff.mp (cube_facet_halfspaces A B c hcross hstrict i) (x : Point)).mpr
    have hi := cube_facet_span_plane A B c hcross i x.property
    refine ⟨hi,fun j => ?_⟩
    obtain rfl | ⟨k,rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · exact hi.le
    · exact (Set.mem_iInter.mp hx k).le
  · exact isOpen_iInter_of_finite (fun j =>
      isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const)
  · apply Set.mem_iInter.mpr
    intro j
    exact hother _ (Fin.succAbove_ne i j)


#print axioms cube_projection_facet_interior
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_facet_coordinates =====================
section


set_option maxHeartbeats 900000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_projection_positive_coordinates (A B : Fin 4 → Point) (c : ℝ) (hc : 0<c)
    (hBunit : ∀i,‖B i‖=1) (hBinj : Function.Injective B)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hstrict : ∀i,inner ℝ (A i) (B i)<c) (i : Fin 4) :
    ∃w : Fin 3 → ℝ,(∀j,0<w j) ∧ (∑j,w j=1) ∧
      (∑j,w j • A (i.succAbove j)=c • B i) := by
  obtain ⟨w,hw,hx⟩ := cube_affine_coordinates A (cube_affine_independent A B c hcross hstrict) (c • B i)
  have hself : inner ℝ (c • B i) (B i)=c := by
    rw [inner_smul_left,conj_trivial,real_inner_self_eq_norm_sq,hBunit i];norm_num
  have hi : w i=0 := (cube_coordinate_plane A B c hcross hstrict w hw i).mp (hx ▸ hself)
  have hp : ∀j,j≠i → 0<w j := by
    intro j hji
    have hh := (inner_lt_one_iff_real_of_norm_eq_one (hBunit i) (hBunit j)).mpr
      (fun h => hji (hBinj h).symm)
    have hh' : inner ℝ (c • B i) (B j)<c := by
      rw [inner_smul_left,conj_trivial]
      exact (mul_lt_mul_of_pos_left hh hc).trans_eq (mul_one c)
    rw [hx,cube_cross_inner_sum A B c hcross w j,hw,mul_one] at hh'
    have hs := hstrict j
    nlinarith
  refine ⟨fun j => w (i.succAbove j),fun j => hp _ (Fin.succAbove_ne i j),?_,?_⟩
  · rw [Fin.sum_univ_succAbove w i,hi,zero_add] at hw;exact hw
  · rw [Fin.sum_univ_succAbove (fun j => w j • A j) i,hi,zero_smul,zero_add] at hx
    exact hx.symm

theorem cube_facet_radius_sq (A B : Fin 4 → Point) (c : ℝ)
    (hAunit : ∀i,‖A i‖=1) (hBunit : ∀i,‖B i‖=1)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c) (i : Fin 4) (j : Fin 3) :
    ‖A (i.succAbove j)-c • B i‖^2=1-c^2 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,conj_trivial,
    real_inner_self_eq_norm_sq,hAunit,hBunit,hcross _ i (Fin.succAbove_ne i j)]
  rw [real_inner_comm (A (i.succAbove j)),hcross _ i (Fin.succAbove_ne i j)]
  ring

theorem cube_facet_circumcenter (A B : Fin 4 → Point) (c : ℝ) (hc : 0<c)
    (hAunit : ∀i,‖A i‖=1) (hBunit : ∀i,‖B i‖=1)
    (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hstrict : ∀i,inner ℝ (A i) (B i)<c) (i : Fin 4) :
    ∃t : Affine.Triangle ℝ Point,t.points=A ∘ i.succAbove ∧
      t.circumcenter=c • B i ∧ t.circumradius=Real.sqrt (1-c^2) := by
  let t : Affine.Triangle ℝ Point := ⟨A ∘ i.succAbove,
    (polar_tetrahedra_facet_independent A B c hAunit hAinj hc hcross i.succAbove
      Fin.succAbove_right_injective).affineIndependent⟩
  have hmem : c • B i∈affineSpan ℝ (Set.range t.points) :=
    convexHull_subset_affineSpan _ (intrinsicInterior_subset
      (cube_projection_facet_interior A B c hc hBunit hBinj hcross hstrict i))
  have hr : ∀j,dist (t.points j) (c • B i)=Real.sqrt (1-c^2) := by
    intro j
    rw [dist_eq_norm]
    rw [←cube_facet_radius_sq A B c hAunit hBunit hcross i j,Real.sqrt_sq (norm_nonneg _)]
    rfl
  exact ⟨t,rfl,(t.eq_circumcenter_of_dist_eq hmem hr).symm,(t.eq_circumradius_of_dist_eq hmem hr).symm⟩

#print axioms cube_projection_positive_coordinates
#print axioms cube_facet_radius_sq
#print axioms cube_facet_circumcenter
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_acute_triangle =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem positive_circumcenter_acute_inner_zero (T : Fin 3 → Point) (O : Point)
    (hT : AffineIndependent ℝ T) (w : Fin 3 → ℝ) (hwpos : 0<w 0)
    (hwsum : ∑i,w i=1) (hwrepr : ∑i,w i • T i=O)
    (hnorm : ∀i,‖T i-O‖^2=‖T 0-O‖^2) :
    0 < inner ℝ (T 1-T 0) (T 2-T 0) := by
  let x := T 0-O
  let y := T 1-O
  let z := T 2-O
  have hsum : w 0+w 1+w 2=1 := by simpa only [Fin.sum_univ_three] using hwsum
  have hrepr : w 0 • T 0+w 1 • T 1+w 2 • T 2=O := by
    simpa only [Fin.sum_univ_three] using hwrepr
  have hrel : w 0 • x+w 1 • y+w 2 • z=0 := by
    calc
      w 0 • x+w 1 • y+w 2 • z =
        (w 0 • T 0+w 1 • T 1+w 2 • T 2)-(w 0+w 1+w 2) • O := by dsimp [x,y,z];module
      _ = 0 := by rw [hrepr,hsum,one_smul,sub_self]
  have hm : y+z≠0 := by
    intro hm
    have hmean : T 1+T 2=(2:ℝ) • O := by
      calc
        T 1+T 2 = y+z+(2:ℝ) • O := by dsimp [y,z];module
        _ = (2:ℝ) • O := by rw [hm,zero_add]
    let w' : Fin 3 → ℝ := ![w 0,w 1-1/2,w 2-1/2]
    have hsum' : ∑i,w' i=0 := by
      rw [Fin.sum_univ_three]
      change w 0+(w 1-1/2)+(w 2-1/2)=0
      linarith
    have hrepr' : ∑i,w' i • T i=0 := by
      calc
        ∑i,w' i • T i = (w 0 • T 0+w 1 • T 1+w 2 • T 2)-(1/2:ℝ) • (T 1+T 2) := by
          rw [Fin.sum_univ_three]
          change w 0 • T 0+(w 1-1/2) • T 1+(w 2-1/2) • T 2=_
          module
        _ = 0 := by rw [hrepr,hmean];module
    have hz := hT.eq_zero_of_sum_eq_zero hsum' hrepr' 0 (Finset.mem_univ _)
    change w 0=0 at hz
    exact hwpos.ne' hz
  have hmp : 0 < inner ℝ (y+z) (y+z) := real_inner_self_pos.mpr hm
  have hy : inner ℝ y y=inner ℝ x x := by
    simpa only [real_inner_self_eq_norm_sq] using hnorm 1
  have hz : inner ℝ z z=inner ℝ x x := by
    simpa only [real_inner_self_eq_norm_sq] using hnorm 2
  have hi := congrArg (fun v => inner ℝ v (y+z)) hrel
  simp only [inner_add_left,inner_add_right,inner_smul_left,conj_trivial,inner_zero_left] at hi hmp
  have hxy : inner ℝ y x=inner ℝ x y := real_inner_comm _ _
  have hxz : inner ℝ z x=inner ℝ x z := real_inner_comm _ _
  have hyz : inner ℝ z y=inner ℝ y z := real_inner_comm _ _
  have hid : w 0 * inner ℝ (y-x) (z-x)=inner ℝ (y+z) (y+z)/2 := by
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,hxy,hxz,hyz]
    simp only [hy,hz,hyz] at hi hmp ⊢
    have he : (w 0+w 1+w 2)*(inner ℝ x x+inner ℝ y z)=inner ℝ x x+inner ℝ y z := by rw [hsum,one_mul]
    nlinarith
  have hpos : 0 < inner ℝ (y-x) (z-x) := by
    apply (mul_pos_iff_of_pos_left hwpos).mp
    rw [hid]
    exact div_pos (real_inner_self_pos.mpr hm) (by norm_num)
  have h1 : y-x=T 1-T 0 := by dsimp [x,y];module
  have h2 : z-x=T 2-T 0 := by dsimp [x,z];module
  rwa [h1,h2] at hpos

#print axioms positive_circumcenter_acute_inner_zero
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_acute_angles =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem positive_circumcenter_acute_inner (T : Fin 3 → Point) (O : Point)
    (hT : AffineIndependent ℝ T) (w : Fin 3 → ℝ) (hwpos : ∀i,0<w i)
    (hwsum : ∑i,w i=1) (hwrepr : ∑i,w i • T i=O)
    (hnorm : ∀i,‖T i-O‖^2=‖T 0-O‖^2)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    0 < inner ℝ (T i-T j) (T k-T j) := by
  let f : Fin 3 → Fin 3 := ![j,i,k]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  have hs : ∑l,w (e l)=1 := (e.sum_comp w).trans hwsum
  have hr : ∑l,w (e l) • T (e l)=O := (e.sum_comp (fun l => w l • T l)).trans hwrepr
  have hh := positive_circumcenter_acute_inner_zero (T ∘ e) O
    (AffineIndependent.comp_embedding e.toEmbedding hT) (w ∘ e) (hwpos (e 0)) hs hr
    (fun l => (hnorm (e l)).trans (hnorm (e 0)).symm)
  change 0 < inner ℝ (T i-T j) (T k-T j) at hh
  exact hh

theorem point_angle_acute_of_inner_pos (x y z : Point)
    (h : 0 < inner ℝ (x-y) (z-y)) : EuclideanGeometry.angle x y z<Real.pi/2 := by
  change Real.arccos (inner ℝ (x-y) (z-y)/(‖x-y‖*‖z-y‖))<Real.pi/2
  apply Real.arccos_lt_pi_div_two.mpr
  have hx : x-y≠0 := by intro hh;rw [hh,inner_zero_left] at h;exact lt_irrefl _ h
  have hz : z-y≠0 := by intro hh;rw [hh,inner_zero_right] at h;exact lt_irrefl _ h
  exact div_pos h (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hz))

theorem positive_circumcenter_acuteAngled (t : Affine.Triangle ℝ Point) (O : Point)
    (w : Fin 3 → ℝ) (hwpos : ∀i,0<w i) (hwsum : ∑i,w i=1)
    (hwrepr : ∑i,w i • t.points i=O)
    (hnorm : ∀i,‖t.points i-O‖^2=‖t.points 0-O‖^2) : t.AcuteAngled := by
  intro i j k hij hik hjk
  exact point_angle_acute_of_inner_pos _ _ _
    (positive_circumcenter_acute_inner t.points O t.independent w hwpos hwsum hwrepr hnorm i j k hij hik hjk)

#print axioms positive_circumcenter_acute_inner
#print axioms positive_circumcenter_acuteAngled
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_acute_equal_circumradius =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem disphenoid_acute_equal_circumradius (A B : Fin 4 → Point) (c : ℝ) (hc : 0<c)
    (hAunit : ∀i,‖A i‖=1) (hBunit : ∀i,‖B i‖=1)
    (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hmatched : ∀i,inner ℝ (A i) (B i)≤c) :
    ∀i,∃t : Affine.Triangle ℝ Point,t.points=A ∘ i.succAbove ∧
      t.circumcenter=c • B i ∧ t.circumradius=Real.sqrt (1-c^2) ∧ t.AcuteAngled := by
  intro i
  have hs := polar_tetrahedra_matched_strict A B c hAunit hAinj hBinj hc hcross hmatched
  obtain ⟨t,ht,hctr,hrad⟩ := cube_facet_circumcenter A B c hc hAunit hBunit hAinj hBinj hcross hs i
  obtain ⟨w,hwp,hws,hwr⟩ := cube_projection_positive_coordinates A B c hc hBunit hBinj hcross hs i
  refine ⟨t,ht,hctr,hrad,positive_circumcenter_acuteAngled t (c • B i) w hwp hws ?_ ?_⟩
  · simpa only [ht,Function.comp_apply] using hwr
  · intro j
    simp only [ht,Function.comp_apply]
    exact (cube_facet_radius_sq A B c hAunit hBunit hcross i j).trans
      (cube_facet_radius_sq A B c hAunit hBunit hcross i 0).symm

#print axioms disphenoid_acute_equal_circumradius
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_sine_rule =====================
section


set_option maxHeartbeats 900000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def edgePrincipalAngle (R : ℝ) (x y : Point) : ℝ := Real.arcsin (dist x y/(2*R))

theorem edgePrincipalAngle_comm (R : ℝ) (x y : Point) :
    edgePrincipalAngle R x y=edgePrincipalAngle R y x := by simp only [edgePrincipalAngle,dist_comm]

theorem acute_triangle_edge_angle (t : Affine.Triangle ℝ Point) (ht : t.AcuteAngled)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    edgePrincipalAngle t.circumradius (t.points i) (t.points k)=
      EuclideanGeometry.angle (t.points i) (t.points j) (t.points k) := by
  have hR := t.circumradius_pos
  have hs := t.dist_div_sin_angle_eq_two_mul_circumradius hij hik hjk
  have hn : Real.sin (EuclideanGeometry.angle (t.points i) (t.points j) (t.points k))≠0 := by
    intro he;rw [he,div_zero] at hs;nlinarith
  have hd := (div_eq_iff hn).mp hs
  have he : dist (t.points i) (t.points k)/(2*t.circumradius)=
      Real.sin (EuclideanGeometry.angle (t.points i) (t.points j) (t.points k)) := by
    apply (div_eq_iff (by positivity : 2*t.circumradius≠0)).mpr
    nlinarith [hd]
  rw [edgePrincipalAngle,he]
  apply Real.arcsin_sin
  · linarith [EuclideanGeometry.angle_nonneg (t.points i) (t.points j) (t.points k),Real.pi_pos]
  · exact (ht i j k hij hik hjk).le

theorem acute_triangle_edge_length (t : Affine.Triangle ℝ Point) (ht : t.AcuteAngled)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    dist (t.points i) (t.points k)=2*t.circumradius*
      Real.sin (edgePrincipalAngle t.circumradius (t.points i) (t.points k)) := by
  rw [acute_triangle_edge_angle t ht i j k hij hik hjk]
  have hs := t.dist_div_sin_angle_eq_two_mul_circumradius hij hik hjk
  have hn : Real.sin (EuclideanGeometry.angle (t.points i) (t.points j) (t.points k))≠0 := by
    intro he;rw [he,div_zero] at hs;nlinarith [t.circumradius_pos]
  exact (div_eq_iff hn).mp hs

theorem acute_triangle_principal_sum (t : Affine.Triangle ℝ Point) (ht : t.AcuteAngled) :
    edgePrincipalAngle t.circumradius (t.points 0) (t.points 1)+
    edgePrincipalAngle t.circumradius (t.points 0) (t.points 2)+
    edgePrincipalAngle t.circumradius (t.points 1) (t.points 2)=Real.pi := by
  have hh := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (t.points 2)
    (t.independent.injective.ne (by decide : (1 : Fin 3)≠0))
  rw [←acute_triangle_edge_angle t ht 0 1 2 (by decide) (by decide) (by decide),
      ←acute_triangle_edge_angle t ht 1 2 0 (by decide) (by decide) (by decide),
      ←acute_triangle_edge_angle t ht 2 0 1 (by decide) (by decide) (by decide),
      edgePrincipalAngle_comm _ (t.points 1) (t.points 0),
      edgePrincipalAngle_comm _ (t.points 2) (t.points 1)] at hh
  linarith

#print axioms acute_triangle_edge_angle
#print axioms acute_triangle_principal_sum
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_opposite_lengths =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem tetra_acute_equal_radii_opposite (A : Fin 4 → Point) (R : ℝ)
    (hf : ∀i : Fin 4,∃t : Affine.Triangle ℝ Point,t.points=A ∘ i.succAbove ∧
      t.circumradius=R ∧ t.AcuteAngled) :
    dist (A 0) (A 1)=dist (A 2) (A 3) ∧
    dist (A 0) (A 2)=dist (A 1) (A 3) ∧
    dist (A 0) (A 3)=dist (A 1) (A 2) := by
  obtain ⟨t0,ht0,hr0,ha0⟩ := hf 0
  obtain ⟨t1,ht1,hr1,ha1⟩ := hf 1
  obtain ⟨t2,ht2,hr2,ha2⟩ := hf 2
  obtain ⟨t3,ht3,hr3,ha3⟩ := hf 3
  have h0 := acute_triangle_principal_sum t0 ha0
  have h1 := acute_triangle_principal_sum t1 ha1
  have h2 := acute_triangle_principal_sum t2 ha2
  have h3 := acute_triangle_principal_sum t3 ha3
  rw [ht0,hr0] at h0
  rw [ht1,hr1] at h1
  rw [ht2,hr2] at h2
  rw [ht3,hr3] at h3
  change edgePrincipalAngle R (A 1) (A 2)+edgePrincipalAngle R (A 1) (A 3)+edgePrincipalAngle R (A 2) (A 3)=Real.pi at h0
  change edgePrincipalAngle R (A 0) (A 2)+edgePrincipalAngle R (A 0) (A 3)+edgePrincipalAngle R (A 2) (A 3)=Real.pi at h1
  change edgePrincipalAngle R (A 0) (A 1)+edgePrincipalAngle R (A 0) (A 3)+edgePrincipalAngle R (A 1) (A 3)=Real.pi at h2
  change edgePrincipalAngle R (A 0) (A 1)+edgePrincipalAngle R (A 0) (A 2)+edgePrincipalAngle R (A 1) (A 2)=Real.pi at h3
  have h01 : edgePrincipalAngle R (A 0) (A 1)=edgePrincipalAngle R (A 2) (A 3) := by linarith
  have h02 : edgePrincipalAngle R (A 0) (A 2)=edgePrincipalAngle R (A 1) (A 3) := by linarith
  have h03 : edgePrincipalAngle R (A 0) (A 3)=edgePrincipalAngle R (A 1) (A 2) := by linarith
  have d01 := acute_triangle_edge_length t3 ha3 0 2 1 (by decide) (by decide) (by decide)
  have d23 := acute_triangle_edge_length t0 ha0 1 0 2 (by decide) (by decide) (by decide)
  have d02 := acute_triangle_edge_length t3 ha3 0 1 2 (by decide) (by decide) (by decide)
  have d13 := acute_triangle_edge_length t0 ha0 0 1 2 (by decide) (by decide) (by decide)
  have d03 := acute_triangle_edge_length t2 ha2 0 1 2 (by decide) (by decide) (by decide)
  have d12 := acute_triangle_edge_length t0 ha0 0 2 1 (by decide) (by decide) (by decide)
  rw [ht3,hr3] at d01 d02
  rw [ht0,hr0] at d23 d13 d12
  rw [ht2,hr2] at d03
  change dist (A 0) (A 1)=2*R*Real.sin (edgePrincipalAngle R (A 0) (A 1)) at d01
  change dist (A 2) (A 3)=2*R*Real.sin (edgePrincipalAngle R (A 2) (A 3)) at d23
  change dist (A 0) (A 2)=2*R*Real.sin (edgePrincipalAngle R (A 0) (A 2)) at d02
  change dist (A 1) (A 3)=2*R*Real.sin (edgePrincipalAngle R (A 1) (A 3)) at d13
  change dist (A 0) (A 3)=2*R*Real.sin (edgePrincipalAngle R (A 0) (A 3)) at d03
  change dist (A 1) (A 2)=2*R*Real.sin (edgePrincipalAngle R (A 1) (A 2)) at d12
  exact ⟨by rw [d01,d23,h01],by rw [d02,d13,h02],by rw [d03,d12,h03]⟩

theorem disphenoid_opposite_lengths (A B : Fin 4 → Point) (c : ℝ) (hc : 0<c)
    (hAunit : ∀i,‖A i‖=1) (hBunit : ∀i,‖B i‖=1)
    (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hmatched : ∀i,inner ℝ (A i) (B i)≤c) :
    dist (A 0) (A 1)=dist (A 2) (A 3) ∧
    dist (A 0) (A 2)=dist (A 1) (A 3) ∧
    dist (A 0) (A 3)=dist (A 1) (A 2) := by
  apply tetra_acute_equal_radii_opposite A (Real.sqrt (1-c^2))
  intro i
  obtain ⟨t,ht,_,hr,ha⟩ := disphenoid_acute_equal_circumradius A B c hc hAunit hBunit hAinj hBinj hcross hmatched i
  exact ⟨t,ht,hr,ha⟩

#print axioms tetra_acute_equal_radii_opposite
#print axioms disphenoid_opposite_lengths
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_centroid_zero =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem unit_dist_eq_inner_eq (x y z w : Point)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) (hw : ‖w‖=1)
    (hd : dist x y=dist z w) : inner ℝ x y=inner ℝ z w := by
  have h := congrArg (fun r : ℝ => r^2) hd
  rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,hx,hy,hz,hw] at h
  nlinarith

theorem disphenoid_sum_zero (A : Fin 4 → Point) (hunit : ∀i,‖A i‖=1)
    (h01 : inner ℝ (A 0) (A 1)=inner ℝ (A 2) (A 3))
    (h02 : inner ℝ (A 0) (A 2)=inner ℝ (A 1) (A 3))
    (h03 : inner ℝ (A 0) (A 3)=inner ℝ (A 1) (A 2))
    (w : Fin 4 → ℝ) (hw : ∑i,w i=1) (hwA : ∑i,w i • A i=0) : ∑i,A i=0 := by
  let S := 1+inner ℝ (A 0) (A 1)+inner ℝ (A 0) (A 2)+inner ℝ (A 0) (A 3)
  have hii : ∀i,inner ℝ (A i) (A i)=1 := by intro i;rw [real_inner_self_eq_norm_sq,hunit];norm_num
  have h10 : inner ℝ (A 1) (A 0)=inner ℝ (A 0) (A 1) := real_inner_comm _ _
  have h20 : inner ℝ (A 2) (A 0)=inner ℝ (A 0) (A 2) := real_inner_comm _ _
  have h30 : inner ℝ (A 3) (A 0)=inner ℝ (A 0) (A 3) := real_inner_comm _ _
  have h21 : inner ℝ (A 2) (A 1)=inner ℝ (A 1) (A 2) := real_inner_comm _ _
  have h31 : inner ℝ (A 3) (A 1)=inner ℝ (A 1) (A 3) := real_inner_comm _ _
  have h32 : inner ℝ (A 3) (A 2)=inner ℝ (A 2) (A 3) := real_inner_comm _ _
  have hrow : ∀j,inner ℝ (∑i,A i) (A j)=S := by
    intro j
    rw [Fin.sum_univ_four]
    fin_cases j
    · change inner ℝ (A 0+A 1+A 2+A 3) (A 0)=S
      simp only [inner_add_left,hii,h10,h20,h30,h21,h31,h32]
      dsimp [S] <;> linarith
    · change inner ℝ (A 0+A 1+A 2+A 3) (A 1)=S
      simp only [inner_add_left,hii,h10,h20,h30,h21,h31,h32]
      dsimp [S] <;> linarith
    · change inner ℝ (A 0+A 1+A 2+A 3) (A 2)=S
      simp only [inner_add_left,hii,h10,h20,h30,h21,h31,h32]
      dsimp [S] <;> linarith
    · change inner ℝ (A 0+A 1+A 2+A 3) (A 3)=S
      simp only [inner_add_left,hii,h10,h20,h30,h21,h31,h32]
      dsimp [S] <;> linarith
  have hS : S=0 := by
    have hh : inner ℝ (∑i,A i) (∑i,w i • A i)=S := by
      simp only [inner_sum,inner_smul_right,hrow]
      rw [←Finset.sum_mul,hw,one_mul]
    rw [hwA,inner_zero_right] at hh
    exact hh.symm
  have hn : inner ℝ (∑i,A i) (∑i,A i)=0 := by
    simp only [inner_sum,hrow,hS,Finset.sum_const_zero]
  exact (inner_self_eq_zero).mp hn

#print axioms disphenoid_sum_zero
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_hadamard_frame =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def hadamardG (A : Fin 4 → Point) : Point := (1/4:ℝ) • (A 0+A 1+A 2+A 3)
def hadamardU (A : Fin 4 → Point) : Point := (1/4:ℝ) • (A 0+A 1-A 2-A 3)
def hadamardV (A : Fin 4 → Point) : Point := (1/4:ℝ) • (A 0-A 1+A 2-A 3)
def hadamardW (A : Fin 4 → Point) : Point := (1/4:ℝ) • (A 0-A 1-A 2+A 3)

theorem hadamard_half_pairs (A : Fin 4 → Point) (h : ∑i,A i=0) :
    hadamardU A=(1/2:ℝ) • (A 0+A 1) ∧
    hadamardV A=(1/2:ℝ) • (A 0+A 2) ∧
    hadamardW A=(1/2:ℝ) • (A 0+A 3) := by
  have hu : hadamardU A=(1/2:ℝ) • (A 0+A 1)-(1/4:ℝ) • (∑i,A i) := by
    rw [Fin.sum_univ_four];unfold hadamardU;module
  have hv : hadamardV A=(1/2:ℝ) • (A 0+A 2)-(1/4:ℝ) • (∑i,A i) := by
    rw [Fin.sum_univ_four];unfold hadamardV;module
  have hw : hadamardW A=(1/2:ℝ) • (A 0+A 3)-(1/4:ℝ) • (∑i,A i) := by
    rw [Fin.sum_univ_four];unfold hadamardW;module
  simpa only [h,smul_zero,sub_zero] using And.intro hu (And.intro hv hw)

theorem disphenoid_hadamard_frame (A B : Fin 4 → Point) (c : ℝ) (hc : 0<c)
    (hAunit : ∀i,‖A i‖=1) (hBunit : ∀i,‖B i‖=1)
    (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hmatched : ∀i,inner ℝ (A i) (B i)≤c) :
    hadamardG A=0 ∧ inner ℝ (hadamardU A) (hadamardV A)=0 ∧
    inner ℝ (hadamardU A) (hadamardW A)=0 ∧ inner ℝ (hadamardV A) (hadamardW A)=0 ∧
    hadamardU A≠0 ∧ hadamardV A≠0 ∧ hadamardW A≠0 := by
  obtain ⟨d01,d02,d03⟩ := disphenoid_opposite_lengths A B c hc hAunit hBunit hAinj hBinj hcross hmatched
  have h01 := unit_dist_eq_inner_eq _ _ _ _ (hAunit 0) (hAunit 1) (hAunit 2) (hAunit 3) d01
  have h02 := unit_dist_eq_inner_eq _ _ _ _ (hAunit 0) (hAunit 2) (hAunit 1) (hAunit 3) d02
  have h03 := unit_dist_eq_inner_eq _ _ _ _ (hAunit 0) (hAunit 3) (hAunit 1) (hAunit 2) d03
  obtain ⟨w,_,hw,hwA,_⟩ := polar_tetrahedra_positive_relation A B c hAunit hAinj hBinj hc hcross hmatched
  have hsum := disphenoid_sum_zero A hAunit h01 h02 h03 w hw hwA
  obtain ⟨hu,hv,hw⟩ := hadamard_half_pairs A hsum
  have hG : hadamardG A=0 := by
    unfold hadamardG
    rw [←Fin.sum_univ_four,hsum,smul_zero]
  have hii : inner ℝ (A 0) (A 0)=1 := by rw [real_inner_self_eq_norm_sq,hAunit];norm_num
  have h10 : inner ℝ (A 1) (A 0)=inner ℝ (A 0) (A 1) := real_inner_comm _ _
  have h20 : inner ℝ (A 2) (A 0)=inner ℝ (A 0) (A 2) := real_inner_comm _ _
  have hS : 1+inner ℝ (A 0) (A 1)+inner ℝ (A 0) (A 2)+inner ℝ (A 0) (A 3)=0 := by
    have hh := congrArg (fun x => inner ℝ (A 0) x) hsum
    simpa only [inner_sum,Fin.sum_univ_four,inner_add_right,hii,inner_zero_right] using hh
  have huv : inner ℝ (hadamardU A) (hadamardV A)=0 := by
    rw [hu,hv]
    simp only [inner_smul_left,inner_smul_right,conj_trivial,inner_add_left,inner_add_right,hii,h10]
    nlinarith
  have huw : inner ℝ (hadamardU A) (hadamardW A)=0 := by
    rw [hu,hw]
    simp only [inner_smul_left,inner_smul_right,conj_trivial,inner_add_left,inner_add_right,hii,h10]
    nlinarith
  have hvw : inner ℝ (hadamardV A) (hadamardW A)=0 := by
    rw [hv,hw]
    simp only [inner_smul_left,inner_smul_right,conj_trivial,inner_add_left,inner_add_right,hii,h20]
    nlinarith
  have hun : hadamardU A≠0 := by
    intro he
    have hh : inner ℝ (hadamardU A) (B 3)=c := by
      rw [hu,inner_smul_left,conj_trivial,inner_add_left,hcross 0 3 (by decide),hcross 1 3 (by decide)];ring
    rw [he,inner_zero_left] at hh
    exact hc.ne hh
  have hvn : hadamardV A≠0 := by
    intro he
    have hh : inner ℝ (hadamardV A) (B 3)=c := by
      rw [hv,inner_smul_left,conj_trivial,inner_add_left,hcross 0 3 (by decide),hcross 2 3 (by decide)];ring
    rw [he,inner_zero_left] at hh
    exact hc.ne hh
  have hwn : hadamardW A≠0 := by
    intro he
    have hh : inner ℝ (hadamardW A) (B 2)=c := by
      rw [hw,inner_smul_left,conj_trivial,inner_add_left,hcross 0 2 (by decide),hcross 3 2 (by decide)];ring
    rw [he,inner_zero_left] at hh
    exact hc.ne hh
  exact ⟨hG,huv,huw,hvw,hun,hvn,hwn⟩

#print axioms disphenoid_hadamard_frame
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_normalized_frame =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

def hadamardVectors (A : Fin 4 → Point) : Fin 3 → Point :=
  ![hadamardU A,hadamardV A,hadamardW A]

def cubeSign : Fin 4 → Fin 3 → ℝ := ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]

def normalizedFrame (v : Fin 3 → Point) (i : Fin 3) : Point := ‖v i‖⁻¹ • v i

theorem normalizedFrame_orthonormal (v : Fin 3 → Point) (hn : ∀i,v i≠0)
    (ho : Pairwise (fun i j => inner ℝ (v i) (v j)=0)) : Orthonormal ℝ (normalizedFrame v) := by
  constructor
  · intro i
    simp only [normalizedFrame,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn i))
  · intro i j hij
    simp only [normalizedFrame,inner_smul_left,inner_smul_right,conj_trivial,ho hij,mul_zero]

theorem normalizedFrame_rescale (v : Fin 3 → Point) (hn : ∀i,v i≠0) (i : Fin 3) :
    ‖v i‖ • normalizedFrame v i=v i := by
  rw [normalizedFrame,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn i)),one_smul]

theorem hadamard_reconstruct (A : Fin 4 → Point) (i : Fin 4) :
    A i=hadamardG A+∑k,cubeSign i k • hadamardVectors A k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [cubeSign,hadamardVectors,hadamardG,hadamardU,hadamardV,hadamardW] <;> module





theorem hadamardVectors_nonzero_orthogonal (A : Fin 4 → Point)
    (huv : inner ℝ (hadamardU A) (hadamardV A)=0)
    (huw : inner ℝ (hadamardU A) (hadamardW A)=0)
    (hvw : inner ℝ (hadamardV A) (hadamardW A)=0)
    (hun : hadamardU A≠0) (hvn : hadamardV A≠0) (hwn : hadamardW A≠0) :
    (∀i,hadamardVectors A i≠0) ∧
    Pairwise (fun i j => inner ℝ (hadamardVectors A i) (hadamardVectors A j)=0) := by
  constructor
  · intro i
    fin_cases i <;> simp [hadamardVectors,hun,hvn,hwn]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hadamardVectors,real_inner_comm]

#print axioms hadamard_reconstruct
#print axioms normalizedFrame_orthonormal
#print axioms hadamardVectors_nonzero_orthogonal
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_sign_coordinates =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cubeSign_dot (i j : Fin 4) :
    (∑k,cubeSign i k*cubeSign j k)=if i=j then (3:ℝ) else -1 := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · change (1*1+1*1+1*1 : ℝ) = if (0 : Fin 4)=0 then 3 else -1
    norm_num <;> decide
  · change (1*1+1*(-1)+1*(-1) : ℝ) = if (0 : Fin 4)=1 then 3 else -1
    norm_num <;> decide
  · change (1*(-1)+1*1+1*(-1) : ℝ) = if (0 : Fin 4)=2 then 3 else -1
    norm_num <;> decide
  · change (1*(-1)+1*(-1)+1*1 : ℝ) = if (0 : Fin 4)=3 then 3 else -1
    norm_num <;> decide
  · change (1*1+(-1)*1+(-1)*1 : ℝ) = if (1 : Fin 4)=0 then 3 else -1
    norm_num <;> decide
  · change (1*1+(-1)*(-1)+(-1)*(-1) : ℝ) = if (1 : Fin 4)=1 then 3 else -1
    norm_num <;> decide
  · change (1*(-1)+(-1)*1+(-1)*(-1) : ℝ) = if (1 : Fin 4)=2 then 3 else -1
    norm_num <;> decide
  · change (1*(-1)+(-1)*(-1)+(-1)*1 : ℝ) = if (1 : Fin 4)=3 then 3 else -1
    norm_num <;> decide
  · change ((-1)*1+1*1+(-1)*1 : ℝ) = if (2 : Fin 4)=0 then 3 else -1
    norm_num <;> decide
  · change ((-1)*1+1*(-1)+(-1)*(-1) : ℝ) = if (2 : Fin 4)=1 then 3 else -1
    norm_num <;> decide
  · change ((-1)*(-1)+1*1+(-1)*(-1) : ℝ) = if (2 : Fin 4)=2 then 3 else -1
    norm_num <;> decide
  · change ((-1)*(-1)+1*(-1)+(-1)*1 : ℝ) = if (2 : Fin 4)=3 then 3 else -1
    norm_num <;> decide
  · change ((-1)*1+(-1)*1+1*1 : ℝ) = if (3 : Fin 4)=0 then 3 else -1
    norm_num <;> decide
  · change ((-1)*1+(-1)*(-1)+1*(-1) : ℝ) = if (3 : Fin 4)=1 then 3 else -1
    norm_num <;> decide
  · change ((-1)*(-1)+(-1)*1+1*(-1) : ℝ) = if (3 : Fin 4)=2 then 3 else -1
    norm_num <;> decide
  · change ((-1)*(-1)+(-1)*(-1)+1*1 : ℝ) = if (3 : Fin 4)=3 then 3 else -1
    norm_num <;> decide

theorem hadamard_orthonormal_coordinates (A : Fin 4 → Point)
    (hG : hadamardG A=0)
    (hn : ∀i,hadamardVectors A i≠0)
    (ho : Pairwise (fun i j => inner ℝ (hadamardVectors A i) (hadamardVectors A j)=0)) :
    ∃ (e : Fin 3 → Point) (x : Fin 3 → ℝ),Orthonormal ℝ e ∧ (∀k,0<x k) ∧
      ∀i,A i=∑k,(cubeSign i k*x k) • e k := by
  let v := hadamardVectors A
  refine ⟨normalizedFrame v,fun k => ‖v k‖,normalizedFrame_orthonormal v hn ho,
    fun k => norm_pos_iff.mpr (hn k),fun i => ?_⟩
  rw [hadamard_reconstruct A i,hG,zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_smul,normalizedFrame_rescale v hn k]

theorem cube_dual_candidate_inner (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (x : Fin 3 → ℝ) (hx : ∀k,0<x k) (c : ℝ) (i j : Fin 4) :
    inner ℝ (∑k,(-c*cubeSign i k/x k) • e k) (∑k,(cubeSign j k*x k) • e k)=
      -c*(if i=j then 3 else -1) := by
  rw [he.inner_sum]
  simp only [conj_trivial]
  calc
    ∑k,(-c*cubeSign i k/x k)*(cubeSign j k*x k) =
        ∑k,-c*(cubeSign i k*cubeSign j k) := by
      apply Finset.sum_congr rfl
      intro k _
      field_simp [(hx k).ne']
      <;> ring
    _ = -c*(∑k,cubeSign i k*cubeSign j k) := by rw [Finset.mul_sum]
    _ = _ := by rw [cubeSign_dot]

theorem cube_dual_coordinates (A B : Fin 4 → Point) (c : ℝ) (hc : 0<c)
    (hAunit : ∀i,‖A i‖=1) (hAinj : Function.Injective A)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (e : Fin 3 → Point) (he : Orthonormal ℝ e) (x : Fin 3 → ℝ) (hx : ∀k,0<x k)
    (hA : ∀i,A i=∑k,(cubeSign i k*x k) • e k) :
    ∀i,B i=∑k,(-c*cubeSign i k/x k) • e k := by
  intro i
  have hLI := polar_tetrahedra_facet_independent A B c hAunit hAinj hc hcross i.succAbove Fin.succAbove_right_injective
  apply normal_eq_of_independent_triple (A ∘ i.succAbove) hLI
  intro j
  change inner ℝ (B i) (A (i.succAbove j))=inner ℝ (∑k,(-c*cubeSign i k/x k) • e k) (A (i.succAbove j))
  have hb : inner ℝ (B i) (A (i.succAbove j))=c :=
    (real_inner_comm _ _).trans (hcross _ i (Fin.succAbove_ne i j))
  rw [hb,hA,cube_dual_candidate_inner e he x hx c i (i.succAbove j),if_neg (Fin.succAbove_ne i j).symm]
  ring

#print axioms hadamard_orthonormal_coordinates
#print axioms cube_dual_coordinates
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_disphenoid.N_coordinates =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem orthonormal_sum_norm_sq (e : Fin 3 → Point) (he : Orthonormal ℝ e) (l : Fin 3 → ℝ) :
    ‖∑k,l k • e k‖^2=∑k,(l k)^2 := by
  rw [←real_inner_self_eq_norm_sq,he.inner_sum]
  simp only [conj_trivial,pow_two]

theorem cube_coordinate_normalizations (A B : Fin 4 → Point) (c : ℝ)
    (hAunit : ∀i,‖A i‖=1) (hBunit : ∀i,‖B i‖=1)
    (e : Fin 3 → Point) (he : Orthonormal ℝ e) (x : Fin 3 → ℝ)
    (hA : ∀i,A i=∑k,(cubeSign i k*x k) • e k)
    (hB : ∀i,B i=∑k,(-c*cubeSign i k/x k) • e k) :
    (∑k,(x k)^2)=1 ∧ c^2*(∑k,1/(x k)^2)=1 := by
  have hsign : ∀k,cubeSign 0 k=1 := by intro k;fin_cases k <;> rfl
  have hnormA := congrArg (fun z : Point => ‖z‖^2) (hA 0)
  have hnormB := congrArg (fun z : Point => ‖z‖^2) (hB 0)
  rw [hAunit,one_pow,orthonormal_sum_norm_sq e he] at hnormA
  rw [hBunit,one_pow,orthonormal_sum_norm_sq e he] at hnormB
  simp only [hsign,mul_one,one_mul] at hnormA hnormB
  refine ⟨hnormA.symm,?_⟩
  calc
    c^2*(∑k,1/(x k)^2) = ∑k,(-c/x k)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [div_pow,neg_sq,mul_one_div]
    _ = 1 := hnormB.symm

theorem disphenoid_coordinates (A B : Fin 4 → Point) (c : ℝ) (hc : 0<c)
    (hAunit : ∀i,‖A i‖=1) (hBunit : ∀i,‖B i‖=1)
    (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hmatched : ∀i,inner ℝ (A i) (B i)≤c) :
    ∃ (e : Fin 3 → Point) (x : Fin 3 → ℝ),Orthonormal ℝ e ∧ (∀k,0<x k) ∧
      (∀i,A i=∑k,(cubeSign i k*x k) • e k) ∧
      (∀i,B i=∑k,(-c*cubeSign i k/x k) • e k) ∧
      (∑k,(x k)^2)=1 ∧ c^2*(∑k,1/(x k)^2)=1 := by
  obtain ⟨hG,huv,huw,hvw,hun,hvn,hwn⟩ := disphenoid_hadamard_frame A B c hc hAunit hBunit hAinj hBinj hcross hmatched
  obtain ⟨hn,ho⟩ := hadamardVectors_nonzero_orthogonal A huv huw hvw hun hvn hwn
  obtain ⟨e,x,he,hx,hA⟩ := hadamard_orthonormal_coordinates A hG hn ho
  have hB := cube_dual_coordinates A B c hc hAunit hAinj hcross e he x hx hA
  exact ⟨e,x,he,hx,hA,hB,cube_coordinate_normalizations A B c hAunit hBunit e he x hA hB⟩

#print axioms cube_coordinate_normalizations
#print axioms disphenoid_coordinates
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_parameters.N_definitions =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def cubeLower (c : ℝ) : ℝ := 2*c^2/(1+c)
def cubeUpper (c : ℝ) : ℝ := (1+c)/2

def CubeEquations (c : ℝ) (q : Fin 3 → ℝ) : Prop :=
  0<c ∧ (∀k,0<q k) ∧ (∑k,q k=1) ∧ c^2*(∑k,1/q k)=1

def CubeFeasible (c : ℝ) (q : Fin 3 → ℝ) : Prop :=
  CubeEquations c q ∧ ∀k,cubeLower c≤q k ∧ q k≤cubeUpper c

def cubeDual (c : ℝ) (q : Fin 3 → ℝ) (k : Fin 3) : ℝ := c^2/q k

def cubePairAxis : Fin 4 → Fin 4 → Fin 3 :=
  ![![0,0,1,2],![0,0,2,1],![1,2,0,0],![2,1,0,0]]

def cubeModelA (e : Fin 3 → Point) (q : Fin 3 → ℝ) (i : Fin 4) : Point :=
  ∑k,(cubeSign i k*Real.sqrt (q k)) • e k

def cubeModelB (e : Fin 3 → Point) (c : ℝ) (q : Fin 3 → ℝ) (i : Fin 4) : Point :=
  ∑k,(-c*cubeSign i k/Real.sqrt (q k)) • e k

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_parameters.N_sign_products =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cubeSign_weighted_dot (q : Fin 3 → ℝ) (i j : Fin 4) (hij : i≠j) :
    (∑k,cubeSign i k*cubeSign j k*q k)=2*q (cubePairAxis i j)-∑k,q k := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · change 1*1*q 0+1*(-1)*q 1+1*(-1)*q 2=2*q 0-(q 0+q 1+q 2)
    ring
  · change 1*(-1)*q 0+1*1*q 1+1*(-1)*q 2=2*q 1-(q 0+q 1+q 2)
    ring
  · change 1*(-1)*q 0+1*(-1)*q 1+1*1*q 2=2*q 2-(q 0+q 1+q 2)
    ring
  · change 1*1*q 0+(-1)*1*q 1+(-1)*1*q 2=2*q 0-(q 0+q 1+q 2)
    ring
  · exact False.elim (hij rfl)
  · change 1*(-1)*q 0+(-1)*1*q 1+(-1)*(-1)*q 2=2*q 2-(q 0+q 1+q 2)
    ring
  · change 1*(-1)*q 0+(-1)*(-1)*q 1+(-1)*1*q 2=2*q 1-(q 0+q 1+q 2)
    ring
  · change (-1)*1*q 0+1*1*q 1+(-1)*1*q 2=2*q 1-(q 0+q 1+q 2)
    ring
  · change (-1)*1*q 0+1*(-1)*q 1+(-1)*(-1)*q 2=2*q 2-(q 0+q 1+q 2)
    ring
  · exact False.elim (hij rfl)
  · change (-1)*(-1)*q 0+1*(-1)*q 1+(-1)*1*q 2=2*q 0-(q 0+q 1+q 2)
    ring
  · change (-1)*1*q 0+(-1)*1*q 1+1*1*q 2=2*q 2-(q 0+q 1+q 2)
    ring
  · change (-1)*1*q 0+(-1)*(-1)*q 1+1*(-1)*q 2=2*q 1-(q 0+q 1+q 2)
    ring
  · change (-1)*(-1)*q 0+(-1)*1*q 1+1*(-1)*q 2=2*q 0-(q 0+q 1+q 2)
    ring
  · exact False.elim (hij rfl)

#print axioms cubeSign_weighted_dot
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_parameters.N_model_inner =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cubeModelA_inner (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (q : Fin 3 → ℝ) (hq : ∀k,0<q k) (i j : Fin 4) :
    inner ℝ (cubeModelA e q i) (cubeModelA e q j)=∑k,cubeSign i k*cubeSign j k*q k := by
  unfold cubeModelA
  rw [he.inner_sum]
  simp only [conj_trivial]
  apply Finset.sum_congr rfl
  intro k _
  calc
    (cubeSign i k*Real.sqrt (q k))*(cubeSign j k*Real.sqrt (q k)) =
      cubeSign i k*cubeSign j k*(Real.sqrt (q k))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (hq k).le]

theorem cubeModelB_inner (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (c : ℝ) (q : Fin 3 → ℝ) (hq : ∀k,0<q k) (i j : Fin 4) :
    inner ℝ (cubeModelB e c q i) (cubeModelB e c q j)=
      ∑k,cubeSign i k*cubeSign j k*(c^2/q k) := by
  unfold cubeModelB
  rw [he.inner_sum]
  simp only [conj_trivial]
  apply Finset.sum_congr rfl
  intro k _
  calc
    (-c*cubeSign i k/Real.sqrt (q k))*(-c*cubeSign j k/Real.sqrt (q k)) =
      cubeSign i k*cubeSign j k*(c^2/(Real.sqrt (q k))^2) := by ring
    _ = _ := by rw [Real.sq_sqrt (hq k).le]

theorem cubeModel_cross_inner (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (c : ℝ) (q : Fin 3 → ℝ) (hq : ∀k,0<q k) (i j : Fin 4) :
    inner ℝ (cubeModelA e q i) (cubeModelB e c q j)=
      if i=j then -3*c else c := by
  rw [real_inner_comm (cubeModelB e c q j)]
  unfold cubeModelA cubeModelB
  rw [cube_dual_candidate_inner e he (fun k => Real.sqrt (q k))
    (fun k => Real.sqrt_pos.mpr (hq k)) c j i]
  by_cases hij : i=j
  · subst j;rw [if_pos rfl,if_pos rfl];ring
  · rw [if_neg hij,if_neg (Ne.symm hij)];ring

theorem cubeModelA_off_diagonal (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (q : Fin 3 → ℝ) (hq : ∀k,0<q k) (hsum : ∑k,q k=1)
    (i j : Fin 4) (hij : i≠j) :
    inner ℝ (cubeModelA e q i) (cubeModelA e q j)=2*q (cubePairAxis i j)-1 := by
  rw [cubeModelA_inner e he q hq,cubeSign_weighted_dot q i j hij,hsum]

theorem cubeModelB_off_diagonal (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (c : ℝ) (q : Fin 3 → ℝ) (hq : ∀k,0<q k) (hsum : c^2*(∑k,1/q k)=1)
    (i j : Fin 4) (hij : i≠j) :
    inner ℝ (cubeModelB e c q i) (cubeModelB e c q j)=2*c^2/q (cubePairAxis i j)-1 := by
  rw [cubeModelB_inner e he c q hq,cubeSign_weighted_dot (fun k => c^2/q k) i j hij]
  have hh : (∑k,c^2/q k)=1 := by simpa only [Finset.mul_sum,mul_one_div] using hsum
  rw [hh]
  ring

#print axioms cubeModelA_inner
#print axioms cubeModelB_inner
#print axioms cubeModel_cross_inner
#print axioms cubeModelA_off_diagonal
#print axioms cubeModelB_off_diagonal
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_parameters.N_duality =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cube_bounds_positive (c : ℝ) (hc : 0<c) : 0<cubeLower c ∧ 0<cubeUpper c := by
  unfold cubeLower cubeUpper
  constructor <;> positivity

theorem cube_bounds_reciprocal (c : ℝ) (hc : 0<c) :
    c^2/cubeUpper c=cubeLower c ∧ c^2/cubeLower c=cubeUpper c := by
  have hc0 := hc.ne'
  have hc1 : 1+c≠0 := by positivity
  unfold cubeUpper cubeLower
  constructor <;> field_simp <;> ring

theorem cube_dual_upper_iff (c q : ℝ) (hc : 0<c) (hq : 0<q) :
    c^2/q≤cubeUpper c ↔ cubeLower c≤q := by
  have hU := (cube_bounds_positive c hc).2
  have he := (cube_bounds_reciprocal c hc).1
  rw [←he,div_le_iff₀ hq,div_le_iff₀ hU]
  rw [mul_comm q]

theorem cube_dual_lower_iff (c q : ℝ) (hc : 0<c) (hq : 0<q) :
    cubeLower c≤c^2/q ↔ q≤cubeUpper c := by
  have hL := (cube_bounds_positive c hc).1
  have he := (cube_bounds_reciprocal c hc).2
  rw [←he,le_div_iff₀ hq,le_div_iff₀ hL]
  rw [mul_comm q]

theorem cube_dual_involution (c : ℝ) (q : Fin 3 → ℝ) (hc : 0<c) (hq : ∀k,0<q k) :
    cubeDual c (cubeDual c q)=q := by
  funext k
  unfold cubeDual
  field_simp [(hc.ne'),(hq k).ne']

theorem cube_dual_equations (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q) :
    CubeEquations c (cubeDual c q) := by
  obtain ⟨hc,hq,hs,hr⟩ := h
  refine ⟨hc,fun k => div_pos (sq_pos_of_pos hc) (hq k),?_,?_⟩
  · simpa only [cubeDual,Finset.mul_sum,mul_one_div] using hr
  · calc
      c^2*(∑k,1/cubeDual c q k) = ∑k,q k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        unfold cubeDual
        field_simp [hc.ne',(hq k).ne']
      _ = 1 := hs

theorem cube_parameters_duality (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q) :
    CubeFeasible c (cubeDual c q) ∧ cubeDual c (cubeDual c q)=q ∧
    (∀k,cubeDual c q k=cubeUpper c ↔ q k=cubeLower c) ∧
    (∀k,cubeDual c q k=cubeLower c ↔ q k=cubeUpper c) := by
  have hc := h.1.1
  have hq := h.1.2.1
  have hb := cube_bounds_positive c hc
  refine ⟨⟨cube_dual_equations c q h.1,?_⟩,cube_dual_involution c q hc hq,?_,?_⟩
  · intro k
    exact ⟨(cube_dual_lower_iff c (q k) hc (hq k)).mpr (h.2 k).2,
      (cube_dual_upper_iff c (q k) hc (hq k)).mpr (h.2 k).1⟩
  · intro k
    unfold cubeDual
    rw [div_eq_iff (hq k).ne',←(cube_bounds_reciprocal c hc).1,eq_div_iff hb.2.ne']
    constructor <;> intro hh <;> nlinarith
  · intro k
    unfold cubeDual
    rw [div_eq_iff (hq k).ne',←(cube_bounds_reciprocal c hc).2,eq_div_iff hb.1.ne']
    constructor <;> intro hh <;> nlinarith

#print axioms cube_parameters_duality
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_parameters.N_all_pairs =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def CubeModelInnerBound (e : Fin 3 → Point) (c : ℝ) (q : Fin 3 → ℝ) : Prop :=
  (∀i j,i≠j → inner ℝ (cubeModelA e q i) (cubeModelA e q j)≤c) ∧
  (∀i j,i≠j → inner ℝ (cubeModelB e c q i) (cubeModelB e c q j)≤c) ∧
  (∀i j,inner ℝ (cubeModelA e q i) (cubeModelB e c q j)≤c)

theorem cubePairAxis_zero_succ (k : Fin 3) : cubePairAxis 0 k.succ=k := by
  fin_cases k <;> rfl

theorem cube_model_bounds_iff (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q) :
    CubeModelInnerBound e c q ↔ ∀k,cubeLower c≤q k ∧ q k≤cubeUpper c := by
  obtain ⟨hc,hq,hs,hr⟩ := h
  constructor
  · rintro ⟨hA,hB,_⟩ k
    have ha := hA 0 k.succ (Fin.succ_ne_zero k).symm
    have hb := hB 0 k.succ (Fin.succ_ne_zero k).symm
    rw [cubeModelA_off_diagonal e he q hq hs 0 k.succ (Fin.succ_ne_zero k).symm,
      cubePairAxis_zero_succ] at ha
    rw [cubeModelB_off_diagonal e he c q hq hr 0 k.succ (Fin.succ_ne_zero k).symm,
      cubePairAxis_zero_succ] at hb
    have hu : q k≤cubeUpper c := by unfold cubeUpper;linarith
    have hv : c^2/q k≤cubeUpper c := by
      rw [mul_div_assoc] at hb
      unfold cubeUpper;linarith
    exact ⟨(cube_dual_upper_iff c (q k) hc (hq k)).mp hv,hu⟩
  · intro hbox
    refine ⟨?_,?_,?_⟩
    · intro i j hij
      rw [cubeModelA_off_diagonal e he q hq hs i j hij]
      have hh := (hbox (cubePairAxis i j)).2
      unfold cubeUpper at hh
      linarith
    · intro i j hij
      rw [cubeModelB_off_diagonal e he c q hq hr i j hij]
      have hh := (cube_dual_upper_iff c (q (cubePairAxis i j)) hc (hq _)).mpr (hbox _).1
      unfold cubeUpper at hh
      rw [mul_div_assoc]
      linarith
    · intro i j
      rw [cubeModel_cross_inner e he c q hq]
      split_ifs <;> linarith

theorem cube_parameters_all_pairs (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q) :
    (CubeModelInnerBound e c q ↔ CubeFeasible c q) ∧
    (∀i j,i≠j → inner ℝ (cubeModelA e q i) (cubeModelA e q j)=2*q (cubePairAxis i j)-1) ∧
    (∀i j,i≠j → inner ℝ (cubeModelB e c q i) (cubeModelB e c q j)=2*c^2/q (cubePairAxis i j)-1) ∧
    (∀i j,inner ℝ (cubeModelA e q i) (cubeModelB e c q j)=if i=j then -3*c else c) := by
  refine ⟨?_,cubeModelA_off_diagonal e he q h.2.1 h.2.2.1,
    cubeModelB_off_diagonal e he c q h.2.1 h.2.2.2,cubeModel_cross_inner e he c q h.2.1⟩
  rw [cube_model_bounds_iff e he c q h]
  exact ⟨fun hb => ⟨h,hb⟩,fun hh => hh.2⟩

#print axioms cube_parameters_all_pairs
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_parameters.N_extract_model =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cube_extract_model (A B : Fin 4 → Point) (c : ℝ) (hc : 0<c)
    (hAunit : ∀i,‖A i‖=1) (hBunit : ∀i,‖B i‖=1)
    (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c)
    (hAA : ∀i j,i≠j → inner ℝ (A i) (A j)≤c)
    (hBB : ∀i j,i≠j → inner ℝ (B i) (B j)≤c)
    (hAB : ∀i j,inner ℝ (A i) (B j)≤c) :
    ∃ (e : Fin 3 → Point) (q : Fin 3 → ℝ),Orthonormal ℝ e ∧ CubeFeasible c q ∧
      (∀i,A i=cubeModelA e q i) ∧ (∀i,B i=cubeModelB e c q i) := by
  obtain ⟨e,x,he,hx,hA,hB,hs,hr⟩ := disphenoid_coordinates A B c hc hAunit hBunit hAinj hBinj hcross (fun i => hAB i i)
  let q : Fin 3 → ℝ := fun k => (x k)^2
  have hq : ∀k,0<q k := fun k => sq_pos_of_pos (hx k)
  have hroot : ∀k,Real.sqrt (q k)=x k := fun k => Real.sqrt_sq (hx k).le
  have hEq : CubeEquations c q := ⟨hc,hq,hs,hr⟩
  have hAm : ∀i,A i=cubeModelA e q i := by intro i;simpa only [cubeModelA,hroot] using hA i
  have hBm : ∀i,B i=cubeModelB e c q i := by intro i;simpa only [cubeModelB,hroot] using hB i
  have hbound : CubeModelInnerBound e c q := by
    constructor
    · intro i j hij;rw [←hAm i,←hAm j];exact hAA i j hij
    constructor
    · intro i j hij;rw [←hBm i,←hBm j];exact hBB i j hij
    · intro i j;rw [←hAm i,←hBm j];exact hAB i j
  exact ⟨e,q,he,(cube_parameters_all_pairs e he c q hEq).1.mp hbound,hAm,hBm⟩

#print axioms cube_extract_model
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_parameters.N_active_count =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cube_at_most_one_upper (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q)
    (i j : Fin 3) (hi : q i=cubeUpper c) (hj : q j=cubeUpper c) : i=j := by
  classical
  by_contra hij
  have hp : (∑k∈({i,j} : Finset (Fin 3)),q k)≤∑k,q k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => (h.2.1 k).le)
  rw [Finset.sum_pair hij,h.2.2.1,hi,hj] at hp
  unfold cubeUpper at hp
  linarith [h.1]










end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_parameters.N_continuous_model =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cubeModelA_continuous (e : Fin 3 → Point) (i : Fin 4) :
    Continuous (fun z : ℝ × (Fin 3 → ℝ) => cubeModelA e z.2 i) := by
  unfold cubeModelA
  fun_prop

















end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_descent.N_definitions =====================
section


noncomputable section
open SquareAntiprismVerification Filter Topology
namespace Blueprint.Thomson.Tail.Implementation

def HasCubeDescent (c : ℝ) (q : Fin 3 → ℝ) : Prop :=
  (c,q)∈closure {z : ℝ × (Fin 3 → ℝ) | CubeFeasible z.1 z.2 ∧ z.1<c}

def CubeDescentCurve (c : ℝ) (q : Fin 3 → ℝ) : Prop :=
  ∃ γ : ℝ → ℝ × (Fin 3 → ℝ),ContinuousAt γ 0 ∧ γ 0=(c,q) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ),CubeFeasible (γ t).1 (γ t).2 ∧ (γ t).1<c

theorem CubeDescentCurve.hasCubeDescent {c : ℝ} {q : Fin 3 → ℝ} (h : CubeDescentCurve c q) :
    HasCubeDescent c q := by
  obtain ⟨γ,hγ,h0,hm⟩ := h
  exact mem_closure_of_tendsto (h0 ▸ hγ.tendsto.mono_left nhdsWithin_le_nhds) hm

theorem cube_equations_reindex (c : ℝ) (q : Fin 3 → ℝ) (e : Equiv.Perm (Fin 3))
    (h : CubeEquations c q) : CubeEquations c (q ∘ e) := by
  refine ⟨h.1,fun k => h.2.1 _,?_,?_⟩
  · exact (Equiv.sum_comp e q).trans h.2.2.1
  · change c^2*(∑k,1/q (e k))=1
    rw [Equiv.sum_comp e (fun k => 1/q k)]
    exact h.2.2.2

theorem cube_feasible_reindex (c : ℝ) (q : Fin 3 → ℝ) (e : Equiv.Perm (Fin 3))
    (h : CubeFeasible c q) : CubeFeasible c (q ∘ e) :=
  ⟨cube_equations_reindex c q e h.1,fun k => h.2 _⟩

theorem cube_bounds_strict (c : ℝ) (hc : 0<c) (hc1 : c<1) : cubeLower c<cubeUpper c := by
  have h1 : 0<1+c := by positivity
  unfold cubeLower cubeUpper
  apply (div_lt_iff₀ h1).mpr
  nlinarith [mul_pos (sub_pos.mpr hc1) (show 0<3*c+1 by positivity)]

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_descent.N_double_active =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem packingHeight_positive_root_unique (c : ℝ) (hc : 0<c) (hp : 7*c^2+2*c-1=0) :
    c=packingHeight := by
  have ha := packingHeight_mem_Ioo.1
  have hh : (c-packingHeight)*(7*(c+packingHeight)+2)=0 := by nlinarith [packingHeight_quadratic]
  have hn : 7*(c+packingHeight)+2≠0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)

theorem cube_double_active_ordered (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q)
    (h0 : q 0=cubeUpper c) (h1 : q 1=cubeLower c) : c=packingHeight ∧ q 2=c := by
  obtain ⟨hc,hq,hs,hr⟩ := h
  rw [Fin.sum_univ_three,h0,h1] at hs
  have hh : (∑k,c^2/q k)=1 := by simpa only [Finset.mul_sum,mul_one_div] using hr
  rw [Fin.sum_univ_three,h0,h1,(cube_bounds_reciprocal c hc).1,
    (cube_bounds_reciprocal c hc).2] at hh
  have he : c^2/q 2=q 2 := by linarith
  have hsq : c^2=(q 2)^2 := by
    have hh := (div_eq_iff (hq 2).ne').mp he
    nlinarith
  have hq2 : q 2=c := by nlinarith [hq 2]
  rw [hq2] at hs
  have hpoly : 7*c^2+2*c-1=0 := by
    unfold cubeUpper cubeLower at hs
    have hn : 1+c≠0 := by positivity
    field_simp [hn] at hs
    nlinarith
  exact ⟨packingHeight_positive_root_unique c hc hpoly,hq2⟩

theorem fin3_equiv_pair (i j : Fin 3) (hij : i≠j) :
    ∃e : Equiv.Perm (Fin 3),e 0=i ∧ e 1=j := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact ⟨Equiv.refl _,rfl,rfl⟩
  · exact ⟨Equiv.swap 1 2,by decide,by decide⟩
  · exact ⟨Equiv.swap 0 1,by decide,by decide⟩
  · exact False.elim (hij rfl)
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2),by decide,by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2),by decide,by decide⟩
  · exact ⟨Equiv.swap 0 2,by decide,by decide⟩
  · exact False.elim (hij rfl)


















end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_descent.N_value =====================
section


noncomputable section
open Real Filter Topology
namespace Blueprint.Thomson.Tail.Implementation

def cubeValue (q : Fin 3 → ℝ) : ℝ := (√(∑k,1/q k))⁻¹

theorem cube_reciprocal_sum_pos (q : Fin 3 → ℝ) (hq : ∀k,0<q k) : 0<∑k,1/q k :=
  Finset.sum_pos (fun k _ => one_div_pos.mpr (hq k)) Finset.univ_nonempty

theorem cubeValue_pos (q : Fin 3 → ℝ) (hq : ∀k,0<q k) : 0<cubeValue q :=
  inv_pos.mpr (Real.sqrt_pos.mpr (cube_reciprocal_sum_pos q hq))

theorem cubeValue_equations (q : Fin 3 → ℝ) (hq : ∀k,0<q k) (hs : ∑k,q k=1) :
    CubeEquations (cubeValue q) q := by
  refine ⟨cubeValue_pos q hq,hq,hs,?_⟩
  rw [cubeValue,inv_pow,Real.sq_sqrt (cube_reciprocal_sum_pos q hq).le,inv_mul_cancel₀ (cube_reciprocal_sum_pos q hq).ne']

theorem cubeValue_eq (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q) : cubeValue q=c := by
  have hv := cubeValue_equations q h.2.1 h.2.2.1
  have he : (cubeValue q)^2=c^2 := (mul_right_cancel₀ (cube_reciprocal_sum_pos q h.2.1).ne' (hv.2.2.2.trans h.2.2.2.symm))
  nlinarith [hv.1,h.1]

theorem cubeValue_continuousAt (q : Fin 3 → ℝ) (hq : ∀k,0<q k) : ContinuousAt cubeValue q := by
  unfold cubeValue
  apply ContinuousAt.inv₀
  · apply ContinuousAt.sqrt
    apply tendsto_finsetSum
    intro k _
    exact continuousAt_const.div (continuous_apply k).continuousAt (hq k).ne'
  · exact (Real.sqrt_pos.mpr (cube_reciprocal_sum_pos q hq)).ne'

theorem cubeValue_lt_of_sum (q q' : Fin 3 → ℝ) (hq : ∀k,0<q k) (hq' : ∀k,0<q' k)
    (hs : (∑k,1/q k)<∑k,1/q' k) : cubeValue q'<cubeValue q := by
  apply (inv_lt_inv₀ (Real.sqrt_pos.mpr (cube_reciprocal_sum_pos q' hq'))
    (Real.sqrt_pos.mpr (cube_reciprocal_sum_pos q hq))).mpr
  exact Real.sqrt_lt_sqrt (cube_reciprocal_sum_pos q hq).le hs

theorem CubeDescentCurve.reindex {c : ℝ} {q : Fin 3 → ℝ} (h : CubeDescentCurve c q)
    (e : Equiv.Perm (Fin 3)) : CubeDescentCurve c (q ∘ e) := by
  obtain ⟨γ,hγ,h0,hm⟩ := h
  refine ⟨fun t => ((γ t).1,(γ t).2 ∘ e),?_,by simp only [h0],?_⟩
  · exact hγ.fst.prodMk (continuousAt_pi.mpr (fun k => ((continuous_apply (e k)).continuousAt.comp hγ.snd)))
  · filter_upwards [hm] with t ht
    exact ⟨cube_feasible_reindex _ _ e ht.1,ht.2⟩

theorem cube_equations_unequal (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q) (hc : c<7/25) :
    ∃i j,q i<q j := by
  by_contra hn
  push_neg at hn
  have he : q=fun _ => q 0 := funext (fun k => le_antisymm (hn 0 k) (hn k 0))
  have hs := h.2.2.1
  rw [he] at hs
  have h0 : q 0=1/3 := by norm_num at hs;linarith
  have hr := h.2.2.2
  rw [he,h0] at hr
  norm_num at hr
  nlinarith [h.1]

#print axioms cubeValue_equations
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_descent.N_interior_descent =====================
section


noncomputable section
open Real Filter Topology
namespace Blueprint.Thomson.Tail.Implementation

def cubeSpread (q : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := ![q 0-t,q 1+t,q 2]

@[simp] theorem cubeSpread_zero (q : Fin 3 → ℝ) : cubeSpread q 0=q := by
  ext k
  fin_cases k <;> simp [cubeSpread]

theorem cubeSpread_continuous (q : Fin 3 → ℝ) : Continuous (cubeSpread q) := by
  apply continuous_pi
  intro k
  fin_cases k <;> simp only [cubeSpread,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> fun_prop

theorem cubeSpread_positive (q : Fin 3 → ℝ) (hq : ∀k,0<q k) (t : ℝ) (ht : 0<t) (ht0 : t<q 0) :
    ∀k,0<cubeSpread q t k := by
  intro k
  fin_cases k
  · change 0<q 0-t;linarith
  · change 0<q 1+t;linarith [hq 1]
  · exact hq 2

theorem cubeSpread_sum (q : Fin 3 → ℝ) (hs : ∑k,q k=1) (t : ℝ) : ∑k,cubeSpread q t k=1 := by
  rw [Fin.sum_univ_three] at hs ⊢
  change q 0-t+(q 1+t)+q 2=1
  linarith

theorem reciprocal_spread_strict (x y t : ℝ) (hx : 0<x) (hy : 0<y) (hxy : x<y)
    (ht : 0<t) (htx : t<x) : 1/x+1/y<1/(x-t)+1/(y+t) := by
  have hx' : 0<x-t := by linarith
  have hy' : 0<y+t := by linarith
  have hp : (x-t)*(y+t)<x*y := by nlinarith [mul_pos ht (show 0<y-x+t by linarith)]
  calc
    1/x+1/y=(x+y)/(x*y) := by field_simp;ring
    _<(x+y)/((x-t)*(y+t)) := div_lt_div_of_pos_left (by positivity) (mul_pos hx' hy') hp
    _=1/(x-t)+1/(y+t) := by field_simp;ring

theorem cubeSpread_reciprocal_strict (q : Fin 3 → ℝ) (hq : ∀k,0<q k) (h01 : q 0<q 1)
    (t : ℝ) (ht : 0<t) (ht0 : t<q 0) : (∑k,1/q k)<∑k,1/cubeSpread q t k := by
  have hh := reciprocal_spread_strict (q 0) (q 1) t (hq 0) (hq 1) h01 ht ht0
  simp only [Fin.sum_univ_three]
  change 1/q 0+1/q 1+1/q 2<1/(q 0-t)+1/(q 1+t)+1/q 2
  linarith

theorem cubeLower_continuousAt (c : ℝ) (hc : 0<c) : ContinuousAt cubeLower c := by
  unfold cubeLower
  fun_prop (disch := positivity)

theorem cubeUpper_continuous : Continuous cubeUpper := by unfold cubeUpper;fun_prop

theorem cube_interior_curve_ordered (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q)
    (hstrict : ∀k,cubeLower c<q k ∧ q k<cubeUpper c) (h01 : q 0<q 1) :
    CubeDescentCurve c q := by
  let Q : ℝ → Fin 3 → ℝ := cubeSpread q
  let C : ℝ → ℝ := fun t => cubeValue (Q t)
  have hQ : ContinuousAt Q 0 := (cubeSpread_continuous q).continuousAt
  have hQ0 : Q 0=q := cubeSpread_zero q
  have hC0 : C 0=c := by simp only [C,hQ0,cubeValue_eq c q h.1]
  have hC : ContinuousAt C 0 := by
    exact (hQ0 ▸ cubeValue_continuousAt q h.1.2.1).comp hQ
  have hb : ∀ᶠt in nhds (0:ℝ),∀k,cubeLower (C t)<Q t k ∧ Q t k<cubeUpper (C t) := by
    apply Filter.eventually_all.mpr
    intro k
    have hL := (cubeLower_continuousAt c h.1.1)
    have hU := cubeUpper_continuous.continuousAt (x := c)
    have hqk : ContinuousAt (fun t => Q t k) 0 := (continuousAt_pi.mp hQ) k
    exact ((hC0 ▸ hL).comp hC |>.eventually_lt hqk (by simpa only [Function.comp_apply,hC0,hQ0] using (hstrict k).1)).and
      (hqk.eventually_lt ((hC0 ▸ hU).comp hC) (by simpa only [Function.comp_apply,hC0,hQ0] using (hstrict k).2))
  refine ⟨fun t => (C t,Q t),hC.prodMk hQ,by change (C 0,Q 0)=(c,q);rw [hC0,hQ0],?_⟩
  have ht0 : ∀ᶠt in nhds (0:ℝ),t<q 0 := continuousAt_id.eventually_lt continuousAt_const (h.1.2.1 0)
  filter_upwards [nhdsWithin_le_nhds hb,nhdsWithin_le_nhds ht0,self_mem_nhdsWithin] with t hbt htq ht
  have htpos : 0<t := ht
  have hqt := cubeSpread_positive q h.1.2.1 t htpos htq
  refine ⟨⟨cubeValue_equations (Q t) hqt (cubeSpread_sum q h.1.2.2.1 t),fun k => ⟨(hbt k).1.le,(hbt k).2.le⟩⟩,?_⟩
  rw [←cubeValue_eq c q h.1]
  exact cubeValue_lt_of_sum q (Q t) h.1.2.1 hqt (cubeSpread_reciprocal_strict q h.1.2.1 h01 t htpos htq)

theorem cube_descent_interior_descent (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q)
    (hc : c<7/25) (hstrict : ∀k,cubeLower c<q k ∧ q k<cubeUpper c) :
    CubeDescentCurve c q ∧ HasCubeDescent c q := by
  obtain ⟨i,j,hij⟩ := cube_equations_unequal c q h.1 hc
  obtain ⟨e,he0,he1⟩ := fin3_equiv_pair i j (fun he => by rw [he] at hij;exact lt_irrefl _ hij)
  have hm := cube_interior_curve_ordered c (q ∘ e) (cube_feasible_reindex c q e h)
    (fun k => hstrict (e k)) (by simpa only [Function.comp_apply,he0,he1] using hij)
  have hh : CubeDescentCurve c q := by
    have hs := hm.reindex e.symm
    simpa only [Function.comp_def,Equiv.apply_symm_apply] using hs
  exact ⟨hh,hh.hasCubeDescent⟩

#print axioms cube_descent_interior_descent
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_descent.N_upper_roots =====================
section


noncomputable section
open Real Filter Topology
namespace Blueprint.Thomson.Tail.Implementation

def cubeRootSum (c : ℝ) : ℝ := (1-c)/2
def cubeRootProduct (c : ℝ) : ℝ := c^2*(1+c)/(2*(1+2*c))
def cubeRootDiscriminant (c : ℝ) : ℝ := cubeRootSum c^2-4*cubeRootProduct c
def cubeRootPlus (c : ℝ) : ℝ := (cubeRootSum c+√(cubeRootDiscriminant c))/2
def cubeRootMinus (c : ℝ) : ℝ := (cubeRootSum c-√(cubeRootDiscriminant c))/2

theorem cube_discriminant_formula (c : ℝ) (hc : 0<c) :
    cubeRootDiscriminant c=(1-11*c^2-6*c^3)/(4*(1+2*c)) := by
  unfold cubeRootDiscriminant cubeRootSum cubeRootProduct
  have hn : 1+2*c≠0 := by positivity
  field_simp [hn]
  ring

theorem cube_discriminant_positive (c : ℝ) (hc : 0<c) (hcub : c≤7/25) :
    0<cubeRootDiscriminant c := by
  rw [cube_discriminant_formula c hc]
  apply div_pos _ (by positivity)
  have h2 : c^2≤(7/25:ℝ)^2 := by gcongr
  have h3 : c^3≤(7/25:ℝ)^3 := by gcongr
  nlinarith

theorem cube_roots_sum_product (c : ℝ) (hc : 0<c) (hcub : c≤7/25) :
    cubeRootPlus c+cubeRootMinus c=cubeRootSum c ∧
    cubeRootPlus c*cubeRootMinus c=cubeRootProduct c := by
  have hd := Real.sq_sqrt (cube_discriminant_positive c hc hcub).le
  constructor
  · unfold cubeRootPlus cubeRootMinus;ring
  · unfold cubeRootPlus cubeRootMinus
    change (√(cubeRootDiscriminant c))^2=(cubeRootSum c)^2-4*cubeRootProduct c at hd
    nlinarith

theorem cube_roots_positive (c : ℝ) (hc : 0<c) (hcub : c≤7/25) :
    0<cubeRootMinus c ∧ cubeRootMinus c<cubeRootPlus c := by
  have hD := cube_discriminant_positive c hc hcub
  have hs : 0<cubeRootSum c := by unfold cubeRootSum;linarith
  have hp : 0<cubeRootProduct c := by unfold cubeRootProduct;positivity
  have hsq := Real.sq_sqrt hD.le
  have hrootpos := Real.sqrt_pos.mpr hD
  have hrootlt : √(cubeRootDiscriminant c)<cubeRootSum c := by
    change (√(cubeRootDiscriminant c))^2=(cubeRootSum c)^2-4*cubeRootProduct c at hsq
    nlinarith
  unfold cubeRootMinus cubeRootPlus
  constructor <;> linarith

theorem cube_upper_sum_product (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q)
    (hc1 : c<1) (h0 : q 0=cubeUpper c) :
    q 1+q 2=cubeRootSum c ∧ q 1*q 2=cubeRootProduct c := by
  have hs := h.2.2.1
  rw [Fin.sum_univ_three,h0] at hs
  have hs2 : 2*(q 1+q 2)=1-c := by unfold cubeUpper at hs;linarith
  have hr := h.2.2.2
  rw [Fin.sum_univ_three] at hr
  have hn0 := (h.2.1 0).ne'
  have hn1 := (h.2.1 1).ne'
  have hn2 := (h.2.1 2).ne'
  have hrpoly : c^2*(q 1*q 2+q 0*q 2+q 0*q 1)=q 0*q 1*q 2 := by
    field_simp [hn0,hn1,hn2] at hr
    nlinarith
  rw [h0] at hrpoly
  unfold cubeUpper at hrpoly
  have hh : c^2*(2*(q 1*q 2)+(1+c)*(q 1+q 2))=(1+c)*(q 1*q 2) := by nlinarith [hrpoly]
  have hf : (1-c)*(2*(1+2*c)*(q 1*q 2)-c^2*(1+c))=0 := by
    linear_combination -2*hh+c^2*(1+c)*hs2
  have hf' := (mul_eq_zero.mp hf).resolve_left (sub_pos.mpr hc1).ne'
  refine ⟨by unfold cubeRootSum;linarith,?_⟩
  unfold cubeRootProduct
  have hn : 2*(1+2*c)≠0 := by have hc:=h.1;positivity
  apply (eq_div_iff hn).mpr
  nlinarith

theorem cube_roots_recover (c x y : ℝ) (hc : 0<c) (hcub : c≤7/25)
    (hs : x+y=cubeRootSum c) (hp : x*y=cubeRootProduct c) (hxy : y≤x) :
    x=cubeRootPlus c ∧ y=cubeRootMinus c := by
  have hD : cubeRootDiscriminant c=(x-y)^2 := by unfold cubeRootDiscriminant;rw [←hs,←hp];ring
  have hsqrt : √(cubeRootDiscriminant c)=x-y := by rw [hD,Real.sqrt_sq (sub_nonneg.mpr hxy)]
  unfold cubeRootPlus cubeRootMinus
  rw [hsqrt]
  constructor <;> linarith

#print axioms cube_upper_sum_product
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_descent.N_upper_model =====================
section


noncomputable section
open Real Filter Topology
namespace Blueprint.Thomson.Tail.Implementation

def cubeUpperModel (c : ℝ) : Fin 3 → ℝ := ![cubeUpper c,cubeRootPlus c,cubeRootMinus c]

theorem cube_upper_equations_of_sum_product (c : ℝ) (q : Fin 3 → ℝ) (hc : 0<c)
    (hq : ∀k,0<q k) (h0 : q 0=cubeUpper c)
    (hs : q 1+q 2=cubeRootSum c) (hp : q 1*q 2=cubeRootProduct c) : CubeEquations c q := by
  refine ⟨hc,hq,?_,?_⟩
  · rw [Fin.sum_univ_three,add_assoc,h0,hs]
    unfold cubeUpper cubeRootSum
    ring
  · have hrpoly : c^2*(q 1*q 2+q 0*q 2+q 0*q 1)=q 0*q 1*q 2 := by
      calc
        _=c^2*(cubeRootProduct c+cubeUpper c*cubeRootSum c) := by rw [←hs,←hp,←h0];ring
        _=cubeUpper c*cubeRootProduct c := by
          unfold cubeUpper cubeRootSum cubeRootProduct
          have hn : 1+2*c≠0 := by positivity
          field_simp [hn]
          ring
        _=q 0*q 1*q 2 := by rw [←h0,←hp];ring
    rw [Fin.sum_univ_three]
    have hn0 := (hq 0).ne'
    have hn1 := (hq 1).ne'
    have hn2 := (hq 2).ne'
    field_simp [hn0,hn1,hn2]
    nlinarith [hrpoly]

theorem cubeUpperModel_equations (c : ℝ) (hc : 0<c) (hcub : c≤7/25) :
    CubeEquations c (cubeUpperModel c) := by
  obtain ⟨hs,hp⟩ := cube_roots_sum_product c hc hcub
  obtain ⟨hm,hpm⟩ := cube_roots_positive c hc hcub
  apply cube_upper_equations_of_sum_product c (cubeUpperModel c) hc _ rfl hs hp
  intro k
  fin_cases k
  · change 0<cubeUpper c;unfold cubeUpper;positivity
  · exact hm.trans hpm
  · exact hm

theorem cubeUpperModel_continuousAt (c : ℝ) (hc : 0<c) : ContinuousAt cubeUpperModel c := by
  apply continuousAt_pi.mpr
  intro k
  fin_cases k
  · change ContinuousAt cubeUpper c
    exact cubeUpper_continuous.continuousAt
  · change ContinuousAt cubeRootPlus c
    unfold cubeRootPlus cubeRootDiscriminant cubeRootSum cubeRootProduct
    fun_prop (disch := positivity)
  · change ContinuousAt cubeRootMinus c
    unfold cubeRootMinus cubeRootDiscriminant cubeRootSum cubeRootProduct
    fun_prop (disch := positivity)

theorem cubeUpperModel_recover (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q)
    (hc : c<7/25) (h0 : q 0=cubeUpper c) (h21 : q 2≤q 1) : cubeUpperModel c=q := by
  obtain ⟨hs,hp⟩ := cube_upper_sum_product c q h (by linarith) h0
  obtain ⟨h1,h2⟩ := cube_roots_recover c (q 1) (q 2) h.1 hc.le hs hp h21
  ext k
  fin_cases k
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

#print axioms cubeUpperModel_equations
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_descent.N_upper_branch =====================
section


noncomputable section
open Real Filter Topology
namespace Blueprint.Thomson.Tail.Implementation

theorem cube_upper_curve_ordered (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q) (hc : c<7/25)
    (h0 : q 0=cubeUpper c) (h21 : q 2≤q 1)
    (hlo : ∀k,cubeLower c<q k) (hhi : ∀k,k≠0 → q k<cubeUpper c) : CubeDescentCurve c q := by
  let C : ℝ → ℝ := fun t => c-t
  let Q : ℝ → Fin 3 → ℝ := fun t => cubeUpperModel (C t)
  have hC : ContinuousAt C 0 := by unfold C;fun_prop
  have hC0 : C 0=c := by simp [C]
  have hQ : ContinuousAt Q 0 := (hC0 ▸ cubeUpperModel_continuousAt c h.1.1).comp hC
  have hQ0 : Q 0=q := by change cubeUpperModel (c-0)=q;rw [sub_zero];exact cubeUpperModel_recover c q h.1 hc h0 h21
  have hL : ContinuousAt (fun t => cubeLower (C t)) 0 :=
    (hC0 ▸ cubeLower_continuousAt c h.1.1).comp hC
  have hU : ContinuousAt (fun t => cubeUpper (C t)) 0 := cubeUpper_continuous.continuousAt.comp hC
  have hb : ∀ᶠt in nhds (0:ℝ),∀k,cubeLower (C t)<Q t k ∧ Q t k≤cubeUpper (C t) := by
    apply Filter.eventually_all.mpr
    intro k
    have hqk : ContinuousAt (fun t => Q t k) 0 := (continuousAt_pi.mp hQ) k
    have hlo' := hL.eventually_lt hqk (by simpa only [hC0,hQ0] using hlo k)
    have hhi' : ∀ᶠt in nhds (0:ℝ),Q t k≤cubeUpper (C t) := by
      by_cases hk : k=0
      · subst k;exact Filter.Eventually.of_forall (fun t => le_rfl)
      · exact (hqk.eventually_lt hU (by simpa only [hC0,hQ0] using hhi k hk)).mono (fun _ ht => ht.le)
    exact hlo'.and hhi'
  refine ⟨fun t => (C t,Q t),hC.prodMk hQ,by change (C 0,Q 0)=(c,q);rw [hC0,hQ0],?_⟩
  have ht0 : ∀ᶠt in nhds (0:ℝ),t<c := continuousAt_id.eventually_lt continuousAt_const h.1.1
  filter_upwards [nhdsWithin_le_nhds hb,nhdsWithin_le_nhds ht0,self_mem_nhdsWithin] with t hbt htq ht
  have htpos : 0<t := ht
  have hct : 0<c-t := by linarith
  refine ⟨⟨cubeUpperModel_equations (c-t) hct (by linarith),fun k => ⟨(hbt k).1.le,(hbt k).2⟩⟩,?_⟩
  change c-t<c
  linarith

theorem cube_upper_curve_zero (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q) (hc : c<7/25)
    (h0 : q 0=cubeUpper c) (hlo : ∀k,cubeLower c<q k) (hhi : ∀k,k≠0 → q k<cubeUpper c) :
    CubeDescentCurve c q := by
  by_cases h21 : q 2≤q 1
  · exact cube_upper_curve_ordered c q h hc h0 h21 hlo hhi
  · let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have he0 : e 0=0 := by decide
    have he1 : e 1=2 := by decide
    have he2 : e 2=1 := by decide
    have hs : CubeDescentCurve c (q ∘ e) := by
      apply cube_upper_curve_ordered c (q ∘ e) (cube_feasible_reindex c q e h) hc
      · simpa only [Function.comp_apply,he0] using h0
      · simpa only [Function.comp_apply,he1,he2] using (le_of_lt (lt_of_not_ge h21))
      · exact fun k => hlo (e k)
      · intro k hk
        apply hhi (e k)
        intro he
        exact hk (e.injective (he.trans he0.symm))
    have hs' := hs.reindex e.symm
    simpa only [Function.comp_def,Equiv.apply_symm_apply] using hs'

theorem cube_descent_upper_branch (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q) (hc : c<7/25)
    (i : Fin 3) (hi : q i=cubeUpper c) (hlo : ∀k,cubeLower c<q k) :
    CubeDescentCurve c q ∧ HasCubeDescent c q := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have he0 : e 0=i := Equiv.swap_apply_left 0 i
  have hs : CubeDescentCurve c (q ∘ e) := by
    apply cube_upper_curve_zero c (q ∘ e) (cube_feasible_reindex c q e h) hc
    · simpa only [Function.comp_apply,he0] using hi
    · exact fun k => hlo (e k)
    · intro k hk
      rcases lt_or_eq_of_le (h.2 (e k)).2 with ht | he
      · exact ht
      · have hei := cube_at_most_one_upper c q h.1 (e k) i he hi
        exact False.elim (hk (e.injective (hei.trans he0.symm)))
  have hh : CubeDescentCurve c q := by
    have hs' := hs.reindex e.symm
    simpa only [Function.comp_def,Equiv.apply_symm_apply] using hs'
  exact ⟨hh,hh.hasCubeDescent⟩

#print axioms cube_descent_upper_branch
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_descent.N_lower_branch =====================
section


noncomputable section
open Real Filter Topology
namespace Blueprint.Thomson.Tail.Implementation

theorem CubeDescentCurve.dual {c : ℝ} {q : Fin 3 → ℝ} (h : CubeDescentCurve c q)
    (hfeas : CubeFeasible c q) : CubeDescentCurve c (cubeDual c q) := by
  obtain ⟨γ,hγ,h0,hm⟩ := h
  let D : ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ) := fun z => (z.1,cubeDual z.1 z.2)
  have hD : ContinuousAt D (c,q) := by
    apply ContinuousAt.prodMk continuousAt_fst
    apply continuousAt_pi.mpr
    intro k
    unfold cubeDual
    exact (continuousAt_fst.pow 2).div
      ((continuous_apply k).continuousAt.comp continuousAt_snd) (hfeas.1.2.1 k).ne'
  refine ⟨D ∘ γ,(h0 ▸ hD).comp hγ,by simp only [Function.comp_apply,h0,D],?_⟩
  filter_upwards [hm] with t ht
  exact ⟨(cube_parameters_duality _ _ ht.1).1,ht.2⟩

theorem cube_descent_lower_branch (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q) (hc : c<7/25)
    (i : Fin 3) (hi : q i=cubeLower c) (hhi : ∀k,q k<cubeUpper c) :
    CubeDescentCurve c q ∧ HasCubeDescent c q := by
  obtain ⟨hd,hinv,hu,hl⟩ := cube_parameters_duality c q h
  have hdu : cubeDual c q i=cubeUpper c := (hu i).mpr hi
  have hdl : ∀k,cubeLower c<cubeDual c q k := by
    intro k
    rcases lt_or_eq_of_le (hd.2 k).1 with ht | he
    · exact ht
    · have he' : q k=cubeUpper c := (hl k).mp he.symm
      exact False.elim ((ne_of_lt (hhi k)) he')
  have hcand := (cube_descent_upper_branch c (cubeDual c q) hd hc i hdu hdl).1
  have hh : CubeDescentCurve c q := by
    have hdcurve := hcand.dual hd
    simpa only [hinv] using hdcurve
  exact ⟨hh,hh.hasCubeDescent⟩

#print axioms cube_descent_lower_branch
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_descent.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def CubeAntiprismParameters (c : ℝ) (q : Fin 3 → ℝ) : Prop :=
  c=packingHeight ∧ ∃e : Equiv.Perm (Fin 3),q ∘ e=![cubeUpper c,cubeLower c,c]

theorem cube_double_active_parameters (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q)
    (hc : c<7/25) (i j : Fin 3) (hi : q i=cubeUpper c) (hj : q j=cubeLower c) :
    CubeAntiprismParameters c q := by
  have hij : i≠j := by
    intro he;subst j
    have hh := cube_bounds_strict c h.1.1 (by linarith)
    rw [←hi,←hj] at hh
    exact lt_irrefl _ hh
  obtain ⟨e,he0,he1⟩ := fin3_equiv_pair i j hij
  have h0 : (q ∘ e) 0=cubeUpper c := by rw [Function.comp_apply,he0,hi]
  have h1 : (q ∘ e) 1=cubeLower c := by rw [Function.comp_apply,he1,hj]
  obtain ⟨ha,h2⟩ := cube_double_active_ordered c (q ∘ e) (cube_equations_reindex c q e h.1) h0 h1
  refine ⟨ha,e,?_⟩
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

theorem cube_descent_assemble (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q) (hc : c<7/25) :
    CubeAntiprismParameters c q ∨ (CubeDescentCurve c q ∧ HasCubeDescent c q) := by
  by_cases hu : ∃i,q i=cubeUpper c
  · obtain ⟨i,hi⟩ := hu
    by_cases hl : ∃j,q j=cubeLower c
    · obtain ⟨j,hj⟩ := hl
      exact Or.inl (cube_double_active_parameters c q h hc i j hi hj)
    · apply Or.inr
      apply cube_descent_upper_branch c q h hc i hi
      intro k
      rcases lt_or_eq_of_le (h.2 k).1 with ht | he
      · exact ht
      · exact False.elim (hl ⟨k,he.symm⟩)
  · have hhi : ∀k,q k<cubeUpper c := by
      intro k
      rcases lt_or_eq_of_le (h.2 k).2 with ht | he
      · exact ht
      · exact False.elim (hu ⟨k,he⟩)
    by_cases hl : ∃j,q j=cubeLower c
    · obtain ⟨j,hj⟩ := hl
      exact Or.inr (cube_descent_lower_branch c q h hc j hj hhi)
    · apply Or.inr
      apply cube_descent_interior_descent c q h hc
      intro k
      refine ⟨?_,hhi k⟩
      rcases lt_or_eq_of_le (h.2 k).1 with ht | he
      · exact ht
      · exact False.elim (hl ⟨k,he.symm⟩)

#print axioms cube_descent_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_endgame.N_model_realization =====================
section


noncomputable section
open Real SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def cubeVertexModel (e : Fin 3 → Point) (c : ℝ) (q : Fin 3 → ℝ) (v : CubeVertex) : Point :=
  if v.1=0 then cubeModelA e q v.2 else cubeModelB e c q v.2

def cubeConfiguration (e : Fin 3 → Point) (label : CubeVertex ≃ Fin 8) (c : ℝ) (q : Fin 3 → ℝ) : Fin 8 → Point :=
  cubeVertexModel e c q ∘ label.symm

theorem cubeSign_square (i : Fin 4) (k : Fin 3) : cubeSign i k*cubeSign i k=1 := by
  fin_cases i <;> fin_cases k <;> norm_num [cubeSign]

theorem cubeModel_units (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q) :
    (∀i,‖cubeModelA e q i‖=1) ∧ (∀i,‖cubeModelB e c q i‖=1) := by
  constructor
  · intro i
    have hi := cubeModelA_inner e he q h.2.1 i i
    simp only [cubeSign_square,one_mul,h.2.2.1,real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg (cubeModelA e q i)]
  · intro i
    have hi := cubeModelB_inner e he c q h.2.1 i i
    have hs : (∑k,c^2/q k)=1 := by simpa only [Finset.mul_sum,mul_one_div] using h.2.2.2
    simp only [cubeSign_square,one_mul,hs,real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg (cubeModelB e c q i)]

theorem cubeVertexModel_unit (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q) (v : CubeVertex) :
    ‖cubeVertexModel e c q v‖=1 := by
  unfold cubeVertexModel
  split
  · exact (cubeModel_units e he c q h).1 v.2
  · exact (cubeModel_units e he c q h).2 v.2

theorem cubeVertexModel_bound (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q) (v w : CubeVertex) (hvw : v≠w) :
    inner ℝ (cubeVertexModel e c q v) (cubeVertexModel e c q w)≤c := by
  obtain ⟨hA,hB,hAB⟩ := (cube_model_bounds_iff e he c q h.1).mpr h.2
  obtain ⟨v,i⟩ := v
  obtain ⟨w,j⟩ := w
  fin_cases v <;> fin_cases w
  · change inner ℝ (cubeModelA e q i) (cubeModelA e q j)≤c
    exact hA i j (fun hij => hvw (Prod.ext rfl hij))
  · exact hAB i j
  · change inner ℝ (cubeModelB e c q i) (cubeModelA e q j)≤c
    rw [real_inner_comm]
    exact hAB j i
  · change inner ℝ (cubeModelB e c q i) (cubeModelB e c q j)≤c
    exact hB i j (fun hij => hvw (Prod.ext rfl hij))

theorem cubeConfiguration_unit (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (label : CubeVertex ≃ Fin 8) (c : ℝ) (q : Fin 3 → ℝ) (h : CubeEquations c q) :
    ∀i,‖cubeConfiguration e label c q i‖=1 := fun i => cubeVertexModel_unit e he c q h (label.symm i)

theorem cubeConfiguration_bound (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (label : CubeVertex ≃ Fin 8) (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q) :
    PackingInnerBound c (cubeConfiguration e label c q) := by
  intro i j hij
  exact cubeVertexModel_bound e he c q h (label.symm i) (label.symm j) (label.symm.injective.ne hij)

theorem cubeConfiguration_maximum (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (label : CubeVertex ≃ Fin 8) (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q) :
    packingMaxInner (cubeConfiguration e label c q)=c := by
  apply le_antisymm ((packingMaxInner_le_iff _ c).mpr (cubeConfiguration_bound e he label c q h))
  have hh := inner_le_packingMaxInner (cubeConfiguration e label c q) (label (0,0)) (label (1,1))
    (label.injective.ne (by decide))
  have heq : inner ℝ (cubeConfiguration e label c q (label (0,0)))
      (cubeConfiguration e label c q (label (1,1)))=c := by
    change inner ℝ (cubeVertexModel e c q (label.symm (label (0,0))))
      (cubeVertexModel e c q (label.symm (label (1,1))))=c
    simp only [Equiv.symm_apply_apply]
    change inner ℝ (cubeModelA e q 0) (cubeModelB e c q 1)=c
    rw [cubeModel_cross_inner e he c q h.1.2.1,if_neg (by decide)]
  rwa [heq] at hh







theorem cubeConfiguration_continuousAt (e : Fin 3 → Point) (label : CubeVertex ≃ Fin 8)
    (c : ℝ) (q : Fin 3 → ℝ) (hq : ∀k,0<q k) :
    ContinuousAt (fun z : ℝ × (Fin 3 → ℝ) => cubeConfiguration e label z.1 z.2) (c,q) := by
  apply continuousAt_pi.mpr
  intro i
  dsimp only [cubeConfiguration,Function.comp_apply,cubeVertexModel]
  split
  · exact (cubeModelA_continuous e _).continuousAt
  · unfold cubeModelB
    fun_prop (disch := exact (Real.sqrt_pos.mpr (hq _)).ne')


#print axioms cubeConfiguration_maximum
#print axioms cubeConfiguration_continuousAt
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_endgame.N_local_descent =====================
section


noncomputable section
open Real SquareAntiprismVerification Filter Topology
namespace Blueprint.Thomson.Tail.Implementation

def PackingLocalMinimum (Y : Fin 8 → Point) : Prop :=
  IsLocalMinOn packingMaxInner {Z | ∀i,‖Z i‖=1} Y

theorem cube_local_minimum_no_descent (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (label : CubeVertex ≃ Fin 8) (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q)
    (hmin : PackingLocalMinimum (cubeConfiguration e label c q)) : ¬CubeDescentCurve c q := by
  rintro ⟨γ,hγ,h0,hm⟩
  let Y : ℝ → Fin 8 → Point := fun t => cubeConfiguration e label (γ t).1 (γ t).2
  have hY0 : Y 0=cubeConfiguration e label c q := by simp only [Y,h0]
  have hY : ContinuousAt Y 0 :=
    (h0 ▸ cubeConfiguration_continuousAt e label c q h.1.2.1).comp hγ
  have hYn : Tendsto Y (𝓝[>] (0:ℝ)) (nhds (cubeConfiguration e label c q)) := by
    rw [←hY0]
    exact hY.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠt in 𝓝[>] (0:ℝ),Y t∈{Z | ∀i,‖Z i‖=1} := by
    filter_upwards [hm] with t ht
    exact cubeConfiguration_unit e he label _ _ ht.1.1
  have hwithin : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝[{Z | ∀i,‖Z i‖=1}] (cubeConfiguration e label c q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hYn,hmem⟩
  have hmin' : ∀ᶠt in 𝓝[>] (0:ℝ),packingMaxInner (cubeConfiguration e label c q)≤packingMaxInner (Y t) :=
    hwithin.eventually hmin
  obtain ⟨t,ht,hmt⟩ := (hm.and hmin').exists
  rw [cubeConfiguration_maximum e he label c q h] at hmt
  change c≤packingMaxInner (cubeConfiguration e label (γ t).1 (γ t).2) at hmt
  rw [cubeConfiguration_maximum e he label _ _ ht.1] at hmt
  exact (not_lt_of_ge hmt) ht.2

theorem cube_local_minimum_parameters (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (label : CubeVertex ≃ Fin 8) (c : ℝ) (q : Fin 3 → ℝ) (h : CubeFeasible c q) (hc : c<7/25)
    (hmin : PackingLocalMinimum (cubeConfiguration e label c q)) : CubeAntiprismParameters c q := by
  rcases cube_descent_assemble c q h hc with hexc | ⟨hcurve,_⟩
  · exact hexc
  · exact False.elim (cube_local_minimum_no_descent e he label c q h hmin hcurve)

#print axioms cube_local_minimum_parameters
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_exterior_irreducible.N_compact_minimum =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def packingUnitSet : Set (Fin 8 → Point) := {Y | ∀i,‖Y i‖=1}
def packingExterior (H : (Fin 8 → Point) → ℝ) (η : ℝ) : Set (Fin 8 → Point) :=
  {Y | Y∈packingUnitSet ∧ H Y≤η}
def ExteriorMinimizer (H : (Fin 8 → Point) → ℝ) (η : ℝ) (Y : Fin 8 → Point) : Prop :=
  Y∈packingExterior H η ∧ IsMinOn packingMaxInner (packingExterior H η) Y

theorem packingUnitSet_compact : IsCompact packingUnitSet := by
  simpa [packingUnitSet,Set.pi,Metric.mem_sphere,dist_zero_right] using
    (isCompact_univ_pi (fun _ : Fin 8=>isCompact_sphere (0:Point) 1))

theorem packingExterior_compact (H : (Fin 8 → Point) → ℝ) (η : ℝ)
    (hH : ContinuousOn H packingUnitSet) : IsCompact (packingExterior H η) := by
  exact hH.lowerSemicontinuousOn.isCompact_inter_preimage_Iic packingUnitSet_compact η

theorem exterior_irreducible_compact_minimum (H : (Fin 8 → Point) → ℝ) (η cstar : ℝ)
    (hH : ContinuousOn H packingUnitSet)
    (hstart : ∃Y,Y∈packingExterior H η ∧ packingMaxInner Y≤cstar) :
    ∃Y,ExteriorMinimizer H η Y ∧ 0<packingMaxInner Y ∧ packingMaxInner Y≤cstar := by
  obtain ⟨Z,hZ,hZb⟩ := hstart
  obtain ⟨Y,hY,hmin⟩ := (packingExterior_compact H η hH).exists_isMinOn ⟨Z,hZ⟩
    packingMaxInner_continuous.continuousOn
  exact ⟨Y,⟨hY,hmin⟩,rank_positive Y hY.1,(hmin hZ).trans hZb⟩

#print axioms exterior_irreducible_compact_minimum
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_exterior_irreducible.N_contact_count_minimum =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

def ExteriorCountMinimum (H : (Fin 8 → Point) → ℝ) (η : ℝ) (Y : Fin 8 → Point) : Prop :=
  ExteriorMinimizer H η Y ∧ ∀Z,ExteriorMinimizer H η Z →
    (packingContacts (packingMaxInner Y) Y).card≤(packingContacts (packingMaxInner Z) Z).card

theorem ExteriorMinimizer.value_eq {H : (Fin 8 → Point) → ℝ} {η : ℝ} {Y Z : Fin 8 → Point}
    (hY : ExteriorMinimizer H η Y) (hZ : ExteriorMinimizer H η Z) : packingMaxInner Y=packingMaxInner Z :=
  le_antisymm (hY.2 hZ.1) (hZ.2 hY.1)

theorem exterior_irreducible_contact_count_minimum (H : (Fin 8 → Point) → ℝ) (η cstar : ℝ)
    (hH : ContinuousOn H packingUnitSet)
    (hstart : ∃Y,Y∈packingExterior H η ∧ packingMaxInner Y≤cstar) :
    ∃Y,ExteriorCountMinimum H η Y ∧ 0<packingMaxInner Y ∧ packingMaxInner Y≤cstar := by
  classical
  obtain ⟨Z,hZ,hZp,hZb⟩ := exterior_irreducible_compact_minimum H η cstar hH hstart
  let Q : ℕ → Prop := fun n=>∃Y,ExteriorMinimizer H η Y ∧ (packingContacts (packingMaxInner Y) Y).card=n
  have hex : ∃n,Q n := ⟨_,Z,hZ,rfl⟩
  obtain ⟨Y,hY,hYcard⟩ := Nat.find_spec hex
  have he : packingMaxInner Y=packingMaxInner Z := hY.value_eq hZ
  refine ⟨Y,⟨hY,?_⟩,by rw [he]; exact hZp,by rw [he]; exact hZb⟩
  intro W hW
  rw [hYcard]
  exact Nat.find_min' hex ⟨W,hW,rfl⟩

#print axioms exterior_irreducible_contact_count_minimum
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_exterior_irreducible.N_interior_and_push =====================
section


noncomputable section
open SquareAntiprismVerification
open Filter
open scoped Topology
namespace Blueprint.Thomson.Tail.Implementation

theorem exterior_sublevel_neighborhood (H : (Fin 8 → Point) → ℝ) (η : ℝ)
    (hH : ContinuousOn H packingUnitSet) (Y : Fin 8 → Point) (hYu : Y∈packingUnitSet) (hY : H Y<η) :
    ∃ε>0,∀Z,Z∈packingUnitSet → dist Z Y<ε → H Z<η := by
  have he : ∀ᶠZ in 𝓝[packingUnitSet] Y,H Z<η :=
    (hH.continuousWithinAt hYu).eventually (gt_mem_nhds hY)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp he
  exact ⟨ε,hε,fun Z hZu hdist=>hball ⟨hdist,hZu⟩⟩

theorem exterior_minimizer_local (H : (Fin 8 → Point) → ℝ) (η : ℝ)
    (hH : ContinuousOn H packingUnitSet) (Y : Fin 8 → Point)
    (hmin : ExteriorMinimizer H η Y) (hY : H Y<η) : PackingLocalMinimum Y := by
  have he : ∀ᶠZ in 𝓝[packingUnitSet] Y,H Z<η :=
    (hH.continuousWithinAt hmin.1.1).eventually (gt_mem_nhds hY)
  change ∀ᶠZ in 𝓝[packingUnitSet] Y,packingMaxInner Y≤packingMaxInner Z
  filter_upwards [he,self_mem_nhdsWithin] with Z hZ hZu
  exact hmin.2 ⟨hZu,hZ.le⟩

theorem exterior_irreducible_interior_and_push (H : (Fin 8 → Point) → ℝ) (η cstar : ℝ)
    (hH : ContinuousOn H packingUnitSet)
    (hboundary : ¬∃Y,Y∈packingUnitSet ∧ H Y=η ∧ packingMaxInner Y≤cstar)
    (Y : Fin 8 → Point) (hmin : ExteriorCountMinimum H η Y) (hp : 0<packingMaxInner Y)
    (hb : packingMaxInner Y≤cstar) :
    H Y<η ∧ PackingLocalMinimum Y ∧ PackingIrreducible (packingMaxInner Y) Y := by
  have hY : H Y<η := lt_of_le_of_ne hmin.1.1.2 (by
    intro heq
    exact hboundary ⟨Y,hmin.1.1.1,heq,hb⟩)
  refine ⟨hY,exterior_minimizer_local H η hH Y hmin.1 hY,?_⟩
  obtain ⟨ε,hε,hball⟩ := exterior_sublevel_neighborhood H η hH Y hmin.1.1.1 hY
  intro i hneighbor hpush
  obtain ⟨v,hv,horth,hcontact⟩ := hpush
  obtain ⟨Z,hZu,hZb,hZd,hZcontact⟩ := push Y i (packingMaxInner Y) hmin.1.1.1 hp
    ((packingMaxInner_le_iff Y _).mp le_rfl) hneighbor v hv horth hcontact ε hε
  have hZe : Z∈packingExterior H η := ⟨hZu,(hball Z hZu hZd).le⟩
  have he : packingMaxInner Z=packingMaxInner Y :=
    le_antisymm ((packingMaxInner_le_iff Z _).mpr hZb) (hmin.1.2 hZe)
  have hZm : ExteriorMinimizer H η Z := ⟨hZe,fun W hW=>by rw [he];exact hmin.1.2 hW⟩
  have hcard := hmin.2 Z hZm
  rw [he] at hcard
  have hstrict := Finset.card_lt_card hZcontact
  exact (not_lt_of_ge hcard) hstrict

#print axioms exterior_irreducible_interior_and_push
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_exterior_irreducible.N_assemble =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem exterior_irreducible_assemble (H : (Fin 8 → Point) → ℝ) (η cstar : ℝ)
    (hH : ContinuousOn H packingUnitSet) (hc : cstar<1)
    (hboundary : ¬∃Y,Y∈packingUnitSet ∧ H Y=η ∧ packingMaxInner Y≤cstar)
    (hstart : ∃Y,Y∈packingExterior H η ∧ packingMaxInner Y≤cstar) :
    ∃Y,IsConfiguration Y ∧ H Y<η ∧ 0<packingMaxInner Y ∧ packingMaxInner Y≤cstar ∧
      PackingLocalMinimum Y ∧ PackingIrreducible (packingMaxInner Y) Y ∧
      (packingContacts (packingMaxInner Y) Y).Nonempty := by
  obtain ⟨Y,hmin,hp,hb⟩ := exterior_irreducible_contact_count_minimum H η cstar hH hstart
  obtain ⟨hy,hlocal,hirr⟩ := exterior_irreducible_interior_and_push H η cstar hH hboundary Y hmin hp hb
  have hconfig : IsConfiguration Y := packingInnerBound_configuration Y (packingMaxInner Y)
    hmin.1.1.1 (hb.trans_lt hc) ((packingMaxInner_le_iff Y _).mp le_rfl)
  obtain ⟨i,j,hij,he⟩ := packingMaxInner_attained Y
  exact ⟨Y,hconfig,hy,hp,hb,hlocal,hirr,(i,j),(mem_packingContacts _ _ _).mpr ⟨hij,he⟩⟩

#print axioms exterior_irreducible_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_endgame.N_only_double_active =====================
section


noncomputable section
open Real SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cube_extract_configuration (Y : Fin 8 → Point) (hY : Blueprint.Thomson.IsConfiguration Y)
    (c : ℝ) (hc : 0<c) (hb : PackingInnerBound c Y) (hspan : HasSpanningCube (actualContactGraph Y c)) :
    ∃(e : Fin 3 → Point)(label : CubeVertex ≃ Fin 8)(q : Fin 3 → ℝ),
      Orthonormal ℝ e ∧ CubeFeasible c q ∧ Y=cubeConfiguration e label c q := by
  obtain ⟨label,hlabel⟩ := hspan
  let A : Fin 4 → Point := fun i => Y (label (0,i))
  let B : Fin 4 → Point := fun i => Y (label (1,i))
  have hAinj : Function.Injective A := by
    intro i j hij
    exact congrArg Prod.snd (label.injective (hY.2 hij))
  have hBinj : Function.Injective B := by
    intro i j hij
    exact congrArg Prod.snd (label.injective (hY.2 hij))
  have hcross : ∀i j,i≠j → inner ℝ (A i) (B j)=c := fun i j hij => (hlabel i j hij).2
  have hAA : ∀i j,i≠j → inner ℝ (A i) (A j)≤c := by
    intro i j hij
    apply hb
    intro he
    exact hij (congrArg Prod.snd (label.injective he))
  have hBB : ∀i j,i≠j → inner ℝ (B i) (B j)≤c := by
    intro i j hij
    apply hb
    intro he
    exact hij (congrArg Prod.snd (label.injective he))
  have hAB : ∀i j,inner ℝ (A i) (B j)≤c := by
    intro i j
    apply hb
    intro he
    have hh := congrArg Prod.fst (label.injective he)
    norm_num at hh
  obtain ⟨e,q,he,hq,hA,hB⟩ := cube_extract_model A B c hc (fun i => hY.1 _) (fun i => hY.1 _)
    hAinj hBinj hcross hAA hBB hAB
  refine ⟨e,label,q,he,hq,?_⟩
  funext i
  obtain ⟨⟨v,j⟩,rfl⟩ := label.surjective i
  fin_cases v
  · simpa [cubeConfiguration,cubeVertexModel,A] using hA j
  · simpa [cubeConfiguration,cubeVertexModel,B] using hB j

theorem cube_endgame_only_double_active (Y : Fin 8 → Point) (hY : Blueprint.Thomson.IsConfiguration Y)
    (c : ℝ) (hmax : packingMaxInner Y=c) (hc : 0<c) (hcub : c<7/25)
    (hspan : HasSpanningCube (actualContactGraph Y c)) (hmin : PackingLocalMinimum Y) :
    c=packingHeight ∧ ∃(e : Fin 3 → Point)(label : CubeVertex ≃ Fin 8)(q : Fin 3 → ℝ),
      Orthonormal ℝ e ∧ CubeFeasible c q ∧ Y=cubeConfiguration e label c q ∧ CubeAntiprismParameters c q := by
  have hb : PackingInnerBound c Y := (packingMaxInner_le_iff Y c).mp hmax.le
  obtain ⟨e,label,q,he,hq,hrepr⟩ := cube_extract_configuration Y hY c hc hb hspan
  have hparam : CubeAntiprismParameters c q := cube_local_minimum_parameters e he label c q hq hcub (hrepr ▸ hmin)
  exact ⟨hparam.1,e,label,q,he,hq,hrepr,hparam⟩

#print axioms cube_endgame_only_double_active
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_endgame.N_axis_reindex =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def cubeTetraPermutation (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun := Fin.cases 0 (fun k => (σ.symm k).succ)
  invFun := Fin.cases 0 (fun k => (σ k).succ)
  left_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp
  right_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp

theorem cubeSign_formula (i : Fin 4) (k : Fin 3) : cubeSign i k=if i=0 ∨ i=k.succ then 1 else -1 := by
  fin_cases i <;> fin_cases k <;> norm_num [cubeSign] <;> decide

theorem cubeSign_permute (σ : Equiv.Perm (Fin 3)) (i : Fin 4) (k : Fin 3) :
    cubeSign (cubeTetraPermutation σ i) k=cubeSign i (σ k) := by
  simp only [cubeSign_formula]
  induction i using Fin.cases with
  | zero => simp [cubeTetraPermutation]
  | succ i => simp [cubeTetraPermutation,Equiv.symm_apply_eq]

theorem cubeModelA_reindex_axes (e : Fin 3 → Point) (q : Fin 3 → ℝ)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 4) :
    cubeModelA (e ∘ σ) (q ∘ σ) i=cubeModelA e q (cubeTetraPermutation σ.symm i) := by
  unfold cubeModelA
  rw [←Equiv.sum_comp σ (fun k => (cubeSign (cubeTetraPermutation σ.symm i) k*Real.sqrt (q k)) • e k)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp_apply,cubeSign_permute,Equiv.symm_apply_apply]

theorem cubeModelB_reindex_axes (e : Fin 3 → Point) (c : ℝ) (q : Fin 3 → ℝ)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 4) :
    cubeModelB (e ∘ σ) c (q ∘ σ) i=cubeModelB e c q (cubeTetraPermutation σ.symm i) := by
  unfold cubeModelB
  rw [←Equiv.sum_comp σ (fun k => (-c*cubeSign (cubeTetraPermutation σ.symm i) k/Real.sqrt (q k)) • e k)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp_apply,cubeSign_permute,Equiv.symm_apply_apply]

def cubeAxisLabel (label : CubeVertex ≃ Fin 8) (σ : Equiv.Perm (Fin 3)) : CubeVertex ≃ Fin 8 :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) (cubeTetraPermutation σ.symm)).trans label

theorem cubeConfiguration_reindex_axes (e : Fin 3 → Point) (label : CubeVertex ≃ Fin 8)
    (c : ℝ) (q : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    cubeConfiguration (e ∘ σ) (cubeAxisLabel label σ) c (q ∘ σ)=cubeConfiguration e label c q := by
  funext i
  obtain ⟨⟨v,j⟩,rfl⟩ := (cubeAxisLabel label σ).surjective i
  have hh : label.symm (cubeAxisLabel label σ (v,j))=(v,cubeTetraPermutation σ.symm j) := by simp [cubeAxisLabel]
  simp only [cubeConfiguration,Function.comp_apply,Equiv.symm_apply_apply,hh]
  fin_cases v
  · change cubeModelA (e ∘ σ) (q ∘ σ) j=cubeModelA e q (cubeTetraPermutation σ.symm j)
    exact cubeModelA_reindex_axes e q σ j
  · change cubeModelB (e ∘ σ) c (q ∘ σ) j=cubeModelB e c q (cubeTetraPermutation σ.symm j)
    exact cubeModelB_reindex_axes e c q σ j

theorem orthonormal_permute (e : Fin 3 → Point) (he : Orthonormal ℝ e) (σ : Equiv.Perm (Fin 3)) :
    Orthonormal ℝ (e ∘ σ) :=
  ⟨fun i => he.1 (σ i),fun i j hij => he.2 (σ.injective.ne hij)⟩

#print axioms cubeConfiguration_reindex_axes
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_endgame.N_antiprism_radicals =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def antiprismCubeQ : Fin 3 → ℝ := ![cubeUpper packingHeight,cubeLower packingHeight,packingHeight]
def cubeU : ℝ := √(cubeUpper packingHeight)
def cubeL : ℝ := √(cubeLower packingHeight)
def cubeH : ℝ := √packingHeight
def cubeR : ℝ := √(1-packingHeight)

theorem antiprism_cube_bounds : cubeLower packingHeight+cubeUpper packingHeight=1-packingHeight ∧
    cubeLower packingHeight*cubeUpper packingHeight=packingHeight^2 := by
  have ha := packingHeight_mem_Ioo.1
  have hn : 1+packingHeight≠0 := by positivity
  constructor
  · unfold cubeLower cubeUpper
    field_simp [hn]
    nlinarith [packingHeight_quadratic]
  · unfold cubeLower cubeUpper
    field_simp [hn] <;> ring

theorem antiprism_cube_radicals :
    0<cubeU ∧ 0<cubeL ∧ 0<cubeH ∧ 0<cubeR ∧
    cubeU*cubeL=packingHeight ∧ cubeU^2+cubeL^2=cubeR^2 ∧
    (cubeU-cubeL)/√2=cubeL ∧ (cubeU+cubeL)/√2=cubeU ∧
    packingHeight/cubeU=cubeL ∧ packingHeight/cubeL=cubeU ∧ packingHeight/cubeH=cubeH := by
  have ha := packingHeight_mem_Ioo
  have hb := cube_bounds_positive packingHeight ha.1
  have hu : 0<cubeU := Real.sqrt_pos.mpr hb.2
  have hl : 0<cubeL := Real.sqrt_pos.mpr hb.1
  have hh : 0<cubeH := Real.sqrt_pos.mpr ha.1
  have hr : 0<cubeR := Real.sqrt_pos.mpr (by linarith [ha.2])
  have hu2 : cubeU^2=cubeUpper packingHeight := Real.sq_sqrt hb.2.le
  have hl2 : cubeL^2=cubeLower packingHeight := Real.sq_sqrt hb.1.le
  have hh2 : cubeH^2=packingHeight := Real.sq_sqrt ha.1.le
  have hr2 : cubeR^2=1-packingHeight := Real.sq_sqrt (by linarith [ha.2])
  have hprod : cubeU*cubeL=packingHeight := by
    have hs : (cubeU*cubeL)^2=packingHeight^2 := by
      rw [mul_pow,hu2,hl2,mul_comm,antiprism_cube_bounds.2]
    nlinarith [mul_pos hu hl]
  have hsum : cubeU^2+cubeL^2=cubeR^2 := by rw [hu2,hl2,hr2];linarith [antiprism_cube_bounds.1]
  have hdiff : cubeU^2-cubeL^2=2*packingHeight := by
    rw [hu2,hl2]
    have hb' := antiprism_cube_bounds.1
    unfold cubeUpper at hb' ⊢
    linarith
  have hs2 : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0<√(2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hUL : cubeL<cubeU := by nlinarith
  have hm : cubeU-cubeL=√2*cubeL := by
    have he : (√2*cubeL)^2=2*cubeL^2 := by rw [mul_pow,hs2]
    nlinarith [mul_pos hspos hl]
  have hp : cubeU+cubeL=√2*cubeU := by
    have he : (√2*cubeU)^2=2*cubeU^2 := by rw [mul_pow,hs2]
    nlinarith [mul_pos hspos hu]
  refine ⟨hu,hl,hh,hr,hprod,hsum,?_,?_,?_,?_,?_⟩
  · apply (div_eq_iff hspos.ne').mpr;rw [hm];ring
  · apply (div_eq_iff hspos.ne').mpr;rw [hp];ring
  · apply (div_eq_iff hu.ne').mpr;nlinarith [hprod]
  · apply (div_eq_iff hl.ne').mpr;exact hprod.symm
  · apply (div_eq_iff hh.ne').mpr;nlinarith [hh2]

#print axioms antiprism_cube_radicals
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_FI.N_congruence.N_isometry =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem congruence_isometry (v : Fin 3 → Point) (hv : Orthonormal ℝ v) :
    ∃ U : Point ≃ₗᵢ[ℝ] Point, (∀ x, U x=∑ i, x i • v i) ∧
      ∀ x i, (U.symm x) i=inner ℝ (v i) x := by
  let b := basisOfOrthonormalOfCardEqFinrank hv (by simp [Point])
  let B := b.toOrthonormalBasis (by simpa [b] using hv)
  have hB : (B : Fin 3 → Point)=v := by simp [B,b]
  refine ⟨B.repr.symm,?_,?_⟩
  · intro x
    have he := B.sum_repr_symm x
    rw [hB] at he
    exact he.symm
  · intro x i
    have he := B.repr_apply_apply x i
    rw [hB] at he
    exact he



end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_GI.N_cube_endgame.N_antiprism_coordinates =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def cubeCanonicalPoint (v : CubeVertex) : Point :=
  if v.1=0 then !₂[cubeSign v.2 0*cubeU,cubeSign v.2 1*cubeL,cubeSign v.2 2*cubeH]
  else !₂[-cubeSign v.2 0*cubeL,-cubeSign v.2 1*cubeU,-cubeSign v.2 2*cubeH]

def cubeHorizontalFrame : Fin 3 → Point :=
  ![!₂[cubeU/cubeR,cubeL/cubeR,0],!₂[-cubeL/cubeR,cubeU/cubeR,0],!₂[0,0,1]]

def cubeModelLabel : Fin 8 → CubeVertex :=
  ![(0,0),(1,1),(0,3),(1,2),(1,3),(0,2),(1,0),(0,1)]

def cubeModelLabelEquiv : Fin 8 ≃ CubeVertex := Equiv.ofBijective cubeModelLabel (by decide)

theorem cubeHorizontalFrame_orthonormal : Orthonormal ℝ cubeHorizontalFrame := by
  obtain ⟨hu,hl,hh,hr,hprod,hsum,hminus,hplus,huDiv,hlDiv,hhDiv⟩ := antiprism_cube_radicals
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;> norm_num [cubeHorizontalFrame,Fin.sum_univ_succ]
  all_goals field_simp [hr.ne'] <;> nlinarith [hsum]

theorem cubeCanonicalPoint_isometry (e : Fin 3 → Point) (U : Point ≃ₗᵢ[ℝ] Point)
    (hU : ∀x,U x=∑k,x k • e k) (v : CubeVertex) :
    U (cubeCanonicalPoint v)=cubeVertexModel e packingHeight antiprismCubeQ v := by
  obtain ⟨v,i⟩ := v
  obtain ⟨_,_,_,_,_,_,_,_,huDiv,hlDiv,hhDiv⟩ := antiprism_cube_radicals
  have huD (z : ℝ) : -packingHeight*z/cubeU=(-z)*cubeL := by calc
    _=(-z)*(packingHeight/cubeU) := by ring
    _=(-z)*cubeL := by rw [huDiv]
  have hlD (z : ℝ) : -packingHeight*z/cubeL=(-z)*cubeU := by calc
    _=(-z)*(packingHeight/cubeL) := by ring
    _=(-z)*cubeU := by rw [hlDiv]
  have hhD (z : ℝ) : -packingHeight*z/cubeH=(-z)*cubeH := by calc
    _=(-z)*(packingHeight/cubeH) := by ring
    _=(-z)*cubeH := by rw [hhDiv]
  fin_cases v
  · change U (!₂[cubeSign i 0*cubeU,cubeSign i 1*cubeL,cubeSign i 2*cubeH])=cubeModelA e antiprismCubeQ i
    rw [hU,Fin.sum_univ_three,cubeModelA,Fin.sum_univ_three]
    rfl
  · change U (!₂[-cubeSign i 0*cubeL,-cubeSign i 1*cubeU,-cubeSign i 2*cubeH])=cubeModelB e packingHeight antiprismCubeQ i
    rw [hU,Fin.sum_univ_three,cubeModelB,Fin.sum_univ_three]
    change (-cubeSign i 0*cubeL) • e 0+(-cubeSign i 1*cubeU) • e 1+(-cubeSign i 2*cubeH) • e 2=
      (-packingHeight*cubeSign i 0/cubeU) • e 0+(-packingHeight*cubeSign i 1/cubeL) • e 1+
        (-packingHeight*cubeSign i 2/cubeH) • e 2
    rw [huD,hlD,hhD]

theorem cube_antiprism_coordinate_isometry (U : Point ≃ₗᵢ[ℝ] Point)
    (hU : ∀x,U x=∑k,x k • cubeHorizontalFrame k) (i : Fin 8) :
    U (X packingHeight i)=cubeCanonicalPoint (cubeModelLabel i) := by
  obtain ⟨_,_,_,hr,_,_,hm,hp,_,_,_⟩ := antiprism_cube_radicals
  have hspos : 0<√(2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hm' := (div_eq_iff hspos.ne').mp hm
  have hp' := (div_eq_iff hspos.ne').mp hp
  have hX : X packingHeight=
    ![!₂[cubeR,0,cubeH],!₂[0,cubeR,cubeH],!₂[-cubeR,0,cubeH],!₂[0,-cubeR,cubeH],
      !₂[cubeR/√2,cubeR/√2,-cubeH],!₂[-(cubeR/√2),cubeR/√2,-cubeH],
      !₂[-(cubeR/√2),-(cubeR/√2),-cubeH],!₂[cubeR/√2,-(cubeR/√2),-cubeH]] := rfl
  rw [hU,hX]
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [cubeHorizontalFrame,cubeCanonicalPoint,cubeModelLabel,cubeSign,Fin.sum_univ_succ]
  all_goals field_simp [hr.ne',hspos.ne'] <;> nlinarith [hm',hp']

#print axioms cube_antiprism_coordinate_isometry
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_endgame.N_antiprism_congruence =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem ordered_cube_antiprism_congruent (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (label : CubeVertex ≃ Fin 8) :
    Congruent (cubeConfiguration e label packingHeight antiprismCubeQ) (X packingHeight) := by
  obtain ⟨Ue,hUe,_⟩ := Blueprint.Thomson.Finite.congruence_isometry e he
  obtain ⟨Uf,hUf,_⟩ := Blueprint.Thomson.Finite.congruence_isometry cubeHorizontalFrame cubeHorizontalFrame_orthonormal
  let σ : Equiv.Perm (Fin 8) := label.symm.trans cubeModelLabelEquiv.symm
  refine ⟨Uf.trans Ue,σ,fun i => ?_⟩
  change cubeVertexModel e packingHeight antiprismCubeQ (label.symm i)=Ue (Uf (X packingHeight (σ i)))
  rw [cube_antiprism_coordinate_isometry Uf hUf,cubeCanonicalPoint_isometry e Ue hUe]
  congr 1
  change label.symm i=cubeModelLabelEquiv (cubeModelLabelEquiv.symm (label.symm i))
  exact (Equiv.apply_symm_apply cubeModelLabelEquiv (label.symm i)).symm

theorem target_reference_congruent : Congruent (X packingHeight) packingReference := by
  refine ⟨LinearIsometryEquiv.refl ℝ Point,cyclicIndexEquiv.symm,fun i => ?_⟩
  change X packingHeight i=X packingHeight (cyclicIndex (cyclicIndexEquiv.symm i))
  rw [←cyclicIndexEquiv_apply,Equiv.apply_symm_apply]

theorem cube_parameters_antiprism_congruent (e : Fin 3 → Point) (he : Orthonormal ℝ e)
    (label : CubeVertex ≃ Fin 8) (c : ℝ) (q : Fin 3 → ℝ) (hparam : CubeAntiprismParameters c q) :
    Congruent (cubeConfiguration e label c q) packingReference := by
  obtain ⟨rfl,σ,hq⟩ := hparam
  have hnew := ordered_cube_antiprism_congruent (e ∘ σ) (orthonormal_permute e he σ) (cubeAxisLabel label σ)
  have hreindex := cubeConfiguration_reindex_axes e label packingHeight q σ
  rw [hq] at hreindex
  change cubeConfiguration (e ∘ σ) (cubeAxisLabel label σ) packingHeight antiprismCubeQ=
    cubeConfiguration e label packingHeight q at hreindex
  rw [hreindex] at hnew
  exact gauge_congruent_trans hnew target_reference_congruent

theorem cube_endgame_antiprism_congruence (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (c : ℝ) (hmax : packingMaxInner Y=c) (hc : 0<c) (hcub : c<7/25)
    (hspan : HasSpanningCube (actualContactGraph Y c)) (hmin : PackingLocalMinimum Y) :
    Congruent Y packingReference := by
  obtain ⟨_,e,label,q,he,hq,hrepr,hparam⟩ := cube_endgame_only_double_active Y hY c hmax hc hcub hspan hmin
  rw [hrepr]
  exact cube_parameters_antiprism_congruent e he label c q hparam

#print axioms cube_endgame_antiprism_congruence
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_endgame.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem cube_endgame_assemble (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (hc : 0<packingMaxInner Y) (hcub : packingMaxInner Y<7/25)
    (hspan : HasSpanningCube (actualContactGraph Y (packingMaxInner Y))) (hmin : PackingLocalMinimum Y) :
    packingMaxInner Y=packingHeight ∧ Congruent Y packingReference :=
  ⟨(cube_endgame_only_double_active Y hY _ rfl hc hcub hspan hmin).1,
    cube_endgame_antiprism_congruence Y hY _ rfl hc hcub hspan hmin⟩

#print axioms cube_endgame_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== ThomsonCompact.TailC.Boundary.ContactData =====================
section


/-!
# TailC.Boundary: the contact data are the old exact contact quadratics (workstream TC1)

`contact_data`: for every contact `e = (i, d')`, the compact record list `gC (2 i + d')` (coefficients scaled by
`Dg = 17920000000`, sorted by quadratic index) converts to exactly the old normalized polynomial
`contactValue e`, whose evaluation is `boundaryContactPolynomial e` (`contactValue_eval`, proven in the old
project from the exact geometry, `GeometryKernels.contactRaw_eval`).
-/

namespace ThomsonCompact.TailC.Boundary
open ThomsonCompact.TailC Blueprint.CAP.BoundaryDirect

/-- `k mod 13` as a variable index. -/
def fin13 (k : Nat) : Fin 13 := ⟨k % 13, Nat.mod_lt _ (by decide)⟩

/-- The old word of the quadratic monomial `s` (`x_0 = 1`, `x_(j+1) = y_j`). -/
noncomputable def word (s : Nat) : Word :=
  bif Nat.beq (qb s) 0 then [] else
    bif Nat.beq (qa s) 0 then [fin13 (Nat.sub (qb s) 1)] else [fin13 (Nat.sub (qa s) 1), fin13 (Nat.sub (qb s) 1)]

/-- Sign-magnitude as a rational. -/
def smvQ (x : Bool × Nat) : ℚ := bif x.1 then -(x.2 : ℚ) else (x.2 : ℚ)

/-- The scale of the contact records. -/
def dG : Nat := 17920000000

/-- Record list → old sparse polynomial. -/
noncomputable def toPoly (l : List Ent) : Poly :=
  l.map (fun e => (word e.1, (smvQ e.2.1 / (dG : ℚ), smvQ e.2.2 / (dG : ℚ))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem contact_data : ∀ e : Blueprint.Thomson.Tail.ContactIndex,
    contactValue e = toPoly (decSV (gC (Nat.add (Nat.mul 2 e.1.val) e.2.val))) := by
  decide +kernel

end ThomsonCompact.TailC.Boundary

end

-- ===================== ThomsonCompact.TailC.Boundary.Sound =====================
section


/-!
# TailC.Boundary: the compact boundary SOS certificate (workstream TC1)

`boundary_sos_infeasible_compact : BoundarySOSInfeasible` — the same statement as the old
`Blueprint.Thomson.Tail.Implementation.boundary_sos_infeasible`, through the same interface lemma
`boundary_infeasible_of_bounded_residual`, with the multipliers given explicitly as sums of squares of the forms
stored in `DataF`/`DataE` (generated from the paper's 539 factor entries by `tools/tailc_boundary_export.py`):

* `freeM  = Σ_k (H_k(y)/Dh)²`, `upperM = Σ_m (λᵘ_m(y)/Du)²`, `lowerM = Σ_m (λˡ_m(y)/Du)²`,
  `edgeM e = Σ_m (λᵉ_m(y)/De)²` (`σ_d ∘ S^{-i}`), all nonnegative by construction;
* `residualM := -1 - (freeM + upperM (1 - N) + lowerM (N - ℓ) + Σ_e edgeM e · g_e)`, so the identity is `ring`;
* `|residualM y| < 1` on the cube: `bD · residualM = -Σ_γ κ(C_γ) M4_γ` with the 2380 coefficients `C_γ` computed by
  the kernel leaf `checkAll_true` (Level 1: 18 Gram stages, Level 2: 124 products), the index tables
  (`LeafTabs`), the exact contact data (`ContactData`, against the old exact geometry), and the `√2` bracket.
-/

namespace ThomsonCompact.TailC.Boundary
open ThomsonCompact.TailC Finset
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation

/-! ## Generic facts -/

theorem allLt_spec (f : ℕ → Bool) : ∀ n, allLt n f = true → ∀ k < n, f k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' : (allLt n f && f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact allLt_spec f n h'.1 k hk
    · exact h'.2

theorem mkL_go {α : Type} (f : ℕ → α) : ∀ (n k : ℕ),
    (Nat.rec (motive := fun _ => Nat → List α) (fun _ => []) (fun _ ih k => f k :: ih (Nat.add k 1)) n k) =
      (List.range n).map (fun j => f (k + j))
  | 0, k => rfl
  | n + 1, k => by
    show f k :: (Nat.rec (motive := fun _ => Nat → List α) (fun _ => []) (fun _ ih k => f k :: ih (Nat.add k 1))
      n (Nat.add k 1)) = _
    rw [mkL_go f n, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left (fun j _ => ?_)
    simp only [Function.comp, nadd]; congr 1; omega

theorem mkL_eq {α : Type} (f : ℕ → α) (n : ℕ) : mkL f n = (List.range n).map f := by
  rw [mkL, mkL_go]; simp

theorem minN_eq (a b : ℕ) : minN a b = min a b := by
  simp only [minN, brec, nble, decide_eq_true_iff]; split_ifs with h <;> omega
theorem maxN_eq (a b : ℕ) : maxN a b = max a b := by
  simp only [maxN, brec, nble, decide_eq_true_iff]; split_ifs with h <;> omega

theorem fld_lt (x off w : ℕ) : fld x off w < 2 ^ w := by
  rw [fld_eq]; exact Nat.mod_lt _ (by positivity)

theorem gamF_eq (P : SP) (s t : ℕ) : gamF P s t = gamD P s t := by
  simp only [gamF, gamD, dig, fld_eq, nmul]

/-! ## Monomials -/

/-- Homogeneous coordinates: `x_0 = 1`, `x_(j+1) = y_j`. -/
noncomputable def xa (y : Fin 13 → ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 1 else if h : a - 1 < 13 then y ⟨a - 1, h⟩ else 0

/-- Quadratic monomial `s`. -/
noncomputable def mq (y : Fin 13 → ℝ) (s : ℕ) : ℝ := xa y (qa s) * xa y (qb s)

/-- Quartic monomial `γ`. -/
noncomputable def M4 (y : Fin 13 → ℝ) (γ : ℕ) : ℝ :=
  xa y (fld (r4 γ) 0 4) * xa y (fld (r4 γ) 4 4) * xa y (fld (r4 γ) 8 4) * xa y (fld (r4 γ) 12 4)

theorem xa_minmax (y : Fin 13 → ℝ) (a b : ℕ) : xa y (min a b) * xa y (max a b) = xa y a * xa y b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

theorem abs_xa_le (y : Fin 13 → ℝ) (hy : ∀ j, |y j| ≤ 1) (a : ℕ) : |xa y a| ≤ 1 := by
  unfold xa; split_ifs
  · simp
  · exact hy _
  · simp

theorem abs_M4_le (y : Fin 13 → ℝ) (hy : ∀ j, |y j| ≤ 1) (γ : ℕ) : |M4 y γ| ≤ 1 := by
  unfold M4
  rw [abs_mul, abs_mul, abs_mul]
  have h := abs_xa_le y hy
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (h _) (abs_nonneg _) (h _)) (abs_nonneg _) (h _)) (abs_nonneg _) (h _)

theorem q2_facts : qa 0 = 0 ∧ qb 0 = 0 ∧ ∀ s < 105, qa s ≤ qb s ∧ qb s ≤ 13 := by
  have h := q2Ok_true
  simp only [q2Ok, Bool.and_eq_true, nbeq, decide_eq_true_iff] at h
  refine ⟨h.1.1, h.1.2, fun s hs => ?_⟩
  have := allLt_spec _ 105 h.2 s hs
  simpa only [Bool.and_eq_true, nble, decide_eq_true_iff] using this

theorem g1_facts (a b : ℕ) (ha : a < 14) (hb : b < 14) :
    gamD sp1 a b < 105 ∧ qa (gamD sp1 a b) = min a b ∧ qb (gamD sp1 a b) = max a b := by
  have h := allLt_spec _ 14 (allLt_spec _ 14 g1Ok_true a ha) b hb
  simp only [Bool.and_eq_true, nbeq, nblt, decide_eq_true_iff, gamF_eq, minN_eq, maxN_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem xa_mul_g1 (y : Fin 13 → ℝ) (a b : ℕ) (ha : a < 14) (hb : b < 14) :
    xa y a * xa y b = mq y (gamD sp1 a b) := by
  obtain ⟨_, h1, h2⟩ := g1_facts a b ha hb
  rw [mq, h1, h2, xa_minmax]

theorem merge4_fields (a b c d : ℕ) (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    fld (merge4 a b c d) 0 4 = min a c ∧ fld (merge4 a b c d) 4 4 = min (min b d) (max a c) ∧
    fld (merge4 a b c d) 8 4 = max (min b d) (max a c) ∧ fld (merge4 a b c d) 12 4 = max b d := by
  simp only [merge4, minN_eq, maxN_eq, nadd, nmul, fld_eq]
  norm_num
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem g2_facts (s t : ℕ) (hs : s < 105) (ht : t < 105) :
    gamD sp2 s t < 2380 ∧ merge4 (qa s) (qb s) (qa t) (qb t) = r4 (gamD sp2 s t) := by
  have h := allLt_spec _ 105 (allLt_spec _ 105 g2Ok_true s hs) t ht
  simp only [Bool.and_eq_true, nbeq, nblt, decide_eq_true_iff, gamF_eq, nadd, zero_add] at h
  exact h

theorem mq_mul_g2 (y : Fin 13 → ℝ) (s t : ℕ) (hs : s < 105) (ht : t < 105) :
    mq y s * mq y t = M4 y (gamD sp2 s t) := by
  obtain ⟨_, h⟩ := g2_facts s t hs ht
  have l16 : ∀ x, qa x < 16 ∧ qb x < 16 := fun x =>
    ⟨by have := fld_lt q2tab (Nat.mul 8 x) 4; norm_num at this; exact this,
     by have := fld_lt q2tab (Nat.add (Nat.mul 8 x) 4) 4; norm_num at this; exact this⟩
  obtain ⟨f0, f1, f2, f3⟩ := merge4_fields _ _ _ _ (l16 s).1 (l16 s).2 (l16 t).1 (l16 t).2
  rw [M4, ← h, f0, f1, f2, f3, mq, mq]
  have e1 := xa_minmax y (min (qb s) (qb t)) (max (qa s) (qa t))
  have e2 := xa_minmax y (qa s) (qa t)
  have e3 := xa_minmax y (qb s) (qb t)
  calc xa y (qa s) * xa y (qb s) * (xa y (qa t) * xa y (qb t))
      = (xa y (qa s) * xa y (qa t)) * (xa y (qb s) * xa y (qb t)) := by ring
    _ = (xa y (min (qa s) (qa t)) * xa y (max (qa s) (qa t))) *
          (xa y (min (qb s) (qb t)) * xa y (max (qb s) (qb t))) := by rw [e2, e3]
    _ = xa y (min (qa s) (qa t)) * (xa y (min (qb s) (qb t)) * xa y (max (qa s) (qa t))) *
          xa y (max (qb s) (qb t)) := by ring
    _ = _ := by rw [← e1]; ring

/-! ## Stage facts from the leaf -/

theorem checks : l1U.1 = true ∧ l1L.1 = true ∧ (∀ e < 16, (l1E e).1 = true) ∧ l2.1 = true ∧
    bndSum l2.2 < sqQ * bD := by
  have h := checkAll_true
  simp only [checkAll, Bool.and_eq_true, nblt, decide_eq_true_iff, nmul] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, allLt_spec _ 16 h3, h4, h5⟩

theorem sp1_W : 1 ≤ sp1.W := by decide
theorem sp1_W2 : 1 ≤ sp1.W2 := by decide
theorem sp2_W : 1 ≤ sp2.W := by decide
theorem sp2_W2 : 1 ≤ sp2.W2 := by decide

theorem gram_sv (src : ℕ → ℕ) (y : Fin 13 → ℝ) (hok : (stage sp1 (gramTerms src)).1 = true) :
    sv (stage sp1 (gramTerms src)).2 (mq y) = ∑ m ∈ range 14, (sv (decSV (src m)) (xa y)) ^ 2 := by
  rw [stage_real sp1 (gramTerms src) sp1_W sp1_W2 (fun i hi j hj => (g1_facts i j hi hj).1) hok (xa y) (mq y)
    (fun i hi j hj => xa_mul_g1 y i j hi hj), gramTerms, mkL_eq, List.map_map, lsum_range]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp [Function.comp, pow_two]

/-! ## The constraint lists -/

/-- `qWeight` scaled by 4 (as in `NormKernels.qWeight`). -/
def qWn : Fin 13 → ℕ × ℕ := ![(8, 9), (4, 1), (4, 1), (8, 9), (8, 9), (4, 1), (4, 1), (8, 9), (8, 9), (4, 2), (4, 2),
  (4, 1), (8, 9)]

theorem qw4_eq : ∀ j : Fin 13, qw4 j.val = qWn j := by decide +kernel

theorem diag_eq (j : Fin 13) : ((qWn j).1 : ℝ) + ((qWn j).2 : ℝ) * Real.sqrt 2 = 4 * boundaryDiagonal j := by
  fin_cases j <;> simp [qWn, boundaryDiagonal, boundaryM, boundaryZ, boundaryT] <;> ring

theorem d_facts (j : ℕ) (hj : j < 13) : qa (dIdx j) = j + 1 ∧ qb (dIdx j) = j + 1 := by
  have h := allLt_spec _ 13 dOk_true j hj
  simpa only [Bool.and_eq_true, nbeq, nadd, decide_eq_true_iff] using h

theorem mq_dIdx (y : Fin 13 → ℝ) (j : Fin 13) : mq y (dIdx j.val) = y j ^ 2 := by
  obtain ⟨h1, h2⟩ := d_facts j.val j.isLt
  rw [mq, h1, h2]
  simp [xa, pow_two]

theorem mq_zero (y : Fin 13 → ℝ) : mq y 0 = 1 := by
  rw [mq, q2_facts.1, q2_facts.2.1]; simp [xa]

theorem sv_cons (e : Ent) (l : List Ent) (m : ℕ → ℝ) : sv (e :: l) m = κ (ev e) * m e.1 + sv l m := by
  simp [sv]

theorem κ_ev (e : Ent) : κ (ev e) = smv e.2.1 + smv e.2.2 * Real.sqrt 2 := by
  rw [κ_apply]; rfl

theorem sv_diag (y : Fin 13 → ℝ) (f : ℕ → Ent) (hf : ∀ j, (f j).1 = dIdx j) :
    sv (mkL f 13) (mq y) = ∑ j : Fin 13, κ (ev (f j.val)) * y j ^ 2 := by
  rw [sv, mkL_eq, List.map_map, lsum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Function.comp, hf, mq_dIdx]

theorem sv_nuL (y : Fin 13 → ℝ) : sv nuL (mq y) = 4 * (1 - boundaryNormPolynomial y) := by
  rw [nuL, sv_cons, sv_diag y _ (fun j => rfl), mq_zero, boundaryNormPolynomial, mul_sub, mul_one, Finset.mul_sum]
  have h0 : κ (ev (0, (false, 4), (false, 0))) = 4 := by rw [κ_ev]; simp [smv]
  rw [h0, mul_one, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [κ_ev]
  simp only [smv, if_true]
  rw [qw4_eq j]
  have := diag_eq j
  push_cast
  linear_combination (-(y j ^ 2)) * this

theorem sv_nlL (y : Fin 13 → ℝ) : sv nlL (mq y) = 14884 * (boundaryNormPolynomial y - 3620 / 3721) := by
  rw [nlL, sv_cons, sv_diag y _ (fun j => rfl), mq_zero, boundaryNormPolynomial, mul_sub, Finset.mul_sum]
  have h0 : κ (ev (0, (true, 14480), (false, 0))) = -14480 := by rw [κ_ev]; simp [smv]
  rw [h0, mul_one, add_comm, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [κ_ev]
    simp only [smv, Bool.false_eq_true, if_false, nmul]
    rw [qw4_eq j]
    have := diag_eq j
    push_cast
    linear_combination (3721 * y j ^ 2) * this
  · norm_num

theorem sv_oneL (y : Fin 13 → ℝ) : sv oneL (mq y) = 1 := by
  simp [oneL, sv, κ_ev, smv, mq_zero]

/-! ## The contact bridge -/

theorem lsum_div {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum / c = (l.map fun a => f a / c).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

theorem abs_lsum_le_r {α : Type*} (l : List α) (f : α → ℝ) : |(l.map f).sum| ≤ (l.map fun a => |f a|).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem wordEval_word (y : Fin 13 → ℝ) (s : ℕ) (hs : s < 105) :
    Blueprint.CAP.BoundaryDirect.wordEval (word s) y = mq y s := by
  obtain ⟨_, _, h⟩ := q2_facts
  obtain ⟨hab, hb⟩ := h s hs
  simp only [word, mq, nbeq, nsub, Bool.cond_decide]
  by_cases h0 : qb s = 0
  · have ha : qa s = 0 := by omega
    simp [h0, ha, xa, Blueprint.CAP.BoundaryDirect.wordEval]
  · by_cases ha : qa s = 0
    · simp only [h0, ha, if_false, if_true]
      simp [Blueprint.CAP.BoundaryDirect.wordEval, xa, h0, fin13, Nat.mod_eq_of_lt (show qb s - 1 < 13 by omega),
        show qb s - 1 < 13 by omega]
    · simp only [h0, ha, if_false]
      simp [Blueprint.CAP.BoundaryDirect.wordEval, xa, h0, ha, fin13, Nat.mod_eq_of_lt (show qb s - 1 < 13 by omega),
        Nat.mod_eq_of_lt (show qa s - 1 < 13 by omega), show qb s - 1 < 13 by omega, show qa s - 1 < 13 by omega]

theorem eval_toPoly (y : Fin 13 → ℝ) (l : List Ent) (hl : ∀ e ∈ l, e.1 < 105) :
    Blueprint.CAP.BoundaryDirect.eval (toPoly l) y = sv l (mq y) / dG := by
  rw [Blueprint.CAP.BoundaryDirect.eval, toPoly, List.map_map, sv, lsum_div]
  refine lsum_congr _ _ _ (fun e he => ?_)
  simp only [Function.comp, Blueprint.CAP.BoundaryDirect.qeval, wordEval_word y e.1 (hl e he), κ_ev]
  simp only [smvQ, smv, Bool.cond_eq_ite]
  split_ifs <;> push_cast <;> ring

theorem gC_idx (k : ℕ) (hk : k < 16) : ∀ e ∈ decSV (gC k), e.1 < 105 := by
  have hidx := (stage_sound sp2 l2Terms sp2_W sp2_W2 (fun i hi j hj => (g2_facts i j hi hj).1) checks.2.2.2.1).2
  refine (hidx (decSV (gC k), (l1E k).2, cE) ?_).1
  simp only [l2Terms, List.mem_cons, List.mem_append, mkL_eq, List.mem_map, List.mem_range]
  right; right; right; right
  exact ⟨k, hk, rfl⟩

theorem contact_sv (e : ContactIndex) (y : Fin 13 → ℝ) :
    boundaryContactPolynomial e y = sv (decSV (gC (2 * e.1.val + e.2.val))) (mq y) / dG := by
  rw [← Blueprint.CAP.BoundaryDirect.contactValue_eval, contact_data e]
  exact eval_toPoly y _ (gC_idx _ (by have h1 := e.1.isLt; have h2 := e.2.isLt; simp only [nadd, nmul]; omega))

/-! ## The multipliers -/

def bDh : ℝ := 2000000000000000
def bDu : ℝ := 1000000000000000

/-- The free multiplier `Σ_k (H_k / Dh)²`. -/
noncomputable def freeM (y : Fin 13 → ℝ) : ℝ := ∑ k ∈ range 105, (sv (decSV (hF k)) (mq y) / bDh) ^ 2

/-- The upper annulus multiplier. -/
noncomputable def upperM (y : Fin 13 → ℝ) : ℝ := ∑ m ∈ range 14, (sv (decSV (lamU m)) (xa y) / bDu) ^ 2

/-- The lower annulus multiplier. -/
noncomputable def lowerM (y : Fin 13 → ℝ) : ℝ := ∑ m ∈ range 14, (sv (decSV (lamL m)) (xa y) / bDu) ^ 2

/-- The edge multipliers (index `k = 2 i + d'`). -/
noncomputable def edgeK (k : ℕ) (y : Fin 13 → ℝ) : ℝ :=
  ∑ m ∈ range 14, (sv (decSV (lamE (Nat.add (Nat.mul 14 k) m))) (xa y) / bDh) ^ 2

noncomputable def edgeM (e : ContactIndex) (y : Fin 13 → ℝ) : ℝ := edgeK (2 * e.1.val + e.2.val) y

/-- The residual (by definition, so that the identity holds). -/
noncomputable def residualM (y : Fin 13 → ℝ) : ℝ :=
  -1 - (freeM y + upperM y * (1 - boundaryNormPolynomial y) + lowerM y * (boundaryNormPolynomial y - 3620 / 3721) +
    ∑ e, edgeM e y * boundaryContactPolynomial e y)

theorem sum_range_pairs (F : ℕ → ℝ) : ∀ n, ∑ k ∈ range (2 * n), F k = ∑ i ∈ range n, (F (2 * i) + F (2 * i + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, sum_range_pairs F n,
      Finset.sum_range_succ]
    ring

theorem sum_contact (F : ℕ → ℝ) : ∑ e : ContactIndex, F (2 * e.1.val + e.2.val) = ∑ k ∈ range 16, F k := by
  rw [Fintype.sum_prod_type, show (16 : ℕ) = 2 * 8 from rfl, sum_range_pairs,
    ← Fin.sum_univ_eq_sum_range (fun i => F (2 * i) + F (2 * i + 1))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fin.sum_univ_two]; simp

theorem free_part (y : Fin 13 → ℝ) : (bD : ℝ) * freeM y =
    ∑ k ∈ range 105, (cF : ℝ) * (sv (decSV (hF k)) (mq y) * sv (decSV (hF k)) (mq y)) := by
  rw [freeM, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [bD, cF, bDh, div_pow]
  push_cast
  field_simp
  ring

theorem gram_part (D c d : ℝ) (hD : D ≠ 0) (hc : c * d * D ^ 2 = 1) (S : ℕ → ℝ) (n : ℕ) (X : ℝ) :
    (∑ m ∈ range n, (S m / D) ^ 2) * X = c * (d * X * ∑ m ∈ range n, S m ^ 2) := by
  have : ∑ m ∈ range n, (S m / D) ^ 2 = (∑ m ∈ range n, S m ^ 2) / D ^ 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun m _ => by rw [div_pow])
  rw [this]
  field_simp
  linear_combination (-(X * ∑ m ∈ range n, S m ^ 2)) * hc

theorem edge_part (y : Fin 13 → ℝ) : (bD : ℝ) * ∑ e : ContactIndex, edgeM e y * boundaryContactPolynomial e y =
    ∑ k ∈ range 16, (cE : ℝ) * (sv (decSV (gC k)) (mq y) *
      ∑ m ∈ range 14, (sv (decSV (lamE (Nat.add (Nat.mul 14 k) m))) (xa y)) ^ 2) := by
  have h : ∀ e : ContactIndex, edgeM e y * boundaryContactPolynomial e y =
      edgeK (2 * e.1.val + e.2.val) y * (sv (decSV (gC (2 * e.1.val + e.2.val))) (mq y) / dG) := by
    intro e; rw [contact_sv]; rfl
  have hs := sum_contact (fun k => edgeK k y * (sv (decSV (gC k)) (mq y) / dG))
  rw [Finset.sum_congr rfl (fun e _ => h e), hs, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [edgeK]
  rw [← mul_assoc, mul_comm (bD : ℝ), mul_assoc, ← mul_div_assoc,
    gram_part bDh ((cE : ℝ) * dG / bD) 1 (by norm_num [bDh]) (by norm_num [bD, cE, dG, bDh])]
  have hdG : (dG : ℝ) ≠ 0 := by norm_num [dG]
  have hbD : (bD : ℝ) ≠ 0 := by norm_num [bD]
  field_simp

/-- `bD · residual = -Σ_γ κ(C_γ) M4_γ`. -/
theorem residual_identity (y : Fin 13 → ℝ) : (bD : ℝ) * residualM y = -sv l2.2 (M4 y) := by
  obtain ⟨hU, hL, hE, h2, _⟩ := checks
  have hsv : sv l2.2 (M4 y) = _ := stage_real sp2 l2Terms sp2_W sp2_W2 (fun i hi j hj => (g2_facts i j hi hj).1) h2
    (mq y) (M4 y) (fun i hi j hj => mq_mul_g2 y i j hi hj)
  have hgU := gram_sv lamU y hU
  have hgL := gram_sv lamL y hL
  have hgE : ∀ k ∈ range 16, (cE : ℝ) * (sv (decSV (gC k)) (mq y) * sv (l1E k).2 (mq y)) =
      (cE : ℝ) * (sv (decSV (gC k)) (mq y) *
        ∑ m ∈ range 14, (sv (decSV (lamE (Nat.add (Nat.mul 14 k) m))) (xa y)) ^ 2) :=
    fun k hk => by rw [show (l1E k).2 = (stage sp1 (gramTerms fun m => lamE (Nat.add (Nat.mul 14 k) m))).2 from rfl,
      gram_sv _ y (hE k (Finset.mem_range.1 hk))]
  have hup : (bD : ℝ) * (upperM y * (1 - boundaryNormPolynomial y)) =
      (cU : ℝ) * (sv nuL (mq y) * sv l1U.2 (mq y)) := by
    rw [sv_nuL, show (l1U.2 : List Ent) = (stage sp1 (gramTerms lamU)).2 from rfl, hgU, upperM,
      gram_part bDu ((cU : ℝ) / bD) 4 (by norm_num [bDu]) (by norm_num [bD, cU, bDu])]
    field_simp; norm_num [bD]; ring
  have hlo : (bD : ℝ) * (lowerM y * (boundaryNormPolynomial y - 3620 / 3721)) =
      (cL : ℝ) * (sv nlL (mq y) * sv l1L.2 (mq y)) := by
    rw [sv_nlL, show (l1L.2 : List Ent) = (stage sp1 (gramTerms lamL)).2 from rfl, hgL, lowerM,
      gram_part bDu ((cL : ℝ) / bD) 14884 (by norm_num [bDu]) (by norm_num [bD, cL, bDu])]
    field_simp; norm_num [bD]; ring
  rw [hsv, l2Terms]
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, mkL_eq, List.map_map, lsum_range,
    Function.comp]
  rw [Finset.sum_congr rfl hgE, ← edge_part, ← hup, ← hlo, ← free_part, sv_oneL, residualM]
  ring

/-! ## The residual bound -/

theorem abs_le_max_of {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : |b| ≤ max |a| |c| := by
  rcases le_total 0 b with h | h
  · exact le_max_of_le_right (by rw [abs_of_nonneg h]; exact h2.trans (le_abs_self c))
  · exact le_max_of_le_left (by rw [abs_of_nonpos h]; exact (neg_le_neg h1).trans (neg_le_abs a))

theorem linB_eq (q p : ℕ) (e : Ent) : (linB q p e : ℝ) = |(q : ℝ) * smv e.2.1 + p * smv e.2.2| := by
  obtain ⟨i, ⟨su, mu⟩, ⟨sv, mv⟩⟩ := e
  have hd : ∀ a b : ℕ, (((a - b) + (b - a) : ℕ) : ℝ) = |(a : ℝ) - b| := by
    intro a b
    rcases le_total a b with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 h))]; ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
  have hnn : (0 : ℝ) ≤ q * mu + p * mv := by positivity
  cases su <;> cases sv
  · show ((Nat.add (Nat.mul q mu) (Nat.mul p mv) : ℕ) : ℝ) = _
    simp only [smv, nadd, nmul, Bool.false_eq_true, if_false]; push_cast; rw [abs_of_nonneg hnn]
  · show ((Nat.add (Nat.sub (Nat.mul q mu) (Nat.mul p mv)) (Nat.sub (Nat.mul p mv) (Nat.mul q mu)) : ℕ) : ℝ) = _
    simp only [smv, nadd, nsub, nmul, Bool.false_eq_true, if_false, if_true]
    rw [hd]; push_cast; congr 1; ring
  · show ((Nat.add (Nat.sub (Nat.mul q mu) (Nat.mul p mv)) (Nat.sub (Nat.mul p mv) (Nat.mul q mu)) : ℕ) : ℝ) = _
    simp only [smv, nadd, nsub, nmul, Bool.false_eq_true, if_false, if_true]
    rw [hd, ← abs_neg]; push_cast; congr 1; ring
  · show ((Nat.add (Nat.mul q mu) (Nat.mul p mv) : ℕ) : ℝ) = _
    simp only [smv, nadd, nmul, if_true]; push_cast
    rw [show (q : ℝ) * -(mu : ℝ) + p * -(mv : ℝ) = -((q : ℝ) * mu + p * mv) by ring, abs_neg, abs_of_nonneg hnn]

theorem sqrt2_bracket : (sqL : ℝ) / sqQ ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (sqU : ℝ) / sqQ := by
  have hq : (0 : ℝ) < sqQ := by norm_num [sqQ]
  constructor
  · rw [Real.le_sqrt (by positivity) (by norm_num), div_pow, div_le_iff₀ (by positivity)]
    norm_num [sqL, sqQ]
  · rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
    norm_num [sqU, sqQ]

theorem abs_κ_le (e : Ent) : |κ (ev e)| ≤ (maxN (linB sqQ sqL e) (linB sqQ sqU e) : ℝ) / sqQ := by
  have hq : (0 : ℝ) < sqQ := by norm_num [sqQ]
  obtain ⟨hL, hU⟩ := sqrt2_bracket
  rw [maxN_eq, Nat.cast_max, linB_eq, linB_eq, κ_ev, le_div_iff₀ hq]
  set u : ℝ := ((smv e.2.1 : ℤ) : ℝ)
  set v : ℝ := ((smv e.2.2 : ℤ) : ℝ)
  have hL' : (sqL : ℝ) ≤ sqQ * Real.sqrt 2 := by rw [div_le_iff₀ hq] at hL; linarith
  have hU' : sqQ * Real.sqrt 2 ≤ (sqU : ℝ) := by rw [le_div_iff₀ hq] at hU; linarith
  have key : |sqQ * u + sqQ * Real.sqrt 2 * v| ≤ max |sqQ * u + sqL * v| |sqQ * u + sqU * v| := by
    rcases le_total 0 v with hv | hv
    · exact abs_le_max_of (by nlinarith) (by nlinarith)
    · rw [max_comm]; exact abs_le_max_of (by nlinarith) (by nlinarith)
  calc |u + v * Real.sqrt 2| * sqQ = |sqQ * u + sqQ * Real.sqrt 2 * v| := by
        rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq]; congr 1; ring
    _ ≤ _ := key

theorem bndSum_eq : ∀ l : List Ent, bndSum l = (l.map fun e => maxN (linB sqQ sqL e) (linB sqQ sqU e)).sum
  | [] => rfl
  | e :: l => by
    show Nat.add (maxN (linB sqQ sqL e) (linB sqQ sqU e)) (bndSum l) = _
    rw [bndSum_eq l]; simp [nadd]

theorem abs_sv_le (y : Fin 13 → ℝ) (hy : ∀ j, |y j| ≤ 1) (l : List Ent) :
    |sv l (M4 y)| ≤ (bndSum l : ℝ) / sqQ := by
  rw [sv, bndSum_eq, Nat.cast_list_sum, List.map_map, lsum_div]
  refine (abs_lsum_le_r _ _).trans (List.sum_le_sum (fun e _ => ?_))
  rw [abs_mul]
  calc |κ (ev e)| * |M4 y e.1| ≤ |κ (ev e)| * 1 := by gcongr; exact abs_M4_le y hy _
    _ ≤ _ := by rw [mul_one]; exact abs_κ_le e

theorem residual_small (y : Fin 13 → ℝ) (hy : ∀ j, |y j| ≤ 1) : |residualM y| < 1 := by
  have hid := residual_identity y
  have hbD : (0 : ℝ) < bD := by norm_num [bD]
  have hq : (0 : ℝ) < sqQ := by norm_num [sqQ]
  have hb : (bndSum l2.2 : ℝ) < sqQ * bD := by exact_mod_cast checks.2.2.2.2
  have h2 : |sv l2.2 (M4 y)| < bD := by
    calc _ ≤ (bndSum l2.2 : ℝ) / sqQ := abs_sv_le y hy l2.2
      _ < bD := by rw [div_lt_iff₀ hq]; linarith
  have h3 : residualM y = -sv l2.2 (M4 y) / bD := by
    field_simp; linarith
  rw [h3, abs_div, abs_neg, abs_of_pos hbD, div_lt_one hbD]
  exact h2

/-- **The boundary SOS exclusion**, compact proof: the same statement as
`Blueprint.Thomson.Tail.Implementation.boundary_sos_infeasible`. -/
theorem boundary_sos_infeasible_compact : BoundarySOSInfeasible := by
  apply boundary_infeasible_of_bounded_residual freeM upperM lowerM edgeM residualM
  · intro y; unfold freeM; exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  · intro y; unfold upperM; exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  · intro y; unfold lowerM; exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  · intro e y; unfold edgeM edgeK; exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  · intro y; unfold residualM; ring
  · exact residual_small

#print axioms boundary_sos_infeasible_compact

end ThomsonCompact.TailC.Boundary

end

-- ===================== AllS.Units.N_FI.N_congruence.N_upper_frame =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

def standardFrame : Fin 3 → Point := ![!₂[1,0,0],!₂[0,1,0],!₂[0,0,1]]

def SquareRealization.frame {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y) : Fin 3 → Point :=
  fun i => S.isometry (standardFrame i)





























theorem SquareRealization.center_inner {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y)
    (ha : 0 ≤ a) (i : Fin 8) (hi : i ∈ S.labels) : inner ℝ S.center (Y i)=a := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  rw [S.points,center,S.isometry.inner_map_map]
  fin_cases j <;> rw [PiLp.inner_apply] <;>
    norm_num [X,Fin.sum_univ_succ,← pow_two,Real.sq_sqrt ha]
  all_goals change √a*√a=a
  all_goals nlinarith [Real.sq_sqrt ha]



end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_congruence.N_lower_diagonals =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

theorem lower_axis_coordinate (a z : ℝ) (ha : a < 1)
    (hz : √(1-a)*z-a=contacts a 2 ∨ √(1-a)*z-a=contacts a 3) :
    z=√(1-a)/√2 ∨ z= -(√(1-a)/√2) := by
  have hr := Real.sqrt_pos.mpr (show 0 < 1-a by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ 1-a by linarith)
  have he : √(1-a)*(√(1-a)/√2)=(1-a)/√2 := by rw [← mul_div_assoc,← pow_two,hs]
  rcases hz with hz | hz
  · left
    apply mul_left_cancel₀ hr.ne'
    change √(1-a)*z-a= -a+(1-a)/√2 at hz
    linarith
  · right
    apply mul_left_cancel₀ hr.ne'
    change √(1-a)*z-a= -a-(1-a)/√2 at hz
    rw [mul_neg]
    linarith

theorem upper_axis_dot (a : ℝ) (y : Point) :
    inner ℝ (X a 0) y=√(1-a)*y 0+√a*y 2 ∧
      inner ℝ (X a 1) y=√(1-a)*y 1+√a*y 2 := by
  constructor <;> rw [PiLp.inner_apply] <;>
    norm_num [X,Fin.sum_univ_succ] <;> ring

theorem congruence_lower_diagonals {a : ℝ} {Y : Fin 8 → Point} (ha : physical a)
    (S T : SquareRealization a Y) (hcent : T.center= -S.center)
    (hcross : ∀ i ∈ S.labels, ∀ j ∈ T.labels,
      inner ℝ (Y i) (Y j)=contacts a 2 ∨ inner ℝ (Y i) (Y j)=contacts a 3)
    (j : Fin 8) (hj : j ∈ T.labels) :
    let y := S.isometry.symm (Y j)
    y 2= -√a ∧ (y 0=√(1-a)/√2 ∨ y 0= -(√(1-a)/√2)) ∧
      (y 1=√(1-a)/√2 ∨ y 1= -(√(1-a)/√2)) := by
  let y := S.isometry.symm (Y j)
  have haI := physical_mem_Ioo a ha
  have hc := T.center_inner haI.1.le j hj
  rw [hcent,inner_neg_left] at hc
  have he : inner ℝ S.center (Y j)=√a*y 2 := by
    change inner ℝ (S.isometry (!₂[0,0,√a])) (Y j)=_
    calc
      _ = inner ℝ (S.isometry (!₂[0,0,√a])) (S.isometry y) := by dsimp [y]; rw [S.isometry.apply_symm_apply]
      _ = _ := by rw [S.isometry.inner_map_map,PiLp.inner_apply]; norm_num [Fin.sum_univ_succ]; ring
  have hy2 : y 2= -√a := by
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr haI.1).ne'
    nlinarith [Real.sq_sqrt haI.1.le]
  have he2 : √a*y 2= -a := by linarith
  have haxes (k : Fin 4) : inner ℝ (Y (S.label k)) (Y j)=inner ℝ (X a (Fin.castAdd 4 k)) y := by
    rw [S.points]
    calc
      _ = inner ℝ (S.isometry (X a (Fin.castAdd 4 k))) (S.isometry y) := by dsimp [y]; rw [S.isometry.apply_symm_apply]
      _ = _ := S.isometry.inner_map_map _ _
  have hm (k : Fin 4) : S.label k ∈ S.labels := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  have h0 := hcross _ (hm 0) j hj
  have h1 := hcross _ (hm 1) j hj
  rw [haxes 0] at h0
  rw [haxes 1] at h1
  change inner ℝ (X a 0) y=contacts a 2 ∨ inner ℝ (X a 0) y=contacts a 3 at h0
  change inner ℝ (X a 1) y=contacts a 2 ∨ inner ℝ (X a 1) y=contacts a 3 at h1
  rw [(upper_axis_dot a y).1,he2] at h0
  rw [(upper_axis_dot a y).2,he2] at h1
  exact ⟨hy2,lower_axis_coordinate a (y 0) haI.2 h0,lower_axis_coordinate a (y 1) haI.2 h1⟩

#check congruence_lower_diagonals
#print axioms congruence_lower_diagonals
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_congruence.N_relabel =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem congruence_relabel (a : ℝ) (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (U : Point ≃ₗᵢ[ℝ] Point) (hc : ∀ i, ∃ j, Y i=U (X a j)) : Congruent Y (X a) := by
  choose f hf using hc
  have hi : Function.Injective f := by
    intro i j hij
    apply hY.2
    rw [hf i,hf j,hij]
  exact ⟨U,Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,hf⟩

#check congruence_relabel
#print axioms congruence_relabel
end Blueprint.Thomson.Finite
end
end
