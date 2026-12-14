import AllS.Units.N_GI.N_product_gauge.All
import AllS.Units.N_GI.N_boundary_basis.All
import AllS.Units.N_GI.N_matching_delete.All
import MathPart
import AllS.Units.N_GI.N_contact_taylor.All
import Blueprint.All
import AllS.Units.N_GI.N_weighted_two_value.All
import AllS.Units.N_GI.N_minimizer_exists.All
import AllS.Units.N_GI.N_contact_spectrum.All
import Mathlib.Analysis.Convex.Jensen

/-! Amalgamation (`tools/pilot/merge.py`) of 55 modules, in this order:
  AllS.Units.N_GI.N_boundary_annulus.N_product_equation
  AllS.Units.N_GI.N_boundary_annulus.N_lower
  AllS.Units.N_GI.N_boundary_annulus.N_sum_squares
  AllS.Units.N_GI.N_boundary_annulus.N_product_second_order
  AllS.Units.N_GI.N_boundary_annulus.N_upper
  AllS.Units.N_GI.N_boundary_annulus.N_weighted_coordinates
  AllS.Units.N_GI.N_boundary_polynomials.N_assemble
  AllS.Units.N_GI.N_stationary_chart.N_sphere_stationarity
  AllS.Units.N_GI.N_stationary_chart.N_chart_curve
  AllS.Units.N_GI.N_pair_hessian.N_chart_second
  AllS.Units.N_GI.N_pair_hessian.N_chart_bounds
  AllS.Units.N_GI.N_pair_hessian.N_pair_second
  AllS.Units.N_GI.N_pair_hessian.N_pair_upper_formula
  AllS.Units.N_GI.N_pair_hessian.N_pair_eight_thirds
  AllS.Units.N_GI.N_pair_hessian.N_assemble
  AllS.Units.N_GI.N_contact_weights.N_jensen
  AllS.Units.N_GI.N_trial_ceiling.N_trial_in_range
  AllS.Units.N_GI.N_trial_ceiling.N_scalar_log
  AllS.Units.N_GI.N_trial_ceiling.N_contact_trial
  AllS.Units.N_GI.N_contact_weights.N_scalar_bounds
  AllS.Units.N_GI.N_contact_weights.N_jensen_surplus
  AllS.Units.N_GI.N_contact_weights.N_linear_upper
  AllS.Units.N_GI.N_contact_weights.N_linear_lower
  AllS.Units.N_GI.N_contact_weights.N_hessian_weight
  AllS.Units.N_GI.N_contact_weights.N_log_error
  AllS.Units.N_GI.N_stationary_chart.N_chart_zero
  AllS.Units.N_GI.N_stationary_chart.N_assemble
  AllS.Units.N_GI.N_trial_ceiling.N_noncontact_trial
  AllS.Units.N_GI.N_trial_ceiling.N_family_minimum
  AllS.Units.N_GI.N_trial_ceiling.N_global_minimum_ceiling
  AllS.Units.N_GI.N_trial_ceiling.N_assemble
  AllS.Units.N_FI.N_potential_jets.N_tower
  AllS.Units.N_FI.N_newton_hermite.N_power_jets
  AllS.Units.N_FI.N_newton_hermite.N_basis_jet
  AllS.Units.N_FI.N_newton_hermite.N_divided_difference_monomials
  AllS.Units.N_FI.N_newton_hermite.N_polynomial_newton
  AllS.Units.N_FI.N_newton_hermite.N_stage_invariant
  AllS.Units.N_FI.N_newton_hermite.N_confluent_bridge
  AllS.Units.N_FI.N_newton_hermite.N_zero_jets_divisible
  AllS.Units.N_FI.N_newton_hermite.N_unique
  AllS.Units.N_FI.N_sympoly.N_elementary_bridge
  AllS.Units.N_FI.N_sympoly.N_monomial_grade
  AllS.Units.N_FI.N_sympoly.N_component_commutation
  AllS.Units.N_FI.N_sympoly.N_bounded_inverse
  AllS.Units.N_FI.N_sympoly.N_finite_equivalence
  AllS.Units.N_FI.N_sympoly.N_reynolds_coefficient
  AllS.Units.N_FI.N_contact_interpolation.N_orbit_sigma
  AllS.Units.N_FI.N_contact_interpolation.N_standard_rank
  AllS.Units.N_FI.N_contact_interpolation.N_scalar_lagrange
  AllS.Units.N_FI.N_contact_interpolation.N_standard_interpolant
  AllS.Units.N_FI.N_moment_kernels.N_canonical_QSR
  AllS.Units.N_FI.N_contact_interpolation.N_trivial_sign_parts
  AllS.Units.N_FI.N_kernels.N_named_features
  AllS.Units.N_FI.N_kernels.N_parity_nodes
  AllS.Units.N_FI.N_kernels.N_standard_metric
-/

-- ===================== AllS.Units.N_GI.N_boundary_annulus.N_product_equation =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def gnomonicCoordinates (Y : Fin 8 → Point) : TangentCoordinates := inverseCoordinates (gnomonicTangent Y)
def gnomonicSquareSum (Y : Fin 8 → Point) : ℝ := ∑i,‖gnomonicTangent Y i‖^2

theorem gnomonicCoordinates_tangent (Y : Fin 8 → Point) (hal : IsProductAligned Y)
    (hp : 0<productGauge Y) (i : Fin 8) : tangentVector (gnomonicCoordinates Y) i=gnomonicTangent Y i := by
  rw [gnomonicCoordinates,inverseCoordinates_tangent]
  have h := (product_slice_positive_factors Y hal hp i).2
  simpa [SquareAntiprismVerification.inverseSphereChart,real_inner_comm,h]

theorem gnomonicCoordinates_mem_slice (Y : Fin 8 → Point) (hal : IsProductAligned Y)
    (hp : 0<productGauge Y) : gnomonicCoordinates Y∈rotationSlice :=
  inverseCoordinates_mem_rotationSlice _ (product_slice_slice_stationarity Y hal hp)

theorem gnomonicCoordinates_norm_sq (Y : Fin 8 → Point) (hal : IsProductAligned Y)
    (hp : 0<productGauge Y) : ‖gnomonicCoordinates Y‖^2=gnomonicSquareSum Y := by
  rw [←tangentVector_sum_norm_sq]
  simp only [gnomonicCoordinates_tangent Y hal hp,gnomonicSquareSum]

theorem boundary_annulus_product_equation (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hal : IsProductAligned Y) (hg : productGauge Y=239/250) :
    (Finset.univ.prod (fun i : Fin 8 => 1+‖gnomonicTangent Y i‖^2))=(250/239:ℝ)^2 ∧
    ∀i,‖gnomonicTangent Y i‖^2≤(1-√2/8)*gnomonicSquareSum Y := by
  have hp : 0<productGauge Y := by rw [hg]; norm_num
  have hfac : productGauge Y=Finset.univ.prod (fun i : Fin 8 => productFactor Y i) := by
    rw [productGauge_aligned_value Y hal]
    apply Finset.prod_congr rfl
    intro i _
    exact max_eq_left (product_slice_positive_factors Y hal hp i).1.le
  have hs (i : Fin 8) : (1+‖gnomonicTangent Y i‖^2)*(productFactor Y i)^2=1 := by
    rw [(gnomonic_inverse Y hY i (product_slice_positive_factors Y hal hp i).1).1]
    have hn : √(1+‖gnomonicTangent Y i‖^2)≠0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp
    exact (Real.sq_sqrt (by positivity)).symm
  have hprod : (Finset.univ.prod (fun i : Fin 8 => 1+‖gnomonicTangent Y i‖^2))*(productGauge Y)^2=1 := by
    rw [hfac,←Finset.prod_pow,←Finset.prod_mul_distrib]
    simp only [hs,Finset.prod_const_one]
  constructor
  · rw [hg] at hprod
    nlinarith [hprod]
  · intro i
    have h := slice_point_bound_assemble (gnomonicCoordinates Y) (gnomonicCoordinates_mem_slice Y hal hp) i
    simpa only [gnomonicCoordinates_tangent Y hal hp,gnomonicSquareSum] using h

#print axioms boundary_annulus_product_equation
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_annulus.N_lower =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem eight_product_le_mean (u : Fin 8 → ℝ) (hu : ∀i,0≤u i) :
    (Finset.univ.prod (fun i : Fin 8 => 1+u i))≤(1+(∑i,u i)/8)^8 := by
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin 8 => (1:ℝ))
    (fun i=>1+u i) (by intros; norm_num) (by norm_num) (fun i _=>by linarith [hu i])
  have hn : 0≤Finset.univ.prod (fun i : Fin 8 => 1+u i) := Finset.prod_nonneg (fun i _=>by linarith [hu i])
  have he : ((Finset.univ.prod (fun i : Fin 8 => 1+u i))^(1/8:ℝ))^8=Finset.univ.prod (fun i : Fin 8 => 1+u i) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn]
    norm_num
  norm_num [Finset.sum_add_distrib] at h
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hn _) h 8
  rw [he] at hp
  calc
    _ ≤ ((8+(∑i,u i))/8)^8 := hp
    _ = _ := by congr 1; ring

theorem boundary_annulus_lower_scalar (u : Fin 8 → ℝ) (hu : ∀i,0≤u i)
    (he : (Finset.univ.prod (fun i : Fin 8 => 1+u i))=(250/239:ℝ)^2) : 181/2000<∑i,u i := by
  have h := eight_product_le_mean u hu
  rw [he] at h
  by_contra hn
  have hsum : ∑i,u i≤181/2000 := le_of_not_gt hn
  have hpos : 0≤1+(∑i,u i)/8 := by
    have hs : 0≤∑i,u i := Finset.sum_nonneg (fun i _=>hu i)
    linarith
  have hp := pow_le_pow_left₀ hpos (show 1+(∑i,u i)/8≤1+181/16000 by linarith) 8
  have hr : (1+181/16000:ℝ)^8<(250/239:ℝ)^2 := by norm_num
  linarith

theorem boundary_annulus_lower (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hal : IsProductAligned Y) (hg : productGauge Y=239/250) : 181/2000<gnomonicSquareSum Y :=
  boundary_annulus_lower_scalar (fun i=>‖gnomonicTangent Y i‖^2) (fun _=>sq_nonneg _)
    (boundary_annulus_product_equation Y hY hal hg).1

#print axioms boundary_annulus_lower
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_annulus.N_sum_squares =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem capped_sum_squares {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) (κ : ℝ)
    (hu : ∀i∈s,0≤u i) (hk : 1/2≤κ) (hcap : ∀i∈s,u i≤κ*(∑j∈s,u j)) :
    (∑i∈s,(u i)^2)≤(κ^2+(1-κ)^2)*(∑i∈s,u i)^2 := by
  let S : ℝ := ∑i∈s,u i
  have hS : 0≤S := Finset.sum_nonneg hu
  by_cases hsmall : ∀i∈s,u i≤S/2
  · have hb : (∑i∈s,(u i)^2)≤(S/2)*S := by
      calc
        _ ≤ ∑i∈s,(S/2)*u i := Finset.sum_le_sum (fun i hi=>by nlinarith [hu i hi,hsmall i hi])
        _ = _ := by rw [←Finset.mul_sum]
    have hc : 1/2≤κ^2+(1-κ)^2 := by nlinarith [sq_nonneg (κ-1/2)]
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg S)
    dsimp [S] at *
    nlinarith [hb,hm]
  · push_neg at hsmall
    obtain ⟨i,hi,hM⟩ := hsmall
    have herase : ∑j∈s.erase i,u j=S-u i := by
      have he := Finset.sum_erase_add s u hi
      dsimp [S]
      linarith
    have hqerase : ∑j∈s.erase i,(u j)^2=(∑j∈s,(u j)^2)-(u i)^2 := by
      have he := Finset.sum_erase_add s (fun j=>(u j)^2) hi
      linarith
    have hrest := Finset.sum_sq_le_sq_sum_of_nonneg (s:=s.erase i) (f:=u)
      (fun j hj=>hu j (Finset.mem_of_mem_erase hj))
    rw [herase,hqerase] at hrest
    have hb : u i≤κ*S := hcap i hi
    have hprod := mul_nonneg (sub_nonneg.mpr hb)
      (show 0≤κ*S+u i-S by nlinarith [mul_nonneg (by linarith : 0≤κ-1/2) hS])
    change (∑j∈s,(u j)^2)≤(κ^2+(1-κ)^2)*S^2
    nlinarith [hrest,hprod]

theorem boundary_annulus_sum_squares (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hal : IsProductAligned Y) (hg : productGauge Y=239/250) :
    (∑i,‖gnomonicTangent Y i‖^4)≤
      ((1-√2/8)^2+(√2/8)^2)*(gnomonicSquareSum Y)^2 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hk : (1/2:ℝ)≤1-√2/8 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have h := capped_sum_squares Finset.univ (fun i=>‖gnomonicTangent Y i‖^2) (1-√2/8)
    (fun _ _=>sq_nonneg _) hk (fun i _=>(boundary_annulus_product_equation Y hY hal hg).2 i)
  simpa only [←pow_mul,show 2*2=4 from rfl,sub_sub_cancel,gnomonicSquareSum] using h

#print axioms boundary_annulus_sum_squares
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_annulus.N_product_second_order =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem product_one_add_second_order {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → ℝ) (hu : ∀i∈s,0≤u i) :
    1+(∑i∈s,u i)+((∑i∈s,u i)^2-(∑i∈s,(u i)^2))/2≤ s.prod (fun i=>1+u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hua : 0≤u a := hu a (Finset.mem_insert_self _ _)
    have hus : ∀i∈s,0≤u i := fun i hi=>hu i (Finset.mem_insert_of_mem hi)
    have hi := ih hus
    have hq := Finset.sum_sq_le_sq_sum_of_nonneg hus
    have hm := mul_le_mul_of_nonneg_left hi (by linarith : 0≤1+u a)
    have hrem := mul_nonneg hua (sub_nonneg.mpr hq)
    simp only [Finset.sum_insert ha,Finset.prod_insert ha]
    nlinarith [hm,hrem]

#print axioms product_one_add_second_order
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_annulus.N_upper =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_cap_coefficient : (23/160:ℝ)<(1-√2/8)*(√2/8) := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hlo : (7/5:ℝ)<√2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  nlinarith [hs,hlo]

theorem boundary_annulus_upper_scalar (u : Fin 8 → ℝ) (hu : ∀i,0≤u i)
    (he : Finset.univ.prod (fun i=>1+u i)=(250/239:ℝ)^2)
    (hss : (∑i,(u i)^2)≤((1-√2/8)^2+(√2/8)^2)*(∑i,u i)^2) :
    (∑i,u i)<boundaryRho^2 := by
  have h2 := product_one_add_second_order Finset.univ u (fun i _=>hu i)
  rw [he] at h2
  have hb : 1+(∑i,u i)+(1-√2/8)*(√2/8)*(∑i,u i)^2≤(250/239:ℝ)^2 := by
    nlinarith [hss,h2]
  have hS : 0≤∑i,u i := Finset.sum_nonneg (fun i _=>hu i)
  have hcoef := mul_le_mul_of_nonneg_right boundary_cap_coefficient.le (sq_nonneg (∑i,u i))
  have hrel : 1+(∑i,u i)+(23/160)*(∑i,u i)^2≤(250/239:ℝ)^2 := by linarith
  by_contra hn
  have hge : boundaryRho^2≤∑i,u i := le_of_not_gt hn
  have hsq : (boundaryRho^2)^2≤(∑i,u i)^2 := by nlinarith [sq_nonneg (∑i,u i-boundaryRho^2)]
  have hr : (250/239:ℝ)^2<1+boundaryRho^2+(23/160)*(boundaryRho^2)^2 := by norm_num [boundaryRho]
  nlinarith [hrel,hge,hsq,hr]

theorem boundary_annulus_upper (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hal : IsProductAligned Y) (hg : productGauge Y=239/250) : gnomonicSquareSum Y<boundaryRho^2 := by
  have hss := boundary_annulus_sum_squares Y hY hal hg
  apply boundary_annulus_upper_scalar (fun i=>‖gnomonicTangent Y i‖^2) (fun _=>sq_nonneg _)
    (boundary_annulus_product_equation Y hY hal hg).1
  simpa only [←pow_mul,show 2*2=4 from rfl,gnomonicSquareSum] using hss

#print axioms boundary_annulus_upper
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_annulus.N_weighted_coordinates =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_annulus_weighted_coordinates (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hal : IsProductAligned Y) (hg : productGauge Y=239/250) :
    ∃y : Fin 13 → ℝ,(∀i,gnomonicTangent Y i=boundaryDisplacement y i) ∧
      3620/3721≤(∑j,boundaryDiagonal j*(y j)^2) ∧ (∑j,boundaryDiagonal j*(y j)^2)≤1 := by
  have hp : 0<productGauge Y := by rw [hg]; norm_num
  have hρ : 0<boundaryRho := by norm_num [boundaryRho]
  have hq := gnomonicCoordinates_mem_slice Y hal hp
  obtain ⟨y,hy⟩ := boundarySynthesis_surjective (boundaryRho⁻¹ • gnomonicCoordinates Y)
    (rotationSlice.smul_mem _ hq)
  have he : boundaryRho • boundarySynthesis y=gnomonicCoordinates Y := by
    rw [hy,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]
  have hn : gnomonicSquareSum Y=boundaryRho^2*(∑j,boundaryDiagonal j*(y j)^2) := by
    rw [←gnomonicCoordinates_norm_sq Y hal hp,←he,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,
      mul_pow,boundarySynthesis_norm_sq]
  refine ⟨y,?_,?_,?_⟩
  · intro i
    rw [←gnomonicCoordinates_tangent Y hal hp i,←he,tangentVector_smul]
    rfl
  · have hlo := boundary_annulus_lower Y hY hal hg
    rw [hn] at hlo
    norm_num [boundaryRho] at hlo
    linarith
  · have hup := boundary_annulus_upper Y hY hal hg
    rw [hn] at hup
    norm_num [boundaryRho] at hup
    linarith

#print axioms boundary_annulus_weighted_coordinates
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_polynomials.N_assemble =====================
section


noncomputable section
open Real
open SquareAntiprismVerification (packingMaxInner packingMaxInner_le_iff)
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_polynomials_assemble (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hg : productGauge Y=239/250) (hm : packingMaxInner Y≤packingHeight+33/2000) :
    ∃y : Fin 13 → ℝ,
      3620/3721≤(∑j,boundaryDiagonal j*(y j)^2) ∧ (∑j,boundaryDiagonal j*(y j)^2)≤1 ∧
      ∀e : ContactIndex,0≤boundaryContactPolynomial e y := by
  obtain ⟨U,σ,hZ,hal,hgZ,_⟩ := product_alignment_exists Y hY
  let Z : Fin 8 → Point := fun i=>U (Y (σ i))
  have hmZ : packingMaxInner Z≤packingHeight+33/2000 := by
    apply (packingMaxInner_le_iff Z _).mpr
    intro i j hij
    have h := (packingMaxInner_le_iff Y _).mp hm (σ i) (σ j) (σ.injective.ne hij)
    simpa [Z,U.inner_map_map] using h
  have hgZ : productGauge Z=239/250 := hgZ.trans hg
  obtain ⟨y,hy,hlo,hup⟩ := boundary_annulus_weighted_coordinates Z hZ hal hgZ
  exact ⟨y,hlo,hup,boundary_polynomials_physical_inequalities Z hZ hal hgZ hmZ y hy⟩

#print axioms boundary_polynomials_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_stationary_chart.N_sphere_stationarity =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem stationary_chart_sphere_stationarity (p a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hF : F (2*p) a=0) : Stationary p (X a) ∧
      ∀ Y : Fin 8 → Point, Thomson.Congruent Y (X a) → Stationary p Y := by
  constructor
  · intro γ hγ0 hd hu
    have h := SquareAntiprismVerification.antiprism_curve_stationary p a ha hF γ
      (hγ0.trans (Blueprint.antiprism_coordinates a).symm) hd hu
    simpa only [squaredEnergy_eq_upstream] using h
  · intro Y hcong γ hγ0 hd hu
    have hc : SquareAntiprismVerification.Congruent (γ 0) (SquareAntiprismVerification.X a) := by
      rw [hγ0,Blueprint.antiprism_coordinates]
      exact (upstream_bridge_congruence Y (X a)).2.mp hcong
    have h := SquareAntiprismVerification.congruent_curve_stationary p a ha hF γ hc hd hu
    simpa only [squaredEnergy_eq_upstream] using h

#check stationary_chart_sphere_stationarity
#print axioms stationary_chart_sphere_stationarity
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_stationary_chart.N_chart_curve =====================
section


noncomputable section
open Filter
namespace Blueprint.Thomson.Tail.Implementation

theorem chart_line_tangent (q ξ : TangentCoordinates) (i : Fin 8) (t : ℝ) :
    tangentVector (q+t • ξ) i=tangentVector q i+t • tangentVector ξ i := by
  rw [tangentVector_add,tangentVector_smul]

theorem chart_line_differentiable (q ξ : TangentCoordinates) (hq : ‖q‖ < 1) (i : Fin 8) :
    DifferentiableAt ℝ (fun t : ℝ => orthographicChart (q+t • ξ) i) 0 := by
  have ht : DifferentiableAt ℝ (fun t : ℝ => tangentVector (q+t • ξ) i) 0 := by
    simp only [chart_line_tangent]
    fun_prop
  have hbase : 0 < 1-‖tangentVector q i‖^2 := by
    have hl := (tangentVector_norm_le q i).trans_lt hq
    nlinarith [norm_nonneg (tangentVector q i)]
  have hs : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (1-‖tangentVector (q+t • ξ) i‖^2)) 0 := by
    apply ((differentiableAt_const (1:ℝ)).sub (ht.norm_sq ℝ)).sqrt
    simpa using hbase.ne'
  exact (hs.smul_const (packingReference i)).add ht

theorem chart_line_unit_eventually (q ξ : TangentCoordinates) (hq : ‖q‖ < 1) :
    ∀ᶠ t in nhds (0:ℝ), ∀ i, ‖orthographicChart (q+t • ξ) i‖=1 := by
  have hc : ContinuousAt (fun t : ℝ => ‖q+t • ξ‖) 0 := by fun_prop
  have hh : ‖q+(0:ℝ) • ξ‖ < 1 := by simpa using hq
  have he := hc.eventually (isOpen_Iio.mem_nhds hh)
  filter_upwards [he] with t ht
  exact nearest_chart_chart_unit _ ht

theorem stationary_chart_chart_curve (p a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (q ξ : TangentCoordinates) (hq : ‖q‖ < 1)
    (hc : Thomson.Congruent (orthographicChart q) (X a)) :
    (∀ i, DifferentiableAt ℝ (fun t : ℝ => orthographicChart (q+t • ξ) i) 0) ∧
    (∀ᶠ t in nhds (0:ℝ), ∀ i, ‖orthographicChart (q+t • ξ) i‖=1) ∧
    IsConfiguration (orthographicChart q) := by
  refine ⟨chart_line_differentiable q ξ hq,chart_line_unit_eventually q ξ hq,?_⟩
  obtain ⟨U,σ,h⟩ := hc
  have hX := Blueprint.antiprism_is_configuration a ha
  constructor
  · intro i
    rw [h i,U.norm_map,hX.1]
  · intro i j he
    rw [h i,h j] at he
    exact σ.injective (hX.2 (U.injective he))

#check stationary_chart_chart_curve
#print axioms stationary_chart_chart_curve
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_pair_hessian.N_chart_second =====================
section


noncomputable section
open Real Filter
namespace Blueprint.Thomson.Tail.Implementation

def chartSecondCoefficient (q ξ : TangentCoordinates) (i : Fin 8) : ℝ :=
  ‖tangentVector ξ i‖^2/chartRoot q i+
    (inner ℝ (tangentVector q i) (tangentVector ξ i))^2/(chartRoot q i)^3
def chartSecond (q ξ : TangentCoordinates) (i : Fin 8) : Point :=
  -chartSecondCoefficient q ξ i • packingReference i

theorem chart_line_hasDerivAt (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i : Fin 8) :
    HasDerivAt (fun t : ℝ=>orthographicChart (q+t • ξ) i) (chartDerivative q i ξ) 0 := by
  have hline : HasDerivAt (fun t : ℝ=>q+t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add q
  have hc : HasFDerivAt (fun z=>orthographicChart z i) (chartDerivative q i) (q+(0:ℝ) • ξ) := by
    simpa using derivative_stability_chart_derivative q hq i
  exact hc.comp_hasDerivAt 0 hline

theorem chartRoot_line_hasDerivAt (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i : Fin 8) :
    HasDerivAt (fun t : ℝ=>chartRoot (q+t • ξ) i)
      (-inner ℝ (tangentVector q i) (tangentVector ξ i)/chartRoot q i) 0 := by
  have ht : HasDerivAt (fun t : ℝ=>tangentVector (q+t • ξ) i) (tangentVector ξ i) 0 := by
    simpa only [chart_line_tangent,zero_smul,add_zero,id_eq,one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const (tangentVector ξ i)).const_add (tangentVector q i)
  have hb : 0<1-‖tangentVector q i‖^2 := by
    have hn := (tangentVector_norm_le q i).trans_lt hq
    nlinarith [norm_nonneg (tangentVector q i)]
  have h := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ht.norm_sq).sqrt (by simpa using hb.ne')
  have hh : HasDerivAt (fun t : ℝ=>chartRoot (q+t • ξ) i)
      ((-2*inner ℝ (tangentVector q i) (tangentVector ξ i))/(2*chartRoot q i)) 0 := by
    simpa [chartRoot] using h
  convert hh using 1 <;> ring

theorem pair_hessian_chart_second (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i : Fin 8) :
    HasDerivAt (fun t : ℝ=>chartDerivative (q+t • ξ) i ξ) (chartSecond q ξ i) 0 := by
  have hs := lt_of_lt_of_le (chartRoot_bounds q hq i).1 (chartRoot_bounds q hq i).2.1
  have ht : HasDerivAt (fun t : ℝ=>tangentVector (q+t • ξ) i) (tangentVector ξ i) 0 := by
    simpa only [chart_line_tangent,zero_smul,add_zero,id_eq,one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const (tangentVector ξ i)).const_add (tangentVector q i)
  have hn := ht.inner ℝ (hasDerivAt_const (0:ℝ) (tangentVector ξ i))
  have hquot := hn.div (chartRoot_line_hasDerivAt q ξ hq i) (by simpa using hs.ne')
  have h := (hasDerivAt_const (0:ℝ) (tangentVector ξ i)).sub (hquot.smul_const (packingReference i))
  have he : (fun t : ℝ=>chartDerivative (q+t • ξ) i ξ)=
      fun t : ℝ=>tangentVector ξ i-(inner ℝ (tangentVector (q+t • ξ) i) (tangentVector ξ i)/chartRoot (q+t • ξ) i) • packingReference i := by
    funext t;exact chartDerivative_apply _ _ _
  rw [he]
  convert! h using 1
  simp only [chartSecond,chartSecondCoefficient,zero_smul,add_zero,inner_zero_right,add_zero,
    real_inner_self_eq_norm_sq,zero_sub,←neg_smul]
  congr 1
  field_simp [hs.ne']
  <;> ring

#print axioms pair_hessian_chart_second
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_pair_hessian.N_chart_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem tangent_inner_sq (q ξ : TangentCoordinates) (i : Fin 8) :
    (inner ℝ (tangentVector q i) (tangentVector ξ i))^2≤‖tangentVector q i‖^2*‖tangentVector ξ i‖^2 := by
  have h := mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm (tangentVector q i) (tangentVector ξ i))
  nlinarith [sq_abs (inner ℝ (tangentVector q i) (tangentVector ξ i))]

theorem chartDerivative_norm_sq (q ξ : TangentCoordinates) (i : Fin 8) :
    ‖chartDerivative q i ξ‖^2=‖tangentVector ξ i‖^2+
      (inner ℝ (tangentVector q i) (tangentVector ξ i)/chartRoot q i)^2 := by
  rw [chartDerivative_apply,norm_sub_sq_real,norm_smul,packingReference_norm,
    real_inner_smul_right,tangentVector_orthogonal,Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem chartDerivative_norm (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i : Fin 8) :
    ‖chartDerivative q i ξ‖≤‖tangentVector ξ i‖/chartMinRoot ‖q‖ := by
  obtain ⟨hs,hsi,_⟩ := chartRoot_bounds q hq i
  have hi : 0<chartRoot q i := hs.trans_le hsi
  have hsq := chartRoot_sq q hq i
  have hc := tangent_inner_sq q ξ i
  have hb : ‖chartDerivative q i ξ‖^2≤(‖tangentVector ξ i‖/chartRoot q i)^2 := by
    rw [chartDerivative_norm_sq,div_pow,div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hi)).mpr
    field_simp [hi.ne']
    nlinarith [sq_nonneg ‖tangentVector ξ i‖]
  have hl : ‖chartDerivative q i ξ‖≤‖tangentVector ξ i‖/chartRoot q i := by
    have hp : 0≤‖tangentVector ξ i‖/chartRoot q i := div_nonneg (norm_nonneg _) hi.le
    nlinarith [norm_nonneg (chartDerivative q i ξ)]
  exact hl.trans (div_le_div_of_nonneg_left (norm_nonneg _) hs hsi)

theorem chartSecondCoefficient_nonneg (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i : Fin 8) :
    0≤chartSecondCoefficient q ξ i := by
  have hi := lt_of_lt_of_le (chartRoot_bounds q hq i).1 (chartRoot_bounds q hq i).2.1
  dsimp [chartSecondCoefficient]
  positivity

theorem chartSecondCoefficient_upper (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i : Fin 8) :
    chartSecondCoefficient q ξ i≤‖tangentVector ξ i‖^2/(chartMinRoot ‖q‖)^3 := by
  obtain ⟨hs,hsi,_⟩ := chartRoot_bounds q hq i
  have hi : 0<chartRoot q i := hs.trans_le hsi
  have hsq := chartRoot_sq q hq i
  have hc := tangent_inner_sq q ξ i
  have hb : chartSecondCoefficient q ξ i≤‖tangentVector ξ i‖^2/(chartRoot q i)^3 := by
    dsimp [chartSecondCoefficient]
    apply (le_div_iff₀ (pow_pos hi 3)).mpr
    field_simp [hi.ne']
    nlinarith [sq_nonneg ‖tangentVector ξ i‖]
  apply hb.trans
  apply div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hs 3)
  exact pow_le_pow_left₀ hs.le hsi 3

#print axioms chartDerivative_norm
#print axioms chartSecondCoefficient_upper
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_pair_hessian.N_pair_second =====================
section


noncomputable section
open Real Filter
namespace Blueprint.Thomson.Tail.Implementation

def pairSecond (q ξ : TangentCoordinates) (i j : Fin 8) : ℝ :=
  -2*(inner ℝ (chartSecond q ξ i) (orthographicChart q j)+
    2*inner ℝ (chartDerivative q i ξ) (chartDerivative q j ξ)+
    inner ℝ (orthographicChart q i) (chartSecond q ξ j))

theorem chart_line_in_ball (q ξ : TangentCoordinates) (hq : ‖q‖<1) :
    ∀ᶠ t : ℝ in nhds 0, ‖q+t • ξ‖<1 := by
  have hc : ContinuousAt (fun t : ℝ=>‖q+t • ξ‖) 0 := by fun_prop
  have hh : ‖q+(0:ℝ) • ξ‖<1 := by simpa using hq
  exact hc.eventually (isOpen_Iio.mem_nhds hh)

theorem pairDerivative_line_hasDerivAt (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i j : Fin 8) :
    HasDerivAt (fun t : ℝ=>pairDerivative (q+t • ξ) i j ξ) (pairSecond q ξ i j) 0 := by
  have hi := (pair_hessian_chart_second q ξ hq i).inner ℝ (chart_line_hasDerivAt q ξ hq j)
  have hj := (chart_line_hasDerivAt q ξ hq i).inner ℝ (pair_hessian_chart_second q ξ hq j)
  have h := (hi.add hj).const_mul (-2:ℝ)
  have hh : HasDerivAt (fun t : ℝ=>-2*(inner ℝ (chartDerivative (q+t • ξ) i ξ) (orthographicChart (q+t • ξ) j)+
      inner ℝ (orthographicChart (q+t • ξ) i) (chartDerivative (q+t • ξ) j ξ))) (pairSecond q ξ i j) 0 := by
    convert! h using 1
    simp only [pairSecond,zero_smul,add_zero]
    ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [chart_line_in_ball q ξ hq] with t ht
  exact pairDerivative_apply (q+t • ξ) ξ ht i j

theorem pairSecond_identity (q ξ : TangentCoordinates) (i j : Fin 8) :
    pairSecond q ξ i j =
      2*chartSecondCoefficient q ξ i*inner ℝ (packingReference i) (orthographicChart q j)+
      2*chartSecondCoefficient q ξ j*inner ℝ (packingReference j) (orthographicChart q i)-
      4*inner ℝ (chartDerivative q i ξ) (chartDerivative q j ξ) := by
  simp only [pairSecond,chartSecond,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (orthographicChart q i) (packingReference j)]
  ring

#print axioms pairDerivative_line_hasDerivAt
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_pair_hessian.N_pair_upper_formula =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def pairHessianBound (r : ℝ) : ℝ :=
  2/(chartMinRoot r)^2+2*(packingHeight+chartStretch r*r)/(chartMinRoot r)^3

theorem packingReference_inner_upper (i j : Fin 8) (hij : i≠j) :
    inner ℝ (packingReference i) (packingReference j)≤packingHeight := by
  rw [packingReference_inner_cyclic,if_neg hij]
  split_ifs <;> nlinarith [tail_geometric_constants.1,tail_geometric_constants.2.1]

theorem reference_chart_inner_upper (q : TangentCoordinates) (hq : ‖q‖<1) (i j : Fin 8) (hij : i≠j) :
    inner ℝ (packingReference i) (orthographicChart q j)≤packingHeight+chartStretch ‖q‖*‖q‖ := by
  have h := (le_abs_self (inner ℝ (packingReference i) (orthographicChart q j-packingReference j))).trans
    (abs_real_inner_le_norm (packingReference i) (orthographicChart q j-packingReference j))
  rw [packingReference_norm,one_mul,inner_sub_right] at h
  have hd := (chart_deviation_stretch q hq j).trans
    (mul_le_mul_of_nonneg_left (tangentVector_norm_le q j) (chartStretch_nonneg _))
  have hp := packingReference_inner_upper i j hij
  linarith

theorem pair_hessian_pair_upper_formula (q ξ : TangentCoordinates) (hq : ‖q‖<1)
    (i j : Fin 8) (hij : i≠j) :
    pairSecond q ξ i j≤pairHessianBound ‖q‖*(‖tangentVector ξ i‖^2+‖tangentVector ξ j‖^2) := by
  have hs : 0<chartMinRoot ‖q‖ := (chartRoot_bounds q hq i).1
  have hc := chartStretch_nonneg ‖q‖
  have ha : 0≤packingHeight := by linarith [tail_geometric_constants.1]
  have hb : 0≤packingHeight+chartStretch ‖q‖*‖q‖ := by positivity
  have hi : chartSecondCoefficient q ξ i*inner ℝ (packingReference i) (orthographicChart q j)≤
      (‖tangentVector ξ i‖^2/(chartMinRoot ‖q‖)^3)*(packingHeight+chartStretch ‖q‖*‖q‖) := by
    exact (mul_le_mul_of_nonneg_left (reference_chart_inner_upper q hq i j hij)
      (chartSecondCoefficient_nonneg q ξ hq i)).trans
      (mul_le_mul_of_nonneg_right (chartSecondCoefficient_upper q ξ hq i) hb)
  have hj : chartSecondCoefficient q ξ j*inner ℝ (packingReference j) (orthographicChart q i)≤
      (‖tangentVector ξ j‖^2/(chartMinRoot ‖q‖)^3)*(packingHeight+chartStretch ‖q‖*‖q‖) := by
    exact (mul_le_mul_of_nonneg_left (reference_chart_inner_upper q hq j i hij.symm)
      (chartSecondCoefficient_nonneg q ξ hq j)).trans
      (mul_le_mul_of_nonneg_right (chartSecondCoefficient_upper q ξ hq j) hb)
  have hcross : -inner ℝ (chartDerivative q i ξ) (chartDerivative q j ξ)≤
      ‖tangentVector ξ i‖*‖tangentVector ξ j‖/(chartMinRoot ‖q‖)^2 := by
    have h := (neg_le_abs (inner ℝ (chartDerivative q i ξ) (chartDerivative q j ξ))).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (chartDerivative_norm q ξ hq i)
        (chartDerivative_norm q ξ hq j) (norm_nonneg _) (by positivity)))
    convert! h using 1 <;> ring
  have hpair : 4*(‖tangentVector ξ i‖*‖tangentVector ξ j‖/(chartMinRoot ‖q‖)^2)≤
      (2/(chartMinRoot ‖q‖)^2)*(‖tangentVector ξ i‖^2+‖tangentVector ξ j‖^2) := by
    have h := mul_le_mul_of_nonneg_left
      (show 2*‖tangentVector ξ i‖*‖tangentVector ξ j‖≤‖tangentVector ξ i‖^2+‖tangentVector ξ j‖^2 by
        nlinarith [sq_nonneg (‖tangentVector ξ i‖-‖tangentVector ξ j‖)])
      (show 0≤2/(chartMinRoot ‖q‖)^2 by positivity)
    convert! h using 1 <;> ring
  rw [pairSecond_identity]
  dsimp [pairHessianBound]
  simp only [div_eq_mul_inv] at hi hj hcross hpair ⊢
  nlinarith

#print axioms pair_hessian_pair_upper_formula
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_pair_hessian.N_pair_eight_thirds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem pair_hessian_small_constants (r : ℝ) (hr : 0≤r) (hu : r≤2/125) :
    999/1000<chartMinRoot r ∧ chartStretch r<101/100 := by
  have hsp : 0≤chartMinRoot r := Real.sqrt_nonneg _
  have hsq : (chartMinRoot r)^2=1-r^2 := Real.sq_sqrt (by nlinarith)
  have hs : 999/1000<chartMinRoot r := by nlinarith
  have hc := chartStretch_sq r
  have hcp := chartStretch_nonneg r
  have hd : 2/(1+chartMinRoot r)<2000/1999 := by
    apply (div_lt_iff₀ (by linarith : 0<1+chartMinRoot r)).mpr
    linarith
  exact ⟨hs,by nlinarith⟩

theorem pair_hessian_scalar_bound (r : ℝ) (hr : 0≤r) (hu : r≤2/125) :
    pairHessianBound r<8/3 := by
  obtain ⟨hs,hc⟩ := pair_hessian_small_constants r hr hu
  have hsp : 0<chartMinRoot r := by linarith
  have hcp := chartStretch_nonneg r
  have ha := tail_geometric_constants.2.1
  have htwo := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2)
    (by norm_num : (0:ℝ)<(999/1000)^2) (pow_le_pow_left₀ (by norm_num) hs.le 2)
  have hn : 2*(packingHeight+chartStretch r*r)≤2*(262/1000+(101/100)*(2/125)) := by nlinarith
  have hthree := (div_le_div_of_nonneg_right hn (pow_pos hsp 3).le).trans
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2*(262/1000+(101/100)*(2/125)))
      (by norm_num : (0:ℝ)<(999/1000)^3) (pow_le_pow_left₀ (by norm_num) hs.le 3))
  have h := add_le_add htwo hthree
  norm_num at h
  dsimp [pairHessianBound]
  linarith

theorem pair_hessian_pair_eight_thirds (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : ‖q‖≤contraction/p) : pairHessianBound ‖q‖<8/3 := by
  apply pair_hessian_scalar_bound _ (norm_nonneg _)
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤77/100) (by norm_num : (0:ℝ)<97/2) hp
  change ‖q‖≤(77/100)/p at hq
  norm_num at h
  linarith

#print axioms pair_hessian_pair_eight_thirds
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_pair_hessian.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem pair_hessian_assemble (p : ℝ) (hp : (97:ℝ)/2≤p) (q ξ : TangentCoordinates)
    (hq : ‖q‖≤contraction/p) (i j : Fin 8) (hij : i≠j) :
    pairSecond q ξ i j≤(8:ℝ)/3*(‖tangentVector ξ i‖^2+‖tangentVector ξ j‖^2) := by
  have hq1 : ‖q‖<1 := by have h := tail_small_radius p hp q hq;linarith
  exact (pair_hessian_pair_upper_formula q ξ hq1 i j hij).trans
    (mul_le_mul_of_nonneg_right (pair_hessian_pair_eight_thirds p hp q hq).le (by positivity))

#print axioms pair_hessian_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_weights.N_jensen =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem finite_weighted_exp_jensen {α : Type*} (s : Finset α) (w y : α→ℝ)
    (hw : ∀ i∈s, 0≤w i) (hW : 0<∑ i∈s, w i) :
    (∑ i∈s, w i)*exp ((∑ i∈s, w i*y i)/(∑ i∈s, w i))≤∑ i∈s, w i*exp (y i) := by
  have h := convexOn_exp.map_centerMass_le (p := y) hw hW (fun i _=>Set.mem_univ _)
  have h' : exp ((∑ i∈s, w i*y i)/(∑ i∈s, w i))≤(∑ i∈s, w i*exp (y i))/(∑ i∈s, w i) := by
    simpa [Finset.centerMass,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  simpa [mul_comm] using (le_div_iff₀ hW).mp h'

def contactLinearBalancedX (p : ℝ) (q : TangentCoordinates) (e : ContactIndex) : ℝ :=
  contactScaledLinear p q e-balancedZ e

theorem contactLinearBalancedX_mean (p : ℝ) (q : TangentCoordinates) :
    (∑ e : ContactIndex, contactWeight e*contactLinearBalancedX p q e)=0 := by
  have hl : (∑ e : ContactIndex, contactWeight e*contactScaledLinear p q e)=
      (p/tau)*(∑ e : ContactIndex, contactWeight e*contactLinear q e.1 (contactNext e)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [contactScaledLinear]
    ring
  simp only [contactLinearBalancedX,mul_sub,Finset.sum_sub_distrib,hl,
    contact_spectrum_stress_zero,balancedZ_mean,mul_zero,sub_zero]

theorem contactJ_balanced (p : ℝ) (q : TangentCoordinates) :
    contactJ p q=balancedLambda*(∑ e : ContactIndex, contactWeight e*exp (-contactLinearBalancedX p q e)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have h := balancedZ_exponential e
  have he : -contactLinearBalancedX p q e=balancedZ e+(-contactScaledLinear p q e) := by
    dsimp [contactLinearBalancedX]
    ring
  rw [he,Real.exp_add]
  calc
    _ = (balancedLambda*contactWeight e*exp (balancedZ e))*exp (-contactScaledLinear p q e) := by rw [h]; ring
    _ = _ := by ring

theorem weighted_exp_isolate (x : ContactIndex→ℝ)
    (hx : (∑ e, contactWeight e*x e)=0) (e : ContactIndex)
    (hw : contactWeight e<contactTotalWeight) :
    contactWeight e*exp (-x e)+(contactTotalWeight-contactWeight e)*
      exp (contactWeight e*x e/(contactTotalWeight-contactWeight e)) ≤
        ∑ f : ContactIndex, contactWeight f*exp (-x f) := by
  have hwSum : (∑ f∈Finset.univ.erase e, contactWeight f)=contactTotalWeight-contactWeight e := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset ContactIndex)) contactWeight (Finset.mem_univ e)
    rw [contactWeight_sum] at h
    linarith
  have hxSum : (∑ f∈Finset.univ.erase e, contactWeight f*(-x f))=contactWeight e*x e := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset ContactIndex))
      (fun f=>contactWeight f*x f) (Finset.mem_univ e)
    rw [hx] at h
    simp only [mul_neg,Finset.sum_neg_distrib]
    linarith
  have hj := finite_weighted_exp_jensen (Finset.univ.erase e) contactWeight (fun f=>-x f)
    (fun f _=>(le_trans (by norm_num) (contactWeight_ge_one f))) (by rw [hwSum]; linarith)
  rw [hwSum,hxSum] at hj
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset ContactIndex))
    (fun f=>contactWeight f*exp (-x f)) (Finset.mem_univ e)
  linarith

#print axioms weighted_exp_isolate
#print axioms contactJ_balanced
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_trial_ceiling.N_trial_in_range =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def trialHeight (p : ℝ) : ℝ := packingHeight+tau*balancedD/(2*p)
def trialA : ℝ := balancedD^2/(2*(1-balancedD/((97:ℝ)/2)))
def trialB : ℝ := (contactKappa*balancedD)^2/2

theorem trial_ceiling_trial_in_range (p : ℝ) (hp : (97:ℝ)/2≤p) :
    trialHeight p∈Set.Ioo (0:ℝ) (1/3) := by
  obtain ⟨hal,hau,htl,htu,_,_,_,_⟩ := tail_geometric_constants
  obtain ⟨hdl,hdu,_,_,_,_⟩ := tail_d_constants
  have hp0 : 0<p := by linarith
  have htd : tau*balancedD<(1847:ℝ)/1250*(197556/10^6) :=
    mul_lt_mul htu hdu.le (by linarith) (by norm_num)
  have hquot : tau*balancedD/(2*p)<1/100 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  dsimp [trialHeight]
  constructor
  · positivity
  · linarith

theorem trial_AB_bounds : 0<trialA ∧ trialA<1/50 ∧ 0<trialB ∧ trialB<57/1000 := by
  obtain ⟨hdl,hdu,_,_,hkl,hku⟩ := tail_d_constants
  have hden : 0<2*(1-balancedD/((97:ℝ)/2)) := by linarith
  refine ⟨div_pos (sq_pos_of_pos balancedD_pos) hden,?_,?_,?_⟩
  · unfold trialA
    apply (div_lt_iff₀ hden).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hdu.le) (by linarith : 0≤balancedD)]
  · unfold trialB
    positivity
  · unfold trialB
    nlinarith

#print axioms trial_ceiling_trial_in_range
#print axioms trial_AB_bounds
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_trial_ceiling.N_scalar_log =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem trial_log_add_lower (x : ℝ) (hx : 0≤x) : x-x^2/2≤log (1+x) := by
  apply le_trans _ (Real.le_log_one_add_of_nonneg hx)
  apply (le_div_iff₀ (by linarith : 0<x+2)).mpr
  nlinarith [mul_nonneg hx (sq_nonneg x)]

theorem trial_log_sub_upper (x : ℝ) (hx : 0≤x) (hx1 : x<1) :
    -log (1-x)≤x+x^2/(2*(1-x)) := by
  let f : ℝ→ℝ := fun t=>t+t^2/(2*(1-t))+log (1-t)
  have hd (t : ℝ) (ht : t<1) :
      HasDerivAt f (t^2/(2*(1-t)^2)) t := by
    have hne : 1-t≠0 := by linarith
    have h := ((hasDerivAt_id t).add
      (((hasDerivAt_id t).pow 2).div
        (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).const_mul 2) (by positivity))).add
      (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log hne)
    convert! h using 1 <;> simp [f] <;> field_simp [hne] <;> ring
  have hm : MonotoneOn f (Set.Iio 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iio 1)
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd t (by simpa using ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (by simpa using ht)).deriv]
      positivity
  have h := hm (by norm_num : (0:ℝ)∈Set.Iio 1) hx1 hx
  dsimp [f] at h
  norm_num at h
  linarith

theorem trial_exp_error (x : ℝ) (hx : 0≤x) (hx1 : x<1) :
    exp x≤1+x/(1-x) := by
  convert Real.exp_bound_div_one_sub_of_interval hx hx1 using 1
  have hne : 1-x≠0 := by linarith
  field_simp [hne]
  <;> ring

#print axioms trial_log_sub_upper
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_trial_ceiling.N_contact_trial =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem trial_contact_distances (p : ℝ) (hp : 0<p) :
    SquareAntiprismVerification.dA (trialHeight p)=tau*(1-balancedD/p) ∧
    SquareAntiprismVerification.dC (trialHeight p)=tau*(1+contactKappa*balancedD/p) := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  rw [contactKappa_formula]
  dsimp [SquareAntiprismVerification.dA,SquareAntiprismVerification.dC,trialHeight,tau,packingHeight]
  constructor
  · ring
  · ring_nf
    simp only [hs]
    ring

theorem trial_normalized_rpow (p x : ℝ) (hx : 0<x) :
    tau^p*(tau*x)^(-p)=x^(-p) := by
  rw [Real.mul_rpow tau_pos.le hx.le,←mul_assoc,←Real.rpow_add tau_pos]
  simp

theorem balanced_exp_d : exp balancedD=contactKappa*balancedLambda := by
  have hk : 0<contactKappa := by
    obtain ⟨_,_,_,_,h,_,_,_⟩ := tail_geometric_constants
    linarith
  have hd : (contactKappa+1)*balancedD=log contactKappa := by
    unfold balancedD
    field_simp
  have he : balancedD=log contactKappa+(-contactKappa*balancedD) := by nlinarith
  rw [he,Real.exp_add,Real.exp_log hk]
  rfl

theorem trial_contact_individual (p : ℝ) (hp : (97:ℝ)/2≤p) :
    tau^p*(SquareAntiprismVerification.dA (trialHeight p))^(-p) ≤
      contactKappa*balancedLambda*(1+trialA/(p-trialA)) ∧
    tau^p*(SquareAntiprismVerification.dC (trialHeight p))^(-p) ≤
      balancedLambda*(1+trialB/(p-trialB)) := by
  have hp0 : 0<p := by linarith
  obtain ⟨hA,hAu,hB,hBu⟩ := trial_AB_bounds
  obtain ⟨_,hdu,_,_,hkd,hkdu⟩ := tail_d_constants
  have hdpos := balancedD_pos
  have hdp : balancedD/p≤balancedD/((97:ℝ)/2) :=
    div_le_div_of_nonneg_left hdpos.le (by norm_num) hp
  have hdp1 : balancedD/p<1 := by linarith
  have hbase : 0<1-balancedD/p := by linarith
  have hplus : 0<1+contactKappa*balancedD/p := by positivity
  have hratio : balancedD^2/(2*(1-balancedD/p))≤trialA := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  have hl1 := trial_log_sub_upper (balancedD/p) (by positivity) hdp1
  have hl2 := trial_log_add_lower (contactKappa*balancedD/p) (by positivity)
  have he1 : -p*log (1-balancedD/p)≤balancedD+trialA/p := by
    calc
      _ ≤ p*(balancedD/p+(balancedD/p)^2/(2*(1-balancedD/p))) := by nlinarith [mul_le_mul_of_nonneg_left hl1 hp0.le]
      _ = balancedD+(balancedD^2/(2*(1-balancedD/p)))/p := by field_simp <;> ring
      _ ≤ _ := add_le_add (le_refl _) (div_le_div_of_nonneg_right hratio hp0.le)
  have he2 : -p*log (1+contactKappa*balancedD/p)≤-contactKappa*balancedD+trialB/p := by
    calc
      _ ≤ -p*(contactKappa*balancedD/p-(contactKappa*balancedD/p)^2/2) := by
        nlinarith [mul_le_mul_of_nonneg_left hl2 hp0.le]
      _ = _ := by dsimp [trialB]; field_simp <;> ring
  obtain ⟨hdA,hdC⟩ := trial_contact_distances p hp0
  have hAe : exp (trialA/p)≤1+trialA/(p-trialA) := by
    convert trial_exp_error (trialA/p) (by positivity) ((div_lt_one hp0).mpr (by linarith)) using 1
    field_simp
    <;> ring
  have hBe : exp (trialB/p)≤1+trialB/(p-trialB) := by
    convert trial_exp_error (trialB/p) (by positivity) ((div_lt_one hp0).mpr (by linarith)) using 1
    field_simp
    <;> ring
  have hkp : 0<contactKappa := by nlinarith [hkd]
  have hlp : 0<balancedLambda := Real.exp_pos _
  constructor
  · rw [hdA,trial_normalized_rpow _ _ hbase,Real.rpow_def_of_pos hbase]
    calc
      _ ≤ exp (balancedD+trialA/p) := Real.exp_le_exp.mpr (by nlinarith [he1])
      _ = contactKappa*balancedLambda*exp (trialA/p) := by rw [Real.exp_add,balanced_exp_d]
      _ ≤ _ := mul_le_mul_of_nonneg_left hAe (by positivity)
  · rw [hdC,trial_normalized_rpow _ _ hplus,Real.rpow_def_of_pos hplus]
    calc
      _ ≤ exp (-contactKappa*balancedD+trialB/p) := Real.exp_le_exp.mpr (by nlinarith [he2])
      _ = balancedLambda*exp (trialB/p) := by rw [Real.exp_add]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hBe hlp.le

theorem trial_contact_energy_bound (p : ℝ) (hp : (97:ℝ)/2≤p) :
    tau^p*(8*(SquareAntiprismVerification.dA (trialHeight p))^(-p)+
      8*(SquareAntiprismVerification.dC (trialHeight p))^(-p)) ≤
      balancedLambda*contactTotalWeight+8*balancedLambda*
        (contactKappa*trialA/(p-trialA)+trialB/(p-trialB)) := by
  obtain ⟨h1,h2⟩ := trial_contact_individual p hp
  have hW : contactTotalWeight=8*(contactKappa+1) := by
    rw [contactKappa_formula]
    dsimp [contactTotalWeight]
    ring
  rw [hW]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  nlinarith

theorem trial_ceiling_contact_trial (p : ℝ) (hp : (97:ℝ)/2≤p) :
    (0<trialA ∧ trialA<1/50 ∧ 0<trialB ∧ trialB<57/1000) ∧
    tau^p*(8*(SquareAntiprismVerification.dA (trialHeight p))^(-p)+
      8*(SquareAntiprismVerification.dC (trialHeight p))^(-p)) ≤
      balancedLambda*contactTotalWeight+8*balancedLambda*
        (contactKappa*trialA/(p-trialA)+trialB/(p-trialB)) :=
  ⟨trial_AB_bounds,trial_contact_energy_bound p hp⟩

#print axioms trial_contact_individual
#print axioms trial_ceiling_contact_trial
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_weights.N_scalar_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem tail_epsilon_bounds (p : ℝ) (hp : (97:ℝ)/2≤p) :
    0<tailEpsilon p ∧ tailEpsilon p<621/50000 := by
  have hp0 : 0<p := by linarith
  have hden : 0<tau*p := mul_pos tau_pos hp0
  obtain ⟨_,_,htl,_,_,_,_,_⟩ := tail_geometric_constants
  have hprod : ((147759:ℝ)/10^5)*(97/2)≤tau*p :=
    mul_le_mul htl.le hp (by norm_num) tau_pos.le
  constructor
  · dsimp [tailEpsilon,contraction]
    positivity
  · dsimp [tailEpsilon,contraction]
    apply (div_lt_iff₀ hden).mpr
    linarith

theorem tail_Cstar_upper (p : ℝ) (hp : (97:ℝ)/2≤p) :
    0<tailCstar p ∧ tailCstar p<(3917:ℝ)/250 := by
  obtain ⟨heP,heU⟩ := tail_epsilon_bounds p hp
  have he := Real.exp_bound_div_one_sub_of_interval heP.le (show tailEpsilon p<1 by linarith)
  have hquot : 1/(1-tailEpsilon p)≤1/(1-(621:ℝ)/50000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  dsimp [tailCstar,ceiling]
  exact ⟨by positivity,by nlinarith [he.trans hquot]⟩

#print axioms tail_Cstar_upper
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_weights.N_jensen_surplus =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def jensenU : ℝ := 3411/4000
def jensenW : ℝ := 1083/50
def jensenSurplus : ℝ := exp (-jensenU)-1+jensenU+jensenU^2/(2*(jensenW-1))

theorem exp_neg_surplus_mono (u x : ℝ) (hu : 0≤u) (hux : u≤x) :
    exp (-u)-1+u≤exp (-x)-1+x := by
  have he : exp (-u)≤1 := by simpa using Real.exp_le_exp.mpr (show -u≤0 by linarith)
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-x)) (Real.exp_pos (-u)).le
  have heq : exp (-u)*exp (u-x)=exp (-x) := by rw [←Real.exp_add]; congr 1; ring
  rw [heq] at ht
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hux)]

theorem jensen_surplus_lower (W w x : ℝ) (hw : 1≤w) (hwW : w<W)
    (hW : W≤jensenW) (hx : jensenU≤x) :
    W+jensenSurplus≤w*exp (-x)+(W-w)*exp (w*x/(W-w)) := by
  have hu : 0<jensenU := by norm_num [jensenU]
  have hwm : 0<W-w := sub_pos.mpr hwW
  have hx0 : 0<x := hu.trans_le hx
  have hwp : 0<w := by linarith
  have ht0 : 0≤w*x/(W-w) := by positivity
  have he2 := Real.sum_le_exp_of_nonneg ht0 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he2
  have hFu := Real.add_one_le_exp (-jensenU)
  have hmono := exp_neg_surplus_mono jensenU x hu.le hx
  have hF : exp (-jensenU)-1+jensenU≤w*(exp (-x)-1+x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (by linarith : 0≤exp (-x)-1+x)]
  have hwu : jensenU≤w*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) hx0.le]
  have hsq : jensenU^2≤(w*x)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hwu) (by positivity : 0≤w*x+jensenU)]
  have hr : jensenU^2/(2*(jensenW-1))≤(w*x)^2/(2*(W-w)) := by
    calc
      _ ≤ jensenU^2/(2*(W-w)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right hsq (by positivity)
  have he : (W-w)*(1+w*x/(W-w)+(w*x/(W-w))^2/2)=
      W-w+w*x+(w*x)^2/(2*(W-w)) := by field_simp <;> ring
  have hm := mul_le_mul_of_nonneg_left he2 hwm.le
  rw [he] at hm
  dsimp [jensenSurplus]
  nlinarith

theorem jensen_surplus_positive : 0<jensenSurplus := by
  have h := Real.add_one_le_exp (-jensenU)
  have hr : 0<jensenU^2/(2*(jensenW-1)) := by norm_num [jensenU,jensenW]
  dsimp [jensenSurplus]
  linarith

theorem jensen_common_strict :
    (3917:ℝ)/250<balancedLambda*(contactTotalWeight+jensenSurplus) := by
  have hl := tail_lambda_constants.2.1
  have hc := tail_Cmin_constants.1
  have he := Real.exp_bound (x := -(3411:ℝ)/4000) (by norm_num) (n := 10) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  obtain ⟨heL,_⟩ := abs_le.mp he
  have hmul := mul_nonneg (sub_nonneg.mpr hl.le) jensen_surplus_positive.le
  dsimp [jensenSurplus,jensenU,jensenW] at hmul ⊢
  nlinarith

#print axioms jensen_surplus_lower
#print axioms jensen_common_strict
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_weights.N_linear_upper =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem contact_weights_linear_upper (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (e : ContactIndex) : contactScaledLinear p q e<119/100 := by
  by_contra hn
  have hle : (119:ℝ)/100≤contactScaledLinear p q e := le_of_not_gt hn
  obtain ⟨_,_,_,_,hkL,hkU,_,hWU⟩ := tail_geometric_constants
  obtain ⟨_,_,_,_,_,hkdU⟩ := tail_d_constants
  have hw : contactWeight e<contactTotalWeight := by
    have hWP : (20:ℝ)<contactTotalWeight := by
      obtain ⟨_,_,_,_,_,_,h,_⟩ := tail_geometric_constants
      linarith
    unfold contactWeight
    split_ifs <;> linarith
  have hx : jensenU≤contactLinearBalancedX p q e := by
    dsimp [contactLinearBalancedX,balancedZ,jensenU]
    split_ifs
    · linarith
    · linarith [balancedD_pos]
  have hj := weighted_exp_isolate (contactLinearBalancedX p q) (contactLinearBalancedX_mean p q) e hw
  have hs := jensen_surplus_lower contactTotalWeight (contactWeight e) (contactLinearBalancedX p q e)
    (contactWeight_ge_one e) hw (by dsimp [jensenW]; linarith) hx
  have h := mul_le_mul_of_nonneg_left (hs.trans hj) (Real.exp_pos (-contactKappa*balancedD)).le
  change balancedLambda*(contactTotalWeight+jensenSurplus)≤
    balancedLambda*(∑ f : ContactIndex, contactWeight f*exp (-contactLinearBalancedX p q f)) at h
  rw [←contactJ_balanced] at h
  have hC := (tail_Cstar_upper p hp).2
  have hJ := hq.2.2
  linarith [jensen_common_strict]

#print axioms contact_weights_linear_upper
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_weights.N_linear_lower =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem tail_log_ceiling : log ceiling<(29:ℝ)/10 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤29/10) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  apply (Real.log_lt_iff_lt_exp (by norm_num [ceiling] : 0<ceiling)).mpr
  dsimp [ceiling]
  linarith

theorem tail_log_Cstar (p : ℝ) : log (tailCstar p)=log ceiling+tailEpsilon p := by
  rw [tailCstar,Real.log_mul (by norm_num [ceiling] : ceiling≠0) (Real.exp_pos _).ne',Real.log_exp]

theorem contact_linear_strict_lower (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (e : ContactIndex) : -log (tailCstar p)<contactScaledLinear p q e := by
  obtain ⟨f,hf⟩ := exists_ne e
  have hs := Finset.single_le_sum
    (fun k (_ : k∈(Finset.univ : Finset ContactIndex).erase e)=>(Real.exp_pos (-contactScaledLinear p q k)).le)
    (Finset.mem_erase.mpr ⟨hf,Finset.mem_univ f⟩)
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset ContactIndex))
    (fun k=>exp (-contactScaledLinear p q k)) (Finset.mem_univ e)
  have hlt : exp (-contactScaledLinear p q e)<contactJ p q := by
    dsimp [contactJ]
    linarith [Real.exp_pos (-contactScaledLinear p q f)]
  have hlog := Real.log_lt_log (Real.exp_pos _) (hlt.trans_le hq.2.2)
  rw [Real.log_exp] at hlog
  linarith

theorem contact_weights_linear_lower (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (e : ContactIndex) :
    -log (tailCstar p)<contactScaledLinear p q e ∧
      |(p/tau)*contactDelta q e.1 (contactNext e)|<3 := by
  have hl := contact_linear_strict_lower p hp q hq e
  have hu := contact_weights_linear_upper p hp q hq e
  have he := abs_le.mp (contact_scaled_taylor_error p hp q hq.2.1 e)
  have hε := (tail_epsilon_bounds p hp).2
  have hC := tail_log_ceiling
  rw [tail_log_Cstar] at hl
  refine ⟨contact_linear_strict_lower p hp q hq e,abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith

#print axioms contact_weights_linear_lower
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_weights.N_hessian_weight =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem tail_exp_hessian_constant : exp ((63:ℝ)/50)<25/7 := by
  have h := Real.exp_bound (x := (63:ℝ)/100) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  obtain ⟨_,hU⟩ := abs_le.mp h
  have hexp : exp ((63:ℝ)/100)<47/25 := by linarith
  have he : exp ((63:ℝ)/50)=(exp ((63:ℝ)/100))^2 := by
    rw [pow_two,←Real.exp_add]
    congr 1
    norm_num
  rw [he]
  nlinarith [Real.exp_pos ((63:ℝ)/100)]

theorem contact_weights_hessian_weight (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (e : ContactIndex) :
    (7:ℝ)/25<(tau/squaredDistance (orthographicChart q) e.1 (contactNext e))^(p+2) := by
  have hp0 : 0<p := by linarith
  have hq3 := tail_small_radius p hp q hq.2.1
  have hd : 0<squaredDistance (orthographicChart q) e.1 (contactNext e) := by
    have hsep := (balanced_energy_distinct_chart q hq3).2 _ _ (contactNext_ne e)
    unfold squaredDistance
    nlinarith
  have he := (abs_le.mp (contact_scaled_taylor_error p hp q hq.2.1 e)).2
  have hl := contact_weights_linear_upper p hp q hq e
  have hε := tail_epsilon_bounds p hp
  have hratio : 2/p≤2/((97:ℝ)/2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  have hs : ((119:ℝ)/100+tailEpsilon p)*(1+2/p)<63/50 := by
    have h := mul_le_mul (show (119:ℝ)/100+tailEpsilon p≤119/100+621/50000 by linarith)
      (add_le_add (le_refl 1) hratio) (by positivity) (by norm_num)
    norm_num at h
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hd tau_pos)
  have hδ : squaredDistance (orthographicChart q) e.1 (contactNext e)/tau-1=
      contactDelta q e.1 (contactNext e)/tau := by dsimp [contactDelta]; field_simp [tau_pos.ne'] <;> ring
  rw [hδ] at hlog
  have hlogmul := mul_le_mul_of_nonneg_left hlog (show 0≤p+2 by linarith)
  have hexponent : (p+2)*log (squaredDistance (orthographicChart q) e.1 (contactNext e)/tau)<63/50 := by
    have hx : (p/tau)*contactDelta q e.1 (contactNext e)<119/100+tailEpsilon p := by linarith
    have hmul := mul_lt_mul_of_pos_right hx (show 0<1+2/p by positivity)
    have hid : ((p/tau)*contactDelta q e.1 (contactNext e))*(1+2/p)=
        (p+2)*(contactDelta q e.1 (contactNext e)/tau) := by field_simp <;> ring
    rw [hid] at hmul
    exact hlogmul.trans_lt (hmul.trans hs)
  have hconst : (7:ℝ)/25<exp (-(63:ℝ)/50) := by
    rw [show -(63:ℝ)/50=-((63:ℝ)/50) by ring,Real.exp_neg]
    rw [←one_div]
    apply (lt_div_iff₀ (Real.exp_pos _)).mpr
    linarith [tail_exp_hessian_constant]
  apply hconst.trans
  rw [Real.rpow_def_of_pos (div_pos tau_pos hd)]
  apply Real.exp_lt_exp.mpr
  rw [Real.log_div tau_pos.ne' hd.ne']
  rw [Real.log_div hd.ne' tau_pos.ne'] at hexponent
  nlinarith

#print axioms contact_weights_hessian_weight
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_weights.N_log_error =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem log_one_add_quadratic_error (y : ℝ) (hy : |y|<1) :
    |log (1+y)-y|≤y^2/(2*(1-|y|)) := by
  have ha := abs_lt.mp hy
  have hden : 0<2*(1-|y|) := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0<1+y by linarith)
  rw [abs_of_nonpos (by linarith : log (1+y)-y≤0)]
  by_cases hy0 : 0≤y
  · have hl := trial_log_add_lower y hy0
    have hb : y^2/2≤y^2/(2*(1-|y|)) := by
      apply (le_div_iff₀ hden).mpr
      nlinarith [mul_nonneg (sq_nonneg y) (abs_nonneg y)]
    linarith
  · have hyn : y≤0 := le_of_not_ge hy0
    have hl := trial_log_sub_upper (-y) (by linarith) (by linarith)
    rw [abs_of_nonpos hyn]
    simp only [sub_neg_eq_add,neg_sq] at hl ⊢
    linarith

theorem scaled_log_quadratic_error (p y : ℝ) (hp : (97:ℝ)/2≤p) (hy : |p*y|<3) :
    |p*(log (1+y)-y)|≤9/(2*(p-3)) := by
  have hp0 : 0<p := by linarith
  rw [abs_mul,abs_of_pos hp0] at hy ⊢
  have hb : |y|<3/p := (lt_div_iff₀ hp0).mpr (by nlinarith [hy])
  have hquot : 3/p<1 := (div_lt_one hp0).mpr (by linarith)
  have hy1 : |y|<1 := hb.trans hquot
  have hs : y^2≤(3/p)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hb.le) (by positivity : 0≤3/p+|y|)
    nlinarith [sq_abs y]
  have hL := mul_le_mul_of_nonneg_left (log_one_add_quadratic_error y hy1) hp0.le
  calc
    _ ≤ p*(y^2/(2*(1-|y|))) := hL
    _ = (p*y^2)/(2*(1-|y|)) := by ring
    _ ≤ (p*y^2)/(2*(1-3/p)) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ ≤ (p*(3/p)^2)/(2*(1-3/p)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hp0.le) (by linarith)
    _ = _ := by field_simp <;> ring

theorem contact_weights_log_error (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (e : ContactIndex) :
    |p*log (squaredDistance (orthographicChart q) e.1 (contactNext e)/tau)-contactScaledLinear p q e|<3/25 := by
  let y : ℝ := contactDelta q e.1 (contactNext e)/tau
  have he : (p/tau)*contactDelta q e.1 (contactNext e)=p*y := by dsimp [y]; ring
  have hy := (contact_weights_linear_lower p hp q hq e).2
  rw [he] at hy
  have ht := contact_scaled_taylor_error p hp q hq.2.1 e
  rw [he] at ht
  have hl := scaled_log_quadratic_error p y hp hy
  have hid : squaredDistance (orthographicChart q) e.1 (contactNext e)/tau=1+y := by
    dsimp [y,contactDelta]
    field_simp [tau_pos.ne']
    <;> ring
  rw [hid]
  have hsplit : p*log (1+y)-contactScaledLinear p q e=
      p*(log (1+y)-y)+(p*y-contactScaledLinear p q e) := by ring
  rw [hsplit]
  have htri := (abs_add_le _ _).trans (add_le_add hl ht)
  have hquot : 9/(2*(p-3))≤9/(2*((97:ℝ)/2-3)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hε := (tail_epsilon_bounds p hp).2
  norm_num at hquot
  linarith

#print axioms contact_weights_log_error
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_stationary_chart.N_chart_zero =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem stationary_chart_chart_zero (p a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hF : F (2*p) a=0) (q ξ : TangentCoordinates) (hq : ‖q‖ < 1)
    (hc : Thomson.Congruent (orthographicChart q) (X a)) :
    HasDerivAt (fun t : ℝ => squaredEnergy p (orthographicChart (q+t • ξ))) 0 0 := by
  have hs := (stationary_chart_sphere_stationarity p a ha hF).2 (orthographicChart q) hc
  obtain ⟨hd,hu,_⟩ := stationary_chart_chart_curve p a ha q ξ hq hc
  exact hs (fun t => orthographicChart (q+t • ξ)) (by simp) hd hu

#check stationary_chart_chart_zero
#print axioms stationary_chart_chart_zero
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_stationary_chart.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem stationary_chart_assemble (p a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hF : F (2*p) a=0) : Stationary p (X a) ∧
    ∀ q ξ : TangentCoordinates, ‖q‖ < 1 → Thomson.Congruent (orthographicChart q) (X a) →
      HasDerivAt (fun t : ℝ => squaredEnergy p (orthographicChart (q+t • ξ))) 0 0 :=
  ⟨(stationary_chart_sphere_stationarity p a ha hF).1,stationary_chart_chart_zero p a ha hF⟩

#check stationary_chart_assemble
#print axioms stationary_chart_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_trial_ceiling.N_noncontact_trial =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem trial_error_ratios (p : ℝ) (hp : (97:ℝ)/2≤p) :
    0≤trialA/(p-trialA) ∧ trialA/(p-trialA)≤(1/50)/((97:ℝ)/2-1/50) ∧
    0≤trialB/(p-trialB) ∧ trialB/(p-trialB)≤(57/1000)/((97:ℝ)/2-57/1000) := by
  obtain ⟨hA,hAu,hB,hBu⟩ := trial_AB_bounds
  have hpa : 0<p-trialA := by linarith
  have hpb : 0<p-trialB := by linarith
  refine ⟨by positivity,?_,by positivity,?_⟩
  · calc
      _ ≤ (1/50)/(p-trialA) := div_le_div_of_nonneg_right hAu.le hpa.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  · calc
      _ ≤ (57/1000)/(p-trialB) := div_le_div_of_nonneg_right hBu.le hpb.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

theorem trial_square_normalized_lt_two (p : ℝ) (hp : (97:ℝ)/2≤p) :
    tau^p*(SquareAntiprismVerification.dA (trialHeight p))^(-p)<2 := by
  have h := (trial_contact_individual p hp).1
  obtain ⟨hAr,hArU,_,_⟩ := trial_error_ratios p hp
  obtain ⟨_,_,_,_,hkL,hkU,_,_⟩ := tail_geometric_constants
  obtain ⟨_,_,_,hlU⟩ := tail_lambda_constants
  have hlP : 0<balancedLambda := Real.exp_pos _
  have hkP : 0<contactKappa := by linarith
  have hkl : contactKappa*balancedLambda≤(427:ℝ)/250*(357/500) :=
    mul_le_mul (by linarith) hlU.le hlP.le (by norm_num)
  have hb := mul_le_mul hkl (add_le_add (le_refl 1) hArU) (by linarith) (by norm_num)
  norm_num at hb
  linarith

theorem trial_noncontact_distances (p : ℝ) (hp : (97:ℝ)/2≤p) :
    SquareAntiprismVerification.dB (trialHeight p)=2*SquareAntiprismVerification.dA (trialHeight p) ∧
    2*tau≤SquareAntiprismVerification.dD (trialHeight p) := by
  have hp0 : 0<p := by linarith
  have hh : packingHeight≤trialHeight p := by
    dsimp [trialHeight]
    have := div_nonneg (mul_nonneg tau_pos.le balancedD_pos.le) (by positivity : 0≤2*p)
    linarith
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hsP := Real.sqrt_nonneg (2:ℝ)
  have hsU : √(2:ℝ)<2 := by nlinarith
  have hd : 2*tau≤SquareAntiprismVerification.dD packingHeight := by
    dsimp [SquareAntiprismVerification.dD,tau,packingHeight]
    nlinarith
  refine ⟨by dsimp [SquareAntiprismVerification.dA,SquareAntiprismVerification.dB]; ring,?_⟩
  dsimp [SquareAntiprismVerification.dD] at hd ⊢
  nlinarith [mul_nonneg (by linarith : 0≤2-√(2:ℝ)) (sub_nonneg.mpr hh)]

theorem trial_noncontact_small (p : ℝ) (hp : (97:ℝ)/2≤p) :
    tau^p*(4*(SquareAntiprismVerification.dB (trialHeight p))^(-p)+
      8*(SquareAntiprismVerification.dD (trialHeight p))^(-p)) < 16*(2:ℝ)^(-p) := by
  have hp0 : 0<p := by linarith
  have htr := trial_ceiling_trial_in_range p hp
  have hA : 0<SquareAntiprismVerification.dA (trialHeight p) := by
    dsimp [SquareAntiprismVerification.dA]
    linarith [htr.2]
  have htp := Real.rpow_pos_of_pos tau_pos p
  have htwo := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (-p)
  obtain ⟨hdB,hdD⟩ := trial_noncontact_distances p hp
  have hB : tau^p*(SquareAntiprismVerification.dB (trialHeight p))^(-p)<2*(2:ℝ)^(-p) := by
    rw [hdB,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hA.le]
    have h := mul_lt_mul_of_pos_right (trial_square_normalized_lt_two p hp) htwo
    nlinarith
  have hD : tau^p*(SquareAntiprismVerification.dD (trialHeight p))^(-p)≤(2:ℝ)^(-p) := by
    have h := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) tau_pos) hdD (by linarith : -p≤0)) htp.le
    rw [mul_comm 2 tau,trial_normalized_rpow p 2 (by norm_num)] at h
    exact h
  nlinarith

theorem trial_two_power_small (p : ℝ) (hp : (97:ℝ)/2≤p) :
    16*(2:ℝ)^(-p)<1/10^6 := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith : -p≤-(48:ℝ))
  norm_num [Real.rpow_neg,Real.rpow_natCast] at h
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  linarith

theorem trial_contact_uniform (p : ℝ) (hp : (97:ℝ)/2≤p) :
    tau^p*(8*(SquareAntiprismVerification.dA (trialHeight p))^(-p)+
      8*(SquareAntiprismVerification.dC (trialHeight p))^(-p)) + 1/10^6 < (1547:ℝ)/100 := by
  have hc := (trial_ceiling_contact_trial p hp).2
  obtain ⟨hAr,hArU,hBr,hBrU⟩ := trial_error_ratios p hp
  obtain ⟨_,_,_,_,hkL,hkU,_,_⟩ := tail_geometric_constants
  obtain ⟨_,_,_,hlU⟩ := tail_lambda_constants
  have hlP : 0<balancedLambda := Real.exp_pos _
  have hkP : 0<contactKappa := by linarith
  have hka := mul_le_mul (show contactKappa≤(427:ℝ)/250 by linarith) hArU hAr (by norm_num)
  have herr := add_le_add hka hBrU
  have hspos : 0≤contactKappa*(trialA/(p-trialA))+trialB/(p-trialB) := by positivity
  have hb := mul_le_mul (show 8*balancedLambda≤8*((357:ℝ)/500) by linarith) herr hspos (by norm_num)
  have hC := tail_Cmin_constants.2
  norm_num at hb
  simp only [div_eq_mul_inv] at hc hb
  linarith

theorem trial_energy_formula (p a : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1) :
    squaredEnergy p (X a)=SquareAntiprismVerification.G (2*p) a := by
  rw [squaredEnergy_eq_upstream,←Blueprint.antiprism_coordinates,
    SquareAntiprismVerification.energy_X_eq_G (2*p) a ha]

theorem trial_ceiling_noncontact_trial (p : ℝ) (hp : (97:ℝ)/2≤p) :
    tau^p*(4*(SquareAntiprismVerification.dB (trialHeight p))^(-p)+
      8*(SquareAntiprismVerification.dD (trialHeight p))^(-p)) < 16*(2:ℝ)^(-p) ∧
    tau^p*squaredEnergy p (X (trialHeight p))<(1547:ℝ)/100 := by
  refine ⟨trial_noncontact_small p hp,?_⟩
  have htr := trial_ceiling_trial_in_range p hp
  rw [trial_energy_formula p _ ⟨htr.1,by linarith [htr.2]⟩]
  have hc := trial_contact_uniform p hp
  have hn := (trial_noncontact_small p hp).trans (trial_two_power_small p hp)
  dsimp [SquareAntiprismVerification.G]
  have he : -(2*p)/2 = -p := by ring
  rw [he]
  nlinarith

#print axioms trial_ceiling_noncontact_trial
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_trial_ceiling.N_family_minimum =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem trial_ceiling_family_minimum (p h : ℝ) (hp : (97:ℝ)/2≤p)
    (hh : h∈Set.Ioo (0:ℝ) 1) (hF : F (2*p) h=0) :
    tau^p*squaredEnergy p (X h)<(1547:ℝ)/100 := by
  have hp0 : 0<2*p := by linarith
  have heq := SquareAntiprismVerification.aStar_unique (2*p) hp0.le h hh hF
  have htr := trial_ceiling_trial_in_range p hp
  have htr' : trialHeight p∈Set.Ioo (0:ℝ) 1 := ⟨htr.1,by linarith [htr.2]⟩
  have hmin := (SquareAntiprismVerification.aStar_family_minimizer (2*p) hp0 (trialHeight p) htr').1
  have he : squaredEnergy p (X h)≤ squaredEnergy p (X (trialHeight p)) := by
    rw [trial_energy_formula p h hh,trial_energy_formula p _ htr',heq]
    exact hmin
  exact (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg tau_pos.le p)).trans_lt
    (trial_ceiling_noncontact_trial p hp).2

#print axioms trial_ceiling_family_minimum
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_trial_ceiling.N_global_minimum_ceiling =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem trial_ceiling_global_minimum_ceiling (p : ℝ) (hp : (97:ℝ)/2≤p)
    (Y : Fin 8→Point)
    (hmin : ∀ Z, IsConfiguration Z → squaredEnergy p Y≤ squaredEnergy p Z) :
    tau^p*squaredEnergy p Y<(1547:ℝ)/100 := by
  have htr := trial_ceiling_trial_in_range p hp
  have hZ := Blueprint.antiprism_is_configuration (trialHeight p) ⟨htr.1,by linarith [htr.2]⟩
  exact (mul_le_mul_of_nonneg_left (hmin _ hZ) (Real.rpow_nonneg tau_pos.le p)).trans_lt
    (trial_ceiling_noncontact_trial p hp).2

#print axioms trial_ceiling_global_minimum_ceiling
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_trial_ceiling.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem trial_ceiling_assemble (p : ℝ) (hp : (97:ℝ)/2≤p) :
    trialHeight p∈Set.Ioo (0:ℝ) (1/3) ∧
    tau^p*squaredEnergy p (X (trialHeight p))<ceiling ∧
    (∀ h, h∈Set.Ioo (0:ℝ) 1 → F (2*p) h=0 → tau^p*squaredEnergy p (X h)<ceiling) ∧
    (∀ Y, (∀ Z, IsConfiguration Z → squaredEnergy p Y≤ squaredEnergy p Z) →
      tau^p*squaredEnergy p Y<ceiling) :=
  ⟨trial_ceiling_trial_in_range p hp,(trial_ceiling_noncontact_trial p hp).2,
    fun h hh hF=>trial_ceiling_family_minimum p h hp hh hF,
    fun Y hY=>trial_ceiling_global_minimum_ceiling p hp Y hY⟩

#print axioms trial_ceiling_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_FI.N_potential_jets.N_tower =====================
section


noncomputable section
open scoped BigOperators Topology
open Real
namespace Blueprint.Thomson.Finite

def jetCoeff (s : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (s + 2 * ((j : ℝ) + 1))

def potentialJet (s : ℝ) : ℕ → ℝ → ℝ
  | 0 => phi s
  | m+1 => fun t => jetCoeff s m * (2-2*t)^(-1-(m : ℝ)-s/2)

@[simp] theorem jetCoeff_zero (s : ℝ) : jetCoeff s 0 = 1 := by simp [jetCoeff]

@[simp] theorem jetCoeff_succ (s : ℝ) (m : ℕ) :
    jetCoeff s (m+1) = jetCoeff s m * (s+2*((m : ℝ)+1)) := by
  simp [jetCoeff, Finset.prod_range_succ]

@[simp] theorem potentialJet_zero (s t : ℝ) : potentialJet s 0 t = phi s t := rfl

@[simp] theorem potentialJet_one (s t : ℝ) :
    potentialJet s 1 t = (2-2*t)^(-1-s/2) := by simp [potentialJet]

theorem jetCoeff_pos (s : ℝ) (hs : 0 ≤ s) (m : ℕ) : 0 < jetCoeff s m := by
  apply Finset.prod_pos
  intro j hj
  have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

theorem hasDerivAt_potentialJet (s t : ℝ) (m : ℕ) (hs : 0 ≤ s) (ht : t < 1) :
    HasDerivAt (potentialJet s m) (potentialJet s (m+1) t) t := by
  cases m with
  | zero =>
    change HasDerivAt (phi s) (potentialJet s 1 t) t
    rw [potentialJet_one]
    exact hasDerivAt_phi s t hs ht
  | succ m =>
    have hb : 0 < 2-2*t := by linarith
    have hd : HasDerivAt (fun x : ℝ => 2-2*x) (-2) t := by
      convert! (hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id t).const_mul 2) using 1 <;> norm_num
    have h := (hd.rpow_const (p := -1-(m : ℝ)-s/2) (Or.inl hb.ne')).const_mul (jetCoeff s m)
    convert! h using 1
    · simp only [potentialJet, jetCoeff_succ, Nat.cast_add, Nat.cast_one]
      have he : -1-((m : ℝ)+1)-s/2 = -1-(m : ℝ)-s/2-1 := by ring
      rw [he]
      ring

theorem potentialJet_pos (s t : ℝ) (m : ℕ) (hs : 0 ≤ s) (ht : t < 1)
    (hm : 0 < m) : 0 < potentialJet s m t := by
  cases m with
  | zero => omega
  | succ m =>
    exact mul_pos (jetCoeff_pos s hs m) (Real.rpow_pos_of_pos (by linarith) _)

theorem potential_jets_tower (s t : ℝ) (m : ℕ) (hs : 0 ≤ s) (ht : t < 1) :
    HasDerivAt (potentialJet s m) (potentialJet s (m+1) t) t ∧
    ContinuousAt (potentialJet s m) t ∧
    (0 < m → 0 < potentialJet s m t) := by
  exact ⟨hasDerivAt_potentialJet s t m hs ht,
    (hasDerivAt_potentialJet s t m hs ht).continuousAt,
    potentialJet_pos s t m hs ht⟩









theorem potential_value_factor (s t : ℝ) :
    1+s*phi s t = (2-2*t)^(-s/2) := by
  by_cases hs : s = 0
  · subst s
    simp
  · simp only [phi, if_neg hs]
    field_simp
    ring

































#check potential_jets_tower
#print axioms potential_jets_tower




end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_newton_hermite.N_power_jets =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

theorem power_jet_zero (z : ℝ) (j k : ℕ) (Q : Polynomial ℝ) (hk : k < j) :
    ((Polynomial.derivative^[k]) ((Polynomial.X-Polynomial.C z)^j * Q)).eval z = 0 := by
  have hdiv : (Polynomial.X-Polynomial.C z)^(j-k) ∣
      (Polynomial.derivative^[k]) ((Polynomial.X-Polynomial.C z)^j * Q) :=
    Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k (dvd_mul_right _ _)
  have hx : Polynomial.X-Polynomial.C z ∣
      (Polynomial.derivative^[k]) ((Polynomial.X-Polynomial.C z)^j * Q) := by
    apply dvd_trans _ hdiv
    simpa only [pow_one] using
      (pow_dvd_pow (Polynomial.X-Polynomial.C z) (show 1 ≤ j-k by omega))
  exact Polynomial.dvd_iff_isRoot.mp hx

theorem power_jet_diagonal (z : ℝ) (j : ℕ) (Q : Polynomial ℝ) :
    ((Polynomial.derivative^[j]) ((Polynomial.X-Polynomial.C z)^j * Q)).eval z =
      (j.factorial : ℝ)*Q.eval z := by
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finset_sum]
  rw [Finset.sum_eq_single 0]
  · simp [Polynomial.iterate_derivative_X_sub_pow_self]
  · intro b hb hb0
    have hb' : b ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have hz : ((Polynomial.derivative^[j-b]) ((Polynomial.X-Polynomial.C z)^j)).eval z = 0 := by
      simpa only [mul_one] using power_jet_zero z j (j-b) 1 (by omega)
    simp [Polynomial.eval_smul, Polynomial.eval_mul, hz]
  · simp









end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_newton_hermite.N_basis_jet =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def newtonBasis (z : ℕ → ℝ) (l : ℕ) : Polynomial ℝ :=
  ∏ k ∈ Finset.range l, (Polynomial.X-Polynomial.C (z k))

def priorMultiplicity (z : ℕ → ℝ) (l : ℕ) (x : ℝ) : ℕ := by
  classical
  exact ((Finset.range l).filter (fun k => z k = x)).card

def newtonRemainder (z : ℕ → ℝ) (l : ℕ) (x : ℝ) : Polynomial ℝ := by
  classical
  exact ∏ k ∈ (Finset.range l).filter (fun k => z k ≠ x), (Polynomial.X-Polynomial.C (z k))

theorem newtonBasis_factor (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    newtonBasis z l = (Polynomial.X-Polynomial.C x)^(priorMultiplicity z l x) *
      newtonRemainder z l x := by
  classical
  have hE : (∏ k ∈ (Finset.range l).filter (fun k => z k = x),
      (Polynomial.X-Polynomial.C (z k))) =
      (Polynomial.X-Polynomial.C x)^(priorMultiplicity z l x) := by
    calc
      _ = ∏ _k ∈ (Finset.range l).filter (fun k => z k = x),
          (Polynomial.X-Polynomial.C x) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [(Finset.mem_filter.mp hk).2]
      _ = _ := by simp [priorMultiplicity]
  calc
    newtonBasis z l =
        (∏ k ∈ (Finset.range l).filter (fun k => z k = x),
          (Polynomial.X-Polynomial.C (z k))) * newtonRemainder z l x :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.range l)
        (fun k => z k = x) (fun k => Polynomial.X-Polynomial.C (z k))).symm
    _ = _ := by rw [hE]

theorem newtonRemainder_eval (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    (newtonRemainder z l x).eval x =
      ∏ k ∈ (Finset.range l).filter (fun k => z k ≠ x), (x-z k) := by
  classical
  simp [newtonRemainder, Polynomial.eval_prod]

theorem newtonRemainder_eval_ne_zero (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    (newtonRemainder z l x).eval x ≠ 0 := by
  classical
  rw [newtonRemainder_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (Finset.mem_filter.mp hk).2.symm

theorem newtonBasis_degree (z : ℕ → ℝ) (l : ℕ) : (newtonBasis z l).degree = l := by
  rw [newtonBasis, Polynomial.degree_prod_of_monic]
  · simp
  · intro k hk
    exact Polynomial.monic_X_sub_C (z k)

theorem newtonBasis_jet_zero (z : ℕ → ℝ) (l : ℕ) (x : ℝ) (k : ℕ)
    (hk : k < priorMultiplicity z l x) :
    ((Polynomial.derivative^[k]) (newtonBasis z l)).eval x = 0 := by
  rw [newtonBasis_factor z l x]
  exact power_jet_zero x (priorMultiplicity z l x) k (newtonRemainder z l x) hk

theorem newtonBasis_jet_diagonal (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[priorMultiplicity z l x]) (newtonBasis z l)).eval x =
      ((priorMultiplicity z l x).factorial : ℝ)*(newtonRemainder z l x).eval x := by
  rw [newtonBasis_factor z l x]
  exact power_jet_diagonal x (priorMultiplicity z l x) (newtonRemainder z l x)

theorem newtonBasis_jet_diagonal_ne_zero (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[priorMultiplicity z l x]) (newtonBasis z l)).eval x ≠ 0 := by
  rw [newtonBasis_jet_diagonal]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (newtonRemainder_eval_ne_zero z l x)












end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_newton_hermite.N_divided_difference_monomials =====================
section


/-! Root-authorized implementation repair: exact repeated monic deflation replaces
an auxiliary complete-homogeneous polynomial construction. The source confluent
recurrence and its repeated-node factorial branch remain the same. -/
noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def polynomialDeflate (x : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P /ₘ (Polynomial.X-Polynomial.C x)

theorem polynomialDeflate_decomposition (x : ℝ) (P : Polynomial ℝ) :
    P = Polynomial.C (P.eval x)+(Polynomial.X-Polynomial.C x)*polynomialDeflate x P := by
  have h := (Polynomial.modByMonic_add_div P (Polynomial.X-Polynomial.C x)).symm
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  exact h

theorem polynomialDeflate_eval_relation (x y : ℝ) (P : Polynomial ℝ) :
    P.eval y = P.eval x+(y-x)*(polynomialDeflate x P).eval y := by
  have h := congrArg (Polynomial.eval y) (polynomialDeflate_decomposition x P)
  simpa only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X] using h

theorem polynomialDeflate_eval_swap (x y : ℝ) (P : Polynomial ℝ) :
    (polynomialDeflate x P).eval y = (polynomialDeflate y P).eval x := by
  by_cases hxy : x = y
  · subst y; rfl
  have h₁ := polynomialDeflate_eval_relation x y P
  have h₂ := polynomialDeflate_eval_relation y x P
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hxy))
  nlinarith [h₁, h₂]

theorem polynomialDeflate_commute (x y : ℝ) (P : Polynomial ℝ) :
    polynomialDeflate x (polynomialDeflate y P) = polynomialDeflate y (polynomialDeflate x P) := by
  have hX := polynomialDeflate_decomposition x P
  have hY := polynomialDeflate_decomposition y P
  have hXY := polynomialDeflate_decomposition y (polynomialDeflate x P)
  have hYX := polynomialDeflate_decomposition x (polynomialDeflate y P)
  rw [← polynomialDeflate_eval_swap x y P] at hYX
  have hC := congrArg (Polynomial.C : ℝ → Polynomial ℝ) (polynomialDeflate_eval_relation x y P)
  simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub] at hC
  apply mul_left_cancel₀
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero x) (Polynomial.X_sub_C_ne_zero y))
  linear_combination hX-hY+(Polynomial.X-Polynomial.C x)*hXY-
    (Polynomial.X-Polynomial.C y)*hYX-hC











theorem polynomialDeflate_taylor_coeff (x : ℝ) (P : Polynomial ℝ) (n : ℕ) :
    (Polynomial.taylor x (polynomialDeflate x P)).coeff n = (Polynomial.taylor x P).coeff (n+1) := by
  have h := congrArg (Polynomial.taylor x) (polynomialDeflate_decomposition x P)
  simp only [map_add, Polynomial.taylor_C, Polynomial.taylor_mul, map_sub,
    Polynomial.taylor_X, add_sub_cancel_right] at h
  have hc := congrArg (fun Q : Polynomial ℝ => Q.coeff (n+1)) h
  simpa only [Polynomial.coeff_add, Polynomial.coeff_C, Nat.add_one_ne_zero, ite_false,
    Polynomial.coeff_X_mul, zero_add] using hc.symm

theorem polynomialDeflate_iterate_taylor_coeff (x : ℝ) (P : Polynomial ℝ) (k n : ℕ) :
    (Polynomial.taylor x ((polynomialDeflate x)^[k] P)).coeff n =
      (Polynomial.taylor x P).coeff (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', polynomialDeflate_taylor_coeff, ih]
    congr 1
    omega

theorem polynomialDeflate_iterate_eval (x : ℝ) (P : Polynomial ℝ) (k : ℕ) :
    ((polynomialDeflate x)^[k] P).eval x =
      ((Polynomial.derivative^[k]) P).eval x / (k.factorial : ℝ) := by
  have h := polynomialDeflate_iterate_taylor_coeff x P k 0
  simp only [zero_add, Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero, LinearMap.id_apply] at h
  rw [h, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have hf := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := k)) P
  have hev := congrArg (Polynomial.eval x) hf
  change (k.factorial • Polynomial.hasseDeriv k P).eval x =
    ((Polynomial.derivative^[k]) P).eval x at hev
  simpa only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, mul_comm] using hev













end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_newton_hermite.N_polynomial_newton =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def polynomialJets (P : Polynomial ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.derivative^[k]) P).eval x

def polynomialDeflateBlock (z : ℕ → ℝ) (start : ℕ) : ℕ → Polynomial ℝ → Polynomial ℝ
  | 0, P => P
  | k+1, P => polynomialDeflate (z (start+k)) (polynomialDeflateBlock z start k P)

def polynomialDD (z : ℕ → ℝ) (P : Polynomial ℝ) (k start : ℕ) : ℝ :=
  (polynomialDeflateBlock z start k P).eval (z (start+k))

def confluentTable (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ
  | 0, start => J 0 (z start)
  | k+1, start => if z (start+k+1) = z start then
      J (k+1) (z start) / ((k+1).factorial : ℝ)
    else (confluentTable z J k (start+1)-confluentTable z J k start) /
      (z (start+k+1)-z start)

def GroupedPrefix (z : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ start k, start+k < N → z (start+k) = z start →
    ∀ j ≤ k, z (start+j) = z start

theorem polynomialDeflateBlock_commute (z : ℕ → ℝ) (start k : ℕ) (x : ℝ) (P : Polynomial ℝ) :
    polynomialDeflateBlock z start k (polynomialDeflate x P) =
      polynomialDeflate x (polynomialDeflateBlock z start k P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [polynomialDeflateBlock, ih]
    exact polynomialDeflate_commute (z (start+k)) x _

theorem polynomialDeflateBlock_head (z : ℕ → ℝ) (start k : ℕ) (P : Polynomial ℝ) :
    polynomialDeflateBlock z start (k+1) P =
      polynomialDeflateBlock z (start+1) k (polynomialDeflate (z start) P) := by
  induction k with
  | zero => simp [polynomialDeflateBlock]
  | succ k ih =>
    change polynomialDeflate (z (start+(k+1))) (polynomialDeflateBlock z start (k+1) P) =
      polynomialDeflate (z ((start+1)+k))
        (polynomialDeflateBlock z (start+1) k (polynomialDeflate (z start) P))
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      congrArg (polynomialDeflate (z (start+(k+1)))) ih

theorem polynomialDD_rotate (z : ℕ → ℝ) (P : Polynomial ℝ) (k start : ℕ) :
    polynomialDD z P k start = (polynomialDeflateBlock z (start+1) k P).eval (z start) := by
  cases k with
  | zero => simp [polynomialDD, polynomialDeflateBlock]
  | succ k =>
    rw [polynomialDD, polynomialDeflateBlock_head, polynomialDeflateBlock_commute,
      polynomialDeflate_eval_swap]
    simp only [polynomialDeflateBlock, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem polynomialDD_secant (z : ℕ → ℝ) (P : Polynomial ℝ) (k start : ℕ)
    (hne : z (start+k+1) ≠ z start) :
    polynomialDD z P (k+1) start =
      (polynomialDD z P k (start+1)-polynomialDD z P k start)/(z (start+k+1)-z start) := by
  rw [polynomialDD_rotate z P k start]
  rw [polynomialDD, polynomialDeflateBlock_head, polynomialDeflateBlock_commute]
  have h := polynomialDeflate_eval_relation (z start) (z (start+k+1))
    (polynomialDeflateBlock z (start+1) k P)
  apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
  simp only [polynomialDD]
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (show (polynomialDeflate (z start) (polynomialDeflateBlock z (start+1) k P)).eval
      (z (start+k+1)) * (z (start+k+1)-z start) =
      (polynomialDeflateBlock z (start+1) k P).eval (z (start+k+1)) -
      (polynomialDeflateBlock z (start+1) k P).eval (z start) by nlinarith [h])

theorem polynomialDeflateBlock_constant (z : ℕ → ℝ) (start k : ℕ) (x : ℝ)
    (P : Polynomial ℝ) (hz : ∀ j < k, z (start+j) = x) :
    polynomialDeflateBlock z start k P = (polynomialDeflate x)^[k] P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polynomialDeflateBlock, hz k (by omega), ih (fun j hj => hz j (by omega)),
      Function.iterate_succ_apply']

theorem confluentTable_polynomialDD (z : ℕ → ℝ) (P : Polynomial ℝ) (N : ℕ)
    (hz : GroupedPrefix z N) (k start : ℕ) (hbound : start+k < N) :
    confluentTable z (polynomialJets P) k start = polynomialDD z P k start := by
  induction k generalizing start with
  | zero => simp [confluentTable, polynomialDD, polynomialDeflateBlock, polynomialJets]
  | succ k ih =>
    rw [confluentTable]
    split_ifs with he
    · have hall : ∀ j ≤ k+1, z (start+j) = z start :=
        hz start (k+1) hbound (by simpa only [Nat.add_assoc] using he)
      rw [polynomialDD, polynomialDeflateBlock_constant z start (k+1) (z start) P
        (fun j hj => hall j (by omega)), hall (k+1) le_rfl]
      exact (polynomialDeflate_iterate_eval (z start) P (k+1)).symm
    · rw [ih (start+1) (by omega), ih start (by omega)]
      exact (polynomialDD_secant z P k start he).symm

theorem newtonBasis_succ (z : ℕ → ℝ) (N : ℕ) :
    newtonBasis z (N+1) = newtonBasis z N*(Polynomial.X-Polynomial.C (z N)) := by
  exact Finset.prod_range_succ _ N

theorem polynomial_newton_remainder (z : ℕ → ℝ) (P : Polynomial ℝ) (N : ℕ) :
    P = (∑ i ∈ Finset.range N, Polynomial.C (polynomialDD z P i 0)*newtonBasis z i) +
      newtonBasis z N*polynomialDeflateBlock z 0 N P := by
  induction N with
  | zero => simp [newtonBasis, polynomialDeflateBlock]
  | succ N ih =>
    rw [Finset.sum_range_succ, newtonBasis_succ, polynomialDeflateBlock]
    have h := polynomialDeflate_decomposition (z N) (polynomialDeflateBlock z 0 N P)
    simp only [polynomialDD, zero_add] at ih ⊢
    linear_combination ih+newtonBasis z N*h

theorem polynomialDeflate_degree_lt (x : ℝ) (P : Polynomial ℝ) (n : ℕ)
    (h : P.degree < (n+1 : ℕ)) : (polynomialDeflate x P).degree < n := by
  by_cases hP : P = 0
  · simp [hP, polynomialDeflate]
  have hn : P.natDegree < n+1 := by
    rw [Polynomial.degree_eq_natDegree hP] at h
    exact_mod_cast h
  have hle : P.degree ≤ (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hP]
    exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ hn)
  exact (Polynomial.degree_divByMonic_lt P (Polynomial.X-Polynomial.C x) hP (by simp)).trans_le hle

theorem polynomialDeflateBlock_zero (z : ℕ → ℝ) (P : Polynomial ℝ) (N start : ℕ)
    (h : P.degree < N) : polynomialDeflateBlock z start N P = 0 := by
  induction N generalizing P start with
  | zero => exact Polynomial.degree_eq_bot.mp (WithBot.lt_coe_bot.mp h)
  | succ N ih =>
    rw [polynomialDeflateBlock_head]
    exact ih _ _ (polynomialDeflate_degree_lt (z start) P N h)

theorem newton_hermite_polynomial_newton (z : ℕ → ℝ) (P : Polynomial ℝ) (N : ℕ)
    (hz : GroupedPrefix z N) (hP : P.degree < N) :
    P = ∑ i ∈ Finset.range N, Polynomial.C (confluentTable z (polynomialJets P) i 0)*newtonBasis z i := by
  have h := polynomial_newton_remainder z P N
  rw [polynomialDeflateBlock_zero z P N 0 hP, mul_zero, add_zero] at h
  calc
    P = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [confluentTable_polynomialDD z P N hz i 0 (by simpa using Finset.mem_range.mp hi)]

#check newton_hermite_polynomial_newton
#print axioms newton_hermite_polynomial_newton
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_newton_hermite.N_stage_invariant =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def newtonHermite (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | l+1 =>
    let H := newtonHermite z J l
    let r := priorMultiplicity z l (z l)
    let c := (J r (z l)-((Polynomial.derivative^[r]) H).eval (z l)) /
      ((Polynomial.derivative^[r]) (newtonBasis z l)).eval (z l)
    H + Polynomial.C c * newtonBasis z l

@[simp] theorem priorMultiplicity_zero (z : ℕ → ℝ) (x : ℝ) :
    priorMultiplicity z 0 x = 0 := by simp [priorMultiplicity]

theorem priorMultiplicity_succ (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    priorMultiplicity z (l+1) x = priorMultiplicity z l x + if z l = x then 1 else 0 := by
  classical
  by_cases h : z l = x <;> simp [priorMultiplicity, Finset.range_add_one, Finset.filter_insert, h]

theorem newtonHermite_jet_update (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ)
    (l k : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[k]) (newtonHermite z J (l+1))).eval x =
    ((Polynomial.derivative^[k]) (newtonHermite z J l)).eval x +
    ((J (priorMultiplicity z l (z l)) (z l) -
      ((Polynomial.derivative^[priorMultiplicity z l (z l)]) (newtonHermite z J l)).eval (z l)) /
      ((Polynomial.derivative^[priorMultiplicity z l (z l)]) (newtonBasis z l)).eval (z l)) *
      ((Polynomial.derivative^[k]) (newtonBasis z l)).eval x := by
  simp only [newtonHermite, ← Module.End.pow_apply, map_add]
  simp only [Module.End.pow_apply, Polynomial.iterate_derivative_C_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

theorem newton_hermite_stage_invariant (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (l : ℕ) :
    (newtonHermite z J l).degree < l ∧
    ∀ (x : ℝ) (k : ℕ), k < priorMultiplicity z l x →
      ((Polynomial.derivative^[k]) (newtonHermite z J l)).eval x = J k x := by
  induction l with
  | zero => simp [newtonHermite]
  | succ l ih =>
    constructor
    · let c := (J (priorMultiplicity z l (z l)) (z l) -
        ((Polynomial.derivative^[priorMultiplicity z l (z l)]) (newtonHermite z J l)).eval (z l)) /
        ((Polynomial.derivative^[priorMultiplicity z l (z l)]) (newtonBasis z l)).eval (z l)
      change (newtonHermite z J l + Polynomial.C c * newtonBasis z l).degree < _
      have hc : (Polynomial.C c * newtonBasis z l).degree ≤ (l : WithBot ℕ) := by
        rw [← newtonBasis_degree z l]
        simpa only [Polynomial.smul_eq_C_mul] using Polynomial.degree_smul_le c (newtonBasis z l)
      have hl : (l : WithBot ℕ) < (l+1 : ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self l)
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (ih.1.trans hl) (hc.trans_lt hl))
    · intro x k hk
      rw [newtonHermite_jet_update]
      by_cases hold : k < priorMultiplicity z l x
      · rw [newtonBasis_jet_zero z l x k hold, mul_zero, add_zero]
        exact ih.2 x k hold
      · have hx : z l = x := by
          by_contra hn
          rw [priorMultiplicity_succ, if_neg hn, add_zero] at hk
          exact hold hk
        subst x
        have hk' : k = priorMultiplicity z l (z l) := by
          rw [priorMultiplicity_succ, if_pos rfl] at hk
          omega
        subst k
        rw [div_mul_cancel₀ _ (newtonBasis_jet_diagonal_ne_zero z l (z l))]
        ring

#check newton_hermite_stage_invariant
#print axioms newton_hermite_stage_invariant
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_newton_hermite.N_confluent_bridge =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def sourceNewtonPolynomial (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range N, Polynomial.C (confluentTable z J i 0)*newtonBasis z i

def sourceNewtonHorner (z : ℕ → ℝ) (c : ℕ → ℝ) : ℕ → ℕ → Polynomial ℝ
  | 0, _ => 0
  | N+1, start => Polynomial.C (c start)+(Polynomial.X-Polynomial.C (z start))*
      sourceNewtonHorner z c N (start+1)

theorem priorMultiplicity_of_window (z : ℕ → ℝ) (N start k : ℕ) (x : ℝ)
    (hbound : start+k < N) (hall : ∀ j ≤ k, z (start+j) = x) :
    k < priorMultiplicity z N x := by
  classical
  have hsub : Finset.Icc start (start+k) ⊆ (Finset.range N).filter (fun i => z i = x) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr (by omega)
    · have h := hall (i-start) (by omega)
      simpa only [Nat.add_sub_of_le hi'.1] using h
  have hcard := Finset.card_le_card hsub
  have hc : (Finset.Icc start (start+k)).card = k+1 := by simp only [Nat.card_Icc]; omega
  rw [hc] at hcard
  exact Nat.lt_of_succ_le hcard

theorem confluentTable_congr_jets (z : ℕ → ℝ) (J K : ℕ → ℝ → ℝ) (N : ℕ)
    (hz : GroupedPrefix z N)
    (hJK : ∀ x k, k < priorMultiplicity z N x → J k x = K k x)
    (k start : ℕ) (hbound : start+k < N) :
    confluentTable z J k start = confluentTable z K k start := by
  induction k generalizing start with
  | zero =>
    apply hJK
    exact priorMultiplicity_of_window z N start 0 (z start) hbound
      (by
        intro j hj
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        simp only [hj0, Nat.add_zero])
  | succ k ih =>
    simp only [confluentTable]
    split_ifs with he
    · rw [hJK (z start) (k+1)
        (priorMultiplicity_of_window z N start (k+1) (z start) hbound
          (hz start (k+1) hbound (by simpa only [Nat.add_assoc] using he)))]
    · rw [ih (start+1) (by omega), ih start (by omega)]

theorem sourceNewtonPolynomial_eq (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (N : ℕ)
    (hz : GroupedPrefix z N) : sourceNewtonPolynomial z J N = newtonHermite z J N := by
  symm
  have hstage := newton_hermite_stage_invariant z J N
  calc
    newtonHermite z J N = ∑ i ∈ Finset.range N,
        Polynomial.C (confluentTable z (polynomialJets (newtonHermite z J N)) i 0)*newtonBasis z i :=
      newton_hermite_polynomial_newton z _ N hz hstage.1
    _ = sourceNewtonPolynomial z J N := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [confluentTable_congr_jets z (polynomialJets (newtonHermite z J N)) J N hz
        hstage.2 i 0 (by simpa using Finset.mem_range.mp hi)]

@[simp] theorem newtonBasis_zero (z : ℕ → ℝ) : newtonBasis z 0 = 1 := by simp [newtonBasis]

theorem shifted_newtonBasis_succ (z : ℕ → ℝ) (start i : ℕ) :
    newtonBasis (fun k => z (start+k)) (i+1) =
      newtonBasis (fun k => z (start+1+k)) i*(Polynomial.X-Polynomial.C (z start)) := by
  simp only [newtonBasis, Finset.prod_range_succ', Nat.add_zero,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem sourceNewtonHorner_eq_sum (z : ℕ → ℝ) (c : ℕ → ℝ) (N start : ℕ) :
    sourceNewtonHorner z c N start = ∑ i ∈ Finset.range N,
      Polynomial.C (c (start+i))*newtonBasis (fun k => z (start+k)) i := by
  induction N generalizing start with
  | zero => simp [sourceNewtonHorner]
  | succ N ih =>
    rw [sourceNewtonHorner, ih, Finset.sum_range_succ']
    simp_rw [shifted_newtonBasis_succ]
    simp only [newtonBasis_zero, Nat.add_zero, mul_one, ← mul_assoc,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [← Finset.sum_mul]
    ring

theorem sourceNewtonHorner_eq (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (N : ℕ) :
    sourceNewtonHorner z (fun i => confluentTable z J i 0) N 0 = sourceNewtonPolynomial z J N := by
  simpa only [sourceNewtonPolynomial, Nat.zero_add] using
    sourceNewtonHorner_eq_sum z (fun i => confluentTable z J i 0) N 0

theorem newton_hermite_confluent_bridge (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (N : ℕ)
    (hz : GroupedPrefix z N) :
    sourceNewtonPolynomial z J N = newtonHermite z J N ∧
    sourceNewtonHorner z (fun i => confluentTable z J i 0) N 0 = newtonHermite z J N :=
  ⟨sourceNewtonPolynomial_eq z J N hz,
    (sourceNewtonHorner_eq z J N).trans (sourceNewtonPolynomial_eq z J N hz)⟩

#check newton_hermite_confluent_bridge
#print axioms newton_hermite_confluent_bridge
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_newton_hermite.N_zero_jets_divisible =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

theorem newton_hermite_zero_jets_divisible (P : Polynomial ℝ) (z : ℝ) (m : ℕ)
    (hjets : ∀ j < m, ((Polynomial.derivative^[j]) P).eval z = 0) :
    (Polynomial.X-Polynomial.C z)^m ∣ P := by
  by_cases hP : P = 0
  · simp [hP]
  cases m with
  | zero => simp
  | succ m =>
    have hm : m < P.rootMultiplicity z :=
      Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative hP
        (fun j hj => hjets j (by omega))
    exact (pow_dvd_pow (Polynomial.X-Polynomial.C z) (Nat.succ_le_of_lt hm)).trans
      (Polynomial.pow_rootMultiplicity_dvd P z)

#check newton_hermite_zero_jets_divisible
#print axioms newton_hermite_zero_jets_divisible
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_newton_hermite.N_unique =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

theorem newton_hermite_unique (n : ℕ) (z : Fin n → ℝ) (m : Fin n → ℕ)
    (P Q : Polynomial ℝ) (hz : Function.Injective z)
    (hP : P.degree < (∑ i, m i)) (hQ : Q.degree < (∑ i, m i))
    (hjets : ∀ i j, j < m i → ((Polynomial.derivative^[j]) P).eval (z i) =
      ((Polynomial.derivative^[j]) Q).eval (z i)) : P = Q := by
  classical
  let W : Polynomial ℝ := ∏ i, (Polynomial.X-Polynomial.C (z i))^(m i)
  have hdiv : W ∣ P-Q := by
    apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact (Polynomial.pairwise_coprime_X_sub_C hz hij).pow
    · intro i
      apply newton_hermite_zero_jets_divisible
      intro j hj
      rw [Polynomial.iterate_derivative_sub, Polynomial.eval_sub, hjets i j hj, sub_self]
  have hdegW : W.degree = (∑ i, m i) := by
    dsimp [W]
    rw [Polynomial.degree_prod_of_monic]
    · simp [Polynomial.degree_pow]
    · intro i hi
      exact (Polynomial.monic_X_sub_C (z i)).pow (m i)
  have hdegR : (P-Q).degree < (∑ i, m i) :=
    lt_of_le_of_lt (Polynomial.degree_sub_le P Q) (max_lt hP hQ)
  apply sub_eq_zero.mp
  by_contra h
  have hle := Polynomial.degree_le_of_dvd hdiv h
  rw [hdegW] at hle
  exact (not_lt_of_ge hle) hdegR

#check newton_hermite_unique
#print axioms newton_hermite_unique
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_sympoly.N_elementary_bridge =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def invariantSubst : Poly3 →ₐ[ℝ] Poly3 :=
  MvPolynomial.aeval (fun i : Fin 3 => ![sigma, e2, e3] i)

def invariantWeight (i : Fin 3) : ℕ := i.val + 1

theorem esymm_fin_three (i : Fin 3) : MvPolynomial.esymm (Fin 3) ℝ (i.val + 1) = ![sigma, e2, e3] i := by
  fin_cases i
  · simp [MvPolynomial.esymm_one, Fin.sum_univ_succ, sigma, add_assoc]
  · have hs : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
        {{0, 1}, {0, 2}, {1, 2}} := by decide
    have h₁ : ({0, 1} : Finset (Fin 3)) ∉
        ({{0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
    have h₂ : ({0, 2} : Finset (Fin 3)) ∉
        ({{1, 2}} : Finset (Finset (Fin 3))) := by decide
    change (∑ t ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)),
      ∏ j ∈ t, (MvPolynomial.X j : Poly3)) = e2
    rw [hs, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
    simp [e2, add_assoc]
  · have hs : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) =
        {Finset.univ} := by decide
    simp [MvPolynomial.esymm, hs, Fin.prod_univ_succ, e3, mul_assoc]
#check esymm_fin_three
#print axioms esymm_fin_three

theorem sympoly_elementary_bridge (p : Poly3) : invariantSubst p = (MvPolynomial.esymmAlgHom (Fin 3) ℝ 3 p).val := by
  rw [MvPolynomial.esymmAlgHom_apply]
  have h : (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℝ (i.val + 1)) =
      fun i : Fin 3 => ![sigma, e2, e3] i := funext esymm_fin_three
  rw [h]
  rfl
#check sympoly_elementary_bridge
#print axioms sympoly_elementary_bridge

theorem invariantSubst_injective  : Function.Injective invariantSubst := by
  intro p q h
  apply MvPolynomial.esymmAlgHom_fin_injective ℝ (n := 3) (m := 3) le_rfl
  apply Subtype.ext
  exact (sympoly_elementary_bridge p).symm.trans (h.trans (sympoly_elementary_bridge q))
#check invariantSubst_injective
#print axioms invariantSubst_injective

theorem invariantSubst_symmetric (p : Poly3) : (invariantSubst p).IsSymmetric := by
  rw [sympoly_elementary_bridge]
  exact (MvPolynomial.esymmAlgHom (Fin 3) ℝ 3 p).property
#check invariantSubst_symmetric
#print axioms invariantSubst_symmetric
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_sympoly.N_monomial_grade =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

theorem sigma_homogeneous  : sigma.IsHomogeneous 1 := by
  exact ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).add
    (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3))).add
      (MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3))
#check sigma_homogeneous
#print axioms sigma_homogeneous

theorem e2_homogeneous  : e2.IsHomogeneous 2 := by
  have h (i : Fin 3) := MvPolynomial.isHomogeneous_X ℝ i
  exact ((h 0 |>.mul (h 1)).add (h 0 |>.mul (h 2))).add (h 1 |>.mul (h 2))
#check e2_homogeneous
#print axioms e2_homogeneous

theorem e3_homogeneous  : e3.IsHomogeneous 3 := by
  exact ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).mul
    (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3))).mul
      (MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3))
#check e3_homogeneous
#print axioms e3_homogeneous

theorem invariantWeight_eq (d : Fin 3 →₀ ℕ) : Finsupp.weight invariantWeight d = d 0 + 2 * d 1 + 3 * d 2 := by
  simp [Finsupp.weight_eq_sum, invariantWeight, Fin.sum_univ_succ,
    smul_eq_mul, mul_comm, add_assoc]
#check invariantWeight_eq
#print axioms invariantWeight_eq

theorem invariantSubst_monomial (d : Fin 3 →₀ ℕ) (c : ℝ) : invariantSubst (MvPolynomial.monomial d c) = MvPolynomial.C c * (sigma ^ d 0 * e2 ^ d 1 * e3 ^ d 2) := by
  rw [invariantSubst, MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_fintype d _ (fun i => pow_zero _)]
  simp [Fin.prod_univ_succ, MvPolynomial.algebraMap_eq, mul_assoc]
#check invariantSubst_monomial
#print axioms invariantSubst_monomial

theorem sympoly_monomial_grade (d : Fin 3 →₀ ℕ) (c : ℝ) : (invariantSubst (MvPolynomial.monomial d c)).IsHomogeneous (Finsupp.weight invariantWeight d) := by
  rw [invariantSubst_monomial, invariantWeight_eq]
  simpa only [one_mul] using
    (((sigma_homogeneous.pow (d 0)).mul (e2_homogeneous.pow (d 1))).mul
      (e3_homogeneous.pow (d 2))).C_mul c
#check sympoly_monomial_grade
#print axioms sympoly_monomial_grade
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_sympoly.N_component_commutation =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem sympoly_component_commutation (p : Poly3) (n : ℕ) :
  invariantSubst (MvPolynomial.weightedHomogeneousComponent invariantWeight n p) =
    MvPolynomial.homogeneousComponent n (invariantSubst p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.weightedHomogeneousComponent_of_mem
      (MvPolynomial.isWeightedHomogeneous_monomial invariantWeight d c rfl)]
    rw [MvPolynomial.homogeneousComponent_of_mem (sympoly_monomial_grade d c)]
    split_ifs <;> simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]

#check sympoly_component_commutation
#print axioms sympoly_component_commutation
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_sympoly.N_bounded_inverse =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem sympoly_bounded_inverse (p : Poly3) (D : ℕ)
    (hs : p.IsSymmetric) (hd : p.totalDegree ≤ D) :
  ∃! q : Poly3, invariantSubst q = p ∧
    ∀ d ∈ q.support, Finsupp.weight invariantWeight d ≤ D := by
  obtain ⟨q, hq⟩ := (MvPolynomial.esymmAlgHom_fin_bijective ℝ 3).surjective ⟨p, hs⟩
  have hS : invariantSubst q = p :=
    (sympoly_elementary_bridge q).trans (congrArg Subtype.val hq)
  have hW : ∀ d ∈ q.support, Finsupp.weight invariantWeight d ≤ D := by
    intro d hdq
    by_contra h
    have hn : D < Finsupp.weight invariantWeight d := lt_of_not_ge h
    have hc : MvPolynomial.weightedHomogeneousComponent invariantWeight
        (Finsupp.weight invariantWeight d) q = 0 := by
      apply invariantSubst_injective
      rw [sympoly_component_commutation, hS, map_zero]
      exact MvPolynomial.homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt hd hn)
    have hcoeff := congrArg (MvPolynomial.coeff d) hc
    simp only [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl,
      MvPolynomial.coeff_zero] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hdq) hcoeff
  refine ⟨q, ⟨hS, hW⟩, ?_⟩
  intro r hr
  exact invariantSubst_injective (hr.1.trans hS.symm)

#check sympoly_bounded_inverse
#print axioms sympoly_bounded_inverse
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_sympoly.N_finite_equivalence =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

abbrev TagIndex (D : ℕ) := {t : Tag // t ∈ InvariantTags D}

def tagExponent (t : Tag) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![t.1, t.2.1, t.2.2]

def exponentTag (d : Fin 3 →₀ ℕ) : Tag := (d 0, d 1, d 2)

def boundedSymmetric (D : ℕ) : Submodule ℝ Poly3 :=
  (MvPolynomial.symmetricSubalgebra (Fin 3) ℝ).toSubmodule ⊓
    MvPolynomial.restrictTotalDegree (Fin 3) ℝ D

@[simp] theorem exponentTag_tagExponent (t : Tag) : exponentTag (tagExponent t) = t := by
  rcases t with ⟨i, j, k⟩
  rfl

@[simp] theorem tagExponent_exponentTag (d : Fin 3 →₀ ℕ) : tagExponent (exponentTag d) = d := by
  ext i
  fin_cases i <;> rfl

theorem tagExponent_injective : Function.Injective tagExponent := by
  intro t u h
  simpa only [exponentTag_tagExponent] using congrArg exponentTag h

@[simp] theorem weight_tagExponent (t : Tag) :
    Finsupp.weight invariantWeight (tagExponent t) = tagWeight t := by
  rw [invariantWeight_eq]
  rfl

@[simp] theorem tagWeight_exponentTag (d : Fin 3 →₀ ℕ) :
    tagWeight (exponentTag d) = Finsupp.weight invariantWeight d := by
  rw [invariantWeight_eq]
  rfl

@[simp] theorem mem_boundedSymmetric (D : ℕ) (p : Poly3) :
    p ∈ boundedSymmetric D ↔ p.IsSymmetric ∧ p.totalDegree ≤ D := by
  simp only [boundedSymmetric, Submodule.mem_inf, Subalgebra.mem_toSubmodule,
    MvPolynomial.mem_symmetricSubalgebra, MvPolynomial.mem_restrictTotalDegree]

def rawInvariantSynthesis (D : ℕ) : (TagIndex D → ℝ) →ₗ[ℝ] Poly3 where
  toFun c := ∑ t : TagIndex D, MvPolynomial.monomial (tagExponent t.val) (c t)
  map_add' c d := by simp [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r c := by simp [Pi.smul_apply, Finset.smul_sum, MvPolynomial.smul_monomial]

@[simp] theorem rawInvariantSynthesis_apply (D : ℕ) (c : TagIndex D → ℝ) :
    rawInvariantSynthesis D c =
      ∑ t : TagIndex D, MvPolynomial.monomial (tagExponent t.val) (c t) := rfl

theorem coeff_rawInvariantSynthesis (D : ℕ) (c : TagIndex D → ℝ) (t : TagIndex D) :
    MvPolynomial.coeff (tagExponent t.val) (rawInvariantSynthesis D c) = c t := by
  classical
  simp only [rawInvariantSynthesis_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single t]
  · simp
  · intro b hb hbt
    have hne : tagExponent b.val ≠ tagExponent t.val := by
      intro h
      exact hbt (Subtype.ext (tagExponent_injective h))
    simp [hne]
  · simp

theorem rawInvariantSynthesis_injective (D : ℕ) :
    Function.Injective (rawInvariantSynthesis D) := by
  intro c e h
  funext t
  have h' := congrArg (MvPolynomial.coeff (tagExponent t.val)) h
  simpa only [coeff_rawInvariantSynthesis] using h'

theorem rawInvariantSynthesis_recover (D : ℕ) (q : Poly3)
    (hq : ∀ d ∈ q.support, Finsupp.weight invariantWeight d ≤ D) :
    rawInvariantSynthesis D (fun t => MvPolynomial.coeff (tagExponent t.val) q) = q := by
  classical
  ext d
  by_cases hd : Finsupp.weight invariantWeight d ≤ D
  · let t : TagIndex D := ⟨exponentTag d, mem_InvariantTags.mpr (by simpa using hd)⟩
    have ht : tagExponent t.val = d := tagExponent_exponentTag d
    simpa only [ht] using coeff_rawInvariantSynthesis D
      (fun t => MvPolynomial.coeff (tagExponent t.val) q) t
  · have hq0 : MvPolynomial.coeff d q = 0 := by
      by_contra h
      exact hd (hq d (MvPolynomial.mem_support_iff.mpr h))
    rw [hq0, rawInvariantSynthesis_apply, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro t ht
    rw [MvPolynomial.coeff_monomial]
    have hne : tagExponent t.val ≠ d := by
      intro h
      apply hd
      rw [← h, weight_tagExponent]
      exact mem_InvariantTags.mp t.property
    simp [hne]

def invariantSynthesis (D : ℕ) : (TagIndex D → ℝ) →ₗ[ℝ] Poly3 :=
  invariantSubst.toLinearMap.comp (rawInvariantSynthesis D)

theorem invariantSynthesis_eq (D : ℕ) (c : TagIndex D → ℝ) :
    invariantSynthesis D c = ∑ t : TagIndex D, c t • invariantMonomial t.val := by
  change invariantSubst (rawInvariantSynthesis D c) = _
  rw [rawInvariantSynthesis_apply, map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [invariantSubst_monomial]
  change MvPolynomial.C (c t) * invariantMonomial t.val = c t • invariantMonomial t.val
  rw [MvPolynomial.C_mul']

theorem invariantSynthesis_mem (D : ℕ) (c : TagIndex D → ℝ) :
    invariantSynthesis D c ∈ boundedSymmetric D := by
  rw [mem_boundedSymmetric]
  constructor
  · exact invariantSubst_symmetric _
  · change (invariantSubst (rawInvariantSynthesis D c)).totalDegree ≤ D
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
    rw [rawInvariantSynthesis_apply, map_sum]
    apply Submodule.sum_mem
    intro t ht
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    exact (sympoly_monomial_grade (tagExponent t.val) (c t)).totalDegree_le.trans
      (by simpa using mem_InvariantTags.mp t.property)

def invariantSynthesisBounded (D : ℕ) :
    (TagIndex D → ℝ) →ₗ[ℝ] boundedSymmetric D :=
  (invariantSynthesis D).codRestrict (boundedSymmetric D) (invariantSynthesis_mem D)

theorem invariantSynthesisBounded_bijective (D : ℕ) :
    Function.Bijective (invariantSynthesisBounded D) := by
  constructor
  · intro c e h
    apply rawInvariantSynthesis_injective D
    apply invariantSubst_injective
    exact congrArg Subtype.val h
  · intro p
    obtain ⟨q, ⟨hS, hq⟩, _⟩ := sympoly_bounded_inverse p.val D
      ((mem_boundedSymmetric D p.val).mp p.property).1
      ((mem_boundedSymmetric D p.val).mp p.property).2
    refine ⟨fun t => MvPolynomial.coeff (tagExponent t.val) q, ?_⟩
    apply Subtype.ext
    change invariantSubst (rawInvariantSynthesis D _) = p.val
    rw [rawInvariantSynthesis_recover D q hq, hS]

/-- Exact invariant coordinates on all symmetric polynomials of bounded degree. -/
def sympoly_finite_equivalence (D : ℕ) :
    (TagIndex D → ℝ) ≃ₗ[ℝ] boundedSymmetric D :=
  LinearEquiv.ofBijective (invariantSynthesisBounded D) (invariantSynthesisBounded_bijective D)





#check sympoly_finite_equivalence
#print axioms sympoly_finite_equivalence


end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_sympoly.N_reynolds_coefficient =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- The normalized average over all six coordinate permutations. -/
def reynolds : Poly3 →ₗ[ℝ] Poly3 :=
  (6 : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), (MvPolynomial.rename σ).toLinearMap

/-- Distinct exponent vectors in the coordinate-permutation orbit. -/
def exponentOrbit (α : Fin 3 →₀ ℕ) : Finset (Fin 3 →₀ ℕ) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin 3) => Finsupp.equivMapDomain σ α)






























































































































end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_interpolation.N_orbit_sigma =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def contactSigma (a : ℝ) (r : Fin 5) : ℝ :=
  ∑ j : Fin 3, contacts a (contactRepresentative r j)

def sigmaOrbitOrder : Fin 5 → Fin 5 := ![2,4,3,0,1]

def OrbitSigmaContract : Prop := ∀ a : ℝ, physical a →
  contactSigma a = ![4*a-1,-a+Real.sqrt 2*(1-a),-a-Real.sqrt 2*(1-a),-a,-1] ∧
  StrictMono (contactSigma a ∘ sigmaOrbitOrder)

theorem sigmaOrbitOrder_bijective : Function.Bijective sigmaOrbitOrder := by decide

theorem contactSigma_values (a : ℝ) :
    contactSigma a = ![4*a-1,-a+Real.sqrt 2*(1-a),-a-Real.sqrt 2*(1-a),-a,-1] := by
  have hq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hqn : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have hinv : (Real.sqrt (2 : ℝ))⁻¹ = Real.sqrt 2/2 := by
    field_simp
    nlinarith
  funext r
  fin_cases r <;>
    norm_num [contactSigma,contactRepresentative,contacts,Fin.sum_univ_succ,div_eq_mul_inv,hinv]
  all_goals try dsimp
  all_goals ring

theorem contact_interpolation_orbit_sigma : OrbitSigmaContract := by
  intro a ha
  refine ⟨contactSigma_values a, ?_⟩
  obtain ⟨hl,hu⟩ := ha
  have hb := packing_endpoint_bounds.1
  have hq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hqn := Real.sqrt_nonneg (2 : ℝ)
  have hq1 : 1 < Real.sqrt (2 : ℝ) := by nlinarith
  have hleft := mul_pos (show 0 < 1-a by linarith) (sub_pos.mpr hq1)
  have hright := mul_pos (show 0 < (1/3 : ℝ)-a by linarith)
    (show 0 < 5+Real.sqrt (2 : ℝ) by positivity)
  have h₀ : -a-Real.sqrt 2*(1-a) < -1 := by nlinarith
  have h₁ : (-1 : ℝ) < -a := by linarith
  have h₂ : -a < 4*a-1 := by linarith
  have h₃ : 4*a-1 < -a+Real.sqrt 2*(1-a) := by nlinarith
  rw [contactSigma_values]
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [sigmaOrbitOrder,Function.comp_def] at *
  all_goals try dsimp
  all_goals linarith

theorem contactSigma_injective (a : ℝ) (ha : physical a) : Function.Injective (contactSigma a) := by
  intro i j hij
  obtain ⟨i',rfl⟩ := sigmaOrbitOrder_bijective.2 i
  obtain ⟨j',rfl⟩ := sigmaOrbitOrder_bijective.2 j
  have he : i' = j' := (contact_interpolation_orbit_sigma a ha).2.injective hij
  rw [he]

#check contact_interpolation_orbit_sigma
#print axioms contact_interpolation_orbit_sigma
#check OrbitSigmaContract
#print axioms OrbitSigmaContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_interpolation.N_standard_rank =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def standardP (x : Fin 3 → ℝ) (i : Fin 3) : ℝ := x i-(∑ j, x j)/3

def standardQ (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  standardP x i^2-(∑ j, standardP x j^2)/3

def standardContactPoint (a : ℝ) (r : Fin 5) : Fin 3 → ℝ :=
  contactTripleEval a (contactRepresentative r)

def regularOrbit : Fin 2 → Fin 5 := ![3,4]

def repeatedLambda (a : ℝ) : Fin 3 → ℝ :=
  ![(a-1)/3,a/2-contactSigma a 1/6,a/2-contactSigma a 2/6]

def StandardRankContract : Prop := ∀ a : ℝ, physical a →
  (∀ r : Fin 2, ∀ c d : ℝ,
    (∀ i, c*standardP (standardContactPoint a (regularOrbit r)) i+
      d*standardQ (standardContactPoint a (regularOrbit r)) i = 0) → c=0 ∧ d=0) ∧
  (∀ r : Fin 3, standardQ (standardContactPoint a (Fin.castAdd 2 r)) =
    repeatedLambda a r • standardP (standardContactPoint a (Fin.castAdd 2 r)))

def standardVandermonde (x : Fin 3 → ℝ) : ℝ := (x 0-x 1)*(x 0-x 2)*(x 1-x 2)
























































theorem standard_repeated_lambda (a : ℝ) (r : Fin 3) :
    standardQ (standardContactPoint a (Fin.castAdd 2 r)) =
      repeatedLambda a r • standardP (standardContactPoint a (Fin.castAdd 2 r)) := by
  funext i
  fin_cases r <;> fin_cases i <;>
    norm_num [standardQ,standardP,standardContactPoint,contactTripleEval,contactRepresentative,
      repeatedLambda,contactSigma,contacts,Fin.sum_univ_succ]
  all_goals try dsimp
  all_goals ring









#check StandardRankContract
#print axioms StandardRankContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_interpolation.N_scalar_lagrange =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def scalarLagrange {n : ℕ} (z v : Fin n → ℝ) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ z v

def ScalarLagrangeContract : Prop := ∀ n : ℕ, ∀ z v : Fin n → ℝ,
  Function.Injective z →
    (scalarLagrange z v).degree < n ∧ (∀ i, (scalarLagrange z v).eval (z i) = v i) ∧
    scalarLagrange z v = ∑ i, Polynomial.C (v i) *
      ∏ j ∈ Finset.univ.erase i,
        (Polynomial.X-Polynomial.C (z j))*Polynomial.C ((z i-z j)⁻¹)

theorem scalarLagrange_degree {n : ℕ} (z v : Fin n → ℝ) (hz : Function.Injective z) :
    (scalarLagrange z v).degree < n := by
  simpa [scalarLagrange] using Lagrange.degree_interpolate_lt (s := Finset.univ) v hz.injOn

theorem scalarLagrange_eval {n : ℕ} (z v : Fin n → ℝ) (hz : Function.Injective z) (i : Fin n) :
    (scalarLagrange z v).eval (z i) = v i :=
  Lagrange.eval_interpolate_at_node v hz.injOn (Finset.mem_univ i)













#check ScalarLagrangeContract
#print axioms ScalarLagrangeContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_interpolation.N_standard_interpolant =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

def standardLinear (a : ℝ) (V : Fin 5 → ℝ) : Polynomial ℝ :=
  scalarLagrange ![-a,-1] ![V 3,V 4]

def standardH (a : ℝ) : Polynomial ℝ :=
  (Polynomial.X+Polynomial.C a)*(Polynomial.X+1)

def standardResidual (a : ℝ) (F G : Fin 5 → ℝ) (i : Fin 3) : ℝ :=
  (F (Fin.castAdd 2 i)+repeatedLambda a i*G (Fin.castAdd 2 i)-
    (standardLinear a F).eval (contactSigma a (Fin.castAdd 2 i))-
    repeatedLambda a i*(standardLinear a G).eval (contactSigma a (Fin.castAdd 2 i))) /
      (standardH a).eval (contactSigma a (Fin.castAdd 2 i))

def standardSlope (a : ℝ) (r : Fin 3 → ℝ) : ℝ :=
  (r 1-r 2)/(contactSigma a 1-contactSigma a 2)
def standardIntercept (a : ℝ) (r : Fin 3 → ℝ) : ℝ :=
  r 1-standardSlope a r*contactSigma a 1
def standardGamma (a : ℝ) (r : Fin 3 → ℝ) : ℝ :=
  2*(r 0-standardIntercept a r-standardSlope a r*contactSigma a 0)/(a-1)
def standardBeta (a : ℝ) (r : Fin 3 → ℝ) : ℝ := standardSlope a r+standardGamma a r/6
def standardAlpha (a : ℝ) (r : Fin 3 → ℝ) : ℝ := standardIntercept a r-standardGamma a r*a/2

def standardFStar (a : ℝ) (F G : Fin 5 → ℝ) : Polynomial ℝ :=
  standardLinear a F+standardH a*(Polynomial.C (standardAlpha a (standardResidual a F G))+
    Polynomial.C (standardBeta a (standardResidual a F G))*Polynomial.X)

def standardGStar (a : ℝ) (F G : Fin 5 → ℝ) : Polynomial ℝ :=
  standardLinear a G+Polynomial.C (standardGamma a (standardResidual a F G))*standardH a

def StandardInterpolantContract : Prop := ∀ a : ℝ, physical a → ∀ F G : Fin 5 → ℝ,
  (standardFStar a F G).natDegree ≤ 3 ∧ (standardGStar a F G).natDegree ≤ 2 ∧
  (∀ r : Fin 2,
    (standardFStar a F G).eval (contactSigma a (regularOrbit r)) = F (regularOrbit r) ∧
    (standardGStar a F G).eval (contactSigma a (regularOrbit r)) = G (regularOrbit r)) ∧
  (∀ i : Fin 3,
    (standardFStar a F G).eval (contactSigma a (Fin.castAdd 2 i))+
      repeatedLambda a i*(standardGStar a F G).eval (contactSigma a (Fin.castAdd 2 i)) =
        F (Fin.castAdd 2 i)+repeatedLambda a i*G (Fin.castAdd 2 i))


theorem standardRegularNodes_injective (a : ℝ) (ha : physical a) :
    Function.Injective (![-a,-1] : Fin 2 → ℝ) := by
  have hu := ha.2
  intro i j he
  fin_cases i <;> fin_cases j <;> norm_num at * <;> linarith

theorem standardLinear_degree (a : ℝ) (ha : physical a) (V : Fin 5 → ℝ) :
    (standardLinear a V).natDegree ≤ 1 := by
  have hd : (standardLinear a V).degree < 2 :=
    scalarLagrange_degree _ _ (standardRegularNodes_injective a ha)
  by_cases hz : standardLinear a V = 0
  · simp [hz]
  have h : (standardLinear a V).natDegree < 2 := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hd
  omega

theorem standardLinear_regular (a : ℝ) (ha : physical a) (V : Fin 5 → ℝ) (r : Fin 2) :
    (standardLinear a V).eval (contactSigma a (regularOrbit r)) = V (regularOrbit r) := by
  have h := scalarLagrange_eval ![-a,-1] ![V 3,V 4] (standardRegularNodes_injective a ha) r
  fin_cases r <;> simpa [standardLinear,regularOrbit,contactSigma_values] using h

theorem standardH_eval (a x : ℝ) : (standardH a).eval x = (x+a)*(x+1) := by
  simp [standardH]

theorem standardH_regular (a : ℝ) (r : Fin 2) :
    (standardH a).eval (contactSigma a (regularOrbit r)) = 0 := by
  rw [standardH_eval,contactSigma_values]
  fin_cases r <;> norm_num [regularOrbit]
  all_goals try dsimp
  all_goals simp

theorem standardH_repeated_ne (a : ℝ) (ha : physical a) (i : Fin 3) :
    (standardH a).eval (contactSigma a (Fin.castAdd 2 i)) ≠ 0 := by
  have h3 : contactSigma a (Fin.castAdd 2 i) ≠ contactSigma a 3 :=
    (contactSigma_injective a ha).ne (by fin_cases i <;> decide)
  have h4 : contactSigma a (Fin.castAdd 2 i) ≠ contactSigma a 4 :=
    (contactSigma_injective a ha).ne (by fin_cases i <;> decide)
  have h3v : contactSigma a 3 = -a := by rw [contactSigma_values]; rfl
  have h4v : contactSigma a 4 = -1 := by rw [contactSigma_values]; rfl
  rw [h3v] at h3
  rw [h4v] at h4
  rw [standardH_eval]
  apply mul_ne_zero <;> intro he
  · apply h3; linarith
  · apply h4; linarith

theorem standard_coeff_interpolation (a : ℝ) (ha : physical a) (r : Fin 3 → ℝ) (i : Fin 3) :
    standardAlpha a r+standardBeta a r*contactSigma a (Fin.castAdd 2 i)+
      standardGamma a r*repeatedLambda a i = r i := by
  have hd : contactSigma a 1-contactSigma a 2 ≠ 0 :=
    sub_ne_zero.mpr ((contactSigma_injective a ha).ne (by decide))
  have ha1 : a-1 ≠ 0 := by have hu := ha.2; linarith
  have hl1 : standardIntercept a r+standardSlope a r*contactSigma a 1 = r 1 := by
    unfold standardIntercept
    ring
  have hl2 : standardIntercept a r+standardSlope a r*contactSigma a 2 = r 2 := by
    unfold standardIntercept standardSlope
    field_simp
    <;> ring
  have hg : standardGamma a r*(a-1) =
      2*(r 0-standardIntercept a r-standardSlope a r*contactSigma a 0) := by
    unfold standardGamma
    field_simp
  have hlambda0 : repeatedLambda a 0-a/2+contactSigma a 0/6 = (a-1)/2 := by
    rw [contactSigma_values]
    dsimp [repeatedLambda]
    ring
  have hlambda1 : repeatedLambda a 1-a/2+contactSigma a 1/6 = 0 := by
    dsimp [repeatedLambda]
    ring
  have hlambda2 : repeatedLambda a 2-a/2+contactSigma a 2/6 = 0 := by
    dsimp [repeatedLambda]
    ring
  have he : standardAlpha a r+standardBeta a r*contactSigma a (Fin.castAdd 2 i)+
      standardGamma a r*repeatedLambda a i =
      standardIntercept a r+standardSlope a r*contactSigma a (Fin.castAdd 2 i)+
      standardGamma a r*(repeatedLambda a i-a/2+contactSigma a (Fin.castAdd 2 i)/6) := by
    unfold standardAlpha standardBeta
    ring
  rw [he]
  fin_cases i
  · change standardIntercept a r+standardSlope a r*contactSigma a 0+
      standardGamma a r*(repeatedLambda a 0-a/2+contactSigma a 0/6) = r 0
    rw [hlambda0]
    nlinarith [hg]
  · change standardIntercept a r+standardSlope a r*contactSigma a 1+
      standardGamma a r*(repeatedLambda a 1-a/2+contactSigma a 1/6) = r 1
    rw [hlambda1,mul_zero,add_zero]
    exact hl1
  · change standardIntercept a r+standardSlope a r*contactSigma a 2+
      standardGamma a r*(repeatedLambda a 2-a/2+contactSigma a 2/6) = r 2
    rw [hlambda2,mul_zero,add_zero]
    exact hl2

theorem standard_interpolant_regular (a : ℝ) (ha : physical a) (F G : Fin 5 → ℝ)
    (r : Fin 2) :
    (standardFStar a F G).eval (contactSigma a (regularOrbit r)) = F (regularOrbit r) ∧
    (standardGStar a F G).eval (contactSigma a (regularOrbit r)) = G (regularOrbit r) := by
  simp [standardFStar,standardGStar,standardH_regular,standardLinear_regular a ha]

theorem standard_interpolant_repeated (a : ℝ) (ha : physical a) (F G : Fin 5 → ℝ)
    (i : Fin 3) :
    (standardFStar a F G).eval (contactSigma a (Fin.castAdd 2 i))+
      repeatedLambda a i*(standardGStar a F G).eval (contactSigma a (Fin.castAdd 2 i)) =
        F (Fin.castAdd 2 i)+repeatedLambda a i*G (Fin.castAdd 2 i) := by
  have hH := standardH_repeated_ne a ha i
  have hr : (standardH a).eval (contactSigma a (Fin.castAdd 2 i))*standardResidual a F G i =
      F (Fin.castAdd 2 i)+repeatedLambda a i*G (Fin.castAdd 2 i)-
      (standardLinear a F).eval (contactSigma a (Fin.castAdd 2 i))-
      repeatedLambda a i*(standardLinear a G).eval (contactSigma a (Fin.castAdd 2 i)) := by
    unfold standardResidual
    field_simp
  have hc := standard_coeff_interpolation a ha (standardResidual a F G) i
  simp only [standardFStar,standardGStar,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  calc
    _ = (standardLinear a F).eval (contactSigma a (Fin.castAdd 2 i))+
        repeatedLambda a i*(standardLinear a G).eval (contactSigma a (Fin.castAdd 2 i))+
        (standardH a).eval (contactSigma a (Fin.castAdd 2 i)) *
        (standardAlpha a (standardResidual a F G)+standardBeta a (standardResidual a F G)*
          contactSigma a (Fin.castAdd 2 i)+standardGamma a (standardResidual a F G)*repeatedLambda a i) := by ring
    _ = _ := by rw [hc,hr]; ring

theorem polynomial_affine_natDegree (c d : ℝ) :
    (Polynomial.C c+Polynomial.C d*Polynomial.X).natDegree ≤ 1 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · simp
  · simpa using (Polynomial.natDegree_mul_le (p := Polynomial.C d) (q := (Polynomial.X : Polynomial ℝ)))

theorem standardH_degree (a : ℝ) : (standardH a).natDegree ≤ 2 := by
  have h1 : (Polynomial.X+Polynomial.C a).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have h2 : (Polynomial.X+1 : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  exact Polynomial.natDegree_mul_le.trans (by omega)

theorem standardFStar_degree (a : ℝ) (ha : physical a) (F G : Fin 5 → ℝ) :
    (standardFStar a F G).natDegree ≤ 3 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact (standardLinear_degree a ha F).trans (by decide)
  · apply Polynomial.natDegree_mul_le.trans
    have hH := standardH_degree a
    have hc := polynomial_affine_natDegree (standardAlpha a (standardResidual a F G))
      (standardBeta a (standardResidual a F G))
    omega

theorem standardGStar_degree (a : ℝ) (ha : physical a) (F G : Fin 5 → ℝ) :
    (standardGStar a F G).natDegree ≤ 2 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact (standardLinear_degree a ha G).trans (by decide)
  · have h := Polynomial.natDegree_mul_le
      (p := Polynomial.C (standardGamma a (standardResidual a F G))) (q := standardH a)
    simpa using h.trans (by simpa using standardH_degree a)









#check StandardInterpolantContract
#print axioms StandardInterpolantContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_moment_kernels.N_canonical_QSR =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
open MvPolynomial

/-- The actual three-variable zonal recurrence used by the certificate. -/
def kernelQPoly : ℕ → Poly3
  | 0 => 1
  | 1 => MvPolynomial.X 2-MvPolynomial.X 0*MvPolynomial.X 1
  | k+2 => C 2*(MvPolynomial.X 2-MvPolynomial.X 0*MvPolynomial.X 1)*kernelQPoly (k+1) -
      (1-MvPolynomial.X 0^2)*(1-MvPolynomial.X 1^2)*kernelQPoly k

def kernelSPoly (k i j : ℕ) : Poly3 := reynolds (MvPolynomial.X 0^i*MvPolynomial.X 1^j*kernelQPoly k)

def repeatSubst (x : Fin 3) : Poly3 →ₐ[ℝ] Poly3 := aeval ![MvPolynomial.X x,MvPolynomial.X x,1]

def kernelRPoly (k i j : ℕ) : Poly3 :=
  C 6*kernelSPoly k i j + repeatSubst 0 (kernelSPoly k i j) +
    repeatSubst 1 (kernelSPoly k i j) + repeatSubst 2 (kernelSPoly k i j) +
    C (if k=0 then (1/7 : ℝ) else 0)

def CanonicalKernelContract : Prop :=
  (∀ k, (kernelQPoly k).totalDegree ≤ 2*k) ∧
  (∀ k i j, (kernelSPoly k i j).totalDegree ≤ i+j+2*k) ∧
  (∀ k i j, (kernelRPoly k i j).totalDegree ≤ i+j+2*k)


theorem polyDegree_add_le (p q : Poly3) (D : ℕ)
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) :
    (p+q).totalDegree ≤ D := (totalDegree_add p q).trans (max_le hp hq)

theorem polyDegree_sub_le (p q : Poly3) (D : ℕ)
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) :
    (p-q).totalDegree ≤ D := (totalDegree_sub p q).trans (max_le hp hq)

theorem polyDegree_mul_le (p q : Poly3) (D E : ℕ)
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ E) :
    (p*q).totalDegree ≤ D+E := (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

theorem polyDegree_C_mul_le (c : ℝ) (p : Poly3) :
    (C c*p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_mul (C c) p

theorem kernelQPoly_degree (k : ℕ) : (kernelQPoly k).totalDegree ≤ 2*k := by
  have hB : ((MvPolynomial.X 2-MvPolynomial.X 0*MvPolynomial.X 1) : Poly3).totalDegree ≤ 2 := by
    apply polyDegree_sub_le
    · simp
    · simpa using totalDegree_mul (MvPolynomial.X 0 : Poly3) (MvPolynomial.X 1)
  have hT (i : Fin 3) : ((1-MvPolynomial.X i^2) : Poly3).totalDegree ≤ 2 := by
    apply polyDegree_sub_le <;> simp
  induction k using Nat.twoStepInduction with
  | zero => simp [kernelQPoly]
  | one => simpa [kernelQPoly] using hB
  | more k hk hk1 =>
    rw [kernelQPoly]
    apply polyDegree_sub_le
    · have h := polyDegree_mul_le (C 2*(MvPolynomial.X 2-MvPolynomial.X 0*MvPolynomial.X 1))
        (kernelQPoly (k+1)) 2 (2*(k+1)) ((polyDegree_C_mul_le _ _).trans hB) hk1
      omega
    · have ht := polyDegree_mul_le _ _ 2 2 (hT 0) (hT 1)
      have h := polyDegree_mul_le _ _ (2+2) (2*k) ht hk
      omega

theorem reynolds_degree (p : Poly3) : (reynolds p).totalDegree ≤ p.totalDegree := by
  change ((6 : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), rename σ p).totalDegree ≤ p.totalDegree
  apply (totalDegree_smul_le _ _).trans
  apply totalDegree_finsetSum_le
  intro σ hσ
  exact totalDegree_rename_le σ p

/-- Substitution of affine polynomials does not increase total degree. -/
theorem affine_subst_degree (g : Fin 3 → Poly3) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (p : Poly3) : (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial]
  change (C (p.coeff d) * ∏ i ∈ d.support, g i ^ d i).totalDegree ≤ p.totalDegree
  calc
    _ ≤ (∏ i ∈ d.support, g i ^ d i).totalDegree := polyDegree_C_mul_le _ _
    _ ≤ ∑ i ∈ d.support, (g i ^ d i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ d.support, d i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (totalDegree_pow (g i) (d i)).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ p.totalDegree := le_totalDegree hd

theorem repeatSubst_degree (x : Fin 3) (p : Poly3) :
    (repeatSubst x p).totalDegree ≤ p.totalDegree := by
  apply affine_subst_degree
  intro i
  fin_cases i <;> simp

theorem kernelSPoly_degree (k i j : ℕ) : (kernelSPoly k i j).totalDegree ≤ i+j+2*k := by
  apply (reynolds_degree _).trans
  apply polyDegree_mul_le
  · simpa using totalDegree_mul (MvPolynomial.X 0^i : Poly3) (MvPolynomial.X 1^j)
  · exact kernelQPoly_degree k

theorem kernelRPoly_degree (k i j : ℕ) : (kernelRPoly k i j).totalDegree ≤ i+j+2*k := by
  have hs := kernelSPoly_degree k i j
  unfold kernelRPoly
  apply polyDegree_add_le
  · apply polyDegree_add_le
    · apply polyDegree_add_le
      · apply polyDegree_add_le
        · exact (polyDegree_C_mul_le _ _).trans hs
        · exact (repeatSubst_degree _ _).trans hs
      · exact (repeatSubst_degree _ _).trans hs
    · exact (repeatSubst_degree _ _).trans hs
  · simp







#check kernelQPoly
#check kernelSPoly
#check kernelRPoly
#check CanonicalKernelContract
#print axioms CanonicalKernelContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_interpolation.N_trivial_sign_parts =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def polyLift (p : Polynomial ℝ) (q : Poly3) : Poly3 := p.eval₂ MvPolynomial.C q

def deltaPoly : Poly3 :=
  (MvPolynomial.X 0-MvPolynomial.X 1)*(MvPolynomial.X 0-MvPolynomial.X 2)*
    (MvPolynomial.X 1-MvPolynomial.X 2)

def invariantInterpolant (a : ℝ) (v : Fin 5 → ℝ) : Poly3 :=
  polyLift (scalarLagrange (contactSigma a) v) sigma

def signSigmaNodes (a : ℝ) : Fin 2 → ℝ := ![-a,-1]

def alternatingInterpolant (a : ℝ) (v : Fin 2 → ℝ) : Poly3 :=
  deltaPoly*polyLift (scalarLagrange (signSigmaNodes a) v) sigma

def permutedContact (a : ℝ) (r : Fin 5) (σ : Equiv.Perm (Fin 3)) : Fin 3 → ℝ :=
  contactTripleEval a (contactRepresentative r) ∘ σ

def TrivialSignInterpolationContract : Prop := ∀ a : ℝ, physical a →
  (∀ v : Fin 5 → ℝ, ∀ r : Fin 5, ∀ σ : Equiv.Perm (Fin 3),
    MvPolynomial.eval (permutedContact a r σ) (invariantInterpolant a v) = v r) ∧
  (∀ v : Fin 2 → ℝ, ∀ r : Fin 5, ∀ σ : Equiv.Perm (Fin 3),
    MvPolynomial.eval (permutedContact a r σ) (alternatingInterpolant a v) =
      MvPolynomial.eval (permutedContact a r σ) deltaPoly * ![0,0,0,v 0,v 1] r)

theorem polyLift_eval (p : Polynomial ℝ) (q : Poly3) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (polyLift p q) = p.eval (MvPolynomial.eval x q) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [polyLift,Polynomial.eval₂_add,map_add,Polynomial.eval_add] at *
    rw [hp,hr]
  | monomial n c => simp [polyLift,Polynomial.eval₂_monomial,Polynomial.eval_monomial]

theorem sigma_eval (x : Fin 3 → ℝ) : MvPolynomial.eval x sigma = ∑ i, x i := by
  simp [sigma,Fin.sum_univ_succ]
  ring

theorem sigma_eval_permutedContact (a : ℝ) (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) sigma = contactSigma a r := by
  rw [sigma_eval]
  exact Equiv.sum_comp σ (fun j => contacts a (contactRepresentative r j))

theorem invariantInterpolant_eval (a : ℝ) (ha : physical a) (v : Fin 5 → ℝ)
    (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (invariantInterpolant a v) = v r := by
  rw [invariantInterpolant,polyLift_eval,sigma_eval_permutedContact]
  exact scalarLagrange_eval _ _ (contactSigma_injective a ha) r

theorem deltaPoly_eval (x : Fin 3 → ℝ) :
    MvPolynomial.eval x deltaPoly = (x 0-x 1)*(x 0-x 2)*(x 1-x 2) := by
  simp [deltaPoly]

theorem deltaPoly_eval_ne_iff (x : Fin 3 → ℝ) :
    MvPolynomial.eval x deltaPoly ≠ 0 ↔ Function.Injective x := by
  rw [deltaPoly_eval]
  constructor
  · intro h i j hij
    have h01 : x 0 ≠ x 1 := by intro he; apply h; simp [he]
    have h02 : x 0 ≠ x 2 := by intro he; apply h; simp [he]
    have h12 : x 1 ≠ x 2 := by intro he; apply h; simp [he]
    fin_cases i <;> fin_cases j <;> norm_num at * <;> tauto
  · intro h
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (h.ne (by decide)))
      (sub_ne_zero.mpr (h.ne (by decide)))) (sub_ne_zero.mpr (h.ne (by decide)))

theorem deltaPoly_permute_zero (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3))
    (hx : MvPolynomial.eval x deltaPoly = 0) :
    MvPolynomial.eval (x ∘ σ) deltaPoly = 0 := by
  by_contra hn
  have hi := (deltaPoly_eval_ne_iff (x ∘ σ)).mp hn
  have hix : Function.Injective x := by
    intro i j he
    have he' : (x ∘ σ) (σ.symm i) = (x ∘ σ) (σ.symm j) := by simpa using he
    simpa using congrArg σ (hi he')
  exact (deltaPoly_eval_ne_iff x).mpr hix hx

theorem deltaPoly_repeated (a : ℝ) (r : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a (Fin.castAdd 2 r) σ) deltaPoly = 0 := by
  apply deltaPoly_permute_zero
  rw [deltaPoly_eval]
  fin_cases r <;> simp [contactTripleEval,contactRepresentative]

theorem signSigmaNodes_injective (a : ℝ) (ha : physical a) :
    Function.Injective (signSigmaNodes a) := by
  have hu := ha.2
  intro i j he
  fin_cases i <;> fin_cases j <;> norm_num [signSigmaNodes] at * <;> linarith

theorem alternatingInterpolant_eval (a : ℝ) (ha : physical a) (v : Fin 2 → ℝ)
    (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (alternatingInterpolant a v) =
      MvPolynomial.eval (permutedContact a r σ) deltaPoly * ![0,0,0,v 0,v 1] r := by
  rw [alternatingInterpolant,map_mul,polyLift_eval,sigma_eval_permutedContact]
  fin_cases r
  · have h := deltaPoly_repeated a 0 σ
    change MvPolynomial.eval (permutedContact a 0 σ) deltaPoly = 0 at h
    simp [h]
  · have h := deltaPoly_repeated a 1 σ
    change MvPolynomial.eval (permutedContact a 1 σ) deltaPoly = 0 at h
    simp [h]
  · have h := deltaPoly_repeated a 2 σ
    change MvPolynomial.eval (permutedContact a 2 σ) deltaPoly = 0 at h
    simp [h]
  · change MvPolynomial.eval (permutedContact a 3 σ) deltaPoly *
      (scalarLagrange (signSigmaNodes a) v).eval (contactSigma a 3) =
        MvPolynomial.eval (permutedContact a 3 σ) deltaPoly * v 0
    have he : contactSigma a 3 = signSigmaNodes a 0 := by
      rw [contactSigma_values]
      rfl
    rw [he,scalarLagrange_eval _ _ (signSigmaNodes_injective a ha)]
  · change MvPolynomial.eval (permutedContact a 4 σ) deltaPoly *
      (scalarLagrange (signSigmaNodes a) v).eval (contactSigma a 4) =
        MvPolynomial.eval (permutedContact a 4 σ) deltaPoly * v 1
    have he : contactSigma a 4 = signSigmaNodes a 1 := by
      rw [contactSigma_values]
      rfl
    rw [he,scalarLagrange_eval _ _ (signSigmaNodes_injective a ha)]







#check TrivialSignInterpolationContract
#print axioms TrivialSignInterpolationContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_kernels.N_named_features =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- The literal `P,Q,Z,W,ODD` formulas in canonical.py. -/
def standardPPoly (i : Fin 3) : Poly3 := MvPolynomial.X i-MvPolynomial.C (1/3)*sigma
def standardQPoly (i : Fin 3) : Poly3 :=
  standardPPoly i^2-MvPolynomial.C (1/3)*(∑ j : Fin 3,standardPPoly j^2)
def parityZ : Poly3 := MvPolynomial.X 1+MvPolynomial.X 2
def parityW : Poly3 := MvPolynomial.X 1*MvPolynomial.X 2
def parityOdd : Poly3 := MvPolynomial.X 1-MvPolynomial.X 2

def parityWeight (t : Tag) : ℕ := t.1+t.2.1+2*t.2.2
def parityKey (t : Tag) : TagKey :=
  toLex (parityWeight t,toLex (t.1,toLex (t.2.1,t.2.2)))
def parityLE (t u : Tag) : Prop := parityKey t ≤ parityKey u

local instance : DecidableRel parityLE := fun t u =>
  inferInstanceAs (Decidable (parityKey t ≤ parityKey u))
local instance : IsTrans Tag parityLE := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
local instance : Std.Antisymm parityLE := ⟨fun _ _ h₁ h₂ => by
  have h := congrArg tagOfKey (le_antisymm h₁ h₂)
  exact h⟩
local instance : Std.Total parityLE := ⟨fun t u => le_total (parityKey t) (parityKey u)⟩

def ParityTags (d : ℕ) : Finset Tag :=
  ((Finset.range (d+1)).product
    ((Finset.range (d+1)).product (Finset.range (d/2+1)))).filter
      (fun t => parityWeight t ≤ d)
def parityTagList (d : ℕ) : List Tag := (ParityTags d).sort parityLE

def parityMonomial (t : Tag) : Poly3 :=
  MvPolynomial.X 0^t.1*parityZ^t.2.1*parityW^t.2.2

abbrev StandardTag := Bool × Tag
/-- False labels p; true labels q. Source concatenation is preserved. -/
def standardTagList (d : ℕ) : List StandardTag :=
  (invariantTagList (d-1)).map (false,·) ++ (invariantTagList (d-2)).map (true,·)
def standardRawFeature (minus : Bool) (t : StandardTag) : Poly3 :=
  (if t.1 then
    (if minus then standardQPoly 1-standardQPoly 2 else standardQPoly 0)
   else (if minus then standardPPoly 1-standardPPoly 2 else standardPPoly 0))*
    invariantMonomial t.2

def s3PlusRaw (d : ℕ) : List Poly3 := (invariantTagList d).map invariantMonomial
def s3SignRaw (d : ℕ) : List Poly3 :=
  (invariantTagList (d-3)).map (fun t => deltaPoly*invariantMonomial t)
def s3StandardRaw (minus : Bool) (d : ℕ) : List Poly3 :=
  (standardTagList d).map (standardRawFeature minus)
def s2EvenRaw (d : ℕ) : List Poly3 := (parityTagList d).map parityMonomial
def s2OddRaw (d : ℕ) : List Poly3 :=
  (parityTagList (d-1)).map (fun t => parityOdd*parityMonomial t)

/-- Pivot positions are indices in the actual sorted source lists. -/
def invariantPivots (d : ℕ) : List ℕ :=
  (List.range 5).map (fun i => (invariantTagList d).idxOf (i,0,0))
def signPivots (d : ℕ) : List ℕ :=
  (List.range 2).map (fun i => (invariantTagList (d-3)).idxOf (i,0,0))
def standardPivots (d : ℕ) : List ℕ :=
  (List.range 4).map (fun i => (standardTagList d).idxOf (false,i,0,0)) ++
  (List.range 3).map (fun i => (standardTagList d).idxOf (true,i,0,0))
def evenFiberSizes : Fin 4 → ℕ := ![4,3,3,2]
def oddFiberSizes : Fin 4 → ℕ := ![3,3,2,1]
def parityPivotTags (odd : Bool) : List Tag :=
  (List.finRange 4).flatMap (fun i =>
    (List.range ((if odd then oddFiberSizes else evenFiberSizes) i)).map (fun j => (i.val,j,0)))
def parityPivots (odd : Bool) (d : ℕ) : List ℕ :=
  (parityPivotTags odd).map (fun t => (parityTagList (d-(if odd then 1 else 0))).idxOf t)
def freeRows (n : ℕ) (pivots : List ℕ) : List ℕ :=
  (List.range n).filter (fun i => i ∉ pivots)

def NamedFeaturesContract : Prop :=
  (∀ d, (parityTagList d).Nodup ∧
    (parityTagList d).Pairwise (fun t u => parityKey t ≤ parityKey u) ∧
    ∀ t, t ∈ parityTagList d ↔ parityWeight t ≤ d) ∧
  (∀ d, 4 ≤ d →
    (∀ p ∈ s3PlusRaw d, p.totalDegree ≤ d) ∧
    (∀ p ∈ s3SignRaw d, p.totalDegree ≤ d) ∧
    (∀ b, ∀ p ∈ s3StandardRaw b d, p.totalDegree ≤ d) ∧
    (∀ p ∈ s2EvenRaw d, p.totalDegree ≤ d) ∧
    (∀ p ∈ s2OddRaw d, p.totalDegree ≤ d))

theorem mem_ParityTags {d : ℕ} {t : Tag} : t ∈ ParityTags d ↔ parityWeight t ≤ d := by
  rcases t with ⟨i,j,k⟩
  simp only [ParityTags,Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_,?_,?_⟩,h⟩ <;> dsimp [parityWeight] at h <;> omega

theorem parityTagList_spec (d : ℕ) : (parityTagList d).Nodup ∧
    (parityTagList d).Pairwise (fun t u => parityKey t ≤ parityKey u) ∧
    ∀ t, t ∈ parityTagList d ↔ parityWeight t ≤ d := by
  refine ⟨Finset.sort_nodup _ _,Finset.pairwise_sort (ParityTags d) parityLE,?_⟩
  intro t
  simp only [parityTagList,Finset.mem_sort,mem_ParityTags]

theorem invariantMonomial_degree (t : Tag) : (invariantMonomial t).totalDegree ≤ tagWeight t := by
  have h := (sympoly_monomial_grade (tagExponent t) (1 : ℝ)).totalDegree_le
  rw [weight_tagExponent] at h
  simpa [invariantSubst_monomial,tagExponent,invariantMonomial] using h

theorem sigma_degree : sigma.totalDegree ≤ 1 := sigma_homogeneous.totalDegree_le

theorem standardPPoly_degree (i : Fin 3) : (standardPPoly i).totalDegree ≤ 1 := by
  apply polyDegree_sub_le
  · simp
  · exact (polyDegree_C_mul_le _ _).trans sigma_degree

theorem standardQPoly_degree (i : Fin 3) : (standardQPoly i).totalDegree ≤ 2 := by
  have hp (j : Fin 3) : (standardPPoly j^2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by have h := standardPPoly_degree j; omega)
  apply polyDegree_sub_le
  · exact hp i
  · apply (polyDegree_C_mul_le _ _).trans
    exact MvPolynomial.totalDegree_finsetSum_le (fun j hj => hp j)

theorem deltaPoly_degree : deltaPoly.totalDegree ≤ 3 := by
  have hx (i j : Fin 3) : ((MvPolynomial.X i-MvPolynomial.X j) : Poly3).totalDegree ≤ 1 :=
    polyDegree_sub_le _ _ _ (by simp) (by simp)
  exact polyDegree_mul_le _ _ 2 1
    (polyDegree_mul_le _ _ 1 1 (hx 0 1) (hx 0 2)) (hx 1 2)

theorem parityZ_degree : parityZ.totalDegree ≤ 1 :=
  polyDegree_add_le _ _ _ (by simp) (by simp)
theorem parityW_degree : parityW.totalDegree ≤ 2 :=
  polyDegree_mul_le _ _ 1 1 (by simp) (by simp)
theorem parityOdd_degree : parityOdd.totalDegree ≤ 1 :=
  polyDegree_sub_le _ _ _ (by simp) (by simp)

theorem parityMonomial_degree (t : Tag) : (parityMonomial t).totalDegree ≤ parityWeight t := by
  have hZ : (parityZ^t.2.1).totalDegree ≤ t.2.1 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left t.2.1 parityZ_degree)
  have hW : (parityW^t.2.2).totalDegree ≤ 2*t.2.2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left t.2.2 parityW_degree)
  exact polyDegree_mul_le _ _ (t.1+t.2.1) (2*t.2.2)
    (polyDegree_mul_le _ _ t.1 t.2.1 (by simp) hZ) hW

theorem standardRawFeature_degree (minus : Bool) (t : StandardTag) :
    (standardRawFeature minus t).totalDegree ≤ (if t.1 then 2 else 1)+tagWeight t.2 := by
  apply polyDegree_mul_le
  · cases ht : t.1 <;> cases minus <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact standardPPoly_degree 0
    · exact polyDegree_sub_le _ _ _ (standardPPoly_degree 1) (standardPPoly_degree 2)
    · exact standardQPoly_degree 0
    · exact polyDegree_sub_le _ _ _ (standardQPoly_degree 1) (standardQPoly_degree 2)
  · exact invariantMonomial_degree _





theorem s3SignRaw_degree (d : ℕ) (hd : 4 ≤ d) (p : Poly3) (hp : p ∈ s3SignRaw d) :
    p.totalDegree ≤ d := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  have hw := mem_invariantTagList.mp ht
  exact (polyDegree_mul_le _ _ _ _ deltaPoly_degree (invariantMonomial_degree t)).trans (by omega)

theorem s3StandardRaw_degree (d : ℕ) (hd : 4 ≤ d) (b : Bool) (p : Poly3)
    (hp : p ∈ s3StandardRaw b d) : p.totalDegree ≤ d := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have hw := mem_invariantTagList.mp hu
    exact (standardRawFeature_degree b (false,u)).trans (by dsimp; omega)
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have hw := mem_invariantTagList.mp hu
    exact (standardRawFeature_degree b (true,u)).trans (by dsimp; omega)





















#check NamedFeaturesContract
#print axioms NamedFeaturesContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_kernels.N_parity_nodes =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- The source orders A,C,D,B and C,D,A,B. -/
def parityFiberLabel (odd : Bool) : Fin 4 → Fin 4 :=
  if odd then ![2,3,0,1] else ![0,2,3,1]
def parityFiberSize (odd : Bool) : Fin 4 → ℕ := if odd then oddFiberSizes else evenFiberSizes

/-- Pairs in lexicographic POINTS order, exactly as kernels.py filters them. -/
def parityFiberPairs (odd : Bool) : Fin 4 → List (Fin 4 × Fin 4) :=
  if odd then ![[(0,2),(0,3),(1,3)],[(0,2),(0,3),(1,2)],[(0,1),(2,3)],[(2,3)]]
  else ![[(0,1),(2,2),(2,3),(3,3)],[(0,2),(0,3),(1,3)],[(0,2),(0,3),(1,2)],[(0,0),(2,3)]]

def parityFiberZList (a : ℝ) (odd : Bool) (i : Fin 4) : List ℝ :=
  (parityFiberPairs odd i).map (fun p => contacts a p.1+contacts a p.2)
def parityFiberU (a : ℝ) (odd : Bool) (i : Fin 4) : ℝ := contacts a (parityFiberLabel odd i)
def parityLabelPoints (odd : Bool) : Finset (Fin 3 → Fin 4) :=
  (Finset.univ.biUnion contactLabelOrbit).filter (fun p => p 1 ≤ p 2 ∧ (odd = true → p 1 ≠ p 2))
def parityFiberLabelSet (odd : Bool) (i : Fin 4) : Finset (Fin 3 → Fin 4) :=
  ((parityFiberPairs odd i).map (fun p => ![parityFiberLabel odd i,p.1,p.2])).toFinset

def ParityNodesContract : Prop :=
  (∀ odd i, (parityFiberPairs odd i).length=parityFiberSize odd i) ∧
  (∀ odd, (Finset.univ.biUnion (parityFiberLabelSet odd))=parityLabelPoints odd) ∧
  (∀ odd i j, i≠j → Disjoint (parityFiberLabelSet odd i) (parityFiberLabelSet odd j)) ∧
  (∀ a : ℝ, physical a → ∀ odd,
    Function.Injective (parityFiberU a odd) ∧ ∀ i, (parityFiberZList a odd i).Nodup)

theorem parityFiberPairs_length : ∀ odd i,
    (parityFiberPairs odd i).length=parityFiberSize odd i := by decide

theorem parityFiberLabel_bijective : ∀ odd, Function.Bijective (parityFiberLabel odd) := by decide











theorem parityFiberU_injective (a : ℝ) (ha : physical a) (odd : Bool) :
    Function.Injective (parityFiberU a odd) :=
  (contacts_injective a ha).comp (parityFiberLabel_bijective odd).1

theorem parity_fiber_cross_inequalities (a : ℝ) (ha : physical a) :
    contacts a 2+contacts a 3 < contacts a 0+contacts a 1 ∧
    contacts a 0+contacts a 3 < contacts a 1+contacts a 2 ∧
    contacts a 2+contacts a 3 < contacts a 0+contacts a 0 := by
  have hlo := (contact_order_packing_bounds a ha.1 ha.2).1.1
  have haa := ha.1
  have hau := ha.2
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hr := Real.sqrt_nonneg (2 : ℝ)
  have hr1 : 1 < Real.sqrt 2 := by nlinarith
  have hrne : Real.sqrt 2 ≠ 0 := by positivity
  have hinv : (Real.sqrt 2)⁻¹=Real.sqrt 2/2 := by
    field_simp [hrne]
    nlinarith
  have hp := mul_pos (show 0 < 1-a by linarith) (show 0 < Real.sqrt 2-1 by linarith)
  norm_num [contacts,div_eq_mul_inv,hinv]
  all_goals try dsimp
  constructor
  · linarith
  constructor
  · nlinarith
  · linarith

theorem parityFiberZList_nodup (a : ℝ) (ha : physical a) (odd : Bool) (i : Fin 4) :
    (parityFiberZList a odd i).Nodup := by
  obtain ⟨hD,hDB,hB,hC,hCA,hA,hsum,hsumneg⟩ := contact_order_ordered_contacts a ha
  obtain ⟨hcross0,hcross1,hcross2⟩ := parity_fiber_cross_inequalities a ha
  cases odd <;> fin_cases i <;> simp [parityFiberZList,parityFiberPairs]
  all_goals repeat' constructor
  all_goals intro he; linarith









#check ParityNodesContract
#print axioms ParityNodesContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_kernels.N_standard_metric =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def StandardMetricContract : Prop := ∀ x y : Fin 3 → ℝ,
  (∑ i,x i)=0 → (∑ i,y i)=0 →
  x 0*y 0+(x 1-x 2)*(y 1-y 2)/3 = (2/3 : ℝ)*∑ i,x i*y i











#check StandardMetricContract
#print axioms StandardMetricContract
end Blueprint.Thomson.Finite
end
end
