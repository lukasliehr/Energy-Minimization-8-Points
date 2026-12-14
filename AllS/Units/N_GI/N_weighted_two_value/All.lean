import AllS.Units.N_GI.N_minimizer_exists.All
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Blueprint.All
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Lean_Code.PackingLoss
import Lean_Code.All3
import AllS.Units.N_GI.N_contact_taylor.All
import Lean_Code.All2
import AllS.Units.N_GI.N_contact_spectrum.All

/-! Amalgamation (`tools/pilot/merge.py`) of 46 modules, in this order:
  AllS.Units.N_GI.N_derivative_stability.N_chart_derivative
  AllS.Units.N_GI.N_derivative_stability.N_pair_derivative
  AllS.Units.N_GI.N_derivative_stability.N_metric_bounds
  AllS.Units.N_GI.N_derivative_stability.N_row_error
  AllS.Units.N_GI.N_tail_rational.N_analytic_bounds
  AllS.Units.N_GI.N_weighted_two_value.N_constraint_compact
  AllS.Units.N_GI.N_weighted_two_value.N_weighted_algebra
  AllS.Units.N_GI.N_weighted_two_value.N_tangent_variation
  AllS.Units.N_GI.N_weighted_two_value.N_minimum_and_tangents
  AllS.Units.N_GI.N_weighted_two_value.N_at_most_two
  AllS.Units.N_GI.N_weighted_two_value.N_two_level_algebra
  AllS.Units.N_GI.N_weighted_two_value.N_two_value_formula
  AllS.Units.N_GI.N_weighted_two_value.N_assemble
  Lean_Code.ChartBounds
  Lean_Code.EnergyHessian
  Lean_Code.StationarityCalculus
  AllS.Units.N_GI.N_components.N_closed_degree
  AllS.Units.N_GI.N_components.N_cut_partition
  AllS.Units.N_GI.N_components.N_two_connected
  AllS.Units.N_GI.N_simple_cycles.N_avoiding_path
  AllS.Units.N_GI.N_simple_cycles.N_close_cycle
  AllS.Units.N_GI.N_sector_separation.N_vertex_sectors
  AllS.Units.N_GI.N_face_models.N_active_vertex_model
  AllS.Units.N_GI.N_sector_separation.N_edge_sides
  AllS.Units.N_GI.N_face_models.N_edge_model
  AllS.Units.N_GI.N_face_models.N_isolated_vertex_model
  AllS.Units.N_GI.N_face_models.N_off_graph_model
  AllS.Units.N_GI.N_face_models.N_local_polyhedral
  AllS.Units.N_GI.N_face_convex.N_short_arc_closed
  AllS.Units.N_GI.N_boundary_support.N_initial_left_face
  AllS.Units.N_GI.N_boundary_support.N_next_dart
  AllS.Units.N_GI.N_boundary_support.N_orbit_weak_support
  AllS.Units.N_GI.N_boundary_support.N_strict_support
  AllS.Units.N_GI.N_face_lengths.N_supported_polygon
  AllS.Units.N_GI.N_face_lengths.N_length_three_four
  AllS.Units.N_GI.N_covering.N_face_point_covered
  AllS.Units.N_GI.N_covering.N_sphere_covered
  AllS.Units.N_GI.N_covering.N_no_rattlers
  AllS.Units.N_GI.N_components.N_component_size
  AllS.Units.N_GI.N_components.N_component_unique
  AllS.Units.N_GI.N_boundary_support.N_assemble
  AllS.Units.N_GI.N_convex_domain.N_convexity
  AllS.Units.N_GI.N_convex_domain.N_sublevel_bridge
  Lean_Code.Stationarity
  AllS.Units.N_GI.N_derivative_stability.N_operator_error
  AllS.Units.N_GI.N_derivative_stability.N_singular_lower
-/

-- ===================== AllS.Units.N_GI.N_derivative_stability.N_chart_derivative =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def tangentCLM (i : Fin 8) : TangentCoordinates →L[ℝ] Point :=
  (show TangentCoordinates →ₗ[ℝ] Point from
    { toFun := fun q=>tangentVector q i
      map_add' := fun q v=>tangentVector_add q v i
      map_smul' := fun c q=>tangentVector_smul c q i }).toContinuousLinearMap

@[simp] theorem tangentCLM_apply (i : Fin 8) (q : TangentCoordinates) :
    tangentCLM i q=tangentVector q i := rfl

def chartDerivative (q : TangentCoordinates) (i : Fin 8) : TangentCoordinates →L[ℝ] Point :=
  tangentCLM i - (1/chartRoot q i) •
    (((innerSL ℝ (tangentVector q i)).comp (tangentCLM i)).smulRight (packingReference i))

@[simp] theorem chartDerivative_apply (q ξ : TangentCoordinates) (i : Fin 8) :
    chartDerivative q i ξ=tangentVector ξ i-
      (inner ℝ (tangentVector q i) (tangentVector ξ i)/chartRoot q i) • packingReference i := by
  simp only [chartDerivative,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,tangentCLM_apply]
  module

theorem derivative_stability_chart_derivative (q : TangentCoordinates) (hq : ‖q‖<1) (i : Fin 8) :
    HasFDerivAt (fun z=>orthographicChart z i) (chartDerivative q i) q := by
  have ht := (tangentCLM i).hasFDerivAt (x := q)
  have hbase : 0<1-‖tangentVector q i‖^2 := by
    have hn := (tangentVector_norm_le q i).trans_lt hq
    nlinarith [norm_nonneg (tangentVector q i)]
  have h := (((hasFDerivAt_const (1:ℝ) q).sub ht.norm_sq).sqrt hbase.ne').smul_const (packingReference i)
  have hh := h.add ht
  have hhh : HasFDerivAt (fun z=>orthographicChart z i)
      (((1/(2*chartRoot q i)) • (0-2 • (innerSL ℝ (tangentVector q i)).comp (tangentCLM i))).smulRight (packingReference i)+tangentCLM i) q := hh
  convert hhh using 1
  ext ξ : 1
  simp only [chartDerivative_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,innerSL_apply_apply,tangentCLM_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,zero_sub]
  change tangentVector ξ i - (inner ℝ (tangentVector q i) (tangentVector ξ i)/chartRoot q i) • packingReference i =
    ((1/(2*chartRoot q i))*(-(2*inner ℝ (tangentVector q i) (tangentVector ξ i)))) • packingReference i+tangentVector ξ i
  module

#print axioms derivative_stability_chart_derivative
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_derivative_stability.N_pair_derivative =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def pairDerivative (q : TangentCoordinates) (i j : Fin 8) : TangentCoordinates →L[ℝ] ℝ :=
  2 • (innerSL ℝ (orthographicChart q i-orthographicChart q j)).comp
    (chartDerivative q i-chartDerivative q j)

theorem pair_hasFDerivAt (q : TangentCoordinates) (hq : ‖q‖<1) (i j : Fin 8) :
    HasFDerivAt (fun z=>squaredDistance (orthographicChart z) i j) (pairDerivative q i j) q :=
  ((derivative_stability_chart_derivative q hq i).sub
    (derivative_stability_chart_derivative q hq j)).norm_sq

theorem chartDerivative_orthogonal (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i : Fin 8) :
    inner ℝ (orthographicChart q i) (chartDerivative q i ξ)=0 := by
  have hs := lt_of_lt_of_le (chartRoot_bounds q hq i).1 (chartRoot_bounds q hq i).2.1
  have hP : inner ℝ (packingReference i) (tangentVector ξ i)=0 := by
    rw [real_inner_comm];exact tangentVector_orthogonal ξ i
  change inner ℝ (chartRoot q i • packingReference i+tangentVector q i) (chartDerivative q i ξ)=0
  rw [chartDerivative_apply]
  simp only [inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hP,real_inner_self_eq_norm_sq,packingReference_norm,tangentVector_orthogonal]
  field_simp [hs.ne']
  <;> ring

theorem pairDerivative_apply (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i j : Fin 8) :
    pairDerivative q i j ξ = -2*(inner ℝ (chartDerivative q i ξ) (orthographicChart q j)+
      inner ℝ (orthographicChart q i) (chartDerivative q j ξ)) := by
  simp only [pairDerivative,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply,innerSL_apply_apply,smul_eq_mul,inner_sub_left,inner_sub_right]
  rw [chartDerivative_orthogonal q ξ hq i,chartDerivative_orthogonal q ξ hq j,
    real_inner_comm (orthographicChart q j) (chartDerivative q i ξ)]
  ring

theorem pairDerivative_error_identity (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i j : Fin 8) :
    pairDerivative q i j ξ-contactLinear ξ i j = -2*(
      inner ℝ (tangentVector ξ i) (orthographicChart q j-packingReference j)+
      inner ℝ (orthographicChart q i-packingReference i) (tangentVector ξ j)-
      (inner ℝ (tangentVector q i) (tangentVector ξ i)/chartRoot q i)*inner ℝ (packingReference i) (orthographicChart q j)-
      (inner ℝ (tangentVector q j) (tangentVector ξ j)/chartRoot q j)*inner ℝ (orthographicChart q i) (packingReference j)) := by
  rw [pairDerivative_apply q ξ hq]
  simp only [chartDerivative_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,contactLinear]
  rw [real_inner_comm (packingReference j) (tangentVector ξ i)]
  ring

#print axioms pairDerivative_error_identity
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_derivative_stability.N_metric_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def chartMinRoot (r : ℝ) : ℝ := √(1-r^2)
def chartStretch (r : ℝ) : ℝ := √(2/(1+chartMinRoot r))

theorem chartStretch_nonneg (r : ℝ) : 0≤chartStretch r := Real.sqrt_nonneg _
theorem chartStretch_sq (r : ℝ) : (chartStretch r)^2=2/(1+chartMinRoot r) := by
  apply Real.sq_sqrt
  have h : 0≤chartMinRoot r := Real.sqrt_nonneg _
  positivity

theorem chart_metric_bounds (q : TangentCoordinates) (hq : ‖q‖≤3/10) :
    9/10<chartMinRoot ‖q‖ ∧ chartStretch ‖q‖<20/19 ∧
    1/chartMinRoot ‖q‖<10/9 ∧ chartStretch ‖q‖+1/chartMinRoot ‖q‖<3 := by
  have hr : 0≤‖q‖ := norm_nonneg _
  have hb : 0≤1-‖q‖^2 := by nlinarith
  have hs : (chartMinRoot ‖q‖)^2=1-‖q‖^2 := Real.sq_sqrt hb
  have hsn : 0≤chartMinRoot ‖q‖ := Real.sqrt_nonneg _
  have hsl : 9/10<chartMinRoot ‖q‖ := by nlinarith
  have hsp : 0<chartMinRoot ‖q‖ := by linarith
  have hi : 1/chartMinRoot ‖q‖<10/9 := by apply (div_lt_iff₀ hsp).mpr;linarith
  have hc : chartStretch ‖q‖<20/19 := by
    have hd : 2/(1+chartMinRoot ‖q‖)<20/19 := by
      apply (div_lt_iff₀ (by linarith : 0<1+chartMinRoot ‖q‖)).mpr
      linarith
    have he := chartStretch_sq ‖q‖
    have hp := chartStretch_nonneg ‖q‖
    nlinarith
  exact ⟨hsl,hc,hi,by linarith⟩

theorem chart_deviation_stretch (q : TangentCoordinates) (hq : ‖q‖<1) (i : Fin 8) :
    ‖orthographicChart q i-packingReference i‖≤chartStretch ‖q‖*‖tangentVector q i‖ := by
  obtain ⟨hs,hi,_⟩ := chartRoot_bounds q hq i
  have hsi : 0<chartRoot q i := hs.trans_le hi
  have he : ‖orthographicChart q i-packingReference i‖^2=
      2*‖tangentVector q i‖^2/(1+chartRoot q i) := by
    rw [chart_deviation_sq q hq i,chartRoot_rationalize q hq i]
    ring
  have hu : 2*‖tangentVector q i‖^2/(1+chartRoot q i)≤
      2*‖tangentVector q i‖^2/(1+chartMinRoot ‖q‖) := by
    apply div_le_div_of_nonneg_left (by positivity) (by dsimp [chartMinRoot];linarith)
    exact add_le_add (le_refl _) hi
  have hc := chartStretch_sq ‖q‖
  have hn := chartStretch_nonneg ‖q‖
  have hsq : ‖orthographicChart q i-packingReference i‖^2≤
      (chartStretch ‖q‖*‖tangentVector q i‖)^2 := by
    rw [mul_pow,hc,he]
    convert hu using 1 <;> ring
  nlinarith [norm_nonneg (orthographicChart q i-packingReference i),norm_nonneg (tangentVector q i),
    mul_nonneg hn (norm_nonneg (tangentVector q i))]

#print axioms chart_deviation_stretch
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_derivative_stability.N_row_error =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def pairErrorBlock (q ξ : TangentCoordinates) (i j : Fin 8) : ℝ :=
  inner ℝ (tangentVector ξ i) (orthographicChart q j-packingReference j)-
    (inner ℝ (tangentVector q i) (tangentVector ξ i)/chartRoot q i)*inner ℝ (packingReference i) (orthographicChart q j)

theorem pairErrorBlock_bound (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i j : Fin 8) :
    |pairErrorBlock q ξ i j| ≤
      (chartStretch ‖q‖*‖tangentVector q j‖+‖tangentVector q i‖/chartMinRoot ‖q‖)*‖tangentVector ξ i‖ := by
  obtain ⟨hs,hi,_⟩ := chartRoot_bounds q hq i
  have hsi : 0<chartRoot q i := hs.trans_le hi
  have hA := (abs_real_inner_le_norm (tangentVector ξ i) (orthographicChart q j-packingReference j)).trans
    (mul_le_mul_of_nonneg_left (chart_deviation_stretch q hq j) (norm_nonneg _))
  have hP : |inner ℝ (packingReference i) (orthographicChart q j)|≤1 := by
    simpa [packingReference_norm,nearest_chart_chart_unit q hq] using
      abs_real_inner_le_norm (packingReference i) (orthographicChart q j)
  have hQ : |inner ℝ (tangentVector q i) (tangentVector ξ i)/chartRoot q i|≤
      (‖tangentVector q i‖*‖tangentVector ξ i‖)/chartMinRoot ‖q‖ := by
    rw [abs_div,abs_of_pos hsi]
    exact (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hsi.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs hi)
  have hB := mul_le_mul hQ hP (abs_nonneg _) (by positivity : 0≤‖tangentVector q i‖*‖tangentVector ξ i‖/chartMinRoot ‖q‖)
  rw [mul_one,←abs_mul] at hB
  have h := norm_sub_le (inner ℝ (tangentVector ξ i) (orthographicChart q j-packingReference j))
    ((inner ℝ (tangentVector q i) (tangentVector ξ i)/chartRoot q i)*inner ℝ (packingReference i) (orthographicChart q j))
  simp only [Real.norm_eq_abs] at h
  change |pairErrorBlock q ξ i j|≤_ at h
  calc
    _ ≤ _ := h.trans (add_le_add hA hB)
    _ = _ := by ring

theorem pair_error_abs (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i j : Fin 8) :
    |pairDerivative q i j ξ-contactLinear ξ i j|≤2*(
      (chartStretch ‖q‖*‖tangentVector q j‖+‖tangentVector q i‖/chartMinRoot ‖q‖)*‖tangentVector ξ i‖+
      (chartStretch ‖q‖*‖tangentVector q i‖+‖tangentVector q j‖/chartMinRoot ‖q‖)*‖tangentVector ξ j‖) := by
  have he : pairDerivative q i j ξ-contactLinear ξ i j =
      -2*(pairErrorBlock q ξ i j+pairErrorBlock q ξ j i) := by
    rw [pairDerivative_error_identity q ξ hq]
    dsimp [pairErrorBlock]
    rw [real_inner_comm (orthographicChart q i-packingReference i) (tangentVector ξ j),
      real_inner_comm (orthographicChart q i) (packingReference j)]
    ring
  rw [he,abs_mul]
  norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (pairErrorBlock_bound q ξ hq i j) (pairErrorBlock_bound q ξ hq j i))) (by norm_num)

/-- The two Euclidean block Cauchy inequalities, written without matrix infrastructure. -/
theorem two_slot_error_sq (c b u v x y z : ℝ) (hc : 0≤c) (hb : 0≤b)
    (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y)
    (hz : |z|≤2*((c*v+b*u)*x+(c*u+b*v)*y)) :
    z^2≤4*(c+b)^2*(u^2+v^2)*(x^2+y^2) := by
  have hA : 0≤(c*v+b*u)*x+(c*u+b*v)*y := by positivity
  have hsq : z^2≤4*((c*v+b*u)*x+(c*u+b*v)*y)^2 := by
    have hh := mul_self_le_mul_self (abs_nonneg z) hz
    nlinarith [sq_abs z]
  have hcauchy : ((c*v+b*u)*x+(c*u+b*v)*y)^2≤
      ((c*v+b*u)^2+(c*u+b*v)^2)*(x^2+y^2) := by
    nlinarith [sq_nonneg ((c*v+b*u)*y-(c*u+b*v)*x)]
  have hcoeff : (c*v+b*u)^2+(c*u+b*v)^2≤(c+b)^2*(u^2+v^2) := by
    nlinarith [mul_nonneg (mul_nonneg hc hb) (sq_nonneg (u-v))]
  have hm := mul_le_mul_of_nonneg_right hcoeff (add_nonneg (sq_nonneg x) (sq_nonneg y))
  linarith

theorem pair_error_sq (q ξ : TangentCoordinates) (hq : ‖q‖<1) (i j : Fin 8) :
    (pairDerivative q i j ξ-contactLinear ξ i j)^2≤
      4*(chartStretch ‖q‖+1/chartMinRoot ‖q‖)^2*
        (‖tangentVector q i‖^2+‖tangentVector q j‖^2)*
        (‖tangentVector ξ i‖^2+‖tangentVector ξ j‖^2) := by
  have hs := (chartRoot_bounds q hq i).1
  apply two_slot_error_sq _ _ _ _ _ _ _ (chartStretch_nonneg _) (by positivity)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  convert pair_error_abs q ξ hq i j using 1 <;> ring

def referencePairDerivative (i j : Fin 8) : TangentCoordinates →L[ℝ] ℝ :=
  (-2:ℝ) • ((innerSL ℝ (packingReference j)).comp (tangentCLM i)+
    (innerSL ℝ (packingReference i)).comp (tangentCLM j))

@[simp] theorem referencePairDerivative_apply (ξ : TangentCoordinates) (i j : Fin 8) :
    referencePairDerivative i j ξ=contactLinear ξ i j := by
  simp [referencePairDerivative,contactLinear]
  <;> ring

































end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_tail_rational.N_analytic_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem tail_geometric_constants :
    (261:ℝ)/1000<packingHeight ∧ packingHeight<262/1000 ∧
    (147759:ℝ)/10^5<tau ∧ tau<1847/1250 ∧
    (17071065:ℝ)/10^7<contactKappa ∧ contactKappa<1707107/10^6 ∧
    (5414213:ℝ)/250000<contactTotalWeight ∧ contactTotalWeight<216569/10^4 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hlo : (141421356:ℝ)/10^8<√2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hup : √(2:ℝ)<(141421357:ℝ)/10^8 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  rw [contactKappa_formula]
  dsimp [packingHeight,tau,contactTotalWeight]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem tail_log_constants : (534799:ℝ)/10^6<log contactKappa ∧ log contactKappa<534801/10^6 := by
  obtain ⟨_,_,_,_,hkl,hku,_,_⟩ := tail_geometric_constants
  have hl := Real.sum_range_le_log_div (x := (1414213:ℝ)/5414213) (by norm_num) (by norm_num) 8
  have hu := Real.log_div_le_sum_range_add (x := (707107:ℝ)/2707107) (by norm_num) (by norm_num) 8
  have hlm := Real.log_lt_log (by norm_num : (0:ℝ)<17071065/10^7) hkl
  have hum := Real.log_lt_log (by linarith : 0<contactKappa) hku
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

theorem tail_d_constants :
    (197553:ℝ)/10^6<balancedD ∧ balancedD<197556/10^6 ∧
    (9877:ℝ)/50000<balancedD ∧ balancedD<4939/25000 ∧
    (843:ℝ)/2500<contactKappa*balancedD ∧ contactKappa*balancedD<1349/4000 := by
  obtain ⟨_,_,_,_,hkl,hku,_,_⟩ := tail_geometric_constants
  obtain ⟨hl,hu⟩ := tail_log_constants
  have hden : 0<contactKappa+1 := by linarith
  have hd : (contactKappa+1)*balancedD=log contactKappa := by unfold balancedD; field_simp
  have hdl : (197553:ℝ)/10^6<balancedD := by
    unfold balancedD
    apply (lt_div_iff₀ hden).mpr
    linarith
  have hdu : balancedD<(197556:ℝ)/10^6 := by
    unfold balancedD
    apply (div_lt_iff₀ hden).mpr
    linarith
  exact ⟨hdl,hdu,by linarith,by linarith,by nlinarith,by nlinarith⟩

theorem tail_lambda_constants :
    (71373:ℝ)/10^5<balancedLambda ∧ (7137:ℝ)/10^4<balancedLambda ∧
    balancedLambda<3569/5000 ∧ balancedLambda<357/500 := by
  obtain ⟨_,_,_,_,hkdL,hkdU⟩ := tail_d_constants
  have hl := Real.exp_bound (x := -(1349:ℝ)/4000) (by norm_num) (n := 8) (by norm_num)
  have hu := Real.exp_bound (x := -(843:ℝ)/2500) (by norm_num) (n := 8) (by norm_num)
  have hlm : exp (-(1349:ℝ)/4000)<balancedLambda := Real.exp_lt_exp.mpr (by linarith)
  have hum : balancedLambda<exp (-(843:ℝ)/2500) := Real.exp_lt_exp.mpr (by linarith)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hl hu
  obtain ⟨hl1,hl2⟩ := abs_le.mp hl
  obtain ⟨hu1,hu2⟩ := abs_le.mp hu
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem tail_Cmin_constants :
    (15457:ℝ)/1000<balancedLambda*contactTotalWeight ∧ balancedLambda*contactTotalWeight<15459/1000 := by
  obtain ⟨_,_,_,_,_,_,hWL,hWU⟩ := tail_geometric_constants
  obtain ⟨hl,_,hu,_⟩ := tail_lambda_constants
  have h1 := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hWL)
  have h2 := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hWU)
  constructor <;> nlinarith

#print axioms tail_geometric_constants
#print axioms tail_log_constants
#print axioms tail_d_constants
#print axioms tail_lambda_constants
#print axioms tail_Cmin_constants
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_two_value.N_constraint_compact =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

def weightedMean {n : ℕ} (w x : Fin n → ℝ) : ℝ := ∑ i, w i*x i
def weightedSquare {n : ℕ} (w x : Fin n → ℝ) : ℝ := ∑ i, w i*(x i)^2
def weightedExp {n : ℕ} (w x : Fin n → ℝ) : ℝ := ∑ i, w i*exp (x i)
def weightedFeasible {n : ℕ} (w : Fin n → ℝ) (v : ℝ) : Set (Fin n → ℝ) :=
  {x | weightedMean w x=0 ∧ weightedSquare w x=v^2}

theorem weightedMean_continuous {n : ℕ} (w : Fin n → ℝ) : Continuous (weightedMean w) := by
  unfold weightedMean
  fun_prop

theorem weightedSquare_continuous {n : ℕ} (w : Fin n → ℝ) : Continuous (weightedSquare w) := by
  unfold weightedSquare
  fun_prop

theorem weightedExp_continuous {n : ℕ} (w : Fin n → ℝ) : Continuous (weightedExp w) := by
  unfold weightedExp
  fun_prop

theorem weightedSquare_nonneg {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    0 ≤ weightedSquare w x := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))

theorem weightedMean_smul {n : ℕ} (w x : Fin n → ℝ) (c : ℝ) :
    weightedMean w (fun i => c*x i)=c*weightedMean w x := by
  simp only [weightedMean,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem weightedSquare_smul {n : ℕ} (w x : Fin n → ℝ) (c : ℝ) :
    weightedSquare w (fun i => c*x i)=c^2*weightedSquare w x := by
  simp only [weightedSquare,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem weightedFeasible_nonempty {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (v : ℝ) (hv : 0 < v) : (weightedFeasible w v).Nonempty := by
  let i0 : Fin n := ⟨0,by omega⟩
  let i1 : Fin n := ⟨1,by omega⟩
  have hij : i0 ≠ i1 := by simp [i0,i1]
  let u : Fin n → ℝ := fun i => if i=i0 then 1/w i0 else if i=i1 then -(1/w i1) else 0
  have hsum (f : Fin n → ℝ) (hf : ∀ i, i ≠ i0 → i ≠ i1 → f i=0) :
      (∑ i, f i)=f i0+f i1 := by
    calc
      _ = ∑ i ∈ ({i0,i1} : Finset (Fin n)), f i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
        exact hf i hi.1 hi.2
      _ = _ := Finset.sum_pair hij
  have hw0 := hw i0
  have hw1 := hw i1
  have hmean : weightedMean w u=0 := by
    unfold weightedMean
    rw [hsum (fun i => w i*u i) (by intro i hi hj; simp [u,hi,hj])]
    simp [u,hij,Ne.symm hij,hw0.ne',hw1.ne']
  have hvar : weightedSquare w u=1/w i0+1/w i1 := by
    unfold weightedSquare
    rw [hsum (fun i => w i*(u i)^2) (by intro i hi hj; simp [u,hi,hj])]
    simp [u,Ne.symm hij]
    field_simp
    <;> ring
  have hvarpos : 0 < weightedSquare w u := by rw [hvar]; positivity
  have hroot : 0 < √(weightedSquare w u) := Real.sqrt_pos.mpr hvarpos
  refine ⟨fun i => (v/√(weightedSquare w u))*u i,?_,?_⟩
  · rw [weightedMean_smul,hmean,mul_zero]
  · rw [weightedSquare_smul,div_pow,Real.sq_sqrt hvarpos.le]
    field_simp

theorem weightedFeasible_isCompact {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (v : ℝ) (hv : 0 < v) : IsCompact (weightedFeasible w v) := by
  have hclosed : IsClosed (weightedFeasible w v) :=
    (isClosed_eq (weightedMean_continuous w) continuous_const).inter
      (isClosed_eq (weightedSquare_continuous w) continuous_const)
  have hbox := isCompact_univ_pi (fun i : Fin n => isCompact_Icc (a := -(v/√(w i))) (b := v/√(w i)))
  apply hbox.of_isClosed_subset hclosed
  intro x hx
  simp only [Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Icc]
  intro i
  have ht : w i*(x i)^2 ≤ v^2 := by
    have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
      mul_nonneg (hw j).le (sq_nonneg (x j))) (Finset.mem_univ i)
    exact h.trans_eq hx.2
  have hs := Real.sq_sqrt (hw i).le
  have hs0 := Real.sqrt_pos.mpr (hw i)
  have hb : |x i| ≤ v/√(w i) := by
    apply (le_div_iff₀ hs0).mpr
    have ha := abs_nonneg (x i)
    have hae := sq_abs (x i)
    have hmul : (|x i| *√(w i))^2 ≤ v^2 := by
      calc
        _ = w i*(x i)^2 := by rw [mul_pow,hs,hae]; ring
        _ ≤ _ := ht
    nlinarith [mul_nonneg ha hs0.le]
  exact abs_le.mp hb

theorem weighted_two_value_constraint_compact {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (v : ℝ) (hv : 0 < v) :
    (weightedFeasible w v).Nonempty ∧ IsCompact (weightedFeasible w v) :=
  ⟨weightedFeasible_nonempty hn w hw v hv,weightedFeasible_isCompact w hw v hv⟩

#check weighted_two_value_constraint_compact
#print axioms weighted_two_value_constraint_compact
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_two_value.N_weighted_algebra =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

def weightedDot {n : ℕ} (w x y : Fin n → ℝ) : ℝ := ∑ i, w i*x i*y i











theorem weightedMean_linear {n : ℕ} (w x y : Fin n → ℝ) (a b : ℝ) :
    weightedMean w (fun i => a*x i+b*y i)=a*weightedMean w x+b*weightedMean w y := by
  simp only [weightedMean,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem weightedSquare_linear {n : ℕ} (w x y : Fin n → ℝ) (a b : ℝ) :
    weightedSquare w (fun i => a*x i+b*y i)=
      a^2*weightedSquare w x+2*a*b*weightedDot w x y+b^2*weightedSquare w y := by
  simp only [weightedSquare,weightedDot,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem weightedSquare_zero {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hz : weightedSquare w x=0) : ∀ i, x i=0 := by
  intro i
  have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
    mul_nonneg (hw j).le (sq_nonneg (x j))) (Finset.mem_univ i)
  change w i*(x i)^2 ≤ weightedSquare w x at h
  rw [hz] at h
  have he : w i*(x i)^2=0 := le_antisymm h (mul_nonneg (hw i).le (sq_nonneg _))
  have hx : (x i)^2=0 := (mul_eq_zero.mp he).resolve_left (hw i).ne'
  nlinarith

#print axioms weightedSquare_linear
#print axioms weightedSquare_zero
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_two_value.N_tangent_variation =====================
section


noncomputable section
open Real Filter
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem weighted_tangent_first_variation {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (v : ℝ) (hv : 0 < v) (x : Fin n → ℝ)
    (hx : x ∈ weightedFeasible w v) (hmin : IsMinOn (weightedExp w) (weightedFeasible w v) x)
    (u : Fin n → ℝ) (hum : weightedMean w u=0) (hux : weightedDot w x u=0) :
    weightedDot w (fun i => exp (x i)) u=0 := by
  by_cases hu0 : weightedSquare w u=0
  · have hz := weightedSquare_zero w u hw hu0
    simp [weightedDot,hz]
  have hup : 0 < weightedSquare w u := lt_of_le_of_ne (weightedSquare_nonneg w u hw) (Ne.symm hu0)
  let c : ℝ := v/√(weightedSquare w u)
  have hspos : 0 < √(weightedSquare w u) := Real.sqrt_pos.mpr hup
  have hc : 0 < c := div_pos hv hspos
  have hc2 : c^2*weightedSquare w u=v^2 := by
    dsimp [c]
    rw [div_pow,Real.sq_sqrt hup.le]
    field_simp
  let γ : ℝ → Fin n → ℝ := fun t i => cos t*x i+(c*sin t)*u i
  have hγ0 : γ 0=x := by ext i; simp [γ]
  have hγmem (t : ℝ) : γ t ∈ weightedFeasible w v := by
    constructor
    · rw [show γ t=(fun i => cos t*x i+(c*sin t)*u i) from rfl,weightedMean_linear,hx.1,hum]
      ring
    · rw [show γ t=(fun i => cos t*x i+(c*sin t)*u i) from rfl,weightedSquare_linear,hx.2,hux]
      have htrig := Real.sin_sq_add_cos_sq t
      linear_combination v^2*htrig+(sin t)^2*hc2
  have hder (i : Fin n) : HasDerivAt (fun t => γ t i) (c*u i) 0 := by
    have h := ((Real.hasDerivAt_cos 0).mul_const (x i)).add
      (((Real.hasDerivAt_sin 0).const_mul c).mul_const (u i))
    convert! h using 1 <;> simp [γ]
  have hexp (i : Fin n) : HasDerivAt (fun t => w i*exp (γ t i))
      (w i*(exp (x i)*(c*u i))) 0 := by
    have h := ((hder i).exp).const_mul (w i)
    simpa only [hγ0] using h
  have hf : HasDerivAt (fun t => weightedExp w (γ t))
      (c*weightedDot w (fun i => exp (x i)) u) 0 := by
    have h := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hexp i)
    convert! h using 1
    unfold weightedDot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hlocal : IsLocalMin (fun t => weightedExp w (γ t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change weightedExp w (γ 0) ≤ weightedExp w (γ t)
    rw [hγ0]
    exact hmin (hγmem t)
  have hz := hlocal.hasDerivAt_eq_zero hf
  exact (mul_eq_zero.mp hz).resolve_left hc.ne'

#print axioms weighted_tangent_first_variation
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_two_value.N_minimum_and_tangents =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem weightedMean_affine_sub {n : ℕ} (w x y : Fin n → ℝ) (a b : ℝ) :
    weightedMean w (fun i => y i-a-b*x i)=weightedMean w y-a*(∑ i,w i)-b*weightedMean w x := by
  simp only [weightedMean,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem weightedDot_affine_sub {n : ℕ} (w x y : Fin n → ℝ) (a b : ℝ) :
    weightedDot w x (fun i => y i-a-b*x i)=weightedDot w x y-a*weightedMean w x-b*weightedSquare w x := by
  simp only [weightedMean,weightedDot,weightedSquare,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem weightedDot_affine_add {n : ℕ} (w x u : Fin n → ℝ) (a b : ℝ) :
    weightedDot w (fun i => u i+a+b*x i) u=weightedSquare w u+a*weightedMean w u+b*weightedDot w x u := by
  simp only [weightedMean,weightedDot,weightedSquare,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem weighted_total_pos {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) : 0 < ∑ i,w i := by
  let i : Fin n := ⟨0,by omega⟩
  have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => (hw j).le) (Finset.mem_univ i)
  exact lt_of_lt_of_le (hw i) h

theorem weighted_minimum_affine_exp {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (v : ℝ) (hv : 0 < v) (x : Fin n → ℝ)
    (hx : x ∈ weightedFeasible w v) (hmin : IsMinOn (weightedExp w) (weightedFeasible w v) x) :
    ∃ a b : ℝ, ∀ i, exp (x i)=a+b*x i := by
  let y : Fin n → ℝ := fun i => exp (x i)
  let W := ∑ i,w i
  let a := weightedMean w y/W
  let b := weightedDot w x y/v^2
  let u : Fin n → ℝ := fun i => y i-a-b*x i
  have hW : 0 < W := weighted_total_pos hn w hw
  have ha : a*W=weightedMean w y := div_mul_cancel₀ _ hW.ne'
  have hb : b*v^2=weightedDot w x y := div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne')
  have hum : weightedMean w u=0 := by
    change weightedMean w (fun i => y i-a-b*x i)=0
    rw [weightedMean_affine_sub,hx.1,mul_zero,sub_zero]
    exact sub_eq_zero.mpr ha.symm
  have hux : weightedDot w x u=0 := by
    change weightedDot w x (fun i => y i-a-b*x i)=0
    rw [weightedDot_affine_sub,hx.1,hx.2,mul_zero,sub_zero]
    exact sub_eq_zero.mpr hb.symm
  have hz := weighted_tangent_first_variation w hw v hv x hx hmin u hum hux
  change weightedDot w y u=0 at hz
  have hy : y=(fun i => u i+a+b*x i) := by ext i; dsimp [u]; ring
  rw [hy,weightedDot_affine_add,hum,hux,mul_zero,mul_zero,add_zero,add_zero] at hz
  have hu := weightedSquare_zero w u hw hz
  refine ⟨a,b,?_⟩
  intro i
  have h := hu i
  change exp (x i)-a-b*x i=0 at h
  linarith

theorem weighted_two_value_minimum_and_tangents {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (v : ℝ) (hv : 0 < v) :
    ∃ x ∈ weightedFeasible w v, IsMinOn (weightedExp w) (weightedFeasible w v) x ∧
      ∃ a b : ℝ, ∀ i, exp (x i)=a+b*x i := by
  obtain ⟨hK,hcomp⟩ := weighted_two_value_constraint_compact hn w hw v hv
  obtain ⟨x,hx,hmin⟩ := hcomp.exists_isMinOn hK (weightedExp_continuous w).continuousOn
  exact ⟨x,hx,hmin,weighted_minimum_affine_exp hn w hw v hv x hx hmin⟩

#check weighted_two_value_minimum_and_tangents
#print axioms weighted_two_value_minimum_and_tangents
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_two_value.N_at_most_two =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem exp_affine_no_three (a b l m h : ℝ) (hlm : l < m) (hmh : m < h)
    (hl : exp l=a+b*l) (hm : exp m=a+b*m) (hh : exp h=a+b*h) : False := by
  let A := (h-m)/(h-l)
  let B := (m-l)/(h-l)
  have hden : 0 < h-l := by linarith
  have hA : 0 < A := div_pos (sub_pos.mpr hmh) hden
  have hB : 0 < B := div_pos (sub_pos.mpr hlm) hden
  have hAB : A+B=1 := by dsimp [A,B]; field_simp; ring
  have hmid : A*l+B*h=m := by dsimp [A,B]; field_simp; ring
  have hc := strictConvexOn_exp.2 (Set.mem_univ l) (Set.mem_univ h)
    (show l ≠ h by linarith) hA hB hAB
  simp only [smul_eq_mul] at hc
  rw [hmid,hl,hm,hh] at hc
  have he : A*(a+b*l)+B*(a+b*h)=a+b*m := by
    linear_combination a*hAB+b*hmid
  linarith

theorem exp_affine_two_extrema {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (a b : ℝ) (h : ∀ i, exp (x i)=a+b*x i) :
    ∃ il ih : Fin n, x il ≤ x ih ∧ ∀ i, x i=x il ∨ x i=x ih := by
  have hnon : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨il,_,hlo⟩ := Finset.exists_min_image Finset.univ x hnon
  obtain ⟨ih,_,hhi⟩ := Finset.exists_max_image Finset.univ x hnon
  refine ⟨il,ih,hlo ih (Finset.mem_univ _),?_⟩
  intro i
  by_cases hl : x i=x il
  · exact Or.inl hl
  right
  by_contra hh
  have hl' : x il < x i := lt_of_le_of_ne (hlo i (Finset.mem_univ _)) (Ne.symm hl)
  have hh' : x i < x ih := lt_of_le_of_ne (hhi i (Finset.mem_univ _)) hh
  exact exp_affine_no_three a b (x il) (x i) (x ih) hl' hh' (h il) (h i) (h ih)














end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_two_value.N_two_level_algebra =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

def weightedLevelMass {n : ℕ} (w x : Fin n → ℝ) (l : ℝ) : ℝ :=
  ∑ i, if x i=l then w i else 0

def weightedNegativeMass {n : ℕ} (w x : Fin n → ℝ) : ℝ := ∑ i, if x i<0 then w i else 0

def twoValueExp (W v z : ℝ) : ℝ :=
  z*exp (-v*√((W-z)/(W*z)))+(W-z)*exp (v*√(z/(W*(W-z))))

theorem sum_of_two_levels {n : ℕ} (w x : Fin n → ℝ) (l h : ℝ)
    (hh : l ≠ h) (hx : ∀ i, x i=l ∨ x i=h) (f : ℝ → ℝ) :
    (∑ i,w i*f (x i))=weightedLevelMass w x l*f l+
      ((∑ i,w i)-weightedLevelMass w x l)*f h := by
  simp only [weightedLevelMass,sub_mul,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases hx i with hi|hi
  · simp [hi]
  · simp [hi,Ne.symm hh]

theorem level_masses_positive {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (il ih : Fin n) (hh : x il ≠ x ih) :
    0 < weightedLevelMass w x (x il) ∧
    0 < (∑ i,w i)-weightedLevelMass w x (x il) := by
  have hn (i : Fin n) : 0 ≤ if x i=x il then w i else 0 := by split_ifs; exact (hw i).le; norm_num
  have hlo := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hn i)
    (Finset.mem_univ il)
  simp only [if_pos rfl] at hlo
  have hcomp : (∑ i,w i)-weightedLevelMass w x (x il)=
      ∑ i,if x i=x il then 0 else w i := by
    unfold weightedLevelMass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; split_ifs <;> ring
  have hnn (i : Fin n) : 0 ≤ if x i=x il then 0 else w i := by split_ifs; norm_num; exact (hw i).le
  have hhi := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hnn i)
    (Finset.mem_univ ih)
  simp only [if_neg (Ne.symm hh)] at hhi
  exact ⟨lt_of_lt_of_le (hw il) hlo,by rw [hcomp]; exact lt_of_lt_of_le (hw ih) hhi⟩

theorem two_level_values (W z v l h : ℝ) (hz : 0 < z) (hk : 0 < W-z)
    (hv : 0 < v) (hlh : l < h) (hm : z*l+(W-z)*h=0)
    (hq : z*l^2+(W-z)*h^2=v^2) :
    l < 0 ∧ 0 < h ∧ l=-v*√((W-z)/(W*z)) ∧ h=v*√(z/(W*(W-z))) := by
  have hW : 0 < W := by linarith
  have hl : l < 0 := by
    have hp := mul_pos hk (sub_pos.mpr hlh)
    have hw : W*l < 0 := by nlinarith
    exact neg_of_mul_neg_right hw hW.le
  have hh : 0 < h := by
    have hp := mul_pos hz (sub_pos.mpr hlh)
    have hw : 0 < W*h := by nlinarith
    exact pos_of_mul_pos_right hw hW.le
  have hlsq : l^2=v^2*((W-z)/(W*z)) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff (by positivity)).mpr
    linear_combination (W-z)*hq-((W-z)*h-z*l)*hm
  have hhsq : h^2=v^2*(z/(W*(W-z))) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff (by positivity)).mpr
    linear_combination z*hq-(z*l-(W-z)*h)*hm
  have hradl : 0 ≤ (W-z)/(W*z) := by positivity
  have hradh : 0 ≤ z/(W*(W-z)) := by positivity
  have hsl := Real.sq_sqrt hradl
  have hsh := Real.sq_sqrt hradh
  have hnsl := Real.sqrt_nonneg ((W-z)/(W*z))
  have hnsh := Real.sqrt_nonneg (z/(W*(W-z)))
  refine ⟨hl,hh,?_,?_⟩
  · have he : (v*√((W-z)/(W*z)))^2=l^2 := by rw [mul_pow,hsl,hlsq]
    have hp : 0 ≤ v*√((W-z)/(W*z)) := by positivity
    nlinarith
  · have he : (v*√(z/(W*(W-z))))^2=h^2 := by rw [mul_pow,hsh,hhsq]
    have hp : 0 ≤ v*√(z/(W*(W-z))) := by positivity
    nlinarith

#print axioms sum_of_two_levels
#print axioms two_level_values
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_two_value.N_two_value_formula =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem weighted_two_value_two_value_formula {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (v : ℝ) (hv : 0 < v) (x : Fin n → ℝ)
    (hx : x ∈ weightedFeasible w v) (a b : ℝ) (haff : ∀ i, exp (x i)=a+b*x i) :
    ∃ z : ℝ, 0 < z ∧ z < ∑ i,w i ∧ z=weightedNegativeMass w x ∧
      (∀ i, x i=-v*√(((∑ j,w j)-z)/((∑ j,w j)*z)) ∨
        x i=v*√(z/((∑ j,w j)*((∑ j,w j)-z)))) ∧
      (∃ i, x i=-v*√(((∑ j,w j)-z)/((∑ j,w j)*z))) ∧
      (∃ i, x i=v*√(z/((∑ j,w j)*((∑ j,w j)-z)))) ∧
      weightedExp w x=twoValueExp (∑ i,w i) v z := by
  classical
  obtain ⟨il,ih,hle,hvals⟩ := exp_affine_two_extrema hn x a b haff
  have hW := weighted_total_pos hn w hw
  have hlh : x il < x ih := by
    apply lt_of_le_of_ne hle
    intro he
    have hall (i : Fin n) : x i=x il := by
      rcases hvals i with h|h
      · exact h
      · exact h.trans he.symm
    have hm : (∑ i,w i)*x il=0 := by
      simpa only [weightedMean,hall,Finset.sum_mul] using hx.1
    have hl0 : x il=0 := (mul_eq_zero.mp hm).resolve_left hW.ne'
    have hq : v^2=0 := by
      rw [← hx.2]
      simp [weightedSquare,hall,hl0]
    nlinarith
  let z := weightedLevelMass w x (x il)
  obtain ⟨hz,hk⟩ := level_masses_positive w x hw il ih hlh.ne
  have hm : z*x il+((∑ i,w i)-z)*x ih=0 := by
    have he := sum_of_two_levels w x (x il) (x ih) hlh.ne hvals id
    exact he.symm.trans hx.1
  have hq : z*(x il)^2+((∑ i,w i)-z)*(x ih)^2=v^2 := by
    have he := sum_of_two_levels w x (x il) (x ih) hlh.ne hvals (fun t => t^2)
    exact he.symm.trans hx.2
  obtain ⟨hl,hh,hlf,hhf⟩ := two_level_values (∑ i,w i) z v (x il) (x ih) hz hk hv hlh hm hq
  have hzneg : z=weightedNegativeMass w x := by
    unfold z weightedLevelMass weightedNegativeMass
    apply Finset.sum_congr rfl
    intro i _
    rcases hvals i with hi|hi
    · simp [hi,hl]
    · simp [hi,Ne.symm hlh.ne,not_lt_of_ge hh.le]
  refine ⟨z,hz,by linarith,hzneg,?_,⟨il,hlf⟩,⟨ih,hhf⟩,?_⟩
  · intro i
    rcases hvals i with hi|hi
    · exact Or.inl (hi.trans hlf)
    · exact Or.inr (hi.trans hhf)
  · have he := sum_of_two_levels w x (x il) (x ih) hlh.ne hvals exp
    change weightedExp w x=z*exp (x il)+((∑ i,w i)-z)*exp (x ih) at he
    rw [hlf,hhf] at he
    exact he

#check weighted_two_value_two_value_formula
#print axioms weighted_two_value_two_value_formula
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_two_value.N_assemble =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem weighted_two_value_assemble {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (v : ℝ) (hv : 0 < v) :
    ∃ x ∈ weightedFeasible w v, IsMinOn (weightedExp w) (weightedFeasible w v) x ∧
    ∃ z : ℝ, 0 < z ∧ z < ∑ i,w i ∧ z=weightedNegativeMass w x ∧
      (∀ i, x i=-v*√(((∑ j,w j)-z)/((∑ j,w j)*z)) ∨
        x i=v*√(z/((∑ j,w j)*((∑ j,w j)-z)))) ∧
      (∃ i, x i=-v*√(((∑ j,w j)-z)/((∑ j,w j)*z))) ∧
      (∃ i, x i=v*√(z/((∑ j,w j)*((∑ j,w j)-z)))) ∧
      weightedExp w x=twoValueExp (∑ i,w i) v z := by
  obtain ⟨x,hx,hmin,a,b,haff⟩ := weighted_two_value_minimum_and_tangents hn w hw v hv
  exact ⟨x,hx,hmin,weighted_two_value_two_value_formula hn w hw v hv x hx a b haff⟩

#check weighted_two_value_assemble
#print axioms weighted_two_value_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== Lean_Code.ChartBounds =====================
section


open Real Filter
noncomputable section
namespace SquareAntiprismVerification

def chartPairDistance (q : InfinitesimalCoordinates) (ij : Fin 8 × Fin 8) : ℝ :=
  ‖coordinateChart q ij.1 - coordinateChart q ij.2‖ ^ 2




















































































































































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.EnergyHessian =====================
section


open Real Filter
noncomputable section
namespace SquareAntiprismVerification




















































def energyPairs : Finset (Fin 8 × Fin 8) := Finset.univ.filter (fun ij => ij.1 < ij.2)

@[simp] lemma mem_energyPairs (ij : Fin 8 × Fin 8) :
    ij ∈ energyPairs ↔ ij.1 < ij.2 := by simp [energyPairs]



def chartEnergy (p : ℝ) : InfinitesimalCoordinates → ℝ :=
  ∑ ij ∈ energyPairs, (fun z => chartPairDistance z ij ^ (-p))










































end SquareAntiprismVerification
end
end

-- ===================== Lean_Code.StationarityCalculus =====================
section


open Real
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma energy_sq_pair_sum (p : ℝ) (Y : Fin 8 → ℝ³) :
    E (2 * p) Y = ∑ ij ∈ energyPairs, (‖Y ij.1 - Y ij.2‖ ^ 2) ^ (-p) := by
  simp only [E, energyPairs, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs
  · exact norm_rpow_two_mul _ p
  · rfl

theorem energy_curve_hasDerivAt (p : ℝ) (Y V : Fin 8 → ℝ³)
    (γ : ℝ → Fin 8 → ℝ³) (hY : IsConfiguration Y) (hγzero : γ 0 = Y)
    (hγ : ∀ i, HasDerivAt (fun t => γ t i) (V i) 0) :
    HasDerivAt (fun t => E (2 * p) (γ t))
      (-2 * p * ∑ ij ∈ energyPairs,
        (‖Y ij.1 - Y ij.2‖ ^ 2) ^ (-p - 1) *
          inner ℝ (Y ij.1 - Y ij.2) (V ij.1 - V ij.2)) 0 := by
  have hterm : ∀ ij ∈ energyPairs,
      HasDerivAt (fun t => (‖γ t ij.1 - γ t ij.2‖ ^ 2) ^ (-p))
        (-2 * p * ((‖Y ij.1 - Y ij.2‖ ^ 2) ^ (-p - 1) *
          inner ℝ (Y ij.1 - Y ij.2) (V ij.1 - V ij.2))) 0 := by
    intro ij hij
    have hdiff := ((hγ ij.1).sub (hγ ij.2)).norm_sq
    have hne : γ 0 ij.1 - γ 0 ij.2 ≠ 0 := by
      rw [hγzero]
      exact sub_ne_zero.mpr (fun h => (ne_of_lt ((mem_energyPairs _).mp hij)) (hY.2 h))
    have hpow := hdiff.rpow_const (p := -p)
      (Or.inl (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hne))))
    convert! hpow using 1
    simp only [Pi.sub_apply, hγzero]
    ring
  have hs := HasDerivAt.sum hterm
  convert! hs using 1
  · funext t
    simp only [Finset.sum_apply]
    exact energy_sq_pair_sum p (γ t)
  · rw [Finset.mul_sum]

set_option maxHeartbeats 3000000 in
lemma pair_tangent_sum (Y V : Fin 8 → ℝ³) (r : ℝ)
    (hV : ∀ i, inner ℝ (Y i) (V i) = 0) :
    (∑ ij ∈ energyPairs, (‖Y ij.1 - Y ij.2‖ ^ 2) ^ r *
      inner ℝ (Y ij.1 - Y ij.2) (V ij.1 - V ij.2)) =
    -∑ i : Fin 8, inner ℝ
      (∑ j : Fin 8 with j ≠ i, (‖Y i - Y j‖ ^ 2) ^ r • Y j) (V i) := by
  simp only [energyPairs, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, inner_sub_left, inner_sub_right, inner_add_left,
    inner_smul_left, hV, norm_sub_rev]
  ring

end SquareAntiprismVerification
end
end

-- ===================== AllS.Units.N_GI.N_components.N_closed_degree =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem components_closed_degree (Y : Fin 8 → Point) (c : ℝ)
    (hY : ∀i, ‖Y i‖=1) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (root i : Fin 8)
    (hroot : ∃j, ContactAdj Y c root j)
    (hi : i ∈ contactComponent Y c root) :
    3 ≤ (contactNeighborsWithin Y c (contactComponent Y c root) i).card := by
  apply irreducible_degree_in_closed_set Y c hY ⟨hc, by linarith⟩ hirr _ i
    (reachable_nonisolated ((mem_contactComponent Y c root i).mp hi) hroot)
  intro j hij
  exact contactComponent_closed Y c root i j hi hij

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_components.N_cut_partition =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem components_cut_partition (Y : Fin 8 → Point) (c : ℝ)
    (hY : ∀i, ‖Y i‖=1) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (root : Fin 8)
    (hroot : ∃k, ContactAdj Y c root k) (v i j : Fin 8)
    (hi : i ∈ contactComponent Y c root) (hj : j ∈ contactComponent Y c root)
    (hiv : i≠v) (hjv : j≠v) (hnot : ¬ ContactReachableWithout Y c v i j) :
    ∃ A B : Finset (Fin 8), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      v∉A ∧ v∉B ∧
      (∀x∈A, 3≤(contactNeighborsWithin Y c (insert v A) x).card) ∧
      (∀x∈B, 3≤(contactNeighborsWithin Y c (insert v B) x).card) := by
  classical
  let A : Finset (Fin 8) := Finset.univ.filter (fun x =>
    x ∈ contactComponent Y c root ∧ x ≠ v ∧ ContactReachableWithout Y c v i x)
  let B : Finset (Fin 8) := Finset.univ.filter (fun x =>
    x ∈ contactComponent Y c root ∧ x ≠ v ∧ ¬ ContactReachableWithout Y c v i x)
  have hA : A.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hiv, .refl⟩⟩
  have hB : B.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hjv, hnot⟩⟩
  have hvA : v ∉ A := by simp [A]
  have hvB : v ∉ B := by simp [B]
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have ha : x ∈ contactComponent Y c root ∧ x ≠ v ∧ ContactReachableWithout Y c v i x := by
      simpa [A] using hxA
    have hb : x ∈ contactComponent Y c root ∧ x ≠ v ∧ ¬ ContactReachableWithout Y c v i x := by
      simpa [B] using hxB
    exact hb.2.2 ha.2.2
  refine ⟨A,B,hA,hB,hdis,hvA,hvB,?_,?_⟩
  · intro x hx
    have hxA : x ∈ contactComponent Y c root ∧ x ≠ v ∧ ContactReachableWithout Y c v i x := by
      simpa [A] using hx
    apply irreducible_degree_in_closed_set Y c hY ⟨hc, by linarith⟩ hirr (insert v A) x
      (reachable_nonisolated ((mem_contactComponent Y c root x).mp hxA.1) hroot)
    intro y hxy
    by_cases hyv : y=v
    · exact Finset.mem_insert.mpr (Or.inl hyv)
    · apply Finset.mem_insert_of_mem
      have hyC := contactComponent_closed Y c root x y hxA.1 hxy
      have hyReach : ContactReachableWithout Y c v i y := hxA.2.2.tail ⟨hxy,hxA.2.1,hyv⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyC,hyv,hyReach⟩
  · intro x hx
    have hxB : x ∈ contactComponent Y c root ∧ x ≠ v ∧ ¬ ContactReachableWithout Y c v i x := by
      simpa [B] using hx
    apply irreducible_degree_in_closed_set Y c hY ⟨hc, by linarith⟩ hirr (insert v B) x
      (reachable_nonisolated ((mem_contactComponent Y c root x).mp hxB.1) hroot)
    intro y hxy
    by_cases hyv : y=v
    · exact Finset.mem_insert.mpr (Or.inl hyv)
    · apply Finset.mem_insert_of_mem
      have hyC := contactComponent_closed Y c root x y hxB.1 hxy
      have hyNot : ¬ ContactReachableWithout Y c v i y := by
        intro hyReach
        exact hxB.2.2 (hyReach.tail ⟨hxy.symm,hyv,hxB.2.1⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyC,hyv,hyNot⟩

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_components.N_two_connected =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem components_two_connected (Y : Fin 8 → Point) (c : ℝ)
    (hY : ∀i, ‖Y i‖=1) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (root : Fin 8)
    (hroot : ∃k, ContactAdj Y c root k) (v i j : Fin 8)
    (hi : i ∈ contactComponent Y c root) (hj : j ∈ contactComponent Y c root)
    (hiv : i≠v) (hjv : j≠v) : ContactReachableWithout Y c v i j := by
  by_contra hnot
  obtain ⟨A,B,hA,hB,hdis,hvA,hvB,hdegA,hdegB⟩ :=
    components_cut_partition Y c hY hc hcupper hirr root hroot v i j hi hj hiv hjv hnot
  exact contact_cut_partition_impossible Y c hY hc.le (by linarith)
    A B v hA hB hdis hvA hvB hdegA hdegB

#print axioms components_two_connected
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_simple_cycles.N_avoiding_path =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem simple_cycles_avoiding_path (Y : Fin 8 → Point) (c : ℝ)
    (hY : ∀i,‖Y i‖=1) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (v a b : Fin 8)
    (ha : ContactAdj Y c v a) (hb : ContactAdj Y c v b) (hab : a≠b) :
    ∃p : (contactGraphWithout Y c v).Walk a b, p.IsPath ∧ 0<p.length := by
  have haC := contactComponent_closed Y c v v a (contactComponent_root Y c v) ha
  have hbC := contactComponent_closed Y c v v b (contactComponent_root Y c v) hb
  have hreach := components_two_connected Y c hY hc hcupper hirr v ⟨a,ha⟩
    v a b haC hbC ha.1.symm hb.1.symm
  obtain ⟨p⟩ := contact_walk_without_exists hreach
  let q := p.toPath
  refine ⟨q.val,q.property,?_⟩
  by_contra hn
  have hz : q.val.length=0 := by omega
  have hh := q.val.getVert_length
  rw [hz,q.val.getVert_zero] at hh
  exact hab hh

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_simple_cycles.N_close_cycle =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem simple_cycles_close_cycle (Y : Fin 8 → Point) (c : ℝ)
    (hY : ∀i,‖Y i‖=1) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (v a b : Fin 8)
    (ha : ContactAdj Y c v a) (hb : ContactAdj Y c v b) (hab : a≠b) :
    ∃C : SimpleContactCycle Y c,
      C.vertex 0=v ∧ C.vertex 1=a ∧ C.vertex (Fin.last (C.size+1))=b := by
  obtain ⟨p,hpath,hlen⟩ := simple_cycles_avoiding_path Y c hY hc hcupper hirr v a b ha hb hab
  let C : SimpleContactCycle Y c :=
    ⟨p.length,hlen,cycleVertexOfPath p,
      cycleVertexOfPath_injective p hpath ha.1.symm,
      cycleVertexOfPath_adjacent p ha hb⟩
  refine ⟨C,?_,?_,?_⟩
  · simp [C,cycleVertexOfPath]
  · simp [C,cycleVertexOfPath]
  · simp [C,cycleVertexOfPath]

#print axioms simple_cycles_close_cycle
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_sector_separation.N_vertex_sectors =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem sector_separation_vertex_sectors (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c∈Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y)
    (v a b : Fin 8) (ha : ContactAdj Y c v a) (hb : ContactAdj Y c v b)
    (hturn : 0 < inner ℝ (crossVec (Y v) (Y a)) (Y b)) :
    ∃δ∈Set.Ioo (0:ℝ) 1,
      ∀x∈sphericalOpenCap (Y v) δ,∀y∈sphericalOpenCap (Y v) δ,
        0 < inner ℝ (crossVec (Y v) (Y a)) x →
        0 < inner ℝ (crossVec (Y b) (Y v)) x →
        (inner ℝ (crossVec (Y v) (Y a)) y<0 ∨
          inner ℝ (crossVec (Y b) (Y v)) y<0) →
        ¬JoinedIn (openSphericalRegion (contactGraphTrace Y c)ᶜ) x y := by
  have hab : a≠b := by
    intro h
    rw [h,crossVec_inner_right] at hturn
    exact lt_irrefl _ hturn
  obtain ⟨C,hv,ha',hb'⟩ := simple_cycles_close_cycle Y c hY.1 hc.1 hcupper hirr v a b ha hb hab
  have hnext : C.vertex (C.next 0)=a := by simpa only [SimpleContactCycle.next_apply,zero_add] using ha'
  have hprev : C.vertex (C.next.symm 0)=b := by rw [C.next_symm_zero];exact hb'
  have ht : 0 < inner ℝ (crossVec (Y (C.vertex 0)) (Y (C.vertex (C.next 0))))
      (Y (C.vertex (C.next.symm 0))) := by simpa only [hv,hnext,hprev] using hturn
  obtain ⟨δ,hδ,hsep⟩ := C.vertex_sectors_not_joined hY hc hbound 0 ht
  simp only [hv,hnext,hprev] at hsep
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hx1 hx2 hyN hjoined
  apply hsep x hx y hy hx1 hx2 hyN
  obtain ⟨γ,hγ⟩ := hjoined
  refine ⟨γ,fun t => ⟨(hγ t).1,?_⟩⟩
  intro htrace
  exact (hγ t).2 (C.trace_subset_graph htrace)

#print axioms sector_separation_vertex_sectors
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_face_models.N_active_vertex_model =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem face_models_active_vertex_model (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y)
    (base : Point) (v : Fin 8) (hv : Y v ∈ contactFaceRegion Y c base)
    (hne : ∃ j, j ≠ v ∧ inner ℝ (Y v) (Y j) = c) :
    ∃ a : ContactNeighbor Y c v, ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ y : Point, δ < inner ℝ (Y v) y →
        (y ∈ contactFaceRegion Y c base ↔ ‖y‖ = 1 ∧
          0 ≤ inner ℝ (crossVec (Y v) (Y a)) y ∧
          0 ≤ inner ℝ (crossVec (Y (contactRotateAt Y c hY hc v a)) (Y v)) y) := by
  classical
  have hvunit : ‖Y v‖ = 1 := hY.1 v
  let R := contactRotateAt Y c hY hc v
  let n₁ : ContactNeighbor Y c v → Point := fun a => crossVec (Y v) (Y a)
  let n₂ : ContactNeighbor Y c v → Point := fun a => crossVec (Y (R a)) (Y v)
  have hturn (a : ContactNeighbor Y c v) : 0 < inner ℝ (n₁ a) (Y (R a)) := by
    change 0 < inner ℝ (crossVec (Y v) (Y a)) (Y (R a))
    rw [triple_cyclic]
    exact contactRotateAt_triple_pos Y c hY hc hirr v a
  have hseps (a : ContactNeighbor Y c v) := sector_separation_vertex_sectors Y c hY hc hcupper
    hbound hirr v a (R a) ⟨a.property.1.symm, a.property.2⟩
    ⟨(R a).property.1.symm, (R a).property.2⟩ (hturn a)
  choose t ht hsep using hseps
  obtain ⟨U₁, hU₁, hv₁, hempty⟩ := contactGraphTrace_local_sectors_empty Y c hY hc hbound hirr v
  obtain ⟨U₂, hU₂, hv₂, hcover⟩ := contact_strict_sectors_cover_locally Y c hY hc hirr v hne
  let V : Set Point := ⋂ a : ContactNeighbor Y c v, {y | t a < inner ℝ (Y v) y}
  have hV : IsOpen V := isOpen_iInter_of_finite (fun a => isOpen_lt continuous_const (by fun_prop))
  have hvV : Y v ∈ V := Set.mem_iInter.mpr (fun a => by
    change t a < inner ℝ (Y v) (Y v)
    simpa [real_inner_self_eq_norm_sq, hvunit] using (ht a).2)
  obtain ⟨δ, hδ, hcap⟩ := sphericalOpenCap_small (Y v) (hY.1 v) (U₁ ∩ U₂ ∩ V)
    ((hU₁.inter hU₂).inter hV) ⟨⟨hv₁, hv₂⟩, hvV⟩
  let W : Set Point := {y | δ < inner ℝ (Y v) y}
  have hW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
  have hvW : Y v ∈ W := by simpa [W, real_inner_self_eq_norm_sq, hvunit] using hδ.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hvW)
  obtain ⟨x, hxF, hdist⟩ := Metric.mem_closure_iff.mp hv ε hε
  have hxW := hball (by simpa only [Metric.mem_ball, dist_comm] using hdist)
  have hxEnv : x ∈ openSphericalRegion (contactGraphTrace Y c)ᶜ := pathComponentIn_subset hxF
  have hxcap : x ∈ sphericalOpenCap (Y v) δ := ⟨hxEnv.1, hxW⟩
  obtain ⟨a, hx₁, hx₂⟩ := hcover x (hcap hxcap).1.2 hxEnv.1 hxEnv.2
  let d := Y a + Y (R a)
  have hd₁ : 0 < inner ℝ (n₁ a) d := by
    change 0 < inner ℝ (crossVec (Y v) (Y a)) (Y a + Y (R a))
    rw [inner_add_right, crossVec_inner_right, zero_add]
    exact hturn a
  have hd₂ : 0 < inner ℝ (n₂ a) d := by
    change 0 < inner ℝ (crossVec (Y (R a)) (Y v)) (Y a + Y (R a))
    rw [inner_add_right, crossVec_inner_left, add_zero, triple_cyclic]
    exact hturn a
  have hin (y : Point) (hy : y ∈ sphericalOpenCap (Y v) δ)
      (hy₁ : 0 < inner ℝ (n₁ a) y) (hy₂ : 0 < inner ℝ (n₂ a) y) :
      y ∈ (contactGraphTrace Y c)ᶜ := hempty a y (hcap hy).1.1 hy₁ hy₂
  have hs (y : Point) (hy : y ∈ sphericalOpenCap (Y v) δ)
      (hyN : inner ℝ (n₁ a) y < 0 ∨ inner ℝ (n₂ a) y < 0) :
      ¬JoinedIn (openSphericalRegion (contactGraphTrace Y c)ᶜ) x y := by
    have hxt : x ∈ sphericalOpenCap (Y v) (t a) :=
      ⟨hxEnv.1, Set.mem_iInter.mp (hcap hxcap).2 a⟩
    have hyt : y ∈ sphericalOpenCap (Y v) (t a) :=
      ⟨hy.1, Set.mem_iInter.mp (hcap hy).2 a⟩
    exact hsep a x hxt y hyt hx₁ hx₂ hyN
  exact ⟨a, δ, hδ, component_wedge_local_model (contactGraphTrace Y c)ᶜ base (Y v)
    (n₁ a) (n₂ a) d δ hδ.1 hd₁ hd₂ hin x hxF hxcap hx₁ hx₂ hs⟩

#print axioms face_models_active_vertex_model

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_sector_separation.N_edge_sides =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem sector_separation_edge_sides (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c∈Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y)
    (v a : Fin 8) (ha : ContactAdj Y c v a) (p : Point) (hp : ‖p‖=1)
    (hpedge : p∈OpenContactArc (Y v) (Y a)) :
    ∃U : Set Point, IsOpen U ∧ p∈U ∧ ∀x∈U,∀y∈U,
      0 < inner ℝ (crossVec (Y v) (Y a)) x →
      inner ℝ (crossVec (Y v) (Y a)) y<0 →
      ¬JoinedIn (openSphericalRegion (contactGraphTrace Y c)ᶜ) x y := by
  obtain ⟨j,k,l,hjv,hkv,hlv,hjk,hjl,hkl,hvj,hvk,hvl⟩ :=
    irreducible_three_neighbors Y c hY.1 hc hirr v ⟨a,ha.1.symm,ha.2⟩
  have hneighbor : ∃b,ContactAdj Y c v b ∧ a≠b := by
    by_cases hja : j=a
    · exact ⟨k,⟨hkv.symm,hvk⟩,hja ▸ hjk⟩
    · exact ⟨j,⟨hjv.symm,hvj⟩,Ne.symm hja⟩
  obtain ⟨b,hb,hab⟩ := hneighbor
  obtain ⟨C,hv,ha',hb'⟩ := simple_cycles_close_cycle Y c hY.1 hc.1 hcupper hirr v a b ha hb hab
  have hp' : p∈OpenContactArc (Y (C.vertex 0)) (Y (C.vertex (C.next 0))) := by
    simpa only [SimpleContactCycle.next_apply,zero_add,hv,ha'] using hpedge
  simpa only [SimpleContactCycle.next_apply,zero_add,hv,ha'] using
    C.edge_sides_not_joined hY hc hbound 0 p hp hp'

#print axioms sector_separation_edge_sides
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_face_models.N_edge_model =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem face_models_edge_model (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y)
    (base p : Point) (v a : Fin 8) (ha : ContactAdj Y c v a)
    (hp : p ∈ contactFaceRegion Y c base) (hpedge : p ∈ OpenContactArc (Y v) (Y a)) :
    ∃ n : Point, (n = crossVec (Y v) (Y a) ∨ n = -crossVec (Y v) (Y a)) ∧
      ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ y : Point, δ < inner ℝ p y →
        (y ∈ contactFaceRegion Y c base ↔ ‖y‖ = 1 ∧ 0 ≤ inner ℝ n y) := by
  have hpu : ‖p‖ = 1 := closed_spherical_component_unit _ base p hp
  let n := crossVec (Y v) (Y a)
  obtain ⟨U₁, hU₁, hp₁, hplane⟩ := contactGraphTrace_local_plane Y c hY hc hbound v a ha p hpedge
  obtain ⟨U₂, hU₂, hp₂, hsep⟩ := sector_separation_edge_sides Y c hY hc hcupper hbound hirr v a ha p hpu hpedge
  obtain ⟨δ, hδ, hcap⟩ := sphericalOpenCap_small p hpu (U₁ ∩ U₂) (hU₁.inter hU₂) ⟨hp₁, hp₂⟩
  have hW : IsOpen {y : Point | δ < inner ℝ p y} := isOpen_lt continuous_const (by fun_prop)
  have hpW : δ < inner ℝ p p := by simpa [real_inner_self_eq_norm_sq, hpu] using hδ.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hpW)
  obtain ⟨x, hxF, hdist⟩ := Metric.mem_closure_iff.mp hp ε hε
  have hxW := hball (by simpa only [Metric.mem_ball, dist_comm] using hdist)
  have hxEnv : x ∈ openSphericalRegion (contactGraphTrace Y c)ᶜ := pathComponentIn_subset hxF
  have hxcap : x ∈ sphericalOpenCap p δ := ⟨hxEnv.1, hxW⟩
  have hxne : inner ℝ n x ≠ 0 := fun h => hxEnv.2 ((hplane x (hcap hxcap).1).mpr ⟨hxEnv.1, h⟩)
  have hchoose : ∃ m : Point, (m = n ∨ m = -n) ∧ 0 < inner ℝ m x := by
    by_cases hxpos : 0 < inner ℝ n x
    · exact ⟨n, Or.inl rfl, hxpos⟩
    · refine ⟨-n, Or.inr rfl, ?_⟩
      rw [inner_neg_left]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hxpos) hxne)
  obtain ⟨m, hm, hmx⟩ := hchoose
  have hmne : m ≠ 0 := by intro h; rw [h, inner_zero_left] at hmx; exact lt_irrefl _ hmx
  have hmm : 0 < inner ℝ m m := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hmne)
  have hin (y : Point) (hy : y ∈ sphericalOpenCap p δ) (hy₁ : 0 < inner ℝ m y)
      (hy₂ : 0 < inner ℝ m y) : y ∈ (contactGraphTrace Y c)ᶜ := by
    intro hgraph
    have hyn : inner ℝ n y = 0 := ((hplane y (hcap hy).1).mp hgraph).2
    rcases hm with rfl | rfl
    · linarith
    · simp only [inner_neg_left, hyn, neg_zero] at hy₁
      exact lt_irrefl _ hy₁
  have hs (y : Point) (hy : y ∈ sphericalOpenCap p δ)
      (hyN : inner ℝ m y < 0 ∨ inner ℝ m y < 0) :
      ¬JoinedIn (openSphericalRegion (contactGraphTrace Y c)ᶜ) x y := by
    have hym : inner ℝ m y < 0 := hyN.elim id id
    rcases hm with rfl | rfl
    · exact hsep x (hcap hxcap).2 y (hcap hy).2 hmx hym
    · have hyp : 0 < inner ℝ n y := by simpa using hym
      have hxn : inner ℝ n x < 0 := by simpa using hmx
      exact fun hxy => hsep y (hcap hy).2 x (hcap hxcap).2 hyp hxn hxy.symm
  refine ⟨m, hm, δ, hδ, ?_⟩
  intro y hy
  simpa only [and_self, contactFaceRegion] using component_wedge_local_model (contactGraphTrace Y c)ᶜ base p m m m
    δ hδ.1 hmm hmm hin x hxF hxcap hmx hmx hs y hy

#print axioms face_models_edge_model

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_face_models.N_isolated_vertex_model =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem face_models_isolated_vertex_model (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hbound : PackingInnerBound c Y)
    (base : Point) (v : Fin 8) (hv : Y v ∈ contactFaceRegion Y c base)
    (hiso : ¬∃ j, j ≠ v ∧ inner ℝ (Y v) (Y j) = c) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ y : Point, δ < inner ℝ (Y v) y →
      (y ∈ contactFaceRegion Y c base ↔ ‖y‖ = 1) := by
  have hvu : ‖Y v‖ = 1 := hY.1 v
  obtain ⟨U, hU, hvU, hstar⟩ := contactGraphTrace_local_star Y c hY hc hbound v
  have hpoint (y : Point) (hy : y ∈ U) : y ∈ contactGraphTrace Y c ↔ y = Y v := by
    rw [hstar y hy]
    constructor
    · rintro (h | ⟨j, hj⟩)
      · exact h
      · exact False.elim (hiso ⟨j, j.property⟩)
    · exact Or.inl
  obtain ⟨δ, hδ, hcap⟩ := sphericalOpenCap_small (Y v) hvu U hU hvU
  have hW : IsOpen {y : Point | δ < inner ℝ (Y v) y} := isOpen_lt continuous_const (by fun_prop)
  have hvW : δ < inner ℝ (Y v) (Y v) := by simpa [real_inner_self_eq_norm_sq, hvu] using hδ.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hvW)
  obtain ⟨x, hxF, hdist⟩ := Metric.mem_closure_iff.mp hv ε hε
  have hxW := hball (by simpa only [Metric.mem_ball, dist_comm] using hdist)
  have hxEnv : x ∈ openSphericalRegion (contactGraphTrace Y c)ᶜ := pathComponentIn_subset hxF
  have hxcap : x ∈ sphericalOpenCap (Y v) δ := ⟨hxEnv.1, hxW⟩
  have hxv : x ≠ Y v := fun h => hxEnv.2 ((hpoint x (hcap hxcap)).mpr h)
  refine ⟨δ, hδ, ?_⟩
  intro y hyW
  constructor
  · exact fun hy => closed_spherical_component_unit _ base y hy
  · intro hyu
    by_cases hyv : y = Y v
    · exact hyv ▸ hv
    · have hycap : y ∈ sphericalOpenCap (Y v) δ := ⟨hyu, hyW⟩
      obtain ⟨γ, hγ⟩ := punctured_spherical_cap_joined (Y v) hvu δ hδ x y hxcap hycap hxv hyv
      have hxy : JoinedIn (openSphericalRegion (contactGraphTrace Y c)ᶜ) x y := by
        refine ⟨γ, fun t => ⟨(hγ t).1.1, ?_⟩⟩
        intro hgraph
        exact (hγ t).2 ((hpoint _ (hcap (hγ t).1)).mp hgraph)
      exact subset_closure (hxF.trans hxy)

#print axioms face_models_isolated_vertex_model

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_face_models.N_off_graph_model =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem face_models_off_graph_model (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : 0 < c) (a x : Point)
    (hx : x ∈ contactFaceRegion Y c a) (hxoff : x ∉ contactGraphTrace Y c) :
    ∃ W : Set Point, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, y ∈ contactFaceRegion Y c a ↔ ‖y‖ = 1 :=
  closed_spherical_component_model_off_graph _
    (contactGraphTrace_compact Y c hY hc).isClosed.isOpen_compl a x hx hxoff

#print axioms face_models_off_graph_model

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_face_models.N_local_polyhedral =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem face_models_local_polyhedral (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y) (base : Point) :
    LocallySphericalPolyhedral (contactFaceRegion Y c base) := by
  intro p hp
  have hzero (U : Set Point) (hU : IsOpen U) (hpU : p ∈ U)
      (hmodel : ∀ y ∈ U, y ∈ contactFaceRegion Y c base ↔ ‖y‖ = 1) :
      ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧ ∃ n : ℕ, ∃ normal : Fin n → Point,
        ∀ y ∈ U, y ∈ contactFaceRegion Y c base ↔ ‖y‖ = 1 ∧ ∀ i, 0 ≤ inner ℝ (normal i) y := by
    refine ⟨U, hU, hpU, 0, Fin.elim0, ?_⟩
    intro y hy
    rw [hmodel y hy]
    exact ⟨fun h => ⟨h, fun i => Fin.elim0 i⟩, And.left⟩
  by_cases hpG : p ∈ contactGraphTrace Y c
  · rcases contactGraphTrace_vertex_or_edge Y c hY p hpG with ⟨v, rfl⟩ | ⟨d, hd⟩
    · have hvu : ‖Y v‖ = 1 := hY.1 v
      by_cases hne : ∃ j, j ≠ v ∧ inner ℝ (Y v) (Y j) = c
      · obtain ⟨a, δ, hδ, hm⟩ := face_models_active_vertex_model Y c hY hc hcupper
          hbound hirr base v hp hne
        let n₁ := crossVec (Y v) (Y a)
        let n₂ := crossVec (Y (contactRotateAt Y c hY hc v a)) (Y v)
        refine ⟨{y | δ < inner ℝ (Y v) y}, isOpen_lt continuous_const (by fun_prop), ?_, 2, ![n₁, n₂], ?_⟩
        · simpa [real_inner_self_eq_norm_sq, hvu] using hδ.2
        · intro y hy
          rw [hm y hy]
          constructor
          · rintro ⟨hu, h₁, h₂⟩
            refine ⟨hu, ?_⟩
            intro i
            fin_cases i
            · exact h₁
            · exact h₂
          · rintro ⟨hu, hN⟩
            exact ⟨hu, hN 0, hN 1⟩
      · obtain ⟨δ, hδ, hm⟩ := face_models_isolated_vertex_model Y c hY hc hbound base v hp hne
        exact hzero {y | δ < inner ℝ (Y v) y} (isOpen_lt continuous_const (by fun_prop))
          (by simpa [real_inner_self_eq_norm_sq, hvu] using hδ.2) hm
    · obtain ⟨n, hn, δ, hδ, hm⟩ := face_models_edge_model Y c hY hc hcupper hbound hirr
        base p d.1 d.2.val ⟨d.2.property.1.symm, d.2.property.2⟩ hp hd
      have hpu : ‖p‖ = 1 := closed_spherical_component_unit _ base p hp
      refine ⟨{y | δ < inner ℝ p y}, isOpen_lt continuous_const (by fun_prop), ?_, 1, fun _ => n, ?_⟩
      · simpa [real_inner_self_eq_norm_sq, hpu] using hδ.2
      · intro y hy
        rw [hm y hy]
        exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 0⟩⟩
  · obtain ⟨U, hU, hpU, hm⟩ := face_models_off_graph_model Y c hY hc.1 base p hp hpG
    exact hzero U hU hpU hm

#print axioms face_models_local_polyhedral

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_face_convex.N_short_arc_closed =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem face_convex_short_arc_closed (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y)
    (base : Point) (hbase : ‖base‖ = 1) (hbaseG : base ∉ contactGraphTrace Y c) :
    ShortArcClosed (contactFaceRegion Y c base) := by
  letI : PreconnectedSpace (contactFaceRegion Y c base) :=
    isPreconnected_iff_preconnectedSpace.mp (contactFaceRegion_preconnected Y c base hbase hbaseG)
  exact shortArcClosed_of_compact_local_models (contactFaceRegion_compact Y c base)
    (face_models_local_polyhedral Y c hY hc hcupper hbound hirr base)
    (contactFaceRegion_dense_interior Y c hY hc.1 base)

#print axioms face_convex_short_arc_closed

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_support.N_initial_left_face =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_support_edge_propagation (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y)
    (base : Point) (v a : Fin 8) (ha : ContactAdj Y c v a)
    (p : Point) (hp : p ∈ contactFaceRegion Y c base) (hpedge : p ∈ OpenContactArc (Y v) (Y a)) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, shortSphereArc (Y v) (Y a) r ∈ contactFaceRegion Y c base := by
  let D := contactFaceRegion Y c base
  let f := shortSphereArc (Y v) (Y a)
  let R : Set ℝ := f ⁻¹' D
  have hD : IsClosed D := (contactFaceRegion_compact Y c base).isClosed
  have hanti := contact_endpoints_nonantipodal (Y v) (Y a) (hY.1 a) c hc.1 ha.2
  have hcont (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : ContinuousAt f r :=
    shortSphereArc_continuousAt _ _ (hY.1 v) (hY.1 a) hanti r hr
  have hunit (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : ‖f r‖ = 1 :=
    shortSphereArc_unit _ _ (hY.1 v) (hY.1 a) hanti r hr
  have hloc (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hrD : r ∈ R) : r ∈ interior R := by
    have hre : f r ∈ OpenContactArc (Y v) (Y a) := ⟨r, hr.1, hr.2, rfl⟩
    obtain ⟨n, hn, δ, hδ, hm⟩ := face_models_edge_model Y c hY hc hcupper hbound hirr
      base (f r) v a ha hrD hre
    have hopen : IsOpen {x : Point | δ < inner ℝ (f r) x} := isOpen_lt continuous_const (by fun_prop)
    have hrN : δ < inner ℝ (f r) (f r) := by
      simpa [real_inner_self_eq_norm_sq, hunit r ⟨hr.1.le, hr.2.le⟩] using hδ.2
    have hevent : ∀ᶠ s in nhds r, δ < inner ℝ (f r) (f s) :=
      (hcont r ⟨hr.1.le, hr.2.le⟩) (hopen.mem_nhds hrN)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hevent, isOpen_Ioo.mem_nhds hr] with s hs hsI
    apply (hm (f s) hs).mpr
    refine ⟨hunit s ⟨hsI.1.le, hsI.2.le⟩, ?_⟩
    have hplane : inner ℝ (crossVec (Y v) (Y a)) (f s) = 0 := shortSphereArc_plane (Y v) (Y a) s
    rcases hn with rfl | rfl
    · exact hplane.ge
    · simpa only [inner_neg_left, hplane, neg_zero] using (le_refl (0 : ℝ))
  have hnot (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hrD : r ∉ R) : r ∈ interior Rᶜ := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (hcont r ⟨hr.1.le, hr.2.le⟩) (hD.isOpen_compl.mem_nhds hrD)
  obtain ⟨r₀, hr₀0, hr₀1, hr₀p⟩ := hpedge
  have hr₀D : r₀ ∈ R := by
    have heq : f r₀ = p := hr₀p.symm
    change f r₀ ∈ D
    rw [heq]
    exact hp
  have hall (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : r ∈ R := by
    by_contra hrD
    have hcover : Set.Ioo (0 : ℝ) 1 ⊆ interior R ∪ interior Rᶜ := by
      intro s hs
      by_cases hsD : s ∈ R
      · exact Or.inl (hloc s hs hsD)
      · exact Or.inr (hnot s hs hsD)
    obtain ⟨s, hs, hsR, hsnot⟩ := isPreconnected_Ioo (interior R) (interior Rᶜ)
      isOpen_interior isOpen_interior hcover
      ⟨r₀, ⟨hr₀0, hr₀1⟩, hloc r₀ ⟨hr₀0, hr₀1⟩ hr₀D⟩ ⟨r, hr, hnot r hr hrD⟩
    exact (interior_subset hsnot) (interior_subset hsR)
  have hzero : f 0 ∈ D := by
    by_contra hn
    have hnear : {s | f s ∈ Dᶜ} ∈ nhds (0 : ℝ) :=
      (hcont 0 ⟨le_rfl, zero_le_one⟩) (hD.isOpen_compl.mem_nhds hn)
    obtain ⟨s, hs, hs0, hs1⟩ := exists_small_positive_in_neighborhood _ hnear 1 zero_lt_one
    exact hs (hall s ⟨hs0, hs1⟩)
  have hone : f 1 ∈ D := by
    by_contra hn
    have hfc : ContinuousAt (fun s : ℝ => f (1 - s)) 0 :=
      ContinuousAt.comp (f := fun s : ℝ => 1 - s) (g := f) (x := (0 : ℝ))
        (by simpa using hcont 1 ⟨zero_le_one, le_rfl⟩) (by fun_prop)
    have hnear : {s | f (1 - s) ∈ Dᶜ} ∈ nhds (0 : ℝ) :=
      hfc (by simpa only [sub_zero] using hD.isOpen_compl.mem_nhds hn)
    obtain ⟨s, hs, hs0, hs1⟩ := exists_small_positive_in_neighborhood _ hnear 1 zero_lt_one
    exact hs (hall (1 - s) ⟨by linarith, by linarith⟩)
  intro r hr
  by_cases hr0 : r = 0
  · subst r; exact hzero
  by_cases hr1 : r = 1
  · subst r; exact hone
  · exact hall r ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), lt_of_le_of_ne hr.2 hr1⟩

#print axioms boundary_support_edge_propagation

theorem boundary_support_initial_left_face (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y) (d : ContactDart Y c) :
    ∃ base : Point, ‖base‖ = 1 ∧ base ∉ contactGraphTrace Y c ∧
      FaceSupportsDart Y c (contactFaceRegion Y c base) d := by
  let v := d.1
  let a := d.2.val
  let n := crossVec (Y v) (Y a)
  let p := shortSphereArc (Y v) (Y a) (1 / 2)
  have hadj : ContactAdj Y c v a := ⟨d.2.property.1.symm, d.2.property.2⟩
  have hpedge : p ∈ OpenContactArc (Y v) (Y a) := ⟨1 / 2, by norm_num, by norm_num, rfl⟩
  have hanti := contact_endpoints_nonantipodal (Y v) (Y a) (hY.1 a) c hc.1 hadj.2
  have hpu : ‖p‖ = 1 := shortSphereArc_unit _ _ (hY.1 v) (hY.1 a) hanti (1 / 2) (by norm_num)
  have hnp : inner ℝ n p = 0 := shortSphereArc_plane (Y v) (Y a) (1 / 2)
  have hn : n ≠ 0 := norm_pos_iff.mp (contact_cross_norm_pos (Y v) (Y a) c (hY.1 v) (hY.1 a) hc hadj.2)
  have hnn : 0 < inner ℝ n n := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  obtain ⟨U₁, hU₁, hp₁, hplane⟩ := contactGraphTrace_local_plane Y c hY hc hbound v a hadj p hpedge
  obtain ⟨U₂, hU₂, hp₂, hsep⟩ := sector_separation_edge_sides Y c hY hc hcupper hbound hirr v a hadj p hpu hpedge
  obtain ⟨δ, hδ, hcap⟩ := sphericalOpenCap_small p hpu (U₁ ∩ U₂) (hU₁.inter hU₂) ⟨hp₁, hp₂⟩
  let W : Set Point := {y | δ < inner ℝ p y}
  have hW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
  have hpW : p ∈ W := by simpa [W, real_inner_self_eq_norm_sq, hpu] using hδ.2
  obtain ⟨base, hbW, hbu, hbN⟩ := unit_nearby_strict_normals (fun _ : Unit => n) p n hpu
    (fun _ => hnp) (fun _ => hnn) W hW hpW
  have hbcap : base ∈ sphericalOpenCap p δ := ⟨hbu, hbW⟩
  have hbpos : 0 < inner ℝ n base := hbN ()
  have hbG : base ∉ contactGraphTrace Y c := by
    intro h
    have hh := ((hplane base (hcap hbcap).1).mp h).2
    exact hbpos.ne' hh
  have hbF : base ∈ pathComponentIn (openSphericalRegion (contactGraphTrace Y c)ᶜ) base :=
    mem_pathComponentIn_self ⟨hbu, hbG⟩
  have hin (y : Point) (hy : y ∈ sphericalOpenCap p δ)
      (hy₁ : 0 < inner ℝ n y) (hy₂ : 0 < inner ℝ n y) : y ∈ (contactGraphTrace Y c)ᶜ := by
    intro h
    exact hy₁.ne' (((hplane y (hcap hy).1).mp h).2)
  have hs (y : Point) (hy : y ∈ sphericalOpenCap p δ)
      (hyN : inner ℝ n y < 0 ∨ inner ℝ n y < 0) :
      ¬JoinedIn (openSphericalRegion (contactGraphTrace Y c)ᶜ) base y :=
    hsep base (hcap hbcap).2 y (hcap hy).2 hbpos (hyN.elim id id)
  have hm := component_wedge_local_model (contactGraphTrace Y c)ᶜ base p n n n δ hδ.1 hnn hnn
    hin base hbF hbcap hbpos hbpos hs
  let D := contactFaceRegion Y c base
  have hpD : p ∈ D := (hm p hpW).mpr ⟨hpu, hnp.ge, hnp.ge⟩
  have hglobal : ∀ x ∈ D, 0 ≤ inner ℝ n x := global_halfspace_of_open_local_support D
    (closed_spherical_component_unit _ base)
    (face_convex_short_arc_closed Y c hY hc hcupper hbound hirr base hbu hbG)
    p n hpD hnp W hW hpW (fun x hx hxW => ((hm x hxW).mp hx).2.1)
  refine ⟨base, hbu, hbG, ?_, hglobal⟩
  exact boundary_support_edge_propagation Y c hY hc hcupper hbound hirr base v a hadj p hpD hpedge

#print axioms boundary_support_initial_left_face

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_support.N_next_dart =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_support_next_dart (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y)
    (base : Point) (hbase : ‖base‖ = 1) (hbaseG : base ∉ contactGraphTrace Y c)
    (d : ContactDart Y c) (hs : FaceSupportsDart Y c (contactFaceRegion Y c base) d) :
    FaceSupportsDart Y c (contactFaceRegion Y c base) (contactFaceNext Y c hY hc d) := by
  let D := contactFaceRegion Y c base
  let v := d.2.val
  let a := d.1
  let R := contactRotateAt Y c hY hc v
  have hvu : ‖Y v‖ = 1 := hY.1 v
  have hunit : ∀ x ∈ D, ‖x‖ = 1 := closed_spherical_component_unit _ base
  have hconv : ShortArcClosed D := face_convex_short_arc_closed Y c hY hc hcupper hbound hirr base hbase hbaseG
  have hvD : Y v ∈ D := by
    have hh := hs.1 1 ⟨zero_le_one, le_rfl⟩
    change shortSphereArc (Y a) (Y v) 1 ∈ D at hh
    rwa [shortSphereArc_one _ _ hvu] at hh
  have haD : Y a ∈ D := by
    have hh := hs.1 0 ⟨le_rfl, zero_le_one⟩
    change shortSphereArc (Y a) (Y v) 0 ∈ D at hh
    rwa [shortSphereArc_zero _ _ (hY.1 a)] at hh
  let k : ContactNeighbor Y c v := ⟨a, d.2.property.1.symm,
    (real_inner_comm (Y a) (Y v)).trans d.2.property.2⟩
  obtain ⟨u, δ, hδ, hm⟩ := face_models_active_vertex_model Y c hY hc hcupper
    hbound hirr base v hvD ⟨k, k.property⟩
  let n₁ := crossVec (Y v) (Y u)
  let n₂ := crossVec (Y (R u)) (Y v)
  let U : Set Point := {x | δ < inner ℝ (Y v) x}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hvU : Y v ∈ U := by simpa [U, real_inner_self_eq_norm_sq, hvu] using hδ.2
  have hn₁ : ∀ x ∈ D, 0 ≤ inner ℝ n₁ x :=
    global_halfspace_of_open_local_support D hunit hconv (Y v) n₁ hvD (crossVec_inner_left _ _)
      U hU hvU (fun x hx hxU => ((hm x hxU).mp hx).2.1)
  have hn₂ : ∀ x ∈ D, 0 ≤ inner ℝ n₂ x :=
    global_halfspace_of_open_local_support D hunit hconv (Y v) n₂ hvD (crossVec_inner_right _ _)
      U hU hvU (fun x hx hxU => ((hm x hxU).mp hx).2.2)
  have hturn : 0 < inner ℝ n₁ (Y (R u)) := by
    change 0 < inner ℝ (crossVec (Y v) (Y u)) (Y (R u))
    rw [triple_cyclic]
    exact contactRotateAt_triple_pos Y c hY hc hirr v u
  have hturn' : 0 < inner ℝ n₂ (Y u) := by
    change 0 < inner ℝ (crossVec (Y (R u)) (Y v)) (Y u)
    rw [triple_cyclic]
    exact hturn
  have haCases : a = u.val ∨ a = (R u).val := by
    have hh := contact_ray_in_empty_closed_wedge (Y v) (Y u) (Y (R u)) (Y a) c
      hvu (hY.1 _) (hY.1 _) (hY.1 _) hc u.property.2 (R u).property.2 k.property.2
      hturn (hn₁ _ haD) (hn₂ _ haD) (contactRotateAt_sector_empty Y c hY hc hbound hirr v u k)
    rcases hh with hh | hh
    · exact Or.inl (hY.2 hh)
    · exact Or.inr (hY.2 hh)
  have haLast : a = (R u).val := by
    rcases haCases with haFirst | haLast
    · let normal : Bool → Point := fun i => if i then n₁ else n₂
      have hpN : ∀ i, inner ℝ (normal i) (Y v) = 0 := by
        intro i; cases i
        · exact crossVec_inner_right _ _
        · exact crossVec_inner_left _ _
      have hdN : ∀ i, 0 < inner ℝ (normal i) (Y u + Y (R u)) := by
        intro i; cases i
        · change 0 < inner ℝ n₂ (Y u + Y (R u))
          rw [inner_add_right, show inner ℝ n₂ (Y (R u)) = 0 from crossVec_inner_left _ _, add_zero]
          exact hturn'
        · change 0 < inner ℝ n₁ (Y u + Y (R u))
          rw [inner_add_right, show inner ℝ n₁ (Y u) = 0 from crossVec_inner_right _ _, zero_add]
          exact hturn
      obtain ⟨z, hzU, hzu, hzN⟩ := unit_nearby_strict_normals normal (Y v) (Y u + Y (R u))
        hvu hpN hdN U hU hvU
      have hzD : z ∈ D := (hm z hzU).mpr ⟨hzu, (hzN true).le, (hzN false).le⟩
      have hh := hs.2 z hzD
      change 0 ≤ inner ℝ (crossVec (Y a) (Y v)) z at hh
      rw [haFirst, crossVec_swap, inner_neg_left] at hh
      have hzpos : 0 < inner ℝ (crossVec (Y v) (Y u)) z := hzN true
      exact False.elim (by linarith)
    · exact haLast
  have hnext : (contactFaceNext Y c hY hc d).2.val = u.val := by
    have hk : k = R u := Subtype.ext haLast
    change (R.symm k).val = u.val
    rw [hk, Equiv.symm_apply_apply]
  obtain ⟨q, hqU, hqu, hqedge, hq₂⟩ := contact_arc_point_near_left (Y v) (Y u) n₂ c hvu (hY.1 _)
    hc.1 u.property.2 (crossVec_inner_right _ _) hturn' U hU hvU
  have hq₁ : inner ℝ n₁ q = 0 := by
    obtain ⟨r, hr0, hr1, hr⟩ := hqedge
    have heq : shortSphereArc (Y v) (Y u) r = q := hr.symm
    rw [← heq]
    exact shortSphereArc_plane (Y v) (Y u) r
  have hqD : q ∈ D := (hm q hqU).mpr ⟨hqu, hq₁.ge, hq₂.le⟩
  have hedge := boundary_support_edge_propagation Y c hY hc hcupper hbound hirr base v u
    ⟨u.property.1.symm, u.property.2⟩ q hqD hqedge
  constructor
  · intro r hr
    change shortSphereArc (Y v) (Y (contactFaceNext Y c hY hc d).2.val) r ∈ D
    rw [hnext]
    exact hedge r hr
  · intro x hx
    change 0 ≤ inner ℝ (crossVec (Y v) (Y (contactFaceNext Y c hY hc d).2.val)) x
    rw [hnext]
    exact hn₁ x hx

#print axioms boundary_support_next_dart

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_support.N_orbit_weak_support =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_support_orbit_weak_support {Y : Fin 8 → Point} {c : ℝ}
    {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}
    (C : ContactBoundaryCycle Y c hY hc) (hcupper : c < 3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y) : C.WeakSupport := by
  obtain ⟨base, hbase, hbaseG, hinitial⟩ := boundary_support_initial_left_face Y c hY hc hcupper hbound hirr (C.point 0)
  let D := contactFaceRegion Y c base
  have hall (i : Fin (C.size + 1)) : FaceSupportsDart Y c D (C.point i) := by
    refine Fin.induction ?_ ?_ i
    · exact hinitial
    · intro j ih
      have hh := boundary_support_next_dart Y c hY hc hcupper hbound hirr base hbase hbaseG
        (C.point j.castSucc) ih
      rw [C.step] at hh
      have heq : j.castSucc + 1 = j.succ := by
        apply Fin.ext
        have hj := j.isLt
        have hsize : 1 < C.size + 1 := by omega
        simp [Fin.val_add, Nat.mod_eq_of_lt hsize,
          Nat.mod_eq_of_lt (show j.val + 1 < C.size + 1 by omega)]
      rwa [heq] at hh
  have hvertices (j : Fin (C.size + 1)) : Y (C.vertex j) ∈ D := by
    have hh := (hall j).1 0 ⟨le_rfl, zero_le_one⟩
    change shortSphereArc (Y (C.vertex j)) (Y (C.point j).2.val) 0 ∈ D at hh
    rwa [shortSphereArc_zero _ _ (hY.1 _)] at hh
  intro i j
  rw [C.vertex_next]
  exact (hall i).2 _ (hvertices j)


#print axioms boundary_support_orbit_weak_support

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_support.N_strict_support =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_support_strict_support {Y : Fin 8 → Point} {c : ℝ}
    {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}
    (C : ContactBoundaryCycle Y c hY hc) (hcupper : c < 3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y) : C.StrictSupport :=
  C.strict_support_of_weak_support hirr hbound
    (boundary_support_orbit_weak_support C hcupper hbound hirr)

#print axioms boundary_support_strict_support

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_face_lengths.N_supported_polygon =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation









/-- The supported orbit, reindexed once its length is written n+3, is an actual
strict spherical polygon. Its hemisphere/perimeter results are the generic API. -/
def face_lengths_polygon {n : ℕ} {Y : Fin 8 → Point} {c : ℝ}
    {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}
    (C : ContactBoundaryCycle Y c hY hc) (hsize : C.size + 1 = n + 3)
    (hs : C.StrictSupport) : StrictSphericalPolygon n where
  vertex j := Y (C.vertex (Fin.cast hsize.symm j))
  unit j := hY.1 _
  support := by
    intro i j hji hjnext
    have heq : Fin.cast hsize.symm (i+1) = Fin.cast hsize.symm i + 1 := by
      apply Fin.ext
      simp [Fin.val_add, hsize]
    rw [heq]
    apply hs
    · intro h
      exact hji (Fin.cast_injective _ h)
    · intro h
      exact hjnext (Fin.cast_injective _ (h.trans heq.symm))



end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_face_lengths.N_length_three_four =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

variable {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}

theorem face_lengths_polygon_three_four {n : ℕ} (Q : StrictSphericalPolygon n) (c : ℝ)
    (hc : 0 < c) (hcupper : c < 3/10)
    (hcontact : ∀ i, inner ℝ (Q.vertex i) (Q.vertex (i + 1)) = c) :
    n + 3 = 3 ∨ n + 3 = 4 := by
  have hperim := Q.perimeter_lt_two_pi
  simp only [StrictSphericalPolygon.perimeter, sphereAngle, hcontact,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hperim
  have hangle := (constants_angle_cutoff c hc hcupper).1
  have hn : ((n + 3 : ℕ) : ℝ) < 5 := by
    have hapos : 0 < Real.arccos c := by linarith [Real.pi_pos]
    nlinarith
  have hn' : n + 3 < 5 := by exact_mod_cast hn
  omega

theorem face_lengths_length_three_four (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hcupper : c < 3/10) (hsupport : C.StrictSupport) :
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
      exact face_lengths_polygon_three_four Q c hc.1 hcupper C.contact

#print axioms face_lengths_length_three_four

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_covering.N_face_point_covered =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem covering_polygon_point {n : ℕ} (Q : StrictSphericalPolygon n) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hcontact : ∀ i, inner ℝ (Q.vertex i) (Q.vertex (i + 1)) = c)
    (z : Point) (hz : z ∈ Q.closedRegion) :
    ∃ i, c < inner ℝ z (Q.vertex i) := by
  have hn := face_lengths_polygon_three_four Q c hc.1 hcupper hcontact
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · exact Q.triangle_region_covering c hc hcontact z hz
  · exact Q.quadrilateral_region_covering c hc hcontact z hz

variable {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}

theorem covering_face_point_covered (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hcupper : c < 3/10) (hsupport : C.StrictSupport)
    (z : Point) (hz : z ∈ C.closedRegion) :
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
      exact covering_polygon_point Q c hc hcupper C.contact z hz

theorem covering_region_configuration_vertex (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hcupper : c < 3/10) (hbound : PackingInnerBound c Y)
    (hsupport : C.StrictSupport) (k : Fin 8) (hk : Y k ∈ C.closedRegion) :
    ∃ i, C.vertex i = k := by
  obtain ⟨i, hi⟩ := covering_face_point_covered C hirr hcupper hsupport (Y k) hk
  refine ⟨i, ?_⟩
  by_contra hne
  exact (not_lt_of_ge (hbound k (C.vertex i) (Ne.symm hne))) hi

#print axioms covering_face_point_covered

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_covering.N_sphere_covered =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem covering_polygon_maximal_corner {n : ℕ} (Q : StrictSphericalPolygon n) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hcontact : ∀ i, inner ℝ (Q.vertex i) (Q.vertex (i + 1)) = c)
    (z : Point) (hz : ‖z‖ = 1)
    (hmax : ∀ j, inner ℝ (Q.vertex j) z ≤ inner ℝ (Q.vertex 0) z)
    (hleft : 0 ≤ inner ℝ (crossVec (Q.vertex 0) (Q.vertex 1)) z)
    (hright : 0 ≤ inner ℝ (crossVec (Q.vertex (0 - 1)) (Q.vertex 0)) z) :
    z ∈ Q.closedRegion := by
  have hn := face_lengths_polygon_three_four Q c hc.1 hcupper hcontact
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

variable {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}

theorem covering_boundary_maximal_corner (C : ContactBoundaryCycle Y c hY hc)
    (hirr : PackingIrreducible c Y) (hcupper : c < 3/10) (hsupport : C.StrictSupport)
    (z : Point) (hz : ‖z‖ = 1)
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
      exact covering_polygon_maximal_corner Q c hc hcupper C.contact z hz hmax hleft hright

theorem covering_sphere_covered (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hirr : PackingIrreducible c Y) (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport)
    (z : Point) (hz : ‖z‖ = 1) :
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
  refine ⟨C, covering_boundary_maximal_corner C hirr hcupper (hsupport C) z hz ?_ ?_ ?_⟩
  · intro k
    rw [hzero]
    exact hmax (C.vertex k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.vertex_nonisolated k⟩)
  · simpa only [hzero, hone] using hleft
  · simpa only [hzero, hprev] using hright

#print axioms covering_sphere_covered

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_covering.N_no_rattlers =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem covering_no_rattlers (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcupper : c < 3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc, C.StrictSupport) :
    ∀ k, ∃ j, j ≠ k ∧ inner ℝ (Y k) (Y j) = c := by
  intro k
  obtain ⟨C, hk⟩ := covering_sphere_covered Y c hY hc hcupper hirr hne hsupport
    (Y k) (hY.1 k)
  obtain ⟨i, hi⟩ := covering_region_configuration_vertex C hirr hcupper hbound (hsupport C) k hk
  simpa only [hi] using C.vertex_nonisolated i

#print axioms covering_no_rattlers

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_components.N_component_size =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem components_component_size (Y : Fin 8 → Point) (c : ℝ)
    (hY : ∀i, ‖Y i‖=1) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (root : Fin 8)
    (hroot : ∃j, ContactAdj Y c root j) :
    5 ≤ (contactComponent Y c root).card := by
  apply three_neighbor_component_size Y c hY hc.le (by linarith)
    (contactComponent Y c root) ⟨root, contactComponent_root Y c root⟩
  intro i hi
  exact components_closed_degree Y c hY hc hcupper hirr root i hroot hi

#print axioms components_component_size
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_components.N_component_unique =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem components_component_unique (Y : Fin 8 → Point) (c : ℝ)
    (hY : ∀i, ‖Y i‖=1) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (i j : Fin 8)
    (hi : ∃k, ContactAdj Y c i k) (hj : ∃k, ContactAdj Y c j k) :
    contactComponent Y c i = contactComponent Y c j := by
  have hci := components_component_size Y c hY hc hcupper hirr i hi
  have hcj := components_component_size Y c hY hc hcupper hirr j hj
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

#print axioms components_component_unique
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_support.N_assemble =====================
section


set_option maxHeartbeats 2000000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem boundary_support_assemble {Y : Fin 8 → Point} {c : ℝ}
    {hY : IsConfiguration Y} {hc : c ∈ Set.Ioo (0 : ℝ) 1}
    (C : ContactBoundaryCycle Y c hY hc) (hcupper : c < 3/10)
    (hbound : PackingInnerBound c Y) (hirr : PackingIrreducible c Y) : C.StrictSupport :=
  boundary_support_strict_support C hcupper hbound hirr

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_convex_domain.N_convexity =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def tailEpsilon (p : ℝ) : ℝ := (3/2)*contraction^2/(tau*p)
def tailCstar (p : ℝ) : ℝ := ceiling*exp (tailEpsilon p)
def contactScaledLinear (p : ℝ) (q : TangentCoordinates) (e : ContactIndex) : ℝ :=
  p*contactLinear q e.1 (contactNext e)/tau
def contactJ (p : ℝ) (q : TangentCoordinates) : ℝ := ∑ e : ContactIndex, exp (-contactScaledLinear p q e)
def convexTailDomain (p : ℝ) : Set TangentCoordinates :=
  {q | q∈rotationSlice ∧ ‖q‖≤contraction/p ∧ contactJ p q≤tailCstar p}

theorem contactJ_convex (p : ℝ) : ConvexOn ℝ Set.univ (contactJ p) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  change (∑ e : ContactIndex, exp (-contactScaledLinear p (a • x+b • y) e))≤
    a*(∑ e : ContactIndex, exp (-contactScaledLinear p x e))+
      b*(∑ e : ContactIndex, exp (-contactScaledLinear p y e))
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have h := convexOn_exp.2 (x := -contactScaledLinear p x e) (y := -contactScaledLinear p y e)
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  convert! h using 1
  congr 1
  simp only [contactScaledLinear,contactLinear_add,contactLinear_smul_spectrum,smul_eq_mul]
  ring

theorem convex_domain_convexity (p : ℝ) : Convex ℝ (convexTailDomain p) := by
  have hj : Convex ℝ {q : TangentCoordinates | contactJ p q≤tailCstar p} := by
    simpa using (contactJ_convex p).convex_le (tailCstar p)
  have hr : Convex ℝ {q : TangentCoordinates | ‖q‖≤contraction/p} := by
    simpa [Metric.closedBall,dist_zero_right] using convex_closedBall (0:TangentCoordinates) (contraction/p)
  exact rotationSlice.convex.inter (hr.inter hj)

#print axioms convex_domain_convexity
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_convex_domain.N_sublevel_bridge =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem tail_small_radius (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : ‖q‖≤contraction/p) : ‖q‖≤3/10 := by
  have hp0 : 0<p := by linarith
  have h := (le_div_iff₀ hp0).mp hq
  dsimp [contraction] at h
  nlinarith

theorem contact_scaled_taylor_error (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : ‖q‖≤contraction/p) (e : ContactIndex) :
    |(p/tau)*contactDelta q e.1 (contactNext e)-contactScaledLinear p q e|≤tailEpsilon p := by
  have hp0 : 0<p := by linarith
  have hc : inner ℝ (packingReference e.1) (packingReference (contactNext e))=packingHeight := by
    rw [packingReference_inner_cyclic,if_neg (contactNext_ne e),if_pos (contactNext_contact e)]
  obtain ⟨h1,h2⟩ := contact_taylor_quadratic_remainder q (tail_small_radius p hp q hq) _ _ hc
  have hbound : ‖q‖^2≤(contraction/p)^2 := by
    have hpos : 0≤contraction/p := hq.trans' (norm_nonneg q)
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (add_nonneg hpos (norm_nonneg q))]
  have herr := mul_le_mul_of_nonneg_left (h1.trans h2) (div_pos hp0 tau_pos).le
  have he : (p/tau)*contactDelta q e.1 (contactNext e)-contactScaledLinear p q e=
      (p/tau)*(contactDelta q e.1 (contactNext e)-contactLinear q e.1 (contactNext e)) := by
    dsimp [contactScaledLinear]
    ring
  rw [he,abs_mul,abs_of_pos (div_pos hp0 tau_pos)]
  calc
    _ ≤ (p/tau)*((3/2)*‖q‖^2) := herr
    _ ≤ (p/tau)*((3/2)*(contraction/p)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (by norm_num)) (div_pos hp0 tau_pos).le
    _ = tailEpsilon p := by dsimp [tailEpsilon]; field_simp <;> ring

theorem contactJ_energy_bound (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : ‖q‖≤contraction/p) :
    contactJ p q≤exp (tailEpsilon p)*tau^p*squaredEnergy p (orthographicChart q) := by
  have hp0 : 0<p := by linarith
  have hq3 := tail_small_radius p hp q hq
  have hs : (∑ e : ContactIndex, exp (-contactScaledLinear p q e))≤
      ∑ e : ContactIndex, exp (tailEpsilon p)*tau^p*
        (squaredDistance (orthographicChart q) e.1 (contactNext e))^(-p) := by
    apply Finset.sum_le_sum
    intro e _
    have herr := (abs_le.mp (contact_scaled_taylor_error p hp q hq e)).2
    have hd : 0<squaredDistance (orthographicChart q) e.1 (contactNext e) := by
      have hsep := (balanced_energy_distinct_chart q hq3).2 _ _ (contactNext_ne e)
      unfold squaredDistance
      nlinarith
    calc
      _ ≤ exp (tailEpsilon p-(p/tau)*contactDelta q e.1 (contactNext e)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = exp (tailEpsilon p)*exp (-(p/tau)*contactDelta q e.1 (contactNext e)) := by
        rw [sub_eq_add_neg,Real.exp_add]
        congr 2
        ring
      _ ≤ exp (tailEpsilon p)*(tau^p*(squaredDistance (orthographicChart q) e.1 (contactNext e))^(-p)) :=
        mul_le_mul_of_nonneg_left (rpow_exp_linear_lower p _ hp0 hd) (Real.exp_pos _).le
      _ = _ := by ring
  apply hs.trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (contact_sum_le_energy p _)
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg tau_pos.le p))

/-- The small-radius inclusion; the annulus theorem supplies this radius for
every localized energy sublevel point in the final parent assembly. -/
theorem convexDomain_of_small_sublevel (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hV : q∈rotationSlice) (hq : ‖q‖≤contraction/p)
    (hE : tau^p*squaredEnergy p (orthographicChart q)≤ceiling) : q∈convexTailDomain p := by
  refine ⟨hV,hq,?_⟩
  have h := mul_le_mul_of_nonneg_left hE (Real.exp_pos (tailEpsilon p)).le
  have hj := contactJ_energy_bound p hp q hq
  dsimp [tailCstar]
  nlinarith

#print axioms contactJ_energy_bound
#print axioms convexDomain_of_small_sublevel
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== Lean_Code.Stationarity =====================
section


open Real Filter
noncomputable section
namespace SquareAntiprismVerification
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma antiprism_tangent_energy_zero (p a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hF : F (2 * p) a = 0) (V : Fin 8 → ℝ³)
    (hV : ∀ i, inner ℝ (X a i) (V i) = 0) :
    (∑ ij ∈ energyPairs, (‖X a ij.1 - X a ij.2‖ ^ 2) ^ (-p - 1) *
      inner ℝ (X a ij.1 - X a ij.2) (V ij.1 - V ij.2)) = 0 := by
  rw [show -p - 1 = -q (2 * p) by unfold q; ring, pair_tangent_sum (X a) V _ hV]
  simp only [antiprism_weighted_sum_radial (2 * p) a ha hF, inner_smul_left,
    hV, mul_zero, Finset.sum_const_zero, neg_zero]

theorem antiprism_curve_stationary (p a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hF : F (2 * p) a = 0) (γ : ℝ → Fin 8 → ℝ³)
    (hγzero : γ 0 = X a) (hγ : ∀ i, DifferentiableAt ℝ (fun t => γ t i) 0)
    (hsphere : ∀ᶠ t in nhds 0, ∀ i, ‖γ t i‖ = 1) :
    HasDerivAt (fun t => E (2 * p) (γ t)) 0 0 := by
  let V : Fin 8 → ℝ³ := fun i => deriv (fun t => γ t i) 0
  have hderiv : ∀ i, HasDerivAt (fun t => γ t i) (V i) 0 :=
    fun i => (hγ i).hasDerivAt
  have htangent : ∀ i, inner ℝ (X a i) (V i) = 0 := by
    intro i
    have hd := (hderiv i).norm_sq
    have heq : (fun t => ‖γ t i‖ ^ 2) =ᶠ[nhds 0] (fun _ => (1 : ℝ)) := by
      filter_upwards [hsphere] with t ht
      rw [ht i]
      norm_num
    have hz : HasDerivAt (fun t => ‖γ t i‖ ^ 2) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq heq
    have hh := hd.unique hz
    rw [hγzero] at hh
    linarith
  have h := energy_curve_hasDerivAt p (X a) V γ (X_isConfiguration a ha) hγzero hderiv
  simpa only [antiprism_tangent_energy_zero p a ha hF V htangent, mul_zero] using h

theorem congruent_curve_stationary (p a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hF : F (2 * p) a = 0) (γ : ℝ → Fin 8 → ℝ³)
    (hcong : Congruent (γ 0) (X a)) (hγ : ∀ i, DifferentiableAt ℝ (fun t => γ t i) 0)
    (hsphere : ∀ᶠ t in nhds 0, ∀ i, ‖γ t i‖ = 1) :
    HasDerivAt (fun t => E (2 * p) (γ t)) 0 0 := by
  obtain ⟨Q, σ, hQ⟩ := hcong
  let γ' : ℝ → Fin 8 → ℝ³ := fun t i => Q (γ t (σ i))
  have hzero : γ' 0 = X a := by funext i; exact (hQ i).symm
  have hdiff : ∀ i, DifferentiableAt ℝ (fun t => γ' t i) 0 := by
    intro i
    exact Q.toContinuousLinearMap.differentiableAt.comp 0 (hγ (σ i))
  have hsphere' : ∀ᶠ t in nhds 0, ∀ i, ‖γ' t i‖ = 1 := by
    filter_upwards [hsphere] with t ht
    intro i
    exact (Q.norm_map _).trans (ht (σ i))
  have h := antiprism_curve_stationary p a ha hF γ' hzero hdiff hsphere'
  have heq : (fun t => E (2 * p) (γ' t)) = (fun t => E (2 * p) (γ t)) := by
    funext t
    change E (2 * p) (fun i => Q (γ t (σ i))) = _
    rw [energy_linearIsometry, energy_permutation]
  rw [heq] at h
  exact h

end SquareAntiprismVerification
end
end

-- ===================== AllS.Units.N_GI.N_derivative_stability.N_operator_error =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def contactDerivativeMap (q : TangentCoordinates) : TangentCoordinates →L[ℝ] EuclideanSpace ℝ ContactIndex :=
  (show TangentCoordinates →ₗ[ℝ] EuclideanSpace ℝ ContactIndex from
    { toFun := fun ξ=>WithLp.toLp 2 (fun e=>pairDerivative q e.1 (contactNext e) ξ)
      map_add' := by intros;ext e;simp [contactLinear_add]
      map_smul' := by intros;ext e;simp }).toContinuousLinearMap

def referenceContactMap : TangentCoordinates →L[ℝ] EuclideanSpace ℝ ContactIndex :=
  (show TangentCoordinates →ₗ[ℝ] EuclideanSpace ℝ ContactIndex from
    { toFun := fun ξ=>WithLp.toLp 2 (fun e=>referencePairDerivative e.1 (contactNext e) ξ)
      map_add' := by intros;ext e;simp [contactLinear_add]
      map_smul' := by intros;ext e;simp }).toContinuousLinearMap

@[simp] theorem contactDerivativeMap_apply (q ξ : TangentCoordinates) (e : ContactIndex) :
    contactDerivativeMap q ξ e=pairDerivative q e.1 (contactNext e) ξ := rfl
@[simp] theorem referenceContactMap_apply (ξ : TangentCoordinates) (e : ContactIndex) :
    referenceContactMap ξ e=contactLinear ξ e.1 (contactNext e) := referencePairDerivative_apply ξ _ _

theorem contact_incident_unweighted (u : Fin 8→ℝ) :
    (∑ e : ContactIndex, (u e.1+u (contactNext e)))=4*(∑ i, u i) := by
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,contactNext,Fin.add_def,Fin.succ]
  ring

theorem contact_derivative_error_sq (q ξ : TangentCoordinates) (hq : ‖q‖≤3/10) :
    ‖(contactDerivativeMap q-referenceContactMap) ξ‖^2≤144*‖q‖^2*‖ξ‖^2 := by
  have hq1 : ‖q‖<1 := by linarith
  have hs := (chart_metric_bounds q hq).2.2.2
  have hroot := (chartRoot_bounds q hq1 0).1
  have hpos : 0≤chartStretch ‖q‖+1/chartMinRoot ‖q‖ := by
    have := chartStretch_nonneg ‖q‖
    positivity
  have hpoint (e : ContactIndex) :
      (pairDerivative q e.1 (contactNext e) ξ-contactLinear ξ e.1 (contactNext e))^2≤
      36*(‖tangentVector q e.1‖^2+‖tangentVector q (contactNext e)‖^2)*‖ξ‖^2 := by
    have h := pair_error_sq q ξ hq1 e.1 (contactNext e)
    have hm := mul_le_mul_of_nonneg_left (tangentVector_pair_norm_sq ξ e.1 (contactNext e) (contactNext_ne e))
      (show 0≤4*(chartStretch ‖q‖+1/chartMinRoot ‖q‖)^2*
        (‖tangentVector q e.1‖^2+‖tangentVector q (contactNext e)‖^2) by positivity)
    have hc : 4*(chartStretch ‖q‖+1/chartMinRoot ‖q‖)^2≤36 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (show 0≤‖tangentVector q e.1‖^2+‖tangentVector q (contactNext e)‖^2 by positivity)) (sq_nonneg ‖ξ‖)
    exact (h.trans hm).trans hmul
  rw [EuclideanSpace.norm_sq_eq]
  simp only [ContinuousLinearMap.sub_apply,PiLp.sub_apply,contactDerivativeMap_apply,
    referenceContactMap_apply,Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ ∑ e : ContactIndex, 36*(‖tangentVector q e.1‖^2+‖tangentVector q (contactNext e)‖^2)*‖ξ‖^2 :=
      Finset.sum_le_sum (fun e _=>hpoint e)
    _ = 36*(4*‖q‖^2)*‖ξ‖^2 := by
      rw [←Finset.sum_mul,←Finset.mul_sum,contact_incident_unweighted (fun i=>‖tangentVector q i‖^2),tangentVector_sum_norm_sq]
    _ = _ := by ring

theorem derivative_stability_operator_error (q : TangentCoordinates) (hq : ‖q‖≤3/10) :
    ‖contactDerivativeMap q-referenceContactMap‖≤12*‖q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro ξ
  have h := contact_derivative_error_sq q ξ hq
  have hp : 0≤12*‖q‖*‖ξ‖ := by positivity
  nlinarith [norm_nonneg ((contactDerivativeMap q-referenceContactMap) ξ)]

#print axioms derivative_stability_operator_error
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_derivative_stability.N_singular_lower =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem referenceContactMap_norm_lower (ξ : TangentCoordinates) (hξ : ξ∈rotationSlice) :
    √3*‖ξ‖≤‖referenceContactMap ξ‖ := by
  have h := contact_spectrum_physical_unweighted ξ hξ
  have he : ‖referenceContactMap ξ‖^2=∑ e : ContactIndex, (contactLinear ξ e.1 (contactNext e))^2 := by
    simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  have hs := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hp : 0≤√3*‖ξ‖ := by positivity
  nlinarith [norm_nonneg (referenceContactMap ξ)]

theorem contactDerivativeMap_norm_lower (q ξ : TangentCoordinates) (hq : ‖q‖≤3/10)
    (hξ : ξ∈rotationSlice) :
    (√3-12*‖q‖)*‖ξ‖≤‖contactDerivativeMap q ξ‖ := by
  have hR := referenceContactMap_norm_lower ξ hξ
  have hE := ((contactDerivativeMap q-referenceContactMap).le_opNorm ξ).trans
    (mul_le_mul_of_nonneg_right (derivative_stability_operator_error q hq) (norm_nonneg ξ))
  have ht : ‖referenceContactMap ξ‖≤‖contactDerivativeMap q ξ‖+
      ‖(contactDerivativeMap q-referenceContactMap) ξ‖ := by
    calc
      _ = ‖contactDerivativeMap q ξ-(contactDerivativeMap q-referenceContactMap) ξ‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  nlinarith

theorem derivative_margin_scalar (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : ‖q‖≤contraction/p) :
    77/50<√3-12*‖q‖ := by
  have hp0 : 0<p := by linarith
  have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤77/100) (by norm_num : (0:ℝ)<97/2) hp
  change ‖q‖≤(77/100)/p at hq
  have hs := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hn := Real.sqrt_nonneg (3:ℝ)
  have hsl : (433:ℝ)/250<√3 := by nlinarith
  norm_num at hh
  linarith

theorem derivative_stability_singular_lower (p : ℝ) (hp : (97:ℝ)/2≤p)
    (q ξ : TangentCoordinates) (hq : q∈convexTailDomain p) (hξ : ξ∈rotationSlice) (hξ0 : ξ≠0) :
    (47:ℝ)/20*‖ξ‖^2<∑ e : ContactIndex, (pairDerivative q e.1 (contactNext e) ξ)^2 := by
  have h := contactDerivativeMap_norm_lower q ξ (tail_small_radius p hp q hq.2.1) hξ
  have hs := mul_lt_mul_of_pos_right (derivative_margin_scalar p hp q hq.2.1) (norm_pos_iff.mpr hξ0)
  have hn := hs.trans_le h
  have he : ‖contactDerivativeMap q ξ‖^2=∑ e : ContactIndex, (pairDerivative q e.1 (contactNext e) ξ)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  have hpos := norm_pos_iff.mpr hξ0
  nlinarith [norm_nonneg (contactDerivativeMap q ξ)]

#print axioms derivative_stability_singular_lower
end Blueprint.Thomson.Tail.Implementation
end
end
