import AllS.Units.N_GI.N_weighted_two_value.All
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import AllS.Units.N_GI.N_contact_taylor.All
import Lean_Code.All
import Lean_Code.All2
import Lean_Code.All3
import AllS.Units.N_GI.N_matching_delete.All
import Blueprint.All
import AllS.Units.N_FI.N_newton_hermite.All
import AllS.Units.N_GI.N_minimizer_exists.All
import AllS.Units.N_GI.N_signed_mean.All3
import AllS.Units.N_FI.N_generic_moments.All
import AllS.Units.N_FI.N_moment_kernels.N_candidate_factor
import AllS.Units.N_FI.N_moment_kernels.All

/-! Amalgamation (`tools/pilot/merge.py`) of 56 modules, in this order:
  AllS.Units.N_G.N_weighted_two_value
  AllS.Units.N_GI.N_weighted_monotonicity.N_coefficients
  AllS.Units.N_GI.N_weighted_monotonicity.N_exp_trapezoid
  AllS.Units.N_GI.N_weighted_monotonicity.N_mass_derivative
  AllS.Units.N_GI.N_weighted_monotonicity.N_variance_derivative
  AllS.Units.N_GI.N_weighted_monotonicity.N_mass_one
  AllS.Units.N_GI.N_stationary_flow.N_axis_defined
  AllS.Units.N_GI.N_stationary_flow.N_vertex_derivative
  AllS.Units.N_GI.N_stationary_flow.N_circulation
  AllS.Units.N_GI.N_stationary_flow.N_assemble
  AllS.Units.N_G.N_stationary_flow
  AllS.Units.N_GI.N_cycle_decomposition.N_find_cycle
  AllS.Units.N_GI.N_cycle_decomposition.N_subtract_minimum
  AllS.Units.N_GI.N_cycle_decomposition.N_decompose
  AllS.Units.N_GI.N_cycle_decomposition.N_assemble
  AllS.Units.N_GI.N_edge_cost.N_projected_angle
  AllS.Units.N_GI.N_edge_cost.N_two_geometric_bounds
  AllS.Units.N_GI.N_edge_cost.N_normalized_cost
  AllS.Units.N_GI.N_edge_cost.N_assemble
  AllS.Units.N_G.N_rank_positive
  AllS.Units.N_G.N_push
  AllS.Units.N_GI.N_cube_k4_noE.N_four_cycle_false
  AllS.Units.N_GI.N_cube_k4_noE.N_four_graphs
  AllS.Units.N_GI.N_cube_k4_noE.N_s_components
  AllS.Units.N_GI.N_cube_k4_noE.N_local_quad
  AllS.Units.N_GI.N_cube_k4_noE.N_triangle_thirds
  AllS.Units.N_GI.N_cube_k4_noE.N_finite_neighbors
  AllS.Units.N_GI.N_cube_k4_noE.N_shared_faces
  AllS.Units.N_GI.N_cube_k4_noE.N_face_count
  AllS.Units.N_GI.N_cube_k4_noE.N_pattern_counts
  AllS.Units.N_GI.N_cube_k4_noE.N_triangle_false
  AllS.Units.N_GI.N_cube_k4_noE.N_three_path_false
  AllS.Units.N_GI.N_cube_k4_noE.N_four_path_false
  AllS.Units.N_GI.N_cube_k4_noE.N_assemble
  AllS.Units.N_G.N_cube_k4_noE
  AllS.Units.N_G.N_cube_k4
  AllS.Units.N_GI.N_spanning_cube.N_five_cases
  AllS.Units.N_GI.N_spanning_cube.N_assemble
  AllS.Units.N_FI.N_contact_counts.N_baseline
  AllS.Units.N_FI.N_contact_counts.N_null_vector
  AllS.Units.N_FI.N_contact_counts.N_signs
  AllS.Units.N_FI.N_contact_counts.N_one_dimensional_kernel
  AllS.Units.N_FI.N_contact_counts.N_sign_integer_cases
  AllS.Units.N_FI.N_contact_counts.N_vertex_counts
  AllS.Units.N_F.N_contact_counts
  AllS.Units.N_G.N_boundary_polynomials
  AllS.Units.N_G.N_nearest_chart
  AllS.Units.N_G.N_pair_hessian
  AllS.Units.N_G.N_stationary_chart
  AllS.Units.N_G.N_minimizer_exists
  AllS.Units.N_G.N_trial_ceiling
  AllS.Units.N_F.N_newton_hermite
  AllS.Units.N_F.N_height_upper
  AllS.Units.N_F.N_contact_interpolation
  AllS.Units.N_F.N_moment_kernels
  AllS.Units.N_F.N_rolle_multiset
-/

-- ===================== AllS.Units.N_G.N_weighted_two_value =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail
open Implementation

theorem weighted_two_value {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (v : ℝ) (hv : 0 < v) :
    ∃ x ∈ weightedFeasible w v, IsMinOn (weightedExp w) (weightedFeasible w v) x ∧
    ∃ z : ℝ, 0 < z ∧ z < ∑ i,w i ∧ z=weightedNegativeMass w x ∧
      (∀ i, x i=-v*√(((∑ j,w j)-z)/((∑ j,w j)*z)) ∨
        x i=v*√(z/((∑ j,w j)*((∑ j,w j)-z)))) ∧
      (∃ i, x i=-v*√(((∑ j,w j)-z)/((∑ j,w j)*z))) ∧
      (∃ i, x i=v*√(z/((∑ j,w j)*((∑ j,w j)-z)))) ∧
      weightedExp w x=twoValueExp (∑ i,w i) v z :=
  weighted_two_value_assemble hn w hw v hv

#check weighted_two_value
#print axioms weighted_two_value
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_GI.N_weighted_monotonicity.N_coefficients =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def twoValueA (W z : ℝ) : ℝ := √((W-z)/(W*z))
def twoValueB (W z : ℝ) : ℝ := √(z/(W*(W-z)))

theorem twoValue_coefficients (W z : ℝ) (hz : 0 < z) (hzW : z < W) :
    0 < twoValueA W z ∧ 0 < twoValueB W z ∧
    z*twoValueA W z=(W-z)*twoValueB W z ∧
    twoValueA W z*z*(twoValueA W z+twoValueB W z)=1 ∧
    twoValueB W z*(W-z)*(twoValueA W z+twoValueB W z)=1 ∧
    z*twoValueA W z=√(z*(W-z)/W) := by
  have hW : 0 < W := lt_trans hz hzW
  have hk : 0 < W-z := sub_pos.mpr hzW
  have hA : 0 < twoValueA W z := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < twoValueB W z := Real.sqrt_pos.mpr (by positivity)
  have hAs : (twoValueA W z)^2=(W-z)/(W*z) := Real.sq_sqrt (by positivity)
  have hBs : (twoValueB W z)^2=z/(W*(W-z)) := Real.sq_sqrt (by positivity)
  have hbal2 : (z*twoValueA W z)^2=((W-z)*twoValueB W z)^2 := by
    rw [mul_pow,mul_pow,hAs,hBs]
    field_simp
    <;> ring
  have hbal : z*twoValueA W z=(W-z)*twoValueB W z := by
    nlinarith [mul_pos hz hA,mul_pos hk hB]
  have hsum : z*(twoValueA W z)^2+(W-z)*(twoValueB W z)^2=1 := by
    rw [hAs,hBs]
    field_simp
    <;> ring
  have h1 : twoValueA W z*z*(twoValueA W z+twoValueB W z)=1 := by
    linear_combination hsum+twoValueB W z*hbal
  have h2 : twoValueB W z*(W-z)*(twoValueA W z+twoValueB W z)=1 := by
    linear_combination hsum-twoValueA W z*hbal
  refine ⟨hA,hB,hbal,h1,h2,?_⟩
  have hcs := Real.sq_sqrt (show 0 ≤ z*(W-z)/W by positivity)
  have hcc : (z*twoValueA W z)^2=z*(W-z)/W := by
    rw [mul_pow,hAs]
    field_simp
  nlinarith [Real.sqrt_nonneg (z*(W-z)/W),mul_pos hz hA]

theorem twoValueA_hasDerivAt (W z : ℝ) (hz : 0 < z) (hzW : z < W) :
    HasDerivAt (twoValueA W) (-1/(2*twoValueA W z*z^2)) z := by
  have hW : 0 < W := lt_trans hz hzW
  have hk : 0 < W-z := sub_pos.mpr hzW
  have hbase : 0 < (W-z)/(W*z) := by positivity
  have hg : HasDerivAt (fun t : ℝ => (W-t)/(W*t)) (-1/z^2) z := by
    have h := ((hasDerivAt_const z W).sub (hasDerivAt_id z)).div
      ((hasDerivAt_id z).const_mul W) (by positivity : W*z ≠ 0)
    convert! h using 1 <;> dsimp <;> field_simp <;> ring
  have h := hg.sqrt hbase.ne'
  have hA := (twoValue_coefficients W z hz hzW).1
  convert! h using 1
  dsimp [twoValueA]
  field_simp
  <;> ring

theorem twoValueB_hasDerivAt (W z : ℝ) (hz : 0 < z) (hzW : z < W) :
    HasDerivAt (twoValueB W) (1/(2*twoValueB W z*(W-z)^2)) z := by
  have hW : 0 < W := lt_trans hz hzW
  have hk : 0 < W-z := sub_pos.mpr hzW
  have hbase : 0 < z/(W*(W-z)) := by positivity
  have hg : HasDerivAt (fun t : ℝ => t/(W*(W-t))) (1/(W-z)^2) z := by
    have h := (hasDerivAt_id z).div
      (((hasDerivAt_const z W).sub (hasDerivAt_id z)).const_mul W) (by positivity : W*(W-z) ≠ 0)
    convert! h using 1 <;> dsimp <;> field_simp <;> ring
  have h := hg.sqrt hbase.ne'
  have hB := (twoValue_coefficients W z hz hzW).2.1
  convert! h using 1
  dsimp [twoValueB]
  field_simp
  <;> ring

#print axioms twoValue_coefficients
#print axioms twoValueA_hasDerivAt
#print axioms twoValueB_hasDerivAt
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_monotonicity.N_exp_trapezoid =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem cosh_sinh_gap_positive (h : ℝ) (hh : 0 < h) : 0 < h*cosh h-sinh h := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t*cosh t-sinh t) (x*sinh x) x := by
    have he := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    convert! he using 1 <;> simp <;> ring
  have hmono : StrictMonoOn (fun t : ℝ => t*cosh t-sinh t) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro x hx
    rw [interior_Ici,Set.mem_Ioi] at hx
    rw [(hd x).deriv]
    exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
  have he := hmono (show (0:ℝ) ∈ Set.Ici 0 by simp) hh.le hh
  simpa using he

theorem exp_trapezoid_strict (x y : ℝ) (hxy : x < y) :
    0 < exp x-exp y+(y-x)/2*(exp x+exp y) := by
  let m := (x+y)/2
  let h := (y-x)/2
  have hh : 0 < h := by dsimp [h]; linarith
  have hp := cosh_sinh_gap_positive h hh
  have hplus : exp m*exp h=exp y := by
    rw [← Real.exp_add]
    congr 1
    dsimp [m,h]; ring
  have hminus : exp m*exp (-h)=exp x := by
    rw [← Real.exp_add]
    congr 1
    dsimp [m,h]; ring
  have he : exp x-exp y+h*(exp x+exp y)=2*exp m*(h*cosh h-sinh h) := by
    rw [Real.cosh_eq,Real.sinh_eq,← hplus,← hminus]
    ring
  change 0 < exp x-exp y+h*(exp x+exp y)
  rw [he]
  positivity

#print axioms cosh_sinh_gap_positive
#print axioms exp_trapezoid_strict
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_monotonicity.N_mass_derivative =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def twoValueMassDeriv (W v z : ℝ) : ℝ :=
  exp (-v*twoValueA W z)-exp (v*twoValueB W z)+
    v*(twoValueA W z+twoValueB W z)/2*(exp (-v*twoValueA W z)+exp (v*twoValueB W z))

theorem weighted_monotonicity_mass_derivative (W v z : ℝ) (hv : 0 < v)
    (hz : 0 < z) (hzW : z < W) :
    HasDerivAt (fun t => twoValueExp W v t) (twoValueMassDeriv W v z) z ∧
      0 < twoValueMassDeriv W v z := by
  obtain ⟨hA,hB,hbal,h1,h2,hC⟩ := twoValue_coefficients W z hz hzW
  have hk : 0 < W-z := sub_pos.mpr hzW
  have hinvA : 1/(twoValueA W z*z)=twoValueA W z+twoValueB W z := by
    apply (div_eq_iff (by positivity)).mpr
    nlinarith
  have hinvB : 1/(twoValueB W z*(W-z))=twoValueA W z+twoValueB W z := by
    apply (div_eq_iff (by positivity)).mpr
    nlinarith
  have hza : z*(v/(2*twoValueA W z*z^2))=v*(twoValueA W z+twoValueB W z)/2 := by
    calc
      _ = (v/2)*(1/(twoValueA W z*z)) := by field_simp <;> ring
      _ = _ := by rw [hinvA]; ring
  have hkb : (W-z)*(v/(2*twoValueB W z*(W-z)^2))=v*(twoValueA W z+twoValueB W z)/2 := by
    calc
      _ = (v/2)*(1/(twoValueB W z*(W-z))) := by field_simp <;> ring
      _ = _ := by rw [hinvB]; ring
  have hdx : HasDerivAt (fun t => -v*twoValueA W t) (v/(2*twoValueA W z*z^2)) z := by
    have h := (twoValueA_hasDerivAt W z hz hzW).const_mul (-v)
    convert! h using 1 <;> ring
  have hdy : HasDerivAt (fun t => v*twoValueB W t) (v/(2*twoValueB W z*(W-z)^2)) z := by
    have h := (twoValueB_hasDerivAt W z hz hzW).const_mul v
    convert! h using 1 <;> ring
  refine ⟨?_,?_⟩
  · have h := ((hasDerivAt_id z).mul hdx.exp).add
      (((hasDerivAt_const z W).sub (hasDerivAt_id z)).mul hdy.exp)
    convert! h using 1
    dsimp [twoValueMassDeriv]
    linear_combination -exp (-v*twoValueA W z)*hza-exp (v*twoValueB W z)*hkb
  · have hxy : -v*twoValueA W z < v*twoValueB W z := by
      nlinarith [mul_pos hv hA,mul_pos hv hB]
    have h := exp_trapezoid_strict (-v*twoValueA W z) (v*twoValueB W z) hxy
    dsimp [twoValueMassDeriv]
    convert! h using 1 <;> ring

theorem twoValueExp_strictMono_mass (W v : ℝ) (hv : 0 < v) :
    StrictMonoOn (twoValueExp W v) (Set.Ioo 0 W) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 W)
  · intro z hz
    exact (weighted_monotonicity_mass_derivative W v z hv hz.1 hz.2).1.continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioo] at hz
    obtain ⟨hd,hp⟩ := weighted_monotonicity_mass_derivative W v z hv hz.1 hz.2
    rwa [hd.deriv]

#check weighted_monotonicity_mass_derivative
#print axioms weighted_monotonicity_mass_derivative
#print axioms twoValueExp_strictMono_mass
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_monotonicity.N_variance_derivative =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def twoValueVarianceDeriv (W v z : ℝ) : ℝ :=
  √(z*(W-z)/W)*(exp (v*twoValueB W z)-exp (-v*twoValueA W z))

theorem weighted_monotonicity_variance_derivative (W v z : ℝ) (hv : 0 < v)
    (hz : 0 < z) (hzW : z < W) :
    HasDerivAt (fun t => twoValueExp W t z) (twoValueVarianceDeriv W v z) v ∧
      0 < twoValueVarianceDeriv W v z := by
  obtain ⟨hA,hB,hbal,h1,h2,hC⟩ := twoValue_coefficients W z hz hzW
  have hW : 0 < W := lt_trans hz hzW
  have hk : 0 < W-z := sub_pos.mpr hzW
  have hkC : (W-z)*twoValueB W z=√(z*(W-z)/W) := hbal.symm.trans hC
  refine ⟨?_,?_⟩
  · have hdx : HasDerivAt (fun t : ℝ => -t*twoValueA W z) (-twoValueA W z) v := by
      convert! ((hasDerivAt_id v).neg.mul_const (twoValueA W z)) using 1 <;> ring
    have hdy : HasDerivAt (fun t : ℝ => t*twoValueB W z) (twoValueB W z) v := by
      simpa using (hasDerivAt_id v).mul_const (twoValueB W z)
    have h := (hdx.exp.const_mul z).add (hdy.exp.const_mul (W-z))
    convert! h using 1
    dsimp [twoValueVarianceDeriv]
    linear_combination exp (-v*twoValueA W z)*hC-exp (v*twoValueB W z)*hkC
  · have hxy : -v*twoValueA W z < v*twoValueB W z := by
      nlinarith [mul_pos hv hA,mul_pos hv hB]
    have he : 0 < exp (v*twoValueB W z)-exp (-v*twoValueA W z) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr hxy)
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) he

theorem twoValueExp_strictMono_variance (W z : ℝ) (hz : 0 < z) (hzW : z < W) :
    StrictMonoOn (fun v => twoValueExp W v z) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro v hv
    exact (weighted_monotonicity_variance_derivative W v z hv hz hzW).1.continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioi] at hv
    obtain ⟨hd,hp⟩ := weighted_monotonicity_variance_derivative W v z hv hz hzW
    rwa [hd.deriv]

#check weighted_monotonicity_variance_derivative
#print axioms weighted_monotonicity_variance_derivative
#print axioms twoValueExp_strictMono_variance
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_weighted_monotonicity.N_mass_one =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem weightedNegativeMass_ge_one {n : ℕ} (w x : Fin n → ℝ)
    (hw : ∀ i, 1 ≤ w i) (hp : 0 < weightedNegativeMass w x) : 1 ≤ weightedNegativeMass w x := by
  have hex : ∃ i, x i < 0 := by
    by_contra h
    push_neg at h
    have hz : weightedNegativeMass w x=0 := by
      unfold weightedNegativeMass
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (not_lt_of_ge (h i))
    linarith
  obtain ⟨i,hi⟩ := hex
  have hn (j : Fin n) : 0 ≤ if x j<0 then w j else 0 := by
    split_ifs
    · linarith [hw j]
    · norm_num
  have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hn j)
    (Finset.mem_univ i)
  rw [if_pos hi] at h
  exact le_trans (hw i) h

theorem weighted_monotonicity_mass_one {n : ℕ} (hn : 2 ≤ n) (w x : Fin n → ℝ)
    (hw : ∀ i, 1 ≤ w i) (v : ℝ) (hv : 0 < v) (hm : weightedMean w x=0)
    (hq : v^2 ≤ weightedSquare w x) :
    twoValueExp (∑ i,w i) v 1 ≤ weightedExp w x := by
  have hwp (i : Fin n) : 0 < w i := by linarith [hw i]
  let u := √(weightedSquare w x)
  have hqp : 0 < weightedSquare w x := by nlinarith
  have hu : 0 < u := Real.sqrt_pos.mpr hqp
  have hus : u^2=weightedSquare w x := Real.sq_sqrt hqp.le
  have hvu : v ≤ u := by nlinarith
  have hx : x ∈ weightedFeasible w u := ⟨hm,hus.symm⟩
  obtain ⟨y,hy,hmin,z,hz,hzW,hzmass,hvals,hl,hh,hvalue⟩ := weighted_two_value hn w hwp u hu
  have hmass : 1 ≤ z := by
    rw [hzmass]
    exact weightedNegativeMass_ge_one w y hw (hzmass ▸ hz)
  have hW1 : 1 < ∑ i,w i := lt_of_le_of_lt hmass hzW
  have hmmono := (twoValueExp_strictMono_mass (∑ i,w i) v hv).monotoneOn
    (show (1:ℝ) ∈ Set.Ioo 0 (∑ i,w i) from ⟨by norm_num,hW1⟩)
    ⟨hz,hzW⟩ hmass
  have hvmono := (twoValueExp_strictMono_variance (∑ i,w i) z hz hzW).monotoneOn hv hu hvu
  have henergy : weightedExp w y ≤ weightedExp w x := hmin hx
  calc
    _ ≤ twoValueExp (∑ i,w i) v z := hmmono
    _ ≤ twoValueExp (∑ i,w i) u z := hvmono
    _ = weightedExp w y := hvalue.symm
    _ ≤ _ := henergy

#check weighted_monotonicity_mass_one
#print axioms weighted_monotonicity_mass_one
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_stationary_flow.N_axis_defined =====================
section


noncomputable section
open Real
open SquareAntiprismVerification (crossVec)
namespace Blueprint.Thomson.Tail.Implementation

def forceAngle (m : ℝ) : ℝ := arccos (1-m/2)
def forceAxis (Y : Fin 8 → Point) (i j : Fin 8) (m : ℝ) : Point :=
  (sin (forceAngle m))⁻¹ • crossVec (Y i) (Y j)
def orientedArea (u : Point) (Y : Fin 8 → Point) (i j : Fin 8) : ℝ :=
  inner ℝ u (crossVec (Y i) (Y j))

theorem squaredDistance_inner (Y : Fin 8 → Point) (hY : IsConfiguration Y) (i j : Fin 8) :
    squaredDistance Y i j = 2-2*inner ℝ (Y i) (Y j) := by
  simp [squaredDistance,norm_sub_sq_real,hY.1]
  ring

theorem forceAxis_spec (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) (i j : Fin 8)
    (hd : squaredDistance Y i j=m) :
    (0<forceAngle m ∧ forceAngle m<π/2) ∧ 0<sin (forceAngle m) ∧
      ‖forceAxis Y i j m‖=1 ∧
      orientedArea (forceAxis Y i j m) Y i j=sin (forceAngle m) := by
  have hi : inner ℝ (Y i) (Y j)=1-m/2 := by
    rw [squaredDistance_inner Y hY] at hd
    linarith
  have hc0 : (0 : ℝ)<1-m/2 := by linarith
  have hc1 : 1-m/2<(1 : ℝ) := by linarith
  have ht0 : 0<forceAngle m := Real.arccos_pos.mpr hc1
  have ht1 : forceAngle m<π/2 := Real.arccos_lt_pi_div_two.mpr hc0
  have hs : 0<sin (forceAngle m) := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hcos : cos (forceAngle m)=1-m/2 :=
    Real.cos_arccos (by linarith) hc1.le
  have hc := SquareAntiprismVerification.crossVec_norm_sq (Y i) (Y j)
  rw [hY.1 i,hY.1 j,hi] at hc
  have htrig := Real.sin_sq_add_cos_sq (forceAngle m)
  rw [hcos] at htrig
  have hn : ‖crossVec (Y i) (Y j)‖=sin (forceAngle m) := by
    nlinarith [norm_nonneg (crossVec (Y i) (Y j))]
  refine ⟨⟨ht0,ht1⟩,hs,?_,?_⟩
  · rw [forceAxis,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),hn]
    exact inv_mul_cancel₀ hs.ne'
  · simp only [orientedArea,forceAxis,inner_smul_left,starRingEnd_apply,star_trivial,
      real_inner_self_eq_norm_sq,hn]
    field_simp












end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_stationary_flow.N_vertex_derivative =====================
section


noncomputable section
open Real
open scoped BigOperators
open SquareAntiprismVerification (crossVec)
namespace Blueprint.Thomson.Tail.Implementation

/-- The existing sphere chart has the same first variation as rotation. -/
def tangentRay (x v : Point) (t : ℝ) : Point :=
  sqrt (1-t^2*‖v‖^2) • x+t • v

@[simp] theorem tangentRay_zero (x v : Point) : tangentRay x v 0=x := by
  simp [tangentRay]

theorem tangentRay_hasDerivAt (x v : Point) : HasDerivAt (tangentRay x v) v 0 := by
  have hg : HasDerivAt (fun t : ℝ => 1-t^2*‖v‖^2) 0 0 := by
    simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).pow 2).mul_const (‖v‖^2)).const_sub 1
  have hs : HasDerivAt (fun t : ℝ => sqrt (1-t^2*‖v‖^2)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sqrt
      (x := 1-(0 : ℝ)^2*‖v‖^2) (by norm_num)).comp 0 hg
  have hfirst := hs.smul_const x
  have hsecond := (hasDerivAt_id (𝕜 := ℝ) 0).smul_const v
  convert! hfirst.add hsecond using 1 <;>
    first | rfl | simp [tangentRay,Pi.add_apply]

theorem tangentRay_norm_eventually (x v : Point) (hx : ‖x‖=1)
    (hv : inner ℝ x v=0) : ∀ᶠ t in nhds (0 : ℝ), ‖tangentRay x v t‖=1 := by
  have hc : ContinuousAt (fun t : ℝ => ‖t • v‖) 0 := by fun_prop
  have hn := hc.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp)
  filter_upwards [hn] with t ht
  have horth : inner ℝ (t • v) x=0 := by
    rw [real_inner_comm] at hv
    simp [inner_smul_left,hv]
  have h := SquareAntiprismVerification.sphereChart_norm x (t • v) hx horth ht.le
  simpa [SquareAntiprismVerification.sphereChart,tangentRay,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs] using h

theorem stationary_tangent_identity (p : ℝ) (Y : Fin 8 → Point)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y)
    (V : Fin 8 → Point) (hV : ∀ i, inner ℝ (Y i) (V i)=0) :
    (∑ i : Fin 8, inner ℝ
      (∑ j : Fin 8 with j≠i, (squaredDistance Y i j)^(-p-1) • Y j) (V i))=0 := by
  let γ : ℝ → Fin 8 → Point := fun t i => tangentRay (Y i) (V i) t
  have hγzero : γ 0=Y := by funext i; exact tangentRay_zero _ _
  have hγ : ∀ i, HasDerivAt (fun t => γ t i) (V i) 0 :=
    fun i => tangentRay_hasDerivAt _ _
  have hn : ∀ᶠ t in nhds (0 : ℝ), ∀ i, ‖γ t i‖=1 :=
    Filter.eventually_all.mpr (fun i => tangentRay_norm_eventually _ _ (hY.1 i) (hV i))
  have hz := hstat γ hγzero (fun i => (hγ i).differentiableAt) hn
  have hd := SquareAntiprismVerification.energy_curve_hasDerivAt p Y V γ hY hγzero hγ
  have heq : (fun t => squaredEnergy p (γ t)) =
      (fun t => SquareAntiprismVerification.E (2*p) (γ t)) := by
    funext t
    exact squaredEnergy_eq_upstream _ _
  rw [heq] at hz
  have hu := hz.unique hd
  rw [SquareAntiprismVerification.pair_tangent_sum Y V (-p-1) hV] at hu
  change 0 = -2*p*(-(∑ i : Fin 8, inner ℝ
      (∑ j : Fin 8 with j≠i, (squaredDistance Y i j)^(-p-1) • Y j) (V i))) at hu
  nlinarith

theorem stationary_oriented_vertex (p : ℝ) (Y : Fin 8 → Point)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y)
    (u : Point) (i : Fin 8) :
    (∑ j : Fin 8 with j≠i, (squaredDistance Y i j)^(-p-1)*orientedArea u Y i j)=0 := by
  classical
  let V : Fin 8 → Point := fun k => if k=i then crossVec u (Y i) else 0
  have hV : ∀ k, inner ℝ (Y k) (V k)=0 := by
    intro k
    by_cases hk : k=i
    · subst k
      simp only [V,if_pos rfl]
      rw [real_inner_comm]
      exact SquareAntiprismVerification.crossVec_inner_right _ _
    · simp [V,hk]
  have h := stationary_tangent_identity p Y hY hp hstat V hV
  simp only [V,apply_ite,inner_zero_right] at h
  rw [Finset.sum_ite_eq'] at h
  simp only [Finset.mem_univ,if_true] at h
  rw [sum_inner] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [inner_smul_left,starRingEnd_apply,star_trivial,orientedArea]
  congr 1
  calc
    inner ℝ u (crossVec (Y i) (Y j)) = inner ℝ (crossVec (Y i) (Y j)) u := real_inner_comm _ _
    _ = inner ℝ (crossVec u (Y i)) (Y j) :=
      (SquareAntiprismVerification.triple_cyclic u (Y i) (Y j)).symm
    _ = inner ℝ (Y j) (crossVec u (Y i)) := real_inner_comm _ _











end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_stationary_flow.N_circulation =====================
section


noncomputable section
open Real
open scoped BigOperators
open SquareAntiprismVerification (crossVec)
namespace Blueprint.Thomson.Tail.Implementation

def forceFlow (p : ℝ) (u : Point) (Y : Fin 8 → Point) (i j : Fin 8) : ℝ :=
  (squaredDistance Y i j)^(-p-1)*max (orientedArea u Y i j) 0

@[simp] theorem orientedArea_self (u : Point) (Y : Fin 8 → Point) (i : Fin 8) :
    orientedArea u Y i i=0 := by
  have h : crossVec (Y i) (Y i)=0 := by
    ext k
    fin_cases k <;> simp [crossVec] <;> ring
  simp [orientedArea,h]

theorem orientedArea_swap (u : Point) (Y : Fin 8 → Point) (i j : Fin 8) :
    orientedArea u Y j i= -orientedArea u Y i j := by
  rw [orientedArea,SquareAntiprismVerification.crossVec_swap,inner_neg_right]
  rfl

@[simp] theorem forceFlow_self (p : ℝ) (u : Point) (Y : Fin 8 → Point) (i : Fin 8) :
    forceFlow p u Y i i=0 := by simp [forceFlow]

theorem forceFlow_nonneg (p : ℝ) (u : Point) (Y : Fin 8 → Point) (i j : Fin 8) :
    0 ≤ forceFlow p u Y i j :=
  mul_nonneg (Real.rpow_nonneg (squaredDistance_nonneg Y i j) _) (le_max_right _ _)

theorem forceFlow_difference (p : ℝ) (u : Point) (Y : Fin 8 → Point) (i j : Fin 8) :
    forceFlow p u Y i j-forceFlow p u Y j i=
      (squaredDistance Y i j)^(-p-1)*orientedArea u Y i j := by
  have hd : squaredDistance Y j i=squaredDistance Y i j := by
    simp [squaredDistance,norm_sub_rev]
  simp only [forceFlow,hd,orientedArea_swap u Y i j]
  by_cases h : 0 ≤ orientedArea u Y i j
  · rw [max_eq_left h,max_eq_right (by linarith : -orientedArea u Y i j ≤ 0)]
    ring
  · rw [max_eq_right (le_of_not_ge h),max_eq_left (by linarith : 0 ≤ -orientedArea u Y i j)]
    ring

theorem forceFlow_no_opposite (p : ℝ) (u : Point) (Y : Fin 8 → Point) (i j : Fin 8) :
    ¬(0<forceFlow p u Y i j ∧ 0<forceFlow p u Y j i) := by
  by_cases h : 0 ≤ orientedArea u Y i j
  · have hz : forceFlow p u Y j i=0 := by
      simp [forceFlow,orientedArea_swap u Y i j,
        max_eq_right (by linarith : -orientedArea u Y i j ≤ 0)]
    simp [hz]
  · have hz : forceFlow p u Y i j=0 := by
      simp [forceFlow,max_eq_right (le_of_not_ge h)]
    simp [hz]

theorem forceFlow_balanced (p : ℝ) (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (hp : 0 < p) (hstat : Stationary p Y) (u : Point) (i : Fin 8) :
    (∑ j : Fin 8, forceFlow p u Y i j)=∑ j : Fin 8, forceFlow p u Y j i := by
  have h := stationary_oriented_vertex p Y hY hp hstat u i
  have hf : (∑ j : Fin 8, (squaredDistance Y i j)^(-p-1)*orientedArea u Y i j)=0 := by
    calc
      _ = ∑ j : Fin 8, if j≠i then
          (squaredDistance Y i j)^(-p-1)*orientedArea u Y i j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hji : j=i
        · subst j
          simp
        · simp [hji]
      _ = 0 := by simpa only [Finset.sum_filter] using h
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simpa only [forceFlow_difference] using hf

theorem stationary_flow_circulation (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ : Fin 8) (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y)
    (_hne : i₀ ≠ j₀) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (_hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j) :
    (∀ i, (∑ j : Fin 8, forceFlow p (forceAxis Y i₀ j₀ m) Y i j)=
      ∑ j : Fin 8, forceFlow p (forceAxis Y i₀ j₀ m) Y j i) ∧
    forceFlow p (forceAxis Y i₀ j₀ m) Y i₀ j₀=m^(-p-1)*sin (forceAngle m) ∧
    0<forceFlow p (forceAxis Y i₀ j₀ m) Y i₀ j₀ := by
  obtain ⟨ht,hs,hu,harea⟩ := forceAxis_spec Y hY m hm hmmax i₀ j₀ hd
  have he : forceFlow p (forceAxis Y i₀ j₀ m) Y i₀ j₀=m^(-p-1)*sin (forceAngle m) := by
    simp [forceFlow,hd,harea,max_eq_left hs.le]
  refine ⟨forceFlow_balanced p Y hY hp hstat _,he,?_⟩
  rw [he]
  exact mul_pos (Real.rpow_pos_of_pos hm _) hs

#check stationary_flow_circulation
#print axioms stationary_flow_circulation
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_stationary_flow.N_assemble =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

/-- The four explicit flow properties used by finite cycle decomposition. -/
def NonnegativeCirculation (f : Fin 8 → Fin 8 → ℝ) : Prop :=
  (∀ i j, 0 ≤ f i j) ∧ (∀ i, f i i=0) ∧
  (∀ i j, ¬(0<f i j ∧ 0<f j i)) ∧
  (∀ i, (∑ j : Fin 8, f i j)=∑ j : Fin 8, f j i)

theorem stationary_flow_assemble (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ : Fin 8) (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y)
    (hne : i₀ ≠ j₀) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j) :
    NonnegativeCirculation (forceFlow p (forceAxis Y i₀ j₀ m) Y) ∧
    forceFlow p (forceAxis Y i₀ j₀ m) Y i₀ j₀=m^(-p-1)*sin (forceAngle m) ∧
    0<forceFlow p (forceAxis Y i₀ j₀ m) Y i₀ j₀ := by
  obtain ⟨hbalance,he,hpos⟩ := stationary_flow_circulation Y p m i₀ j₀
    hY hp hstat hne hm hmmax hd hmin
  exact ⟨⟨forceFlow_nonneg p _ Y,forceFlow_self p _ Y,forceFlow_no_opposite p _ Y,hbalance⟩,
    he,hpos⟩

#check stationary_flow_assemble
#print axioms stationary_flow_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_G.N_stationary_flow =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail

theorem stationary_flow (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ : Fin 8) (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y)
    (hne : i₀ ≠ j₀) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j) :
    Implementation.NonnegativeCirculation (Implementation.forceFlow p (Implementation.forceAxis Y i₀ j₀ m) Y) ∧
    Implementation.forceFlow p (Implementation.forceAxis Y i₀ j₀ m) Y i₀ j₀=
      m^(-p-1)*sin (Implementation.forceAngle m) ∧
    0<Implementation.forceFlow p (Implementation.forceAxis Y i₀ j₀ m) Y i₀ j₀ :=
  Implementation.stationary_flow_assemble Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin

#check stationary_flow
#print axioms stationary_flow
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_GI.N_cycle_decomposition.N_find_cycle =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

/-- A simple directed cycle on the actual eight vertices. -/
structure FlowCycle where
  size : ℕ
  length_ge : 3 ≤ size+1
  point : Fin (size+1) → Fin 8
  injective : Function.Injective point

def FlowCycle.Positive (C : FlowCycle) (f : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∀ i, 0 < f (C.point i) (C.point (i+1))




theorem circulation_outgoing (f : Fin 8 → Fin 8 → ℝ) (hf : NonnegativeCirculation f)
    (i j : Fin 8) (hij : 0 < f i j) : ∃ k, 0 < f j k := by
  have hs : 0 < ∑ k : Fin 8, f k j := hij.trans_le
    (Finset.single_le_sum (fun k hk => hf.1 k j) (Finset.mem_univ i))
  rw [← hf.2.2.2 j] at hs
  by_contra hn
  push_neg at hn
  exact (not_lt_of_ge (Finset.sum_nonpos (fun k hk => hn k))) hs

/-- Pigeonhole repetition followed by the existing minimal-period API gives
an injective cyclic enumeration for a finite functional orbit. -/
theorem finite_orbit_cycle (g : Fin 8 → Fin 8) (a : Fin 8) :
    ∃ (n : ℕ) (v : Fin (n+1) → Fin 8), Function.Injective v ∧
      (∀ i, g (v i)=v (i+1)) ∧ (∀ i, ∃ k, v i=g^[k] a) := by
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 9 => g^[i.val] a) (by norm_num)
  have hrep : ∃ r q : ℕ, r < q ∧ g^[r] a=g^[q] a := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i.val,j.val,h,he⟩
    · exact ⟨j.val,i.val,h,he.symm⟩
  obtain ⟨r,q,hrq,heq⟩ := hrep
  let x := g^[r] a
  have hp : Function.IsPeriodicPt g (q-r) x := by
    change g^[q-r] (g^[r] a)=g^[r] a
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrq.le]
    exact heq.symm
  have hpos := hp.minimalPeriod_pos (by omega)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  let v : Fin (n+1) → Fin 8 := fun i => g^[i.val] x
  have hv : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    apply Function.iterate_injOn_Iio_minimalPeriod (f := g) (x := x)
    · simpa only [Set.mem_Iio,hn] using i.isLt
    · simpa only [Set.mem_Iio,hn] using j.isLt
    · exact hij
  have hstep (i : Fin (n+1)) : g (v i)=v (i+1) := by
    by_cases hi : i=Fin.last n
    · subst i
      have hh := Function.isPeriodicPt_minimalPeriod g x
      rw [hn] at hh
      rw [Fin.last_add_one]
      change g (g^[n] x)=x
      change g^[n+1] x=x at hh
      simpa only [Function.iterate_succ_apply'] using hh
    · change g (g^[i.val] x)=g^[(i+1).val] x
      rw [Fin.val_add_one,if_neg hi,Function.iterate_succ_apply']
  refine ⟨n,v,hv,hstep,?_⟩
  intro i
  exact ⟨i.val+r,(Function.iterate_add_apply g i.val r a).symm⟩

theorem cycle_decomposition_find_cycle (f : Fin 8 → Fin 8 → ℝ)
    (hf : NonnegativeCirculation f) (hnonzero : ∃ i j, 0 < f i j) :
    ∃ C : FlowCycle, C.Positive f := by
  classical
  let g : Fin 8 → Fin 8 := fun i =>
    if h : ∃ j, 0 < f i j then h.choose else i
  have hg (i : Fin 8) (hi : ∃ j, 0 < f i j) : 0 < f i (g i) := by
    dsimp [g]
    rw [dif_pos hi]
    exact hi.choose_spec
  obtain ⟨a,b,hab⟩ := hnonzero
  have hactive (k : ℕ) : ∃ j, 0 < f (g^[k] a) j := by
    induction k with
    | zero => exact ⟨b,hab⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact circulation_outgoing f hf _ _ (hg _ ih)
  obtain ⟨n,v,hv,hstep,horbit⟩ := finite_orbit_cycle g a
  have hpositive (i : Fin (n+1)) : 0 < f (v i) (v (i+1)) := by
    rw [← hstep i]
    obtain ⟨k,hk⟩ := horbit i
    rw [hk]
    exact hg _ (hactive k)
  have hlength : 3 ≤ n+1 := by
    by_contra hn
    have hsmall : n=0 ∨ n=1 := by omega
    rcases hsmall with rfl | rfl
    · have h := hpositive 0
      have he : (0+1 : Fin 1)=0 := by decide
      rw [he,hf.2.1] at h
      exact (lt_irrefl 0) h
    · apply hf.2.2.1 (v 0) (v 1)
      constructor
      · simpa using hpositive 0
      · simpa using hpositive 1
  exact ⟨⟨n,hlength,v,hv⟩,hpositive⟩

#check cycle_decomposition_find_cycle
#print axioms cycle_decomposition_find_cycle
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle_decomposition.N_subtract_minimum =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

def FlowCycle.unitFlow (C : FlowCycle) (i j : Fin 8) : ℝ :=
  if ∃ k, C.point k=i ∧ C.point (k+1)=j then 1 else 0

def flowSupport (f : Fin 8 → Fin 8 → ℝ) : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun e => 0 < f e.1 e.2)

theorem FlowCycle.unitFlow_sum (C : FlowCycle) (i j : Fin 8) :
    C.unitFlow i j=∑ k, if C.point k=i then (if C.point (k+1)=j then (1:ℝ) else 0) else 0 := by
  classical
  by_cases he : ∃ k, C.point k=i ∧ C.point (k+1)=j
  · obtain ⟨k,hki,hkj⟩ := he
    rw [FlowCycle.unitFlow,if_pos ⟨k,hki,hkj⟩,Finset.sum_eq_single k]
    · simp [hki,hkj]
    · intro b hb hbk
      have hbne : C.point b ≠ i := fun h => hbk (C.injective (h.trans hki.symm))
      simp [hbne]
    · simp
  · rw [FlowCycle.unitFlow,if_neg he]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hki : C.point k=i
    · have hkj : C.point (k+1) ≠ j := fun h => he ⟨k,hki,h⟩
      simp [hki,hkj]
    · simp [hki]

theorem FlowCycle.unitFlow_balance (C : FlowCycle) (i : Fin 8) :
    (∑ j : Fin 8, C.unitFlow i j)=∑ j : Fin 8, C.unitFlow j i := by
  simp_rw [FlowCycle.unitFlow_sum]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun j k =>
    if C.point k=j then (if C.point (k+1)=i then (1:ℝ) else 0) else 0)]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact (Equiv.sum_comp (Equiv.addRight (1 : Fin (C.size+1)))
    (fun k => if C.point k=i then (1:ℝ) else 0)).symm

theorem FlowCycle.unitFlow_edge (C : FlowCycle) (k : Fin (C.size+1)) :
    C.unitFlow (C.point k) (C.point (k+1))=1 := by
  rw [FlowCycle.unitFlow,if_pos ⟨k,rfl,rfl⟩]

theorem cycle_decomposition_subtract_minimum (f : Fin 8 → Fin 8 → ℝ)
    (hf : NonnegativeCirculation f) (C : FlowCycle) (hC : C.Positive f) :
    ∃ (β : ℝ) (g : Fin 8 → Fin 8 → ℝ), 0 < β ∧ NonnegativeCirculation g ∧
      (flowSupport g).card < (flowSupport f).card ∧
      (∀ i j, f i j=g i j+β*C.unitFlow i j) := by
  classical
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image Finset.univ
    (fun k => f (C.point k) (C.point (k+1))) Finset.univ_nonempty
  let β := f (C.point k) (C.point (k+1))
  let g := fun i j => f i j-β*C.unitFlow i j
  have hβ : 0 < β := hC k
  have hβle (i) : β ≤ f (C.point i) (C.point (i+1)) := hmin i (Finset.mem_univ i)
  have hgle (i j) : g i j ≤ f i j := by
    dsimp [g,FlowCycle.unitFlow]
    split_ifs <;> linarith
  have hg0 (i j) : 0 ≤ g i j := by
    dsimp [g,FlowCycle.unitFlow]
    split_ifs with h
    · obtain ⟨l,rfl,rfl⟩ := h
      simpa using sub_nonneg.mpr (hβle l)
    · simpa using hf.1 i j
  have hgn : NonnegativeCirculation g := by
    refine ⟨hg0,?_,?_,?_⟩
    · intro i
      exact le_antisymm (by simpa [hf.2.1 i] using hgle i i) (hg0 i i)
    · intro i j hij
      exact hf.2.2.1 i j ⟨hij.1.trans_le (hgle i j),hij.2.trans_le (hgle j i)⟩
    · intro i
      simp only [g,Finset.sum_sub_distrib,← Finset.mul_sum]
      rw [hf.2.2.2 i,C.unitFlow_balance i]
  have hsub : flowSupport g ⊆ flowSupport f := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp he).2.trans_le (hgle _ _)⟩
  have hstrict : flowSupport g ⊂ flowSupport f := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub,?_⟩
    intro he
    have hin : (C.point k,C.point (k+1)) ∈ flowSupport f :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hβ⟩
    rw [← he] at hin
    have hp := (Finset.mem_filter.mp hin).2
    simpa [g,β,C.unitFlow_edge] using hp
  refine ⟨β,g,hβ,hgn,Finset.card_lt_card hstrict,?_⟩
  intro i j
  dsimp [g]
  ring

#check cycle_decomposition_subtract_minimum
#print axioms cycle_decomposition_subtract_minimum
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle_decomposition.N_decompose =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

def FlowDecomposition (f : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∃ L : List (ℝ × FlowCycle),
    (∀ b ∈ L, 0 < b.1 ∧ b.2.Positive f) ∧
    (∀ i j, f i j=(L.map (fun b => b.1*b.2.unitFlow i j)).sum)

theorem FlowCycle.unitFlow_nonneg (C : FlowCycle) (i j : Fin 8) : 0 ≤ C.unitFlow i j := by
  unfold FlowCycle.unitFlow
  split_ifs <;> norm_num

theorem cycle_decomposition_decompose (f : Fin 8 → Fin 8 → ℝ)
    (hf : NonnegativeCirculation f) : FlowDecomposition f := by
  suffices ∀ n, ∀ f : Fin 8 → Fin 8 → ℝ, NonnegativeCirculation f →
      (flowSupport f).card=n → FlowDecomposition f from this _ f hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf hn
    by_cases hpos : ∃ i j, 0 < f i j
    · obtain ⟨C,hC⟩ := cycle_decomposition_find_cycle f hf hpos
      obtain ⟨β,g,hβ,hg,hcard,hfg⟩ := cycle_decomposition_subtract_minimum f hf C hC
      obtain ⟨L,hL,hcoords⟩ := ih (flowSupport g).card (by rwa [hn] at hcard) g hg rfl
      have hgle (i j) : g i j ≤ f i j := by
        rw [hfg i j]
        exact le_add_of_nonneg_right (mul_nonneg hβ.le (C.unitFlow_nonneg i j))
      refine ⟨(β,C)::L,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨hβ,hC⟩
        · refine ⟨(hL b hb).1,?_⟩
          intro i
          exact ((hL b hb).2 i).trans_le (hgle _ _)
      · intro i j
        simp only [List.map_cons,List.sum_cons]
        rw [← hcoords i j,hfg i j]
        ring
    · refine ⟨[],by simp,?_⟩
      intro i j
      simp only [List.map_nil,List.sum_nil]
      exact le_antisymm (le_of_not_gt (fun h => hpos ⟨i,j,h⟩)) (hf.1 i j)

#check cycle_decomposition_decompose
#print axioms cycle_decomposition_decompose
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle_decomposition.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem cycle_decomposition_assemble (f : Fin 8 → Fin 8 → ℝ)
    (hf : NonnegativeCirculation f) :
    ∃ L : List (ℝ × FlowCycle),
      (∀ b ∈ L, 0 < b.1 ∧ b.2.Positive f) ∧
      (∀ i j, f i j=(L.map (fun b => b.1*b.2.unitFlow i j)).sum) :=
  cycle_decomposition_decompose f hf

#check cycle_decomposition_assemble
#print axioms cycle_decomposition_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_edge_cost.N_projected_angle =====================
section


noncomputable section
open Real
open SquareAntiprismVerification (crossVec)
namespace Blueprint.Thomson.Tail.Implementation

def projectionHeight (u x : Point) : ℝ := inner ℝ u x
def projectionRadius (u x : Point) : ℝ := sqrt (1-(projectionHeight u x)^2)
def projectionAngle (u x y : Point) : ℝ :=
  arccos ((inner ℝ x y-projectionHeight u x*projectionHeight u y)/
    (projectionRadius u x*projectionRadius u y))

theorem projectionRadius_sq (u x : Point) (hu : ‖u‖=1) (hx : ‖x‖=1) :
    (projectionRadius u x)^2=1-(projectionHeight u x)^2 := by
  have h : |inner ℝ u x| ≤ 1 := by simpa [hu,hx] using abs_real_inner_le_norm u x
  have hsq : (projectionHeight u x)^2 ≤ 1 := by
    have hh := mul_self_le_mul_self (abs_nonneg (inner ℝ u x)) h
    simpa [projectionHeight,sq_abs,← pow_two] using hh
  exact Real.sq_sqrt (by linarith)

theorem projected_angle_spec (u x y : Point) (hu : ‖u‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (harea : 0 < inner ℝ u (crossVec x y)) :
    0 < projectionRadius u x ∧ 0 < projectionRadius u y ∧
    0 < projectionAngle u x y ∧ projectionAngle u x y < π ∧
    inner ℝ u (crossVec x y)=projectionRadius u x*projectionRadius u y*sin (projectionAngle u x y) ∧
    inner ℝ x y=projectionRadius u x*projectionRadius u y*cos (projectionAngle u x y)+
      projectionHeight u x*projectionHeight u y := by
  let b := inner ℝ x y-projectionHeight u x*projectionHeight u y
  let r := projectionRadius u x*projectionRadius u y
  let δ := inner ℝ u (crossVec x y)
  have hg := SquareAntiprismVerification.unit_triple_gram_identity x y u hx hy hu
  rw [← real_inner_comm (crossVec x y) u,← real_inner_comm y u,← real_inner_comm x u] at hg
  have he : δ^2+b^2=r^2 := by
    dsimp [r]
    rw [mul_pow,projectionRadius_sq u x hu hx,projectionRadius_sq u y hu hy]
    dsimp [δ,b,projectionHeight]
    nlinarith [hg]
  have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr : 0 < r := by
    have hd : 0 < δ^2 := sq_pos_of_pos harea
    nlinarith [sq_nonneg b]
  have hrx : 0 < projectionRadius u x := pos_of_mul_pos_left hr (Real.sqrt_nonneg _)
  have hry : 0 < projectionRadius u y := pos_of_mul_pos_right hr (Real.sqrt_nonneg _)
  have hb : -r < b ∧ b < r := by
    have hd : 0 < δ^2 := sq_pos_of_pos harea
    constructor <;> nlinarith [sq_nonneg (b+r),sq_nonneg (b-r)]
  have hq : -1 < b/r ∧ b/r < 1 := by
    constructor
    · apply (lt_div_iff₀ hr).mpr
      simpa using hb.1
    · apply (div_lt_iff₀ hr).mpr
      simpa using hb.2
  have ha0 : 0 < projectionAngle u x y := Real.arccos_pos.mpr hq.2
  have hapi : projectionAngle u x y < π := Real.arccos_lt_pi.mpr hq.1
  have hcos : r*cos (projectionAngle u x y)=b := by
    rw [projectionAngle,Real.cos_arccos hq.1.le hq.2.le]
    change r*(b/r)=b
    field_simp
  have hs : 0 < sin (projectionAngle u x y) := Real.sin_pos_of_pos_of_lt_pi ha0 hapi
  have hsum : (r*sin (projectionAngle u x y))^2+b^2=r^2 := by
    rw [← hcos]
    calc
      _ = r^2*(sin (projectionAngle u x y)^2+cos (projectionAngle u x y)^2) := by ring
      _ = r^2 := by rw [Real.sin_sq_add_cos_sq]; ring
  have hsin : δ=r*sin (projectionAngle u x y) := by
    have hprod := mul_pos hr hs
    nlinarith
  refine ⟨hrx,hry,ha0,hapi,hsin,?_⟩
  change inner ℝ x y=r*cos (projectionAngle u x y)+projectionHeight u x*projectionHeight u y
  rw [hcos]
  dsimp [b]
  ring

theorem edge_cost_projected_angle (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ i j : Fin 8) (hY : IsConfiguration Y) (_hp : 0 < p) (_hstat : Stationary p Y)
    (_hne : i₀ ≠ j₀) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (_hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (harea : 0 < orientedArea (forceAxis Y i₀ j₀ m) Y i j) :
    let u := forceAxis Y i₀ j₀ m
    0 < projectionRadius u (Y i) ∧ 0 < projectionRadius u (Y j) ∧
    0 < projectionAngle u (Y i) (Y j) ∧ projectionAngle u (Y i) (Y j) < π ∧
    orientedArea u Y i j=projectionRadius u (Y i)*projectionRadius u (Y j)*sin (projectionAngle u (Y i) (Y j)) ∧
    inner ℝ (Y i) (Y j)=projectionRadius u (Y i)*projectionRadius u (Y j)*cos (projectionAngle u (Y i) (Y j))+
      projectionHeight u (Y i)*projectionHeight u (Y j) :=
  projected_angle_spec _ _ _ (forceAxis_spec Y hY m hm hmmax i₀ j₀ hd).2.2.1 (hY.1 i) (hY.1 j) harea

#check edge_cost_projected_angle
#print axioms edge_cost_projected_angle
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_edge_cost.N_two_geometric_bounds =====================
section


noncomputable section
open Real
open SquareAntiprismVerification (crossVec)
namespace Blueprint.Thomson.Tail.Implementation

theorem positive_half_angle_products (α : ℝ) (h0 : 0 < α) (hπ : α < π) :
    0 < tan (α/2) ∧ 0 < 1-cos α ∧ 0 < 1+cos α ∧
    tan (α/2)*sin α=1-cos α ∧ (tan (α/2))⁻¹*sin α=1+cos α := by
  have hs : 0 < sin (α/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc : 0 < cos (α/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  have hsin : sin α=2*sin (α/2)*cos (α/2) := by
    simpa only [show 2*(α/2)=α by ring] using Real.sin_two_mul (α/2)
  have hcos : cos α=2*cos (α/2)^2-1 := by
    simpa only [show 2*(α/2)=α by ring] using Real.cos_two_mul (α/2)
  have hid := Real.sin_sq_add_cos_sq (α/2)
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith),?_,?_,?_,?_⟩
  · nlinarith [sq_pos_of_pos hs]
  · nlinarith [sq_pos_of_pos hc]
  · rw [Real.tan_eq_sin_div_cos,hsin,hcos]
    field_simp
    nlinarith
  · rw [Real.tan_eq_sin_div_cos,inv_div,hsin,hcos]
    field_simp
    ring

theorem projection_two_cs (u x y : Point) (hu : ‖u‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    projectionRadius u x*projectionRadius u y+projectionHeight u x*projectionHeight u y ≤ 1 ∧
    projectionRadius u x*projectionRadius u y-projectionHeight u x*projectionHeight u y ≤ 1 := by
  have h1 := projectionRadius_sq u x hu hx
  have h2 := projectionRadius_sq u y hu hy
  constructor
  · nlinarith [sq_nonneg (projectionRadius u x-projectionRadius u y),
      sq_nonneg (projectionHeight u x-projectionHeight u y)]
  · nlinarith [sq_nonneg (projectionRadius u x-projectionRadius u y),
      sq_nonneg (projectionHeight u x+projectionHeight u y)]

theorem projection_geometry_bounds (u x y : Point) (hu : ‖u‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (m : ℝ) (hm : 0 < m) (hmin : m ≤ 2-2*inner ℝ x y)
    (harea : 0 < inner ℝ u (crossVec x y)) :
    let d := 2-2*inner ℝ x y
    let α := projectionAngle u x y
    0 < d ∧ d < 4 ∧
    2*tan (α/2) ≤ d/inner ℝ u (crossVec x y) ∧
    (2*m/(4-m))*(tan (α/2))⁻¹ ≤ d/inner ℝ u (crossVec x y) := by
  let d := 2-2*inner ℝ x y
  let α := projectionAngle u x y
  let r := projectionRadius u x*projectionRadius u y
  let δ := inner ℝ u (crossVec x y)
  obtain ⟨hrx,hry,ha0,hapi,ha,hinner⟩ := projected_angle_spec u x y hu hx hy harea
  obtain ⟨htan,hcosminus,hcosplus,hts,hits⟩ := positive_half_angle_products α ha0 hapi
  obtain ⟨hcsplus,hcsminus⟩ := projection_two_cs u x y hu hx hy
  have hr : 0 < r := mul_pos hrx hry
  have hd : 0 < d := hm.trans_le hmin
  have hlower : 2*r*(1-cos α) ≤ d := by dsimp [d,r,α]; nlinarith [hinner]
  have hupper : 2*r*(1+cos α) ≤ 4-d := by dsimp [d,r,α]; nlinarith [hinner]
  have hd4 : d < 4 := by
    have hp : 0 < 2*r*(1+cos α) := mul_pos (mul_pos (by norm_num) hr) hcosplus
    linarith
  have hdm : 0 < 4-d := by linarith
  have hmm : 0 < 4-m := by linarith
  have hb1 : 2*tan (α/2) ≤ d/δ := by
    apply (le_div_iff₀ harea).mpr
    change 2*tan (α/2)*(inner ℝ u (crossVec x y)) ≤ d
    rw [ha]
    calc
      _ = 2*r*(tan (α/2)*sin α) := by dsimp [r,α]; ring
      _ ≤ d := by rw [hts]; exact hlower
  have hb2 : (2*d/(4-d))*(tan (α/2))⁻¹ ≤ d/δ := by
    apply (le_div_iff₀ harea).mpr
    change (2*d/(4-d))*(tan (α/2))⁻¹*(inner ℝ u (crossVec x y)) ≤ d
    rw [ha]
    calc
      _ = (d/(4-d))*(2*r*((tan (α/2))⁻¹*sin α)) := by dsimp [r,α]; ring
      _ = (d/(4-d))*(2*r*(1+cos α)) := by rw [hits]
      _ ≤ (d/(4-d))*(4-d) := mul_le_mul_of_nonneg_left hupper (div_nonneg hd.le hdm.le)
      _ = d := div_mul_cancel₀ _ hdm.ne'
  have hfrac : 2*m/(4-m) ≤ 2*d/(4-d) := by
    apply (div_le_div_iff₀ hmm hdm).mpr
    nlinarith
  exact ⟨hd,hd4,hb1,(mul_le_mul_of_nonneg_right hfrac (inv_nonneg.mpr htan.le)).trans hb2⟩

theorem edge_cost_two_geometric_bounds (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ i j : Fin 8) (hY : IsConfiguration Y) (_hp : 0 < p) (_hstat : Stationary p Y)
    (_hne : i₀ ≠ j₀) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (harea : 0 < orientedArea (forceAxis Y i₀ j₀ m) Y i j) :
    let u := forceAxis Y i₀ j₀ m
    let α := projectionAngle u (Y i) (Y j)
    0 < squaredDistance Y i j ∧ squaredDistance Y i j < 4 ∧
    2*tan (α/2) ≤ squaredDistance Y i j/orientedArea u Y i j ∧
    (2*m/(4-m))*(tan (α/2))⁻¹ ≤ squaredDistance Y i j/orientedArea u Y i j := by
  have hij : i ≠ j := by
    intro he
    subst j
    simpa [orientedArea_self] using harea
  have h := projection_geometry_bounds (forceAxis Y i₀ j₀ m) (Y i) (Y j)
    (forceAxis_spec Y hY m hm hmmax i₀ j₀ hd).2.2.1 (hY.1 i) (hY.1 j) m hm
    (by simpa [squaredDistance_inner Y hY] using hmin i j hij) harea
  simpa [squaredDistance_inner Y hY,orientedArea] using h

#check edge_cost_two_geometric_bounds
#print axioms edge_cost_two_geometric_bounds
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_edge_cost.N_normalized_cost =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def normalizedEdgeCost (m : ℝ) (u : Point) (Y : Fin 8 → Point) (i j : Fin 8) : ℝ :=
  (sin (forceAngle m)/m)*(squaredDistance Y i j/orientedArea u Y i j)

theorem force_half_angle_ratios (m : ℝ) (hm : 0 < m) (hmm : m ≤ 29/20) :
    0 < tan (forceAngle m/2) ∧
    (sin (forceAngle m)/m)*2=(tan (forceAngle m/2))⁻¹ ∧
    (sin (forceAngle m)/m)*(2*m/(4-m))=tan (forceAngle m/2) := by
  have hc0 : (0:ℝ) < 1-m/2 := by linarith
  have hc1 : 1-m/2 < (1:ℝ) := by linarith
  have h0 : 0 < forceAngle m := Real.arccos_pos.mpr hc1
  have hp2 : forceAngle m < π/2 := Real.arccos_lt_pi_div_two.mpr hc0
  have hpi : forceAngle m < π := by linarith [Real.pi_pos]
  obtain ⟨ht,_,_,hleft,hright⟩ := positive_half_angle_products (forceAngle m) h0 hpi
  have hcos : cos (forceAngle m)=1-m/2 := Real.cos_arccos (by linarith) hc1.le
  rw [hcos] at hleft hright
  have hm4 : 4-m ≠ 0 := by linarith
  refine ⟨ht,?_,?_⟩
  · rw [inv_eq_one_div]
    apply (eq_div_iff ht.ne').mpr
    field_simp [hm.ne'] <;> nlinarith [hleft]
  · have htne := ht.ne'
    have he : sin (forceAngle m)=((4-m)/2)*tan (forceAngle m/2) := by
      have := congrArg (fun z : ℝ => z*tan (forceAngle m/2)) hright
      field_simp at this
      nlinarith
    rw [he]
    field_simp <;> ring

theorem reciprocal_bounds_one (c a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a*b=1) (hca : a ≤ c) (hcb : b ≤ c) : 1 ≤ c := by
  by_contra hc
  have hc1 : c < 1 := lt_of_not_ge hc
  have ha1 : a < 1 := hca.trans_lt hc1
  have hb1 : b < 1 := hcb.trans_lt hc1
  have hp : a*b < 1 := (mul_lt_mul_of_pos_right ha1 hb).trans (by simpa using hb1)
  linarith

theorem edge_cost_normalized_cost (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ i j : Fin 8) (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y)
    (hne : i₀ ≠ j₀) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (harea : 0 < orientedArea (forceAxis Y i₀ j₀ m) Y i j) :
    let u := forceAxis Y i₀ j₀ m
    let α := projectionAngle u (Y i) (Y j)
    let v := forceAngle m/2
    1 ≤ normalizedEdgeCost m u Y i j ∧
    max ((tan v)⁻¹*tan (α/2)) (tan v*(tan (α/2))⁻¹) ≤ normalizedEdgeCost m u Y i j ∧
    normalizedEdgeCost m u Y i₀ j₀=1 := by
  let u := forceAxis Y i₀ j₀ m
  let α := projectionAngle u (Y i) (Y j)
  let v := forceAngle m/2
  have haxis := forceAxis_spec Y hY m hm hmmax i₀ j₀ hd
  have hedge := edge_cost_projected_angle Y p m i₀ j₀ i j hY hp hstat hne hm hmmax hd hmin harea
  have hb := edge_cost_two_geometric_bounds Y p m i₀ j₀ i j hY hp hstat hne hm hmmax hd hmin harea
  obtain ⟨htv,hvleft,hvright⟩ := force_half_angle_ratios m hm hmmax
  have hta : 0 < tan (α/2) := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [hedge.2.2.1]) (by linarith [hedge.2.2.2.1])
  have hs : 0 < sin (forceAngle m)/m := div_pos haxis.2.1 hm
  have hb1 : (tan v)⁻¹*tan (α/2) ≤ normalizedEdgeCost m u Y i j := by
    have h := mul_le_mul_of_nonneg_left hb.2.2.1 hs.le
    calc
      _ = (sin (forceAngle m)/m)*(2*tan (α/2)) := by rw [← hvleft]; ring
      _ ≤ _ := h
  have hb2 : tan v*(tan (α/2))⁻¹ ≤ normalizedEdgeCost m u Y i j := by
    have h := mul_le_mul_of_nonneg_left hb.2.2.2 hs.le
    calc
      _ = (sin (forceAngle m)/m)*((2*m/(4-m))*(tan (α/2))⁻¹) := by rw [← hvright]; ring
      _ ≤ _ := h
  refine ⟨reciprocal_bounds_one _ _ _ (mul_pos (inv_pos.mpr htv) hta)
    (mul_pos htv (inv_pos.mpr hta)) ?_ hb1 hb2,max_le hb1 hb2,?_⟩
  · field_simp [htv.ne',hta.ne']
  · change (sin (forceAngle m)/m)*(squaredDistance Y i₀ j₀/orientedArea u Y i₀ j₀)=1
    rw [hd,haxis.2.2.2]
    field_simp [hm.ne',haxis.2.1.ne']

#check edge_cost_normalized_cost
#print axioms edge_cost_normalized_cost
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_edge_cost.N_assemble =====================
section


noncomputable section
open Real
open SquareAntiprismVerification (crossVec)
namespace Blueprint.Thomson.Tail.Implementation

def PositiveEdgeCostData (Y : Fin 8 → Point) (u : Point) (m : ℝ) (i j : Fin 8) : Prop :=
  let α := projectionAngle u (Y i) (Y j)
  let v := forceAngle m/2
  0 < projectionRadius u (Y i) ∧ 0 < projectionRadius u (Y j) ∧
  0 < α ∧ α < π ∧
  orientedArea u Y i j=projectionRadius u (Y i)*projectionRadius u (Y j)*sin α ∧
  inner ℝ (Y i) (Y j)=projectionRadius u (Y i)*projectionRadius u (Y j)*cos α+
    projectionHeight u (Y i)*projectionHeight u (Y j) ∧
  1 ≤ normalizedEdgeCost m u Y i j ∧
  max ((tan v)⁻¹*tan (α/2)) (tan v*(tan (α/2))⁻¹) ≤ normalizedEdgeCost m u Y i j

theorem forceFlow_pos_area (Y : Fin 8 → Point) (u : Point) (p : ℝ) (i j : Fin 8)
    (hflow : 0 < forceFlow p u Y i j) : 0 < orientedArea u Y i j := by
  by_contra hn
  have hz : forceFlow p u Y i j=0 := by simp [forceFlow,max_eq_right (le_of_not_gt hn)]
  simpa [hz] using hflow

theorem forceFlow_zero_projection (Y : Fin 8 → Point) (u : Point) (p : ℝ) (i j : Fin 8)
    (hY : IsConfiguration Y) (hu : ‖u‖=1)
    (hz : projectionRadius u (Y i)=0 ∨ projectionRadius u (Y j)=0) :
    forceFlow p u Y i j=0 := by
  have hn : orientedArea u Y i j ≤ 0 := by
    apply le_of_not_gt
    intro ha
    have h := projected_angle_spec u (Y i) (Y j) hu (hY.1 i) (hY.1 j) ha
    rcases hz with hz | hz
    · linarith [h.1]
    · linarith [h.2.1]
  simp [forceFlow,max_eq_right hn]

theorem forceFlow_antipodal (Y : Fin 8 → Point) (u : Point) (p : ℝ) (i j : Fin 8)
    (hanti : Y j= -Y i) : forceFlow p u Y i j=0 := by
  have hz : crossVec (Y i) (Y j)=0 := by
    rw [hanti]
    ext k
    fin_cases k <;> simp [crossVec] <;> ring
  simp [forceFlow,orientedArea,hz]

theorem edge_cost_assemble (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ : Fin 8) (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y)
    (hne : i₀ ≠ j₀) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j) :
    let u := forceAxis Y i₀ j₀ m
    (∀ i j, 0 < forceFlow p u Y i j → PositiveEdgeCostData Y u m i j) ∧
    normalizedEdgeCost m u Y i₀ j₀=1 ∧
    (∀ i j, projectionRadius u (Y i)=0 ∨ projectionRadius u (Y j)=0 ∨ Y j= -Y i →
      forceFlow p u Y i j=0) := by
  let u := forceAxis Y i₀ j₀ m
  have haxis := forceAxis_spec Y hY m hm hmmax i₀ j₀ hd
  refine ⟨?_,?_,?_⟩
  · intro i j hf
    have ha := forceFlow_pos_area Y u p i j hf
    obtain ⟨hr1,hr2,ha0,hapi,harea,hinner⟩ :=
      edge_cost_projected_angle Y p m i₀ j₀ i j hY hp hstat hne hm hmmax hd hmin ha
    obtain ⟨hc,hcmax,_⟩ := edge_cost_normalized_cost Y p m i₀ j₀ i j hY hp hstat hne hm hmmax hd hmin ha
    exact ⟨hr1,hr2,ha0,hapi,harea,hinner,hc,hcmax⟩
  · change (sin (forceAngle m)/m)*(squaredDistance Y i₀ j₀/orientedArea u Y i₀ j₀)=1
    rw [hd,haxis.2.2.2]
    field_simp [hm.ne',haxis.2.1.ne']
  · intro i j hz
    rcases hz with hz | hz | hz
    · exact forceFlow_zero_projection Y u p i j hY haxis.2.2.1 (Or.inl hz)
    · exact forceFlow_zero_projection Y u p i j hY haxis.2.2.1 (Or.inr hz)
    · exact forceFlow_antipodal Y u p i j hz

#check edge_cost_assemble
#print axioms edge_cost_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_G.N_rank_positive =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail

lemma rank_positive (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖ = 1) :
    0 < packingMaxInner Y :=
  Implementation.rank_positive_assemble Y hY

end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_G.N_push =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail

theorem push (Y : Fin 8 → Point) (i : Fin 8) (c : ℝ)
    (hY : ∀ j, ‖Y j‖ = 1) (hc : 0 < c) (hbound : PackingInnerBound c Y)
    (hneighbors : ∃ j, j ≠ i ∧ inner ℝ (Y i) (Y j) = c)
    (v : Point) (hv : ‖v‖ = 1) (horth : inner ℝ (Y i) v = 0)
    (hcontact : ∀ j, j ≠ i → inner ℝ (Y i) (Y j) = c → inner ℝ v (Y j) ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Fin 8 → Point, (∀ j, ‖Z j‖ = 1) ∧ PackingInnerBound c Z ∧
      dist Z Y < ε ∧ packingContacts c Z ⊂ packingContacts c Y :=
  Implementation.push_assemble Y i c hY hc hbound hneighbors v hv horth hcontact ε hε

#print axioms push
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_four_cycle_false =====================
section


set_option maxHeartbeats 500000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_k4_noE_four_cycle_false (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (v : Fin 4 → Fin 8) (hinj : Function.Injective v)
    (hcycle : ∀ i : Fin 4,(sharedTriangleGraph hY hc).Adj (v i) (v (i+1))) : False := by
  let S := sharedTriangleGraph hY hc
  have hs := auxiliary_graphs_shared_triangle_degrees Y c hY hc hcupper hirr hbound hne hsupport
  have h02 : inner ℝ (Y (v 0)) (Y (v 2))=c := hs.2.2 (v 1) (v 0) (v 2)
    (fun h => (by decide : (0:Fin 4)≠2) (hinj h)) (S.adj_symm (hcycle 0)) (hcycle 1)
  have h13 : inner ℝ (Y (v 1)) (Y (v 3))=c := hs.2.2 (v 2) (v 1) (v 3)
    (fun h => (by decide : (1:Fin 4)≠3) (hinj h)) (S.adj_symm (hcycle 1)) (hcycle 2)
  have hside (i : Fin 4) := (sharedTriangleGraph_subgraph hY hc (hcycle i)).2
  have h01 := hside 0
  have h12 := hside 1
  have h23 := hside 2
  have h30 := hside 3
  apply no_four_contact_clique_of_card (by simp) (Y ∘ v) c (fun i => hY.1 _) hc.1.le (by linarith)
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try norm_num [Fin.ext_iff] at hij
  all_goals dsimp only [Function.comp_apply]
  all_goals first
    | exact h01 | exact h12 | exact h23 | exact h30 | exact h02 | exact h13
    | exact (real_inner_comm _ _).trans h01 | exact (real_inner_comm _ _).trans h12
    | exact (real_inner_comm _ _).trans h23 | exact (real_inner_comm _ _).trans h30
    | exact (real_inner_comm _ _).trans h02 | exact (real_inner_comm _ _).trans h13

#print axioms cube_k4_noE_four_cycle_false
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_four_graphs =====================
section


set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

/-- The six unordered pairs on four explicitly indexed vertices. -/
def fourGraphAdj (b : Fin 6 → Bool) (i j : Fin 4) : Prop :=
  ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∧ b 0=true ∨
  ((i=0 ∧ j=2) ∨ (i=2 ∧ j=0)) ∧ b 1=true ∨
  ((i=0 ∧ j=3) ∨ (i=3 ∧ j=0)) ∧ b 2=true ∨
  ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) ∧ b 3=true ∨
  ((i=1 ∧ j=3) ∨ (i=3 ∧ j=1)) ∧ b 4=true ∨
  ((i=2 ∧ j=3) ∨ (i=3 ∧ j=2)) ∧ b 5=true

instance (b : Fin 6 → Bool) (i j : Fin 4) : Decidable (fourGraphAdj b i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

/-- Respectively three-vertex path, four-vertex path, triangle, four-cycle. -/
def fourPatternBits (p : Fin 4) : Fin 6 → Bool :=
  match p.val with
  | 0 => ![true,false,false,true,false,false]
  | 1 => ![true,false,false,true,false,true]
  | 2 => ![true,true,false,true,false,false]
  | _ => ![true,false,true,true,false,true]

abbrev fourGraphDegree (b : Fin 6 → Bool) (i : Fin 4) : ℕ :=
  (Finset.univ.filter (fourGraphAdj b i)).card

/-- This is a finite kernel decision over64 graphs and24 permutations. -/
theorem fourGraph_classification : ∀ b : Fin 6 → Bool,
    (∀ i : Fin 4,fourGraphDegree b i≤2) →
    (∃ i : Fin 4,fourGraphDegree b i=2) →
    ∃ p : Fin 4,∃ e : Equiv.Perm (Fin 4),∀ i j,
      fourGraphAdj b (e i) (e j) ↔ fourGraphAdj (fourPatternBits p) i j := by
  decide +kernel

#print axioms fourGraph_classification
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_s_components =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_k4_noE_s_components (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4)
    (hE : ∃v,Fintype.card (ContactNeighbor Y c v)=4 ∧ faceCornerCount (boundaryArray Y c hY hc 3) v=3) :
    ∃p : Fin 4,∃v : Fin 4 → Fin 8,Function.Injective v ∧
      (∀z,Fintype.card (ContactNeighbor Y c z)=4 ↔ ∃i,v i=z) ∧
      ∀i j,(sharedTriangleGraph hY hc).Adj (v i) (v j) ↔ fourGraphAdj (fourPatternBits p) i j := by
  let S := sharedTriangleGraph hY hc
  let d := fun z => Fintype.card (ContactNeighbor Y c z)
  have ha := covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport
  have hd (z : Fin 8) : d z=3 ∨ d z=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound z (ha z)
    rw [←contactNeighbor_card_eq] at hh
    change Fintype.card (ContactNeighbor Y c z)=3 ∨ Fintype.card (ContactNeighbor Y c z)=4
    omega
  have hs := auxiliary_graphs_shared_triangle_degrees Y c hY hc hcupper hirr hbound hne hsupport
  have hcard : Fintype.card {z : Fin 8 // d z=4}=4 := by
    have hh := degree_three_four_count d hd
    have h3 : (Finset.univ.filter (fun z => d z=3)).card=4 := hk
    rw [Fintype.card_subtype]
    omega
  let e0 : Fin 4 ≃ {z : Fin 8 // d z=4} := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin 4 → Fin 8 := fun i => (e0 i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e0.injective
  have hf4 (i : Fin 4) : d (f i)=4 := (e0 i).property
  have hfull (z : Fin 8) : d z=4 ↔ ∃i,f i=z := by
    constructor
    · intro hz
      exact ⟨e0.symm ⟨z,hz⟩,congrArg Subtype.val (e0.apply_symm_apply ⟨z,hz⟩)⟩
    · rintro ⟨i,rfl⟩
      exact hf4 i
  let b : Fin 6 → Bool := ![decide (S.Adj (f 0) (f 1)),decide (S.Adj (f 0) (f 2)),
    decide (S.Adj (f 0) (f 3)),decide (S.Adj (f 1) (f 2)),
    decide (S.Adj (f 1) (f 3)),decide (S.Adj (f 2) (f 3))]
  have hb (i j : Fin 4) : fourGraphAdj b i j ↔ S.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j
    all_goals simp only [fourGraphAdj,b,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Fin.reduceEq,decide_eq_true_eq,false_and,true_and,and_false,and_true,false_or,or_false,true_or,or_true]
    all_goals try exact Iff.rfl
    all_goals try exact ⟨fun h => S.adj_symm h,fun h => S.adj_symm h⟩
    all_goals simp
    all_goals exact ⟨fun h => S.adj_symm h,fun h => S.adj_symm h⟩
  have hdeg (i : Fin 4) : fourGraphDegree b i=S.degree (f i) := by
    have hset : S.neighborFinset (f i)=(Finset.univ.filter (fourGraphAdj b i)).image f := by
      apply Finset.ext
      intro z
      constructor
      · intro hz
        have hadj := (S.mem_neighborFinset _ _).mp hz
        obtain ⟨j,rfl⟩ := (hfull z).mp ((hs.2.1 _ _ hadj).2)
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hb i j).mpr hadj⟩,rfl⟩
      · rintro hz
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        exact (S.mem_neighborFinset _ _).mpr ((hb i j).mp (Finset.mem_filter.mp hj).2)
    rw [←S.card_neighborFinset_eq_degree,hset,Finset.card_image_of_injective _ hf]
  obtain ⟨p,e,he⟩ := fourGraph_classification b (fun i => (hdeg i).trans_le (hs.1 (f i)).1) (by
    obtain ⟨z,hz4,hz3⟩ := hE
    obtain ⟨i,rfl⟩ := (hfull z).mp hz4
    exact ⟨i,(hdeg i).trans ((hs.1 (f i)).2.1.mpr ⟨hz4,hz3⟩)⟩)
  refine ⟨p,f ∘ e,hf.comp e.injective,?_,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := (hfull z).mp hz
      exact ⟨e.symm i,(congrArg f (e.apply_symm_apply i)).trans hi⟩
    · rintro ⟨i,hi⟩
      exact (hfull z).mpr ⟨e i,hi⟩
  · intro i j
    exact (hb (e i) (e j)).symm.trans (he i j)

#print axioms cube_k4_noE_s_components
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_local_quad =====================
section


set_option maxHeartbeats 600000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem quadFace_side_not_shared {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : QuadFace Y c hY hc) (i : Fin 4) :
    ¬(sharedTriangleGraph hY hc).Adj (quadFaceVertex f i) (quadFaceVertex f (i+1)) := by
  intro hs
  have hh := sharedTriangleGraph_flag hY hc (quadFaceDart f i)
  rw [quadFaceDart_tip] at hh
  exact (Bool.false_ne_true) ((quadFaceDart_flag_false f i).symm.trans (hh hs))

theorem contact_not_shared_has_quad {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (v w : Fin 8) (hadj : ContactAdj Y c v w)
    (hnot : ¬(sharedTriangleGraph hY hc).Adj v w) :
    ∃ f : QuadFace Y c hY hc, ∃ i : Fin 4,
      quadFaceVertex f i=v ∧ (quadFaceVertex f (i+1)=w ∨ quadFaceVertex f (i+3)=w) := by
  let q : ContactNeighbor Y c v := ⟨w,hadj.1.symm,hadj.2⟩
  let d : ContactDart Y c := ⟨v,q⟩
  by_cases h1 : contactTriangleFlag hY hc d=true
  · have h2 : contactTriangleFlag hY hc (contactReverse Y c d)≠true := fun h => hnot ⟨q,rfl,h1,h⟩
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

/-- The other side of a quadrilateral corner is an unshared contact edge. -/
theorem unshared_contact_opposite {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (v w : Fin 8) (hadj : ContactAdj Y c v w)
    (hnot : ¬(sharedTriangleGraph hY hc).Adj v w) :
    ∃ z : Fin 8,z≠w ∧ ContactAdj Y c v z ∧
      ¬(sharedTriangleGraph hY hc).Adj v z ∧ (diagonalGraph hsupport).Adj w z := by
  obtain ⟨f,i,hv,hw⟩ := contact_not_shared_has_quad hY hc hcupper hirr hsupport v w hadj hnot
  have hinj := quadFaceVertex_injective f hsupport
  rcases hw with hw | hw
  · let z := quadFaceVertex f (i+3)
    refine ⟨z,?_,?_,?_,?_⟩
    · intro hz
      exact (show i+3≠i+1 by fin_cases i <;> decide) (hinj (hz.trans hw.symm))
    · refine ⟨?_,?_⟩
      · intro hz
        exact (show i≠i+3 by fin_cases i <;> decide) (hinj (hv.trans hz))
      · rw [←hv,real_inner_comm]
        simpa only [show i+3+1=i by fin_cases i <;> decide] using quadFaceVertex_side f (i+3)
    · intro hs
      have hh := quadFace_side_not_shared f (i+3)
      rw [show i+3+1=i by fin_cases i <;> decide,hv] at hh
      exact hh ((sharedTriangleGraph hY hc).adj_symm hs)
    · refine ⟨f,i+1,hw,?_⟩
      congr 1
      fin_cases i <;> decide
  · let z := quadFaceVertex f (i+1)
    refine ⟨z,?_,?_,?_,?_⟩
    · intro hz
      exact (show i+1≠i+3 by fin_cases i <;> decide) (hinj (hz.trans hw.symm))
    · refine ⟨?_,?_⟩
      · intro hz
        exact (show i≠i+1 by fin_cases i <;> decide) (hinj (hv.trans hz))
      · rw [←hv]
        exact quadFaceVertex_side f i
    · intro hs
      have hh := quadFace_side_not_shared f i
      rw [hv] at hh
      exact hh hs
    · refine ⟨f,i+3,hw,?_⟩
      congr 1
      fin_cases i <;> decide

#print axioms unshared_contact_opposite
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_triangle_thirds =====================
section


set_option maxHeartbeats 500000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem contactTriangleFlag_incidence_pos {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (d : ContactDart Y c)
    (hflag : contactTriangleFlag hY hc d=true) :
    0 < faceCornerCount (boundaryArray Y c hY hc 3) d.1 := by
  rw [←contactTriangleFlag_vertex_count]
  apply Finset.sum_pos'
  · intro i _;split_ifs <;> omega
  · exact ⟨d.2,Finset.mem_univ _,by rw [hflag];decide⟩

theorem sharedTriangle_third_avoiding {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (v w z : Fin 8) (hadj : (sharedTriangleGraph hY hc).Adj v w) :
    ∃a : Fin 8,a≠z ∧ ContactAdj Y c v a ∧ ContactAdj Y c w a ∧
      0 < faceCornerCount (boundaryArray Y c hY hc 3) a := by
  obtain ⟨q,rfl,hf,hr⟩ := hadj
  let d : ContactDart Y c := ⟨v,q⟩
  let F := contactFaceNext Y c hY hc
  have build (d : ContactDart Y c) (hd : contactTriangleFlag hY hc d=true) :
      ContactAdj Y c d.1 (F d).2.val ∧ ContactAdj Y c d.2.val (F d).2.val ∧
        0 < faceCornerCount (boundaryArray Y c hY hc 3) (F d).2.val := by
    refine ⟨⟨(contactFaceNext_no_backtrack Y c hY hc hirr d).symm,
      contactTriangleFlag_closing_contact hY hc hirr d hd⟩,
      ⟨(F d).2.property.1.symm,(F d).2.property.2⟩,?_⟩
    apply contactTriangleFlag_incidence_pos hY hc (F (F d))
    rw [contactTriangleFlag_next,contactTriangleFlag_next]
    exact hd
  by_cases hz : (F d).2.val=z
  · refine ⟨(F (contactReverse Y c d)).2.val,?_,?_,?_,?_⟩
    · intro he
      exact sharedTriangle_thirds_distinct hY hc hirr d hf hr (hz.trans he.symm)
    · exact (build (contactReverse Y c d) hr).2.1
    · exact (build (contactReverse Y c d) hr).1
    · exact (build (contactReverse Y c d) hr).2.2
  · exact ⟨(F d).2.val,hz,(build d hf).1,(build d hf).2.1,(build d hf).2.2⟩

#print axioms sharedTriangle_third_avoiding
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_finite_neighbors =====================
section


set_option maxHeartbeats 500000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem graph_neighbors_exhaust (G : SimpleGraph (Fin 8)) (v : Fin 8) (n : ℕ)
    (f : Fin n → Fin 8) (hf : Function.Injective f) (hd : G.degree v=n)
    (hcontact : ∀i,G.Adj v (f i)) (z : Fin 8) (hz : G.Adj v z) : ∃i,f i=z := by
  have hsub : Finset.univ.image f⊆G.neighborFinset v := by
    rintro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact (G.mem_neighborFinset _ _).mpr (hcontact i)
  have heq : Finset.univ.image f=G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [G.card_neighborFinset_eq_degree,hd,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  have hm : z∈Finset.univ.image f := heq.symm ▸ (G.mem_neighborFinset _ _).mpr hz
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
  exact ⟨i,hi⟩

theorem no_four_six_inner_products (Y : Fin 8 → Point) (c : ℝ)
    (hY : ∀i,‖Y i‖=1) (hc : 0≤c) (hcupper : c<3/10)
    (a b d e : Fin 8)
    (hab : inner ℝ (Y a) (Y b)=c) (had : inner ℝ (Y a) (Y d)=c)
    (hae : inner ℝ (Y a) (Y e)=c) (hbd : inner ℝ (Y b) (Y d)=c)
    (hbe : inner ℝ (Y b) (Y e)=c) (hde : inner ℝ (Y d) (Y e)=c) : False := by
  apply no_four_contact_clique_of_card (by simp) (fun i : Fin 4 => Y (![a,b,d,e] i)) c
    (fun i => hY _) hc (by linarith)
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try norm_num [Fin.ext_iff] at hij
  all_goals dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  all_goals first
    | exact hab | exact had | exact hae | exact hbd | exact hbe | exact hde
    | exact (real_inner_comm _ _).trans hab | exact (real_inner_comm _ _).trans had
    | exact (real_inner_comm _ _).trans hae | exact (real_inner_comm _ _).trans hbd
    | exact (real_inner_comm _ _).trans hbe | exact (real_inner_comm _ _).trans hde

#print axioms graph_neighbors_exhaust
#print axioms no_four_six_inner_products
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_shared_faces =====================
section


set_option maxHeartbeats 800000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem triFaceVertices_rotate {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f : TriFace Y c hY hc) (i : Fin 3) :
    triFaceVertices f={triFaceVertex f i,triFaceVertex f (i+1),triFaceVertex f (i+2)} := by
  apply Finset.ext
  intro z
  simp only [triFaceVertices,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    have h : ∀i j : Fin 3,j=i ∨ j=i+1 ∨ j=i+2 := by decide
    rcases h i j with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨i,rfl⟩
    · exact ⟨i+1,rfl⟩
    · exact ⟨i+2,rfl⟩

theorem triangleFlag_face_vertices {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (d : ContactDart Y c)
    (hd : contactTriangleFlag hY hc d=true) :
    ∃ f : TriFace Y c hY hc,triFaceVertices f={d.1,d.2.val,(contactFaceNext Y c hY hc d).2.val} := by
  obtain ⟨f,i,rfl⟩ := triangle_contactDart_face hY hc d hd
  refine ⟨f,?_⟩
  rw [triFaceDart_next,triFaceDart_tip,triFaceDart_tip]
  change triFaceVertices f={triFaceVertex f i,triFaceVertex f (i+1),triFaceVertex f (i+1+1)}
  rw [show i+1+1=i+2 by fin_cases i <;> decide]
  exact triFaceVertices_rotate f i

theorem sharedTriangle_face_avoiding {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (v w z : Fin 8) (hadj : (sharedTriangleGraph hY hc).Adj v w) :
    ∃a : Fin 8,∃f : TriFace Y c hY hc,a≠z ∧ ContactAdj Y c v a ∧ ContactAdj Y c w a ∧
      triFaceVertices f={v,w,a} := by
  obtain ⟨q,rfl,hf,hr⟩ := hadj
  let d : ContactDart Y c := ⟨v,q⟩
  let F := contactFaceNext Y c hY hc
  have build (d : ContactDart Y c) (hd : contactTriangleFlag hY hc d=true) :
      ContactAdj Y c d.1 (F d).2.val ∧ ContactAdj Y c d.2.val (F d).2.val :=
    ⟨⟨(contactFaceNext_no_backtrack Y c hY hc hirr d).symm,
      contactTriangleFlag_closing_contact hY hc hirr d hd⟩,
      ⟨(F d).2.property.1.symm,(F d).2.property.2⟩⟩
  by_cases hz : (F d).2.val=z
  · obtain ⟨f,hfset⟩ := triangleFlag_face_vertices hY hc (contactReverse Y c d) hr
    refine ⟨(F (contactReverse Y c d)).2.val,f,?_,(build _ hr).2,(build _ hr).1,?_⟩
    · intro he
      exact sharedTriangle_thirds_distinct hY hc hirr d hf hr (hz.trans he.symm)
    · exact hfset.trans (Finset.insert_comm _ _ _)
  · obtain ⟨f,hfset⟩ := triangleFlag_face_vertices hY hc d hf
    exact ⟨(F d).2.val,f,hz,(build d hf).1,(build d hf).2,hfset⟩

theorem sharedTriangle_face_common {Y : Fin 8 → Point} {c : ℝ}
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hirr : PackingIrreducible c Y)
    (v w z : Fin 8) (hadj : (sharedTriangleGraph hY hc).Adj v w)
    (hvz : ContactAdj Y c v z) (hwz : ContactAdj Y c w z) :
    ∃f : TriFace Y c hY hc,triFaceVertices f={v,w,z} := by
  obtain ⟨q,rfl,hf,hr⟩ := hadj
  let d : ContactDart Y c := ⟨v,q⟩
  let F := contactFaceNext Y c hY hc
  let a := (F d).2.val
  let b := (F (contactReverse Y c d)).2.val
  have hne : Y a≠Y b := fun hh => sharedTriangle_thirds_distinct hY hc hirr d hf hr (hY.2 hh)
  have hcases : z=a ∨ z=b := by
    have hvw : Y v≠Y q.val := fun hh => q.property.1 (hY.2 hh).symm
    have hh := common_contact_neighbors_exhaust (Y v) (Y a) (Y q.val) (Y b) (Y z) c
      (hY.1 _) (hY.1 _) (hY.1 _) (hY.1 _) (hY.1 _) hc.1 hvw hne
      (contactTriangleFlag_closing_contact hY hc hirr d hf) (F d).2.property.2
      (F (contactReverse Y c d)).2.property.2
      (contactTriangleFlag_closing_contact hY hc hirr (contactReverse Y c d) hr) hvz.2 hwz.2
    exact hh.imp (fun h => hY.2 h) (fun h => hY.2 h)
  rcases hcases with rfl | rfl
  · exact triangleFlag_face_vertices hY hc d hf
  · obtain ⟨f,hfset⟩ := triangleFlag_face_vertices hY hc (contactReverse Y c d) hr
    exact ⟨f,hfset.trans (Finset.insert_comm _ _ _)⟩

theorem triFace_mem_incidence_pos {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (f : TriFace Y c hY hc) (z : Fin 8) (hz : z∈triFaceVertices f) :
    0<faceCornerCount (boundaryArray Y c hY hc 3) z := by
  rw [triangle_incidence_indicator hsupport]
  apply Finset.sum_pos'
  · intro i _;split_ifs <;> omega
  · exact ⟨f,Finset.mem_univ _,by rw [if_pos hz];decide⟩

#print axioms sharedTriangle_face_avoiding
#print axioms sharedTriangle_face_common
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_face_count =====================
section


set_option maxHeartbeats 500000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem triangle_incidence_avoid_three {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hT : Fintype.card (TriFace Y c hY hc)=4)
    (f g h : TriFace Y c hY hc) (hfg : f≠g) (hfh : f≠h) (hgh : g≠h)
    (z : Fin 8) (hzf : z∉triFaceVertices f) (hzg : z∉triFaceVertices g) (hzh : z∉triFaceVertices h) :
    faceCornerCount (boundaryArray Y c hY hc 3) z≤1 := by
  have hsub : triFacesAt (Y:=Y) (c:=c) (hY:=hY) (hc:=hc) z⊆Finset.univ\{f,g,h} := by
    intro a ha
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp ha).2
    have hmem : z∈triFaceVertices a := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun he => hzf (he ▸ hmem),fun he => hzg (he ▸ hmem),fun he => hzh (he ▸ hmem)⟩
  have hh := Finset.card_le_card hsub
  rw [triFacesAt_card hsupport] at hh
  have h3 : ({f,g,h} : Finset (TriFace Y c hY hc)).card=3 := by simp [hfg,hfh,hgh]
  have h4 : (Finset.univ : Finset (TriFace Y c hY hc)).card=4 := Finset.card_univ.trans hT
  have hs := Finset.card_sdiff_of_subset (Finset.subset_univ ({f,g,h} : Finset (TriFace Y c hY hc)))
  omega

theorem triFace_ne_of_member {Y : Fin 8 → Point} {c : ℝ} {hY : IsConfiguration Y}
    {hc : c ∈ Set.Ioo (0:ℝ) 1} (f g : TriFace Y c hY hc) (z : Fin 8)
    (hf : z∈triFaceVertices f) (hg : z∉triFaceVertices g) : f≠g := fun he => hg (he ▸ hf)

#print axioms triangle_incidence_avoid_three
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_pattern_counts =====================
section


set_option maxHeartbeats 600000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem shared_pattern_degree (S : SimpleGraph (Fin 8)) (d : Fin 8 → ℕ) (p : Fin 4)
    (v : Fin 4 → Fin 8) (hinj : Function.Injective v)
    (hfull : ∀z,d z=4 ↔ ∃i,v i=z) (hends : ∀a b,S.Adj a b → d a=4 ∧ d b=4)
    (hpat : ∀i j,S.Adj (v i) (v j) ↔ fourGraphAdj (fourPatternBits p) i j) (i : Fin 4) :
    S.degree (v i)=fourGraphDegree (fourPatternBits p) i := by
  have heq : S.neighborFinset (v i)=(Finset.univ.filter (fourGraphAdj (fourPatternBits p) i)).image v := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      have hadj := (S.mem_neighborFinset _ _).mp hz
      obtain ⟨j,rfl⟩ := (hfull z).mp (hends _ _ hadj).2
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hpat i j).mp hadj⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      exact (S.mem_neighborFinset _ _).mpr ((hpat i j).mpr (Finset.mem_filter.mp hj).2)
  rw [←S.card_neighborFinset_eq_degree,heq,Finset.card_image_of_injective _ hinj]

theorem fourPattern_degrees : ∀p i : Fin 4,fourGraphDegree (fourPatternBits p) i=
    (![![1,2,1,0],![1,2,2,1],![2,2,2,0],![2,2,2,2]] : Fin 4 → Fin 4 → ℕ) p i := by
  decide +kernel

theorem four_labels_deficiency (d t : Fin 8 → ℕ) (v : Fin 4 → Fin 8)
    (hinj : Function.Injective v) (hfull : ∀z,d z=4 ↔ ∃i,v i=z) :
    (∑z : Fin 8,if d z=4 then 3-t z else 0)=∑i : Fin 4,(3-t (v i)) := by
  have hset : Finset.univ.filter (fun z => d z=4)=Finset.univ.image v := by
    apply Finset.ext
    intro z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact hfull z
  rw [←Finset.sum_filter,hset,Finset.sum_image (fun a _ b _ hab => hinj hab)]

theorem high_unused_count (d t : Fin 8 → ℕ)
    (ht : ∀z,d z=3 → t z≤1) (hk : (Finset.univ.filter (fun z => d z=3)).card=4) :
    (Finset.univ.filter (fun z => d z=3 ∧ t z=1)).card+
      (Finset.univ.filter (fun z => d z=3 ∧ t z=0)).card=4 := by
  have he (z : Fin 8) : (if d z=3 ∧ t z=1 then 1 else 0)+(if d z=3 ∧ t z=0 then 1 else 0)=
      (if d z=3 then (1:ℕ) else 0) := by
    by_cases hd : d z=3
    · have hb := ht z hd
      interval_cases htz : t z <;> simp [hd,htz]
    · simp [hd]
  have hh := congrArg (fun f : Fin 8 → ℕ => ∑z,f z) (funext he)
  simp only [Finset.sum_add_distrib] at hh
  simpa only [Finset.card_filter] using hh.trans (by simpa only [Finset.card_filter] using hk)

#print axioms shared_pattern_degree
#print axioms fourPattern_degrees
#print axioms four_labels_deficiency
#print axioms high_unused_count
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_triangle_false =====================
section


set_option maxHeartbeats 1500000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_k4_noE_triangle_false (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4)
    (v : Fin 4 → Fin 8) (hinj : Function.Injective v)
    (hfull : ∀z,Fintype.card (ContactNeighbor Y c z)=4 ↔ ∃i,v i=z)
    (hpat : ∀i j,(sharedTriangleGraph hY hc).Adj (v i) (v j) ↔ fourGraphAdj (fourPatternBits 2) i j) : False := by
  let S := sharedTriangleGraph hY hc
  let d := fun z => Fintype.card (ContactNeighbor Y c z)
  let t := faceCornerCount (boundaryArray Y c hY hc 3)
  let D := diagonalGraph hsupport
  have hs := auxiliary_graphs_shared_triangle_degrees Y c hY hc hcupper hirr hbound hne hsupport
  have ht := (rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).1
  have hv4 (i : Fin 4) : d (v i)=4 := (hfull _).mpr ⟨i,rfl⟩
  have hvne (i j : Fin 4) (h : i≠j) : v i≠v j := fun hh => h (hinj hh)
  have hn01 := hvne 0 1 (by decide)
  have hn02 := hvne 0 2 (by decide)
  have hn12 := hvne 1 2 (by decide)
  have hn30 := hvne 3 0 (by decide)
  have hn31 := hvne 3 1 (by decide)
  have hn32 := hvne 3 2 (by decide)
  have hs01 : S.Adj (v 0) (v 1) := (hpat 0 1).mpr (by decide +kernel)
  have hs12 : S.Adj (v 1) (v 2) := (hpat 1 2).mpr (by decide +kernel)
  have hs02 : S.Adj (v 0) (v 2) := (hpat 0 2).mpr (by decide +kernel)
  have h01 := sharedTriangleGraph_subgraph hY hc hs01
  have h12 := sharedTriangleGraph_subgraph hY hc hs12
  have h02 := sharedTriangleGraph_subgraph hY hc hs02
  obtain ⟨f0,hf0⟩ := sharedTriangle_face_common hY hc hirr (v 0) (v 1) (v 2) hs01 h02 h12
  obtain ⟨a,fa,ha2,h0a,h1a,hfa⟩ := sharedTriangle_face_avoiding hY hc hirr (v 0) (v 1) (v 2) hs01
  obtain ⟨b,fb,hb0,h1b,h2b,hfb⟩ := sharedTriangle_face_avoiding hY hc hirr (v 1) (v 2) (v 0) hs12
  obtain ⟨e,fe,he1,h0e,h2e,hfe⟩ := sharedTriangle_face_avoiding hY hc hirr (v 0) (v 2) (v 1) hs02
  have ha0 := h0a.1.symm
  have ha1 := h1a.1.symm
  have hb1 := h1b.1.symm
  have hb2 := h2b.1.symm
  have he0 := h0e.1.symm
  have he2 := h2e.1.symm
  have hab : a≠b := by
    intro heq
    exact no_four_six_inner_products Y c hY.1 hc.1.le hcupper (v 0) (v 1) (v 2) a
      h01.2 h02.2 h0a.2 h12.2 h1a.2 (heq.symm ▸ h2b.2)
  have hae : a≠e := by
    intro heq
    exact no_four_six_inner_products Y c hY.1 hc.1.le hcupper (v 0) (v 1) (v 2) a
      h01.2 h02.2 h0a.2 h12.2 h1a.2 (heq.symm ▸ h2e.2)
  have hbe : b≠e := by
    intro heq
    exact no_four_six_inner_products Y c hY.1 hc.1.le hcupper (v 0) (v 1) (v 2) b
      h01.2 h02.2 (heq.symm ▸ h0e.2) h12.2 h1b.2 h2b.2
  have hf0a : f0≠fa := triFace_ne_of_member f0 fa (v 2)
    (by simp [hf0]) (by simp [hfa,hn02.symm,hn12.symm,ha2.symm])
  have hf0b : f0≠fb := triFace_ne_of_member f0 fb (v 0)
    (by simp [hf0]) (by simp [hfb,hn01,hn02,hb0.symm])
  have hf0e : f0≠fe := triFace_ne_of_member f0 fe (v 1)
    (by simp [hf0]) (by simp [hfe,hn01.symm,hn12,he1.symm])
  have hfab : fa≠fb := triFace_ne_of_member fa fb (v 0)
    (by simp [hfa]) (by simp [hfb,hn01,hn02,hb0.symm])
  have hfae : fa≠fe := triFace_ne_of_member fa fe (v 1)
    (by simp [hfa]) (by simp [hfe,hn01.symm,hn12,he1.symm])
  have hfbe : fb≠fe := triFace_ne_of_member fb fe (v 1)
    (by simp [hfb]) (by simp [hfe,hn01.symm,hn12,he1.symm])
  have hT : Fintype.card (TriFace Y c hY hc)=4 := by
    have hh := (sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport).2.2.1
    rw [hk] at hh
    exact hh
  have htw : t (v 3)≤1 := by
    have hnroot : v 3∉triFaceVertices f0 := by simp [hf0,hn30,hn31,hn32]
    by_cases hwa : v 3=a
    · apply triangle_incidence_avoid_three hsupport hT f0 fb fe hf0b hf0e hfbe (v 3) hnroot
      · simp [hfb,hwa,ha1,ha2,hab]
      · simp [hfe,hwa,ha0,ha2,hae]
    · by_cases hwb : v 3=b
      · apply triangle_incidence_avoid_three hsupport hT f0 fa fe hf0a hf0e hfae (v 3) hnroot
        · simp [hfa,hwb,hb0,hb1,hab.symm]
        · simp [hfe,hwb,hb0,hb2,hbe]
      · apply triangle_incidence_avoid_three hsupport hT f0 fa fb hf0a hf0b hfab (v 3) hnroot
        · simp [hfa,hn30,hn31,hwa]
        · simp [hfb,hn31,hn32,hwb]
  have hSdeg (i : Fin 4) := shared_pattern_degree S d 2 v hinj hfull hs.2.1 hpat i
  have ht0 : t (v 0)=3 := ((hs.1 (v 0)).2.1.mp ((hSdeg 0).trans (fourPattern_degrees 2 0))).2
  have ht1 : t (v 1)=3 := ((hs.1 (v 1)).2.1.mp ((hSdeg 1).trans (fourPattern_degrees 2 1))).2
  have ht2 : t (v 2)=3 := ((hs.1 (v 2)).2.1.mp ((hSdeg 2).trans (fourPattern_degrees 2 2))).2
  have hH : (Finset.univ.filter (fun z => d z=3 ∧ t z=1)).card=3-t (v 3) := by
    have hh := auxiliary_graphs_incidence_identity Y c hY hc hcupper hirr hbound hne hsupport
    change (∑z,if d z=4 then 3-t z else 0)=_ at hh
    rw [four_labels_deficiency d t v hinj hfull] at hh
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hh
    change (3-t (v 0))+((3-t (v 1))+((3-t (v 2))+(3-t (v 3))))=(Finset.univ.filter (fun z => d z=3 ∧ t z=1)).card at hh
    rw [ht0,ht1,ht2] at hh
    omega
  have hth (z : Fin 8) (hz : d z=3) : t z≤1 := (ht z).1 hz
  have hU : (Finset.univ.filter (fun z => d z=3 ∧ t z=0)).card≤2 := by
    have hh := high_unused_count d t hth hk
    omega
  have hsub : D.neighborFinset (v 3)⊆Finset.univ.filter (fun z => d z=3 ∧ t z=0) := by
    intro z hz
    have hadj := (D.mem_neighborFinset _ _).mp hz
    have hdz : d z=3 ∨ d z=4 := by
      have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound z
        (covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport z)
      rw [←contactNeighbor_card_eq] at hh
      change Fintype.card (ContactNeighbor Y c z)=3 ∨ Fintype.card (ContactNeighbor Y c z)=4
      omega
    rcases hdz with h3 | h4
    · have hb := hth z h3
      have hnot : t z≠1 := fun heq =>
        (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport (v 3) z hadj).2.2
          ⟨hv4 3,by change t (v 3)≤2;omega,h3,heq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3,by omega⟩
    · obtain ⟨i,rfl⟩ := (hfull z).mp h4
      have hforbid (j : Fin 4) (hj : t (v j)=3) : ¬D.Adj (v 3) (v j) := fun heq =>
        (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport (v j) (v 3) (D.adj_symm heq)).1
          ⟨hv4 j,hj,hv4 3,by change t (v 3)≤2;omega⟩
      fin_cases i
      · exact (hforbid 0 ht0 hadj).elim
      · exact (hforbid 1 ht1 hadj).elim
      · exact (hforbid 2 ht2 hadj).elim
      · exact (D.irrefl hadj).elim
  have hdegree : D.degree (v 3)≤2 := by
    have hh := Finset.card_le_card hsub
    rw [D.card_neighborFinset_eq_degree] at hh
    omega
  have hh := auxiliary_graphs_diagonal_degrees Y c hY hc hcupper hirr hsupport (v 3)
  change D.degree (v 3)+t (v 3)=d (v 3) at hh
  have hv := hv4 3
  omega

#print axioms cube_k4_noE_triangle_false
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_three_path_false =====================
section


set_option maxHeartbeats 1800000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_k4_noE_three_path_false (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4)
    (v : Fin 4 → Fin 8) (hinj : Function.Injective v)
    (hfull : ∀z,Fintype.card (ContactNeighbor Y c z)=4 ↔ ∃i,v i=z)
    (hpat : ∀i j,(sharedTriangleGraph hY hc).Adj (v i) (v j) ↔ fourGraphAdj (fourPatternBits 0) i j) : False := by
  let S := sharedTriangleGraph hY hc
  let d := fun z => Fintype.card (ContactNeighbor Y c z)
  let t := faceCornerCount (boundaryArray Y c hY hc 3)
  let D := diagonalGraph hsupport
  have hs := auxiliary_graphs_shared_triangle_degrees Y c hY hc hcupper hirr hbound hne hsupport
  have ht := (rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).1
  have hd (z : Fin 8) : d z=3 ∨ d z=4 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound z
      (covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport z)
    rw [←contactNeighbor_card_eq] at hh
    change Fintype.card (ContactNeighbor Y c z)=3 ∨ Fintype.card (ContactNeighbor Y c z)=4
    omega
  have hth (z : Fin 8) (hz : d z=3) : t z≤1 := (ht z).1 hz
  have hv4 (i : Fin 4) : d (v i)=4 := (hfull _).mpr ⟨i,rfl⟩
  have hvne (i j : Fin 4) (h : i≠j) : v i≠v j := fun hh => h (hinj hh)
  have hn01 := hvne 0 1 (by decide)
  have hn02 := hvne 0 2 (by decide)
  have hn12 := hvne 1 2 (by decide)
  have hn30 := hvne 3 0 (by decide)
  have hn31 := hvne 3 1 (by decide)
  have hn32 := hvne 3 2 (by decide)
  have hs01 : S.Adj (v 0) (v 1) := (hpat 0 1).mpr (by decide +kernel)
  have hs12 : S.Adj (v 1) (v 2) := (hpat 1 2).mpr (by decide +kernel)
  have h01 := sharedTriangleGraph_subgraph hY hc hs01
  have h12 := sharedTriangleGraph_subgraph hY hc hs12
  have h02 : ContactAdj Y c (v 0) (v 2) := ⟨hn02,hs.2.2 (v 1) (v 0) (v 2) hn02 (S.adj_symm hs01) hs12⟩
  obtain ⟨f0,hf0⟩ := sharedTriangle_face_common hY hc hirr (v 0) (v 1) (v 2) hs01 h02 h12
  obtain ⟨a,fa,ha2,h0a,h1a,hfa⟩ := sharedTriangle_face_avoiding hY hc hirr (v 0) (v 1) (v 2) hs01
  obtain ⟨b,fb,hb0,h1b,h2b,hfb⟩ := sharedTriangle_face_avoiding hY hc hirr (v 1) (v 2) (v 0) hs12
  have ha0 := h0a.1.symm
  have ha1 := h1a.1.symm
  have hb1 := h1b.1.symm
  have hb2 := h2b.1.symm
  have hab : a≠b := by
    intro heq
    exact no_four_six_inner_products Y c hY.1 hc.1.le hcupper (v 0) (v 1) (v 2) a
      h01.2 h02.2 h0a.2 h12.2 h1a.2 (heq.symm ▸ h2b.2)
  have hSdeg (i : Fin 4) := (shared_pattern_degree S d 0 v hinj hfull hs.2.1 hpat i).trans (fourPattern_degrees 0 i)
  have ht1 : t (v 1)=3 := ((hs.1 (v 1)).2.1.mp (hSdeg 1)).2
  have ht3le : t (v 3)≤2 := by
    have hb : t (v 3)≤3 := (ht (v 3)).2 (hv4 3)
    have hS0 : S.degree (v 3)=0 := hSdeg 3
    have hn : t (v 3)≠3 := fun heq => by
      have hh := (hs.1 (v 3)).2.1.mpr ⟨hv4 3,heq⟩
      change S.degree (v 3)=2 at hh
      omega
    omega
  have hnotS1a : ¬S.Adj (v 1) a := by
    intro hsa
    obtain ⟨i,hi⟩ := (hfull a).mp (hs.2.1 _ _ hsa).2
    fin_cases i
    · exact ha0 hi.symm
    · exact ha1 hi.symm
    · exact ha2 hi.symm
    · have hh := (hpat 1 3).mp (hi.symm ▸ hsa)
      exact (by decide +kernel : ¬fourGraphAdj (fourPatternBits 0) 1 3) hh
  obtain ⟨z,hza,h1z,hnotS1z,hDaz⟩ := unshared_contact_opposite hY hc hcupper hirr hsupport (v 1) a h1a hnotS1a
  let f : Fin 4 → Fin 8 := ![v 0,v 2,a,b]
  have hf : Function.Injective f := by
    intro i j hh
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals dsimp [f] at hh
    all_goals first
      | exact (ha0 hh).elim | exact (ha0 hh.symm).elim
      | exact (ha2 hh).elim | exact (ha2 hh.symm).elim
      | exact (hb0 hh).elim | exact (hb0 hh.symm).elim
      | exact (hb2 hh).elim | exact (hb2 hh.symm).elim
      | exact (hab hh).elim | exact (hab hh.symm).elim
      | exact (hn02 hh).elim | exact (hn02 hh.symm).elim
  have hfc (i : Fin 4) : (actualContactGraph Y c).Adj (v 1) (f i) := by
    fin_cases i
    · exact (actualContactGraph Y c).adj_symm h01
    · exact h12
    · exact h1a
    · exact h1b
  obtain ⟨i,hi⟩ := graph_neighbors_exhaust (actualContactGraph Y c) (v 1) 4 f hf
    ((actualContactGraph_degree Y c (v 1)).trans (hv4 1)) hfc z h1z
  have hzb : z=b := by
    fin_cases i
    · exact (hnotS1z (hi ▸ S.adj_symm hs01)).elim
    · exact (hnotS1z (hi ▸ hs12)).elim
    · exact (hza hi.symm).elim
    · exact hi.symm
  have hDab : D.Adj a b := hzb ▸ hDaz
  have ha3 (hna : a≠v 3) : d a=3 := by
    rcases hd a with h3 | h4
    · exact h3
    · obtain ⟨i,hi⟩ := (hfull a).mp h4
      fin_cases i
      · exact (ha0 hi.symm).elim
      · exact (ha1 hi.symm).elim
      · exact (ha2 hi.symm).elim
      · exact (hna hi.symm).elim
  have hb3 (hnb : b≠v 3) : d b=3 := by
    rcases hd b with h3 | h4
    · exact h3
    · obtain ⟨i,hi⟩ := (hfull b).mp h4
      fin_cases i
      · exact (hb0 hi.symm).elim
      · exact (hb1 hi.symm).elim
      · exact (hb2 hi.symm).elim
      · exact (hnb hi.symm).elim
  have hta : 0<t a := triFace_mem_incidence_pos hsupport fa a (by simp [hfa])
  have htb : 0<t b := triFace_mem_incidence_pos hsupport fb b (by simp [hfb])
  have hnwa : v 3≠a := by
    intro heq
    have hdb : d b=3 := hb3 (by intro hh;exact hab (heq.symm.trans hh.symm))
    have htbone : t b=1 := by have hh:=hth b hdb;omega
    exact (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport (v 3) b (heq.symm ▸ hDab)).2.2
      ⟨hv4 3,ht3le,hdb,htbone⟩
  have hnwb : v 3≠b := by
    intro heq
    have hda : d a=3 := ha3 (by intro hh;exact hab (hh.trans heq))
    have htaone : t a=1 := by have hh:=hth a hda;omega
    exact (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport (v 3) a (heq.symm ▸ D.adj_symm hDab)).2.2
      ⟨hv4 3,ht3le,hda,htaone⟩
  have hf0a : f0≠fa := triFace_ne_of_member f0 fa (v 2)
    (by simp [hf0]) (by simp [hfa,hn02.symm,hn12.symm,ha2.symm])
  have hf0b : f0≠fb := triFace_ne_of_member f0 fb (v 0)
    (by simp [hf0]) (by simp [hfb,hn01,hn02,hb0.symm])
  have hfab : fa≠fb := triFace_ne_of_member fa fb (v 0)
    (by simp [hfa]) (by simp [hfb,hn01,hn02,hb0.symm])
  have hT : Fintype.card (TriFace Y c hY hc)=4 := by
    have hh := (sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport).2.2.1
    rw [hk] at hh
    exact hh
  have htw : t (v 3)≤1 := triangle_incidence_avoid_three hsupport hT f0 fa fb hf0a hf0b hfab (v 3)
    (by simp [hf0,hn30,hn31,hn32]) (by simp [hfa,hn30,hn31,hnwa]) (by simp [hfb,hn31,hn32,hnwb])
  have endpoint_type (j : Fin 4) (hSj : S.degree (v j)=1) : t (v j)=2 := by
    have hb : t (v j)≤3 := (ht (v j)).2 (hv4 j)
    have hh := sharedTriangleGraph_degree_four_cases hY hc (v j) (hv4 j) hb
    have hn3 : t (v j)≠3 := fun h => by have hs2:=hh.1.mpr h;change S.degree (v j)=2 at hs2;omega
    have hn1 : ¬t (v j)≤1 := fun h => by have hs0:=hh.2.2 h;change S.degree (v j)=0 at hs0;omega
    omega
  have ht0 : t (v 0)=2 := endpoint_type 0 (hSdeg 0)
  have ht2 : t (v 2)=2 := endpoint_type 2 (hSdeg 2)
  have hH : (Finset.univ.filter (fun z => d z=3 ∧ t z=1)).card=5-t (v 3) := by
    have hh := auxiliary_graphs_incidence_identity Y c hY hc hcupper hirr hbound hne hsupport
    change (∑z,if d z=4 then 3-t z else 0)=_ at hh
    rw [four_labels_deficiency d t v hinj hfull] at hh
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hh
    change (3-t (v 0))+((3-t (v 1))+((3-t (v 2))+(3-t (v 3))))=(Finset.univ.filter (fun z => d z=3 ∧ t z=1)).card at hh
    rw [ht0,ht1,ht2] at hh
    omega
  have hU : (Finset.univ.filter (fun z => d z=3 ∧ t z=0)).card=0 := by
    have hh := high_unused_count d t hth hk
    omega
  have hD1 : D.degree (v 1)=1 := (diagonalGraph_typed_degrees Y c hY hc hcupper hirr hsupport (v 1)).1 (hv4 1) ht1
  obtain ⟨w,hw⟩ := (D.degree_pos_iff_exists_adj (v 1)).mp (by omega)
  rcases hd w with h3 | h4
  · have hb := hth w h3
    have hn0 : t w≠0 := by
      intro hw0
      have hm : w∈Finset.univ.filter (fun z => d z=3 ∧ t z=0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3,hw0⟩
      have hh := Finset.card_pos.mpr ⟨w,hm⟩
      omega
    exact (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport (v 1) w hw).2.1
      ⟨hv4 1,ht1,h3,by change t w=1;omega⟩
  · obtain ⟨j,rfl⟩ := (hfull w).mp h4
    have hforbid (j : Fin 4) (hj : t (v j)≤2) : ¬D.Adj (v 1) (v j) := fun h =>
      (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport (v 1) (v j) h).1
        ⟨hv4 1,ht1,hv4 j,hj⟩
    fin_cases j
    · exact hforbid 0 (by omega) hw
    · exact D.irrefl hw
    · exact hforbid 2 (by omega) hw
    · exact hforbid 3 (by omega) hw

#print axioms cube_k4_noE_three_path_false
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_four_path_false =====================
section


set_option maxHeartbeats 1200000
noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation
attribute [local instance] Classical.propDecidable

theorem cube_k4_noE_four_path_false (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (v : Fin 4 → Fin 8) (hinj : Function.Injective v)
    (hfull : ∀z,Fintype.card (ContactNeighbor Y c z)=4 ↔ ∃i,v i=z)
    (hpat : ∀i j,(sharedTriangleGraph hY hc).Adj (v i) (v j) ↔ fourGraphAdj (fourPatternBits 1) i j) : False := by
  let S := sharedTriangleGraph hY hc
  let d := fun z => Fintype.card (ContactNeighbor Y c z)
  let t := faceCornerCount (boundaryArray Y c hY hc 3)
  have hs := auxiliary_graphs_shared_triangle_degrees Y c hY hc hcupper hirr hbound hne hsupport
  have ht := (rhombus_angles_assemble Y c hY hc hcupper hirr hbound hne hsupport).1
  have hv4 (i : Fin 4) : d (v i)=4 := (hfull _).mpr ⟨i,rfl⟩
  have hs01 : S.Adj (v 0) (v 1) := (hpat 0 1).mpr (by decide +kernel)
  have hs12 : S.Adj (v 1) (v 2) := (hpat 1 2).mpr (by decide +kernel)
  have hs23 : S.Adj (v 2) (v 3) := (hpat 2 3).mpr (by decide +kernel)
  have h01 := sharedTriangleGraph_subgraph hY hc hs01
  have h12 := sharedTriangleGraph_subgraph hY hc hs12
  have h23 := sharedTriangleGraph_subgraph hY hc hs23
  have h02 : inner ℝ (Y (v 0)) (Y (v 2))=c := hs.2.2 (v 1) (v 0) (v 2)
    (fun h => (by decide : (0:Fin 4)≠2) (hinj h)) (S.adj_symm hs01) hs12
  have h13 : inner ℝ (Y (v 1)) (Y (v 3))=c := hs.2.2 (v 2) (v 1) (v 3)
    (fun h => (by decide : (1:Fin 4)≠3) (hinj h)) (S.adj_symm hs12) hs23
  obtain ⟨a,ha2,h0a,h1a,hta⟩ := sharedTriangle_third_avoiding hY hc hirr (v 0) (v 1) (v 2) hs01
  have ha0 : a≠v 0 := h0a.1.symm
  have ha1 : a≠v 1 := h1a.1.symm
  have ha3 : a≠v 3 := by
    intro he
    exact no_four_six_inner_products Y c hY.1 hc.1.le hcupper (v 0) (v 1) (v 2) (v 3)
      h01.2 h02 (he ▸ h0a.2) h12.2 h13 h23.2
  have ha4 : d a≠4 := by
    intro hh
    obtain ⟨i,hi⟩ := (hfull a).mp hh
    fin_cases i
    · exact ha0 hi.symm
    · exact ha1 hi.symm
    · exact ha2 hi.symm
    · exact ha3 hi.symm
  have hda : d a=3 := by
    have hh := degree_degree_four Y c hY hc.1 hcupper hirr hbound a
      (covering_no_rattlers Y c hY hc hcupper hirr hbound hne hsupport a)
    rw [←contactNeighbor_card_eq] at hh
    change Fintype.card (ContactNeighbor Y c a)≠4 at ha4
    change Fintype.card (ContactNeighbor Y c a)=3
    omega
  have hta1 : t a=1 := by
    have hh := (ht a).1 hda
    change t a≤1 at hh
    change 0<t a at hta
    omega
  have hnotS1a : ¬S.Adj (v 1) a := fun h => ha4 ((hs.2.1 _ _ h).2)
  obtain ⟨z,hza,h1z,hnotS1z,hDaz⟩ := unshared_contact_opposite hY hc hcupper hirr hsupport (v 1) a h1a hnotS1a
  let f : Fin 4 → Fin 8 := ![v 0,v 2,v 3,a]
  have hf : Function.Injective f := by
    intro i j hh
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals dsimp [f] at hh
    all_goals first
      | exact (ha0 hh).elim | exact (ha0 hh.symm).elim
      | exact (ha2 hh).elim | exact (ha2 hh.symm).elim
      | exact (ha3 hh).elim | exact (ha3 hh.symm).elim
      | have hi := hinj hh;have hv := congrArg Fin.val hi;norm_num at hv
  have hfc (i : Fin 4) : (actualContactGraph Y c).Adj (v 1) (f i) := by
    fin_cases i
    · exact (actualContactGraph Y c).adj_symm h01
    · exact h12
    · exact ⟨fun h => (by decide : (1:Fin 4)≠3) (hinj h),h13⟩
    · exact h1a
  obtain ⟨i,hi⟩ := graph_neighbors_exhaust (actualContactGraph Y c) (v 1) 4 f hf
    ((actualContactGraph_degree Y c (v 1)).trans (hv4 1)) hfc z h1z
  have hz3 : z=v 3 := by
    fin_cases i
    · exact (hnotS1z (hi ▸ S.adj_symm hs01)).elim
    · exact (hnotS1z (hi ▸ hs12)).elim
    · exact hi.symm
    · exact (hza hi.symm).elim
  have hS3 : S.degree (v 3)≤1 := by
    rw [←S.card_neighborFinset_eq_degree]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hneigh (w : Fin 8) (hw : w∈S.neighborFinset (v 3)) : w=v 2 := by
      have hadj := (S.mem_neighborFinset _ _).mp hw
      obtain ⟨j,rfl⟩ := (hfull w).mp (hs.2.1 _ _ hadj).2
      have hp := (hpat 3 j).mp hadj
      have hidx : ∀j : Fin 4,fourGraphAdj (fourPatternBits 1) 3 j → j=2 := by decide +kernel
      exact congrArg v (hidx j hp)
    exact (hneigh x hx).trans (hneigh y hy).symm
  have ht3 : t (v 3)≤2 := by
    have hh := (ht (v 3)).2 (hv4 3)
    change t (v 3)≤3 at hh
    have hnot : t (v 3)≠3 := by
      intro he
      have hd2 := (hs.1 (v 3)).2.1.mpr ⟨hv4 3,he⟩
      change S.degree (v 3)=2 at hd2
      omega
    omega
  have hD : (diagonalGraph hsupport).Adj (v 3) a := (diagonalGraph hsupport).adj_symm (hz3 ▸ hDaz)
  exact (diagonalGraph_no_mixed_types Y c hY hc hcupper hirr hbound hne hsupport (v 3) a hD).2.2
    ⟨hv4 3,ht3,hda,hta1⟩

#print axioms cube_k4_noE_four_path_false
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cube_k4_noE.N_assemble =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cube_k4_noE_assemble (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4) :
    ∀z,Fintype.card (ContactNeighbor Y c z)=4 → faceCornerCount (boundaryArray Y c hY hc 3) z≠3 := by
  intro z hz ht
  obtain ⟨p,v,hinj,hfull,hpat⟩ := cube_k4_noE_s_components Y c hY hc hcupper hirr hbound hne hsupport hk ⟨z,hz,ht⟩
  fin_cases p
  · exact cube_k4_noE_three_path_false Y c hY hc hcupper hirr hbound hne hsupport hk v hinj hfull hpat
  · exact cube_k4_noE_four_path_false Y c hY hc hcupper hirr hbound hne hsupport v hinj hfull hpat
  · exact cube_k4_noE_triangle_false Y c hY hc hcupper hirr hbound hne hsupport hk v hinj hfull hpat
  · apply cube_k4_noE_four_cycle_false Y c hY hc hcupper hirr hbound hne hsupport v hinj
    intro i
    apply (hpat i (i+1)).mpr
    exact (by decide +kernel : ∀i : Fin 4,fourGraphAdj (fourPatternBits 3) i (i+1)) i

#print axioms cube_k4_noE_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_G.N_cube_k4_noE =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail
open Implementation (degreeThreeVertices)

theorem cube_k4_noE (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4) :
    ∀z,Fintype.card (ContactNeighbor Y c z)=4 → faceCornerCount (boundaryArray Y c hY hc 3) z≠3 :=
  Implementation.cube_k4_noE_assemble Y c hY hc hcupper hirr hbound hne hsupport hk

#print axioms cube_k4_noE
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_G.N_cube_k4 =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail
open Implementation (degreeThreeVertices HasSpanningCube actualContactGraph)

theorem cube_k4 (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport)
    (hk : (degreeThreeVertices Y c).card=4)
: HasSpanningCube (actualContactGraph Y c) :=
  Implementation.cube_k4_assemble Y c hY hc hcupper hirr hbound hne hsupport hk
    (cube_k4_noE Y c hY hc hcupper hirr hbound hne hsupport hk)

#print axioms cube_k4
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_GI.N_spanning_cube.N_five_cases =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem spanning_cube_five_cases (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : c ∈ Set.Ioo (0:ℝ) 1) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty)
    (hsupport : ∀ C : ContactBoundaryCycle Y c hY hc,C.StrictSupport) :
    HasSpanningCube (actualContactGraph Y c) := by
  have hk := (sphere_euler_assemble Y c hY hc hcupper hirr hbound hne hsupport).2.2.2.2
  rcases hk with h0 | h2 | h4 | h6 | h8
  · exact cube_k08_assemble Y c hY hc hcupper hirr hbound hne hsupport (Or.inr h0)
  · exact (cube_k2_impossible Y c hY hc hcupper hirr hbound hne hsupport h2).elim
  · exact Blueprint.Thomson.Tail.cube_k4 Y c hY hc hcupper hirr hbound hne hsupport h4
  · exact cube_k6_has_spanning_cube Y c hY hc hcupper hirr hbound hne hsupport h6
  · exact cube_k08_assemble Y c hY hc hcupper hirr hbound hne hsupport (Or.inl h8)

#print axioms spanning_cube_five_cases
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_spanning_cube.N_assemble =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem spanning_cube_assemble (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty) : HasSpanningCube (actualContactGraph Y c) := by
  have hc01 : c∈Set.Ioo (0:ℝ) 1 := ⟨hc,by linarith⟩
  exact spanning_cube_five_cases Y c hY hc01 hcupper hirr hbound hne
    (fun C => boundary_support_assemble C hcupper hbound hirr)

#print axioms spanning_cube_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_FI.N_contact_counts.N_baseline =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

def baselineCounts : Fin 4 → ℕ := ![2,1,2,2]

theorem contact_counts_baseline (a : ℝ) :
    (∑ k, baselineCounts k)=7 ∧
    1+(∑ k, (baselineCounts k : ℝ)*contacts a k)=0 ∧
    1+(∑ k, (baselineCounts k : ℝ)*(contacts a k)^3)=0 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hn : √(2:ℝ) ≠ 0 := by positivity
  have hinv : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  simp only [baselineCounts,contacts,Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Matrix.head_cons,Fin.sum_univ_zero,add_zero,Nat.cast_ofNat]
  refine ⟨by norm_num,by ring,?_⟩
  rw [div_eq_mul_inv,hinv]
  linear_combination -3*a*(a-1)^2*hs

#check contact_counts_baseline
#print axioms contact_counts_baseline
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_counts.N_null_vector =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

def contactDenominator (a : ℝ) (i : Fin 4) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (contacts a i-contacts a j)

def contactNullVector (a : ℝ) (i : Fin 4) : ℝ :=
  (contacts a i-(a-1))/contactDenominator a i

def contactQuartic (a : ℝ) : Polynomial ℝ := Lagrange.nodal Finset.univ (contacts a)






theorem contact_sum (a : ℝ) : (∑ i, contacts a i)=a-1 := by
  simp [contacts,Fin.sum_univ_succ]
  ring

theorem contact_injective (a : ℝ) (ha : physical a) : Function.Injective (contacts a) := by
  obtain ⟨hD,hDB,hB,hC,hCA,hA,_,_⟩ := contact_order_ordered_contacts a ha
  change -1 < -a-(1-a)/√2 at hD
  change -a-(1-a)/√2 < 2*a-1 at hDB
  change 2*a-1 < 0 at hB
  change 0 < -a+(1-a)/√2 at hC
  change -a+(1-a)/√2 < a at hCA
  change a < 1 at hA
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | (exfalso; norm_num [contacts] at h; linarith)

theorem prod_three_fin4 (f : Fin 4 → ℝ) (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∏ x ∈ ({i,j,k} : Finset (Fin 4)), f x)=f i*f j*f k := by
  rw [Finset.prod_insert (by simp [hij,hik]),Finset.prod_pair hjk]
  ring

theorem four_contact_null_vector (v : Fin 4 → ℝ) (hv : Function.Injective v) :
    let w := fun i => (v i-(∑ j, v j))/(∏ j ∈ Finset.univ.erase i, (v i-v j))
    (∑ i, w i)=0 ∧ (∑ i, w i*v i)=0 ∧ (∑ i, w i*(v i)^3)=0 := by
  have hne (i j : Fin 4) (h : i ≠ j) : v i-v j ≠ 0 := sub_ne_zero.mpr (hv.ne h)
  have h01 := hne 0 1 (by decide)
  have h02 := hne 0 2 (by decide)
  have h03 := hne 0 3 (by decide)
  have h12 := hne 1 2 (by decide)
  have h13 := hne 1 3 (by decide)
  have h23 := hne 2 3 (by decide)
  have h10 := hne 1 0 (by decide)
  have h20 := hne 2 0 (by decide)
  have h30 := hne 3 0 (by decide)
  have h21 := hne 2 1 (by decide)
  have h31 := hne 3 1 (by decide)
  have h32 := hne 3 2 (by decide)
  have e0 : Finset.univ.erase (0:Fin 4)={1,2,3} := by decide
  have e1 : Finset.univ.erase (1:Fin 4)={0,2,3} := by decide
  have e2 : Finset.univ.erase (2:Fin 4)={0,1,3} := by decide
  have e3 : Finset.univ.erase (3:Fin 4)={0,1,2} := by decide
  dsimp only
  simp only [Fin.sum_univ_four]
  simp only [e0,e1,e2,e3]
  rw [prod_three_fin4 _ 1 2 3 (by decide) (by decide) (by decide),
    prod_three_fin4 _ 0 2 3 (by decide) (by decide) (by decide),
    prod_three_fin4 _ 0 1 3 (by decide) (by decide) (by decide),
    prod_three_fin4 _ 0 1 2 (by decide) (by decide) (by decide)]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem contact_counts_null_vector (a : ℝ) (ha : physical a) :
    (∑ i, contactNullVector a i)=0 ∧
    (∑ i, contactNullVector a i*contacts a i)=0 ∧
    (∑ i, contactNullVector a i*(contacts a i)^3)=0 := by
  simpa only [contactNullVector,contactDenominator,contact_sum] using
    four_contact_null_vector (contacts a) (contact_injective a ha)

#check contact_counts_null_vector
#print axioms contact_counts_null_vector
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_counts.N_signs =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

theorem contactDenominator_entries (a : ℝ) :
    contactDenominator a 0=(contacts a 0-contacts a 1)*(contacts a 0-contacts a 2)*(contacts a 0-contacts a 3) ∧
    contactDenominator a 1=(contacts a 1-contacts a 0)*(contacts a 1-contacts a 2)*(contacts a 1-contacts a 3) ∧
    contactDenominator a 2=(contacts a 2-contacts a 0)*(contacts a 2-contacts a 1)*(contacts a 2-contacts a 3) ∧
    contactDenominator a 3=(contacts a 3-contacts a 0)*(contacts a 3-contacts a 1)*(contacts a 3-contacts a 2) := by
  have e0 : Finset.univ.erase (0:Fin 4)={1,2,3} := by decide
  have e1 : Finset.univ.erase (1:Fin 4)={0,2,3} := by decide
  have e2 : Finset.univ.erase (2:Fin 4)={0,1,3} := by decide
  have e3 : Finset.univ.erase (3:Fin 4)={0,1,2} := by decide
  simp only [contactDenominator,e0,e1,e2,e3]
  exact ⟨prod_three_fin4 _ _ _ _ (by decide) (by decide) (by decide),
    prod_three_fin4 _ _ _ _ (by decide) (by decide) (by decide),
    prod_three_fin4 _ _ _ _ (by decide) (by decide) (by decide),
    prod_three_fin4 _ _ _ _ (by decide) (by decide) (by decide)⟩

theorem contact_trace_bounds (a : ℝ) (ha : physical a) :
    contacts a 3 < a-1 ∧ a-1 < contacts a 1 := by
  have hb := packing_endpoint_bounds.1
  have ha0 : 1/4 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hr := Real.sqrt_nonneg (2:ℝ)
  have hrlo : 4/3 < √(2:ℝ) := by nlinarith
  have hn : √(2:ℝ) ≠ 0 := by positivity
  have hinv : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  have hprod := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hrlo)
  change -a-(1-a)/√2 < a-1 ∧ a-1 < 2*a-1
  rw [div_eq_mul_inv,hinv]
  constructor <;> nlinarith

theorem contactNullVector_signs (a : ℝ) (ha : physical a) :
    0 < contactNullVector a 0 ∧ 0 < contactNullVector a 1 ∧
    contactNullVector a 2 < 0 ∧ 0 < contactNullVector a 3 := by
  obtain ⟨_,hDB,hB,hC,hCA,_,_,_⟩ := contact_order_ordered_contacts a ha
  obtain ⟨hDT,hTB⟩ := contact_trace_bounds a ha
  obtain ⟨h0,h1,h2,h3⟩ := contactDenominator_entries a
  have hAB : 0 < contacts a 0-contacts a 1 := by linarith
  have hAC : 0 < contacts a 0-contacts a 2 := by linarith
  have hAD : 0 < contacts a 0-contacts a 3 := by linarith
  have hBC : contacts a 1-contacts a 2 < 0 := by linarith
  have hBD : 0 < contacts a 1-contacts a 3 := by linarith
  have hCD : 0 < contacts a 2-contacts a 3 := by linarith
  have hBA : contacts a 1-contacts a 0 < 0 := by linarith
  have hCA' : contacts a 2-contacts a 0 < 0 := by linarith
  have hCB : 0 < contacts a 2-contacts a 1 := by linarith
  have hDA : contacts a 3-contacts a 0 < 0 := by linarith
  have hDB' : contacts a 3-contacts a 1 < 0 := by linarith
  have hDC : contacts a 3-contacts a 2 < 0 := by linarith
  dsimp only [contactNullVector]
  rw [h0,h1,h2,h3]
  exact ⟨div_pos (by linarith) (mul_pos (mul_pos hAB hAC) hAD),
    div_pos (by linarith) (mul_pos (mul_pos_of_neg_of_neg hBA hBC) hBD),
    div_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hCA' hCB) hCD),
    div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hDA hDB') hDC)⟩

#print axioms contactNullVector_signs
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_counts.N_one_dimensional_kernel =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem three_odd_kernel (A B C x y z : ℝ)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hT : A+B+C ≠ 0)
    (h0 : x+y+z=0) (h1 : x*A+y*B+z*C=0) (h3 : x*A^3+y*B^3+z*C^3=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have hxprod : x*((A-B)*(A-C)*(A+B+C))=0 := by
    linear_combination h3-(B^2+B*C+C^2)*h1+B*C*(B+C)*h0
  have hx : x=0 := (mul_eq_zero.mp hxprod).resolve_right
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hAB) (sub_ne_zero.mpr hAC)) hT)
  have hyprod : y*(B-C)=0 := by rw [hx] at h1 h0; linear_combination h1-C*h0
  have hy : y=0 := (mul_eq_zero.mp hyprod).resolve_right (sub_ne_zero.mpr hBC)
  exact ⟨hx,hy,by linarith⟩

theorem contact_counts_one_dimensional_kernel (a : ℝ) (ha : physical a) (δ : Fin 4 → ℝ)
    (h0 : (∑ i, δ i)=0) (h1 : (∑ i, δ i*contacts a i)=0)
    (h3 : (∑ i, δ i*(contacts a i)^3)=0) :
    ∀ i, δ i=(δ 3/contactNullVector a 3)*contactNullVector a i := by
  let lam := δ 3/contactNullVector a 3
  let w : Fin 4 → ℝ := fun i => δ i-lam*contactNullVector a i
  obtain ⟨n0,n1,n3⟩ := contact_counts_null_vector a ha
  have hwd : w 3=0 := by
    dsimp [w,lam]
    have hn := (contactNullVector_signs a ha).2.2.2.ne'
    field_simp <;> ring
  have hw0 : (∑ i, w i)=0 := by
    simp only [w,Finset.sum_sub_distrib,← Finset.mul_sum,h0,n0,mul_zero,sub_self]
  have hw1 : (∑ i, w i*contacts a i)=0 := by
    simp only [w,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,h1,n1,mul_zero,sub_self]
  have hw3 : (∑ i, w i*(contacts a i)^3)=0 := by
    simp only [w,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,h3,n3,mul_zero,sub_self]
  obtain ⟨_,hDB,hB,hC,hCA,_,_,_⟩ := contact_order_ordered_contacts a ha
  have hsum : 0 < contacts a 0+contacts a 1+contacts a 2 := by
    have ht := (contact_trace_bounds a ha).1
    have hs := contact_sum a
    rw [Fin.sum_univ_four] at hs
    linarith
  simp only [Fin.sum_univ_four,hwd,zero_mul,add_zero] at hw0 hw1 hw3
  obtain ⟨hwA,hwB,hwC⟩ := three_odd_kernel (contacts a 0) (contacts a 1) (contacts a 2)
    (w 0) (w 1) (w 2) (by linarith) (by linarith) (by linarith) hsum.ne' hw0 hw1 hw3
  have hw : ∀ i, w i=0 := by
    intro i
    fin_cases i
    · exact hwA
    · exact hwB
    · exact hwC
    · exact hwd
  intro i
  exact sub_eq_zero.mp (hw i)

#check contact_counts_one_dimensional_kernel
#print axioms contact_counts_one_dimensional_kernel
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_counts.N_sign_integer_cases =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem contact_counts_sign_integer_cases (a : ℝ) (ha : physical a) (n : Fin 4 → ℕ)
    (hsum : (∑ i, n i)=7)
    (h1 : 1+(∑ i, (n i:ℝ)*contacts a i)=0)
    (h3 : 1+(∑ i, (n i:ℝ)*(contacts a i)^3)=0) : n=baselineCounts := by
  let δ : Fin 4 → ℝ := fun i => (n i:ℝ)-(baselineCounts i:ℝ)
  obtain ⟨b0,b1,b3⟩ := contact_counts_baseline a
  have d0 : (∑ i, δ i)=0 := by
    dsimp [δ]
    rw [Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hsum,b0]
    norm_num
  have d1 : (∑ i, δ i*contacts a i)=0 := by
    simp only [δ,sub_mul,Finset.sum_sub_distrib]
    linarith
  have d3 : (∑ i, δ i*(contacts a i)^3)=0 := by
    simp only [δ,sub_mul,Finset.sum_sub_distrib]
    linarith
  let lam := δ 3/contactNullVector a 3
  have he : ∀ i, δ i=lam*contactNullVector a i :=
    contact_counts_one_dimensional_kernel a ha δ d0 d1 d3
  obtain ⟨vA,vB,_,vD⟩ := contactNullVector_signs a ha
  have eA := he 0
  have eB := he 1
  have eD := he 3
  change (n 0:ℝ)-2=lam*contactNullVector a 0 at eA
  change (n 1:ℝ)-(↑(1:ℕ):ℝ)=lam*contactNullVector a 1 at eB
  norm_num only [Nat.cast_one] at eB
  change (n 3:ℝ)-2=lam*contactNullVector a 3 at eD
  have hlam : lam=0 := by
    rcases lt_trichotomy lam 0 with hl | hz | hl
    · have hnB : (n 1:ℝ)<1 := by linarith [mul_neg_of_neg_of_pos hl vB]
      have hnD : (n 3:ℝ)<2 := by linarith [mul_neg_of_neg_of_pos hl vD]
      have nB : n 1=0 := by
        have : n 1<1 := by exact_mod_cast hnB
        omega
      have nD : (n 3:ℝ) ≤ 1 := by
        have : n 3<2 := by exact_mod_cast hnD
        have : n 3 ≤ 1 := by omega
        exact_mod_cast this
      obtain ⟨hD,hDB,hB,hC,hCA,_,_,_⟩ := contact_order_ordered_contacts a ha
      have hA : 0 < contacts a 0 := hC.trans hCA
      have hna := mul_nonneg (show 0 ≤ (n 0:ℝ) by positivity) hA.le
      have hnc := mul_nonneg (show 0 ≤ (n 2:ℝ) by positivity) hC.le
      have hnd := mul_le_mul_of_nonpos_right nD (show contacts a 3 ≤ 0 by linarith)
      rw [Fin.sum_univ_four,nB] at h1
      norm_num only [Nat.cast_zero,zero_mul,one_mul] at h1 hnd
      linarith
    · exact hz
    · have hnA : 2 < (n 0:ℝ) := by linarith [mul_pos hl vA]
      have hnB : 1 < (n 1:ℝ) := by linarith [mul_pos hl vB]
      have hnD : 2 < (n 3:ℝ) := by linarith [mul_pos hl vD]
      have nA : 2 < n 0 := by exact_mod_cast hnA
      have nB : 1 < n 1 := by exact_mod_cast hnB
      have nD : 2 < n 3 := by exact_mod_cast hnD
      rw [Fin.sum_univ_four] at hsum
      omega
  funext i
  have hi := he i
  rw [hlam,zero_mul] at hi
  dsimp [δ] at hi
  exact_mod_cast (sub_eq_zero.mp hi)

#check contact_counts_sign_integer_cases
#print axioms contact_counts_sign_integer_cases
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_counts.N_vertex_counts =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

def contactNeighbors (a : ℝ) (Y : Fin 8 → Point) (i : Fin 8) (k : Fin 4) : Finset (Fin 8) :=
  Finset.univ.filter (fun j => j ≠ i ∧ inner ℝ (Y i) (Y j)=contacts a k)

def vertexContactCounts (a : ℝ) (Y : Fin 8 → Point) (i : Fin 8) (k : Fin 4) : ℕ :=
  (contactNeighbors a Y i k).card

theorem contact_count_partition (a : ℝ) (Y : Fin 8 → Point) (ha : physical a)
    (hc : ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) ∈ Set.range (contacts a))
    (i : Fin 8) (f : ℝ → ℝ) :
    (∑ k, (vertexContactCounts a Y i k:ℝ)*f (contacts a k))=
      ∑ j : Fin 8, if j=i then 0 else f (inner ℝ (Y i) (Y j)) := by
  have hn (k : Fin 4) : (vertexContactCounts a Y i k:ℝ)*f (contacts a k)=
      ∑ j : Fin 8, if j ≠ i ∧ inner ℝ (Y i) (Y j)=contacts a k then f (contacts a k) else 0 := by
    simp [vertexContactCounts,contactNeighbors,← Finset.sum_filter]
  simp_rw [hn]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=i
  · simp [hj]
  · obtain ⟨k,hk⟩ := hc i j (Ne.symm hj)
    rw [← hk]
    simp [hj,(contact_injective a ha).eq_iff]

theorem contact_counts_vertex_counts (a : ℝ) (Y : Fin 8 → Point) (ha : physical a)
    (hY : IsConfiguration Y) (hallowed : AllowedContacts a Y)
    (hodd : ∀ i, (∑ j, inner ℝ (Y i) (Y j))=0 ∧
      (∑ j, (inner ℝ (Y i) (Y j))^3)=0) :
    ∀ i, vertexContactCounts a Y i=baselineCounts := by
  have hc := no_antipodes_exclude a Y ha hY hallowed
  intro i
  have hsum : (∑ k, vertexContactCounts a Y i k)=7 := by
    have hp := contact_count_partition a Y ha hc i (fun _ => 1)
    simp only [mul_one] at hp
    have hi : (∑ j : Fin 8, if j=i then (0:ℝ) else 1)=7 := by
      rw [Finset.sum_ite]
      simp [Finset.filter_ne']
    rw [hi,← Nat.cast_sum] at hp
    exact_mod_cast hp
  have moment (r : ℕ) :
      1+(∑ k, (vertexContactCounts a Y i k:ℝ)*(contacts a k)^r)=
        ∑ j, (inner ℝ (Y i) (Y j))^r := by
    rw [contact_count_partition a Y ha hc i (fun x => x^r)]
    have hii : inner ℝ (Y i) (Y i)=1 := by rw [real_inner_self_eq_norm_sq,hY.1]; norm_num
    have hdiag : (∑ j : Fin 8, if j=i then (1:ℝ) else 0)=1 := by simp
    rw [← hdiag,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=i
    · simp [hj,hY.1]
    · simp [hj]
  apply contact_counts_sign_integer_cases a ha _ hsum
  · simpa using (moment 1).trans (by simpa using (hodd i).1)
  · exact (moment 3).trans (hodd i).2

#check contact_counts_vertex_counts
#print axioms contact_counts_vertex_counts
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_F.N_contact_counts =====================
section


namespace Blueprint.Thomson.Finite

theorem vertex_contact_counts (a : ℝ) (ha : physical a) :
    (∀ n : Fin 4 → ℕ, (∑ i, n i)=7 →
      1+(∑ i, (n i:ℝ)*contacts a i)=0 →
      1+(∑ i, (n i:ℝ)*(contacts a i)^3)=0 → n=baselineCounts) ∧
    (∀ Y : Fin 8 → Point, IsConfiguration Y → AllowedContacts a Y →
      (∀ i, (∑ j, inner ℝ (Y i) (Y j))=0 ∧ (∑ j, (inner ℝ (Y i) (Y j))^3)=0) →
      ∀ i, vertexContactCounts a Y i=baselineCounts) :=
  ⟨contact_counts_sign_integer_cases a ha,fun Y => contact_counts_vertex_counts a Y ha⟩

#check vertex_contact_counts
#print axioms vertex_contact_counts
end Blueprint.Thomson.Finite

end

-- ===================== AllS.Units.N_G.N_boundary_polynomials =====================
section


noncomputable section
open SquareAntiprismVerification (packingMaxInner)
namespace Blueprint.Thomson.Tail
open Implementation

theorem boundary_polynomials (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hg : productGauge Y=239/250) (hm : SquareAntiprismVerification.packingMaxInner Y≤packingHeight+33/2000) :
    ∃y : Fin 13 → ℝ,
      3620/3721≤(∑j,boundaryDiagonal j*(y j)^2) ∧ (∑j,boundaryDiagonal j*(y j)^2)≤1 ∧
      ∀e : ContactIndex,0≤boundaryContactPolynomial e y :=
  boundary_polynomials_assemble Y hY hg hm

#print axioms boundary_polynomials
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_G.N_nearest_chart =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem nearest_chart (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖=1)
    (hr : chordOrbitRadius Y < 1) :
    (∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 8)) (q : TangentCoordinates),
      q ∈ rotationSlice ∧ ‖q‖ < 1 ∧
      (∀ i, orthographicChart q i=U (Y (σ i))) ∧
      chordSquare (fun i => U (Y (σ i)))=(chordOrbitRadius Y)^2 ∧
      (chordOrbitRadius Y)^2-(chordOrbitRadius Y)^4/4 ≤ ‖q‖^2 ∧
      ‖q‖^2 ≤ (chordOrbitRadius Y)^2) ∧
    (∀ q : TangentCoordinates, ‖q‖ < 1 → ∀ i, ‖orthographicChart q i‖=1) :=
  ⟨nearest_chart_assemble Y hY hr,nearest_chart_chart_unit⟩

#check nearest_chart
#print axioms nearest_chart
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_G.N_pair_hessian =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem pair_hessian (p : ℝ) (hp : (97:ℝ)/2≤p) (q ξ : TangentCoordinates)
    (hq : ‖q‖≤contraction/p) (i j : Fin 8) (hij : i≠j) :
    pairSecond q ξ i j≤(8:ℝ)/3*(‖tangentVector ξ i‖^2+‖tangentVector ξ j‖^2) :=
  pair_hessian_assemble p hp q ξ hq i j hij

#print axioms pair_hessian
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_G.N_stationary_chart =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem stationary_chart (p a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hF : F (2*p) a=0) : Stationary p (X a) ∧
    ∀ q ξ : TangentCoordinates, ‖q‖ < 1 → Thomson.Congruent (orthographicChart q) (X a) →
      HasDerivAt (fun t : ℝ => squaredEnergy p (orthographicChart (q+t • ξ))) 0 0 :=
  stationary_chart_assemble p a ha hF

#check stationary_chart
#print axioms stationary_chart
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_G.N_minimizer_exists =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem minimizer_exists (p : ℝ) (Z : Fin 8 → Point) (hp : 0 < p)
    (hZ : IsConfiguration Z) :
    ∃ Y, IsConfiguration Y ∧ Stationary p Y ∧
      squaredEnergy p Y ≤ squaredEnergy p Z ∧
      (∀ W, IsConfiguration W → squaredEnergy p Y ≤ squaredEnergy p W) ∧
      Y ∈ separatedConfigurations (separationThreshold p Z) ∧
      IsMinOn (squaredEnergy p) (separatedConfigurations (separationThreshold p Z)) Y ∧
      (∀ i j, i ≠ j → separationThreshold p Z < squaredDistance Y i j) :=
  minimizer_exists_assemble p Z hp hZ

#check minimizer_exists
#print axioms minimizer_exists
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_G.N_trial_ceiling =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem trial_ceiling (p : ℝ) (hp : pStart≤p) :
    trialHeight p∈Set.Ioo (0:ℝ) (1/3) ∧
    tau^p*squaredEnergy p (X (trialHeight p))<ceiling ∧
    (∀ h, h∈Set.Ioo (0:ℝ) 1 → F (2*p) h=0 → tau^p*squaredEnergy p (X h)<ceiling) ∧
    (∀ Y, (∀ Z, IsConfiguration Z → squaredEnergy p Y≤ squaredEnergy p Z) →
      tau^p*squaredEnergy p Y<ceiling) := trial_ceiling_assemble p hp

#print axioms trial_ceiling
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_F.N_newton_hermite =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- The cumulative boundaries of the five repeated-node blocks. -/
def profileOffset (m : Fin 5 → ℕ) : Fin 6 → ℕ :=
  ![0, m 0, m 0+m 1, m 0+m 1+m 2, m 0+m 1+m 2+m 3,
    m 0+m 1+m 2+m 3+m 4]

/-- Label of the k-th expanded node; only k<sum m is consumed. -/
def profileLabel (m : Fin 5 → ℕ) (k : ℕ) : Fin 5 :=
  if k < profileOffset m 1 then 0 else
  if k < profileOffset m 2 then 1 else
  if k < profileOffset m 3 then 2 else
  if k < profileOffset m 4 then 3 else 4

def expandedProfileNode (z : Fin 5 → ℝ) (m : Fin 5 → ℕ) (k : ℕ) : ℝ :=
  z (profileLabel m k)

def profileHermite (z : Fin 5 → ℝ) (m : Fin 5 → ℕ) (J : ℕ → ℝ → ℝ) : Polynomial ℝ :=
  newtonHermite (expandedProfileNode z m) J (∑ i, m i)

theorem profile_total (m : Fin 5 → ℕ) :
    (∑ i, m i) = m 0+m 1+m 2+m 3+m 4 := by
  simp only [Fin.sum_univ_succ]
  change m 0+(m 1+(m 2+(m 3+(m 4+0)))) = m 0+m 1+m 2+m 3+m 4
  omega

theorem profileLabel_val (m : Fin 5 → ℕ) (k : ℕ) :
    (profileLabel m k).val = if k < profileOffset m 1 then 0 else
      if k < profileOffset m 2 then 1 else
      if k < profileOffset m 3 then 2 else
      if k < profileOffset m 4 then 3 else 4 := by
  unfold profileLabel
  split_ifs <;> rfl

theorem profileLabel_cases (m : Fin 5 → ℕ) (k : ℕ) :
    (profileLabel m k = 0 ∧ k < profileOffset m 1) ∨
    (profileLabel m k = 1 ∧ profileOffset m 1 ≤ k ∧ k < profileOffset m 2) ∨
    (profileLabel m k = 2 ∧ profileOffset m 2 ≤ k ∧ k < profileOffset m 3) ∨
    (profileLabel m k = 3 ∧ profileOffset m 3 ≤ k ∧ k < profileOffset m 4) ∨
    (profileLabel m k = 4 ∧ profileOffset m 4 ≤ k) := by
  by_cases h₀ : k < profileOffset m 1
  · exact Or.inl ⟨by rw [profileLabel, if_pos h₀], h₀⟩
  by_cases h₁ : k < profileOffset m 2
  · exact Or.inr (Or.inl ⟨by rw [profileLabel, if_neg h₀, if_pos h₁], by omega, h₁⟩)
  by_cases h₂ : k < profileOffset m 3
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [profileLabel, if_neg h₀, if_neg h₁, if_pos h₂], by omega, h₂⟩))
  by_cases h₃ : k < profileOffset m 4
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [profileLabel, if_neg h₀, if_neg h₁, if_neg h₂, if_pos h₃], by omega, h₃⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr
    ⟨by rw [profileLabel, if_neg h₀, if_neg h₁, if_neg h₂, if_neg h₃], by omega⟩)))

theorem profileLabel_monotone (m : Fin 5 → ℕ) : Monotone (profileLabel m) := by
  intro i j hij
  rcases profileLabel_cases m i with ⟨hi,hI⟩ | ⟨hi,hI⟩ | ⟨hi,hI⟩ | ⟨hi,hI⟩ | ⟨hi,hI⟩
  all_goals rcases profileLabel_cases m j with ⟨hj,hJ⟩ | ⟨hj,hJ⟩ | ⟨hj,hJ⟩ | ⟨hj,hJ⟩ | ⟨hj,hJ⟩
  all_goals rw [hi,hj]
  all_goals norm_num
  all_goals dsimp [profileOffset] at *
  all_goals omega

theorem profileLabel_fiber (m : Fin 5 → ℕ) (i : Fin 5) :
    ((Finset.range (∑ j, m j)).filter (fun k => profileLabel m k = i)) =
      Finset.Ico (profileOffset m i.castSucc) (profileOffset m i.succ) := by
  rw [profile_total]
  fin_cases i <;> ext k <;> simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  all_goals rcases profileLabel_cases m k with ⟨he,hk⟩ | ⟨he,hk⟩ | ⟨he,hk⟩ | ⟨he,hk⟩ | ⟨he,hk⟩
  all_goals rw [he]
  all_goals norm_num
  all_goals dsimp [profileOffset] at *
  all_goals omega

theorem profileLabel_fiber_card (m : Fin 5 → ℕ) (i : Fin 5) :
    ((Finset.range (∑ j, m j)).filter (fun k => profileLabel m k = i)).card = m i := by
  rw [profileLabel_fiber, Nat.card_Ico]
  fin_cases i <;> dsimp [profileOffset] <;> omega

theorem expandedProfileNode_multiplicity (z : Fin 5 → ℝ) (m : Fin 5 → ℕ)
    (hz : Function.Injective z) (i : Fin 5) :
    priorMultiplicity (expandedProfileNode z m) (∑ j, m j) (z i) = m i := by
  classical
  simp only [priorMultiplicity, expandedProfileNode, hz.eq_iff]
  exact profileLabel_fiber_card m i

theorem expandedProfileNode_grouped (z : Fin 5 → ℝ) (m : Fin 5 → ℕ)
    (hz : Function.Injective z) : GroupedPrefix (expandedProfileNode z m) (∑ i, m i) := by
  intro start k hk he j hj
  have hl : profileLabel m (start+k) = profileLabel m start := hz he
  have h₁ := profileLabel_monotone m (show start ≤ start+j by omega)
  have h₂ := profileLabel_monotone m (show start+j ≤ start+k by omega)
  have hmid : profileLabel m (start+j) = profileLabel m start :=
    le_antisymm (hl ▸ h₂) h₁
  exact congrArg z hmid

theorem profileHermite_degree (z : Fin 5 → ℝ) (m : Fin 5 → ℕ) (J : ℕ → ℝ → ℝ) :
    (profileHermite z m J).degree < (∑ i, m i) :=
  (newton_hermite_stage_invariant (expandedProfileNode z m) J (∑ i, m i)).1

theorem profileHermite_jets (z : Fin 5 → ℝ) (m : Fin 5 → ℕ) (J : ℕ → ℝ → ℝ)
    (hz : Function.Injective z) (i : Fin 5) (j : ℕ) (hj : j < m i) :
    polynomialJets (profileHermite z m J) j (z i) = J j (z i) := by
  apply (newton_hermite_stage_invariant (expandedProfileNode z m) J (∑ i, m i)).2
  rw [expandedProfileNode_multiplicity z m hz i]
  exact hj

theorem profileHermite_unique (z : Fin 5 → ℝ) (m : Fin 5 → ℕ) (J : ℕ → ℝ → ℝ)
    (hz : Function.Injective z) (P : Polynomial ℝ) (hP : P.degree < (∑ i, m i))
    (hj : ∀ i j, j < m i → polynomialJets P j (z i) = J j (z i)) :
    P = profileHermite z m J := by
  apply newton_hermite_unique 5 z m P (profileHermite z m J) hz hP (profileHermite_degree z m J)
  intro i j hji
  exact (hj i j hji).trans (profileHermite_jets z m J hz i j hji).symm

def HermiteConstructorContract : Prop :=
  ∀ (z : Fin 5 → ℝ) (m : Fin 5 → ℕ) (J : ℕ → ℝ → ℝ), Function.Injective z →
    (profileHermite z m J).degree < (∑ i, m i) ∧
    (∀ i j, j < m i → polynomialJets (profileHermite z m J) j (z i) = J j (z i)) ∧
    (∀ P : Polynomial ℝ, P.degree < (∑ i, m i) →
      (∀ i j, j < m i → polynomialJets P j (z i) = J j (z i)) → P = profileHermite z m J) ∧
    sourceNewtonPolynomial (expandedProfileNode z m) J (∑ i, m i) = profileHermite z m J ∧
    sourceNewtonHorner (expandedProfileNode z m)
      (fun i => confluentTable (expandedProfileNode z m) J i 0) (∑ i, m i) 0 = profileHermite z m J

theorem hermite_constructor : HermiteConstructorContract := by
  intro z m J hz
  exact ⟨profileHermite_degree z m J, profileHermite_jets z m J hz,
    profileHermite_unique z m J hz,
    newton_hermite_confluent_bridge (expandedProfileNode z m) J (∑ i, m i)
      (expandedProfileNode_grouped z m hz)⟩

theorem profileHermite_permute (z : Fin 5 → ℝ) (m : Fin 5 → ℕ) (J : ℕ → ℝ → ℝ)
    (hz : Function.Injective z) (e : Equiv.Perm (Fin 5)) :
    profileHermite (z ∘ e) (m ∘ e) J = profileHermite z m J := by
  have hsum : (∑ i, m (e i)) = ∑ i, m i := Equiv.sum_comp e m
  apply profileHermite_unique z m J hz
  · simpa only [Function.comp_apply, hsum] using profileHermite_degree (z ∘ e) (m ∘ e) J
  · intro i j hj
    have h := profileHermite_jets (z ∘ e) (m ∘ e) J (hz.comp e.injective) (e.symm i) j
      (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

theorem canonicalNodes_strictMono (a : ℝ) (ha : physical a) : StrictMono (canonicalNodes a) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,_⟩ := contact_order_ordered_contacts a ha
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [canonicalNodes] at * <;> linarith

theorem canonicalNodes_bounds (a : ℝ) (ha : physical a) (i : Fin 5) :
    -1 ≤ canonicalNodes a i ∧ canonicalNodes a i < 1 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,_⟩ := contact_order_ordered_contacts a ha
  fin_cases i <;> norm_num [canonicalNodes] <;> constructor <;> linarith

def hermitePolynomial (s a : ℝ) (m : Fin 5 → ℕ) : Polynomial ℝ :=
  profileHermite (canonicalNodes a) m (potentialJet s)

theorem hermitePolynomial_degree (s a : ℝ) (m : Fin 5 → ℕ) :
    (hermitePolynomial s a m).degree < (∑ i, m i) := profileHermite_degree _ _ _

theorem hermitePolynomial_jets (s a : ℝ) (m : Fin 5 → ℕ) (ha : physical a)
    (i : Fin 5) (j : ℕ) (hj : j < m i) :
    polynomialJets (hermitePolynomial s a m) j (canonicalNodes a i) =
      potentialJet s j (canonicalNodes a i) :=
  profileHermite_jets _ _ _ (canonicalNodes_strictMono a ha).injective i j hj

theorem hermitePolynomial_source_order (s a : ℝ) (m : Fin 5 → ℕ) (ha : physical a) :
    profileHermite (sourceNodes a) (m ∘ sourceNodeOrder) (potentialJet s) =
      hermitePolynomial s a m := by
  rw [sourceNodes_eq_canonical]
  exact profileHermite_permute _ _ _ (canonicalNodes_strictMono a ha).injective sourceNodeOrder

#print axioms profileHermite_permute
#print axioms canonicalNodes_strictMono
#print axioms canonicalNodes_bounds
#print axioms hermitePolynomial_jets
#print axioms hermitePolynomial_source_order
#check hermite_constructor
#print axioms hermite_constructor
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_F.N_height_upper =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite





theorem aS_physical (s : ℝ) (hs : 0 ≤ s) : physical (aS s) := by
  obtain ⟨ha,hF⟩ := aS_mem_and_root s hs
  exact height_upper_physical s (aS s) hs ha.1 ha.2 hF



#print axioms aS_physical
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_F.N_contact_interpolation =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def ContactInterpolationContract : Prop := KernelProjectorContract ∧
  (∀ a : ℝ, physical a →
    (∀ p : Poly3, (invariantProjector a p).totalDegree ≤ 4) ∧
    (∀ p : Poly3, (alternatingProjector a p).totalDegree ≤ 4) ∧
    (∀ F G : Poly3, ∀ i, (standardProjector a F G i).totalDegree ≤ 4)) ∧
  (∀ a : ℝ, ∀ F G : Poly3, ∀ (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) i,
    MvPolynomial.eval (x ∘ σ) (standardProjector a F G i) =
      MvPolynomial.eval x (standardProjector a F G (σ i)))

theorem polyLift_sigma_degree (p : Polynomial ℝ) : (polyLift p sigma).totalDegree ≤ p.natDegree := by
  unfold polyLift
  rw [Polynomial.eval₂_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  apply (polyDegree_C_mul_le _ _).trans
  apply (MvPolynomial.totalDegree_pow _ _).trans
  have h1 := Nat.mul_le_mul_left i sigma_degree
  have h2 := Finset.mem_range.mp hi
  omega

theorem scalarLagrange_natDegree {n : ℕ} (z : Fin n → ℝ) (v : Fin n → ℝ)
    (hz : Function.Injective z) : (scalarLagrange z v).natDegree ≤ n-1 := by
  by_cases hp : scalarLagrange z v=0
  · simp [hp]
  have h : (scalarLagrange z v).natDegree < n :=
    (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (scalarLagrange_degree z v hz)
  omega

theorem invariantProjector_degree (a : ℝ) (ha : physical a) (p : Poly3) :
    (invariantProjector a p).totalDegree ≤ 4 :=
  (polyLift_sigma_degree _).trans
    (scalarLagrange_natDegree _ _ (contactSigma_injective a ha))

theorem alternatingProjector_degree (a : ℝ) (ha : physical a) (p : Poly3) :
    (alternatingProjector a p).totalDegree ≤ 4 := by
  have h : (polyLift (scalarLagrange (signSigmaNodes a)
      (fun r => orbitData a p (regularOrbit r))) sigma).totalDegree ≤ 1 :=
    (polyLift_sigma_degree _).trans
      (scalarLagrange_natDegree _ _ (signSigmaNodes_injective a ha))
  exact polyDegree_mul_le _ _ 3 1 deltaPoly_degree h

theorem standardProjector_degree (a : ℝ) (ha : physical a) (F G : Poly3) (i : Fin 3) :
    (standardProjector a F G i).totalDegree ≤ 4 := by
  apply polyDegree_add_le
  · exact polyDegree_mul_le _ _ 1 3 (standardPPoly_degree i)
      ((polyLift_sigma_degree _).trans (standardFStar_degree a ha _ _))
  · exact polyDegree_mul_le _ _ 2 2 (standardQPoly_degree i)
      ((polyLift_sigma_degree _).trans (standardGStar_degree a ha _ _))








































#check ContactInterpolationContract
#print axioms ContactInterpolationContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_F.N_moment_kernels =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

/-- The actual candidate nullspace for any of the eleven source pivot keys. -/
def CandidateMomentKernelContract : Prop := ∀ a,physical a → ∀ m k : ℕ,k≤8 →
  ∀ p : Fin m,(∃ j : Fin 11,momentPivotKey j=(k,p.val)) →
    (∀ f g : MomentFreeIndex p,
      momentNullspaceColumn (fun i => momentP k i.val a) p f.val g=(if f=g then 1 else 0)) ∧
    canonicalMoment m k (X a)*momentNullspaceColumn (fun i => momentP k i.val a) p=0 ∧
    (∀ v : Fin m → ℝ,(canonicalMoment m k (X a)).mulVec v=0 ↔
      ∃ w : MomentFreeIndex p → ℝ,(momentNullspaceColumn (fun i => momentP k i.val a) p).mulVec w=v) ∧
    Function.Injective (fun w : MomentFreeIndex p → ℝ =>
      (momentNullspaceColumn (fun i => momentP k i.val a) p).mulVec w)

theorem candidate_moment_nullspace : CandidateMomentKernelContract := by
  intro a ha m k hk p hp
  obtain ⟨j,hj⟩ := hp
  have hP : momentP k p.val a≠0 := by
    have h := (moment_kernels_pivot_nonzero a ha j).2
    simpa only [show (momentPivotKey j).1=k from congrArg Prod.fst hj,
      show (momentPivotKey j).2=p.val from congrArg Prod.snd hj] using h
  have hc : 0<8*(1-a)^k*a^(k%2) := by
    obtain ⟨ha0,ha1⟩ := physical_mem_Ioo a ha
    positivity
  apply moment_kernels_nullspace_columns m (fun i => momentP k i.val a) p _ hP hc
  exact (moment_kernels_candidate_factor a ha m k hk).1








end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_F.N_rolle_multiset =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

private theorem count_ofFn_eq_fiber_card {n : ℕ} (z : Fin n → ℝ) (x : ℝ) :
    (List.ofFn z).count x=(Finset.univ.filter (fun i => z i=x)).card := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons,ih]
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_succ]
    by_cases h : z 0=x <;> simp [h,add_comm]

/-- A list-form consumer interface: count records all repeated nodes. -/
theorem rolle_multiset_list (N : ℕ) (f : ℕ → ℝ → ℝ) (l u : ℝ)
    (htower : DerivativeTowerOn f N l u) (L : List ℝ) (hlen : L.length=N+1)
    (hmono : L.SortedLE) (hmem : ∀ x ∈ L, x ∈ Set.Icc l u)
    (hjet : ∀ x ∈ L, ∀ k < L.count x, f k x=0) :
    ∃ ξ ∈ Set.Icc l u, f N ξ=0 := by
  have hz : JetZeroList f L.get := JetZeroList.of_fiber_jets L.get hmono (by
    intro i k hk
    apply hjet (L.get i) (List.get_mem _ _) k
    have hc := count_ofFn_eq_fiber_card L.get (L.get i)
    rw [List.ofFn_get] at hc
    rwa [hc])
  let z : Fin (N+1) → ℝ := fun i => L.get (Fin.cast hlen.symm i)
  apply rolle_multiset_induction N f l u htower z
  · intro i j hij
    exact hmono (show Fin.cast hlen.symm i ≤ Fin.cast hlen.symm j from hij)
  · intro i
    exact hmem _ (List.get_mem _ _)
  · intro i j hij he
    exact hz (Fin.cast hlen.symm i) (Fin.cast hlen.symm j) hij he

/-- Repeated-node Rolle, with the exact total multiplicity and all endpoint
jets represented by a multiset. No ordering assumption is required of inputs. -/
theorem rolle_multiset (N : ℕ) (f : ℕ → ℝ → ℝ) (l u : ℝ)
    (htower : DerivativeTowerOn f N l u) (Z : Multiset ℝ) (hcard : Z.card=N+1)
    (hmem : ∀ x ∈ Z, x ∈ Set.Icc l u)
    (hjet : ∀ x ∈ Z, ∀ k < Z.count x, f k x=0) :
    ∃ ξ ∈ Set.Icc l u, f N ξ=0 := by
  let L := Z.sort (· ≤ ·)
  have hlen : L.length=N+1 := by simpa [L] using hcard
  have hmono : L.SortedLE := (Multiset.pairwise_sort Z (· ≤ ·)).sortedLE
  apply rolle_multiset_list N f l u htower L hlen hmono
  · intro x hx
    exact hmem x ((Multiset.mem_sort (· ≤ ·)).mp hx)
  · intro x hx k hk
    apply hjet x ((Multiset.mem_sort (· ≤ ·)).mp hx) k
    have hc : L.count x=Z.count x := by
      rw [← Multiset.coe_count x L,Multiset.sort_eq]
    rwa [← hc]

/-- Canonical blueprint declaration, retaining the short consumer alias. -/
alias rolle_with_multiplicities := rolle_multiset

#check rolle_with_multiplicities
#print axioms rolle_with_multiplicities
#check rolle_multiset
#print axioms rolle_multiset
end Blueprint.Thomson.Finite
end
end
