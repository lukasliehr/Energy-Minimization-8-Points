import AllS.Units.N_F.All
import Lean_Code.All
import Blueprint.All
import AllS.Units.N_GI.N_cube_k4_noE.All
import AllS.Units.N_FI.N_newton_hermite.All
import AllS.Units.N_GI.N_continuous_annulus.All
import AllS.Units.N_GI.N_weighted_two_value.All
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import AllS.Units.N_GI.N_signed_mean.All2
import AllS.Units.N_GI.N_signed_mean.All3
import AllS.Units.N_GI.N_contact_spectrum.All
import AllS.Units.N_FI.N_quotient.All

/-! Amalgamation (`tools/pilot/merge.py`) of 29 modules, in this order:
  AllS.Units.N_F.N_bpair_cases
  AllS.Units.N_FI.N_exclude_six.N_frame
  AllS.Units.N_AI.N_elementary_series.N_log_geometric
  AllS.Units.N_GI.N_boundary_infeasible.N_certificate_interface
  AllS.Units.N_GI.N_incident_bound.N_jensen_incident
  AllS.Units.N_GI.N_incident_bound.N_bi_upper
  AllS.Units.N_GI.N_incident_bound.N_noncontacts
  AllS.Units.N_GI.N_incident_bound.N_contact_terms
  AllS.Units.N_GI.N_incident_bound.N_all_incident
  AllS.Units.N_GI.N_full_hessian.N_exact_hessian
  AllS.Units.N_GI.N_full_hessian.N_positive_part
  AllS.Units.N_GI.N_full_hessian.N_negative_part
  AllS.Units.N_GI.N_full_hessian.N_strict_margin
  AllS.Units.N_GI.N_centered_quadratic.N_projected_form
  AllS.Units.N_GI.N_centered_quadratic.N_stress_rotation
  AllS.Units.N_GI.N_centered_quadratic.N_projected_identity
  AllS.Units.N_GI.N_variance_basic.N_quadratic_bridge
  AllS.Units.N_GI.N_boundary_infeasible.N_direct_certificate
  AllS.Units.N_GI.N_centered_quadratic.N_bilinear
  AllS.Units.N_GI.N_centered_quadratic.N_spectral_data
  AllS.Units.N_GI.N_centered_quadratic.N_spectral_inequalities
  AllS.Units.N_GI.N_centered_quadratic.N_synthesis_helpers
  AllS.Units.N_F.N_quotient
  AllS.Units.N_FI.N_exclude_six.N_type_coordinates
  AllS.Units.N_FI.N_exclude_six.N_linear_tensor_reduction
  AllS.Units.N_FI.N_exclude_six.N_cubic_tensor_reduction
  AllS.Units.N_FI.N_exclude_six.N_forbidden_inner
  AllS.Units.N_FI.N_exclude_six.N_realization
  AllS.Units.N_FI.N_exclude_six.N_exclude
-/

-- ===================== AllS.Units.N_F.N_bpair_cases =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem bpair_two_integer_patterns {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h3 : oddMoment 3 Y=0) (r t : Fin 8) (hrt : r ≠ t)
    (hB : inner ℝ (Y r) (Y t)=contacts a 1) :
    (bpairCounts a Y r t 0 1=0 ∧ bpairCounts a Y r t 0 2=0 ∧ bpairCounts a Y r t 1 2=2) ∨
    (bpairCounts a Y r t 0 1=1 ∧ bpairCounts a Y r t 0 2=1 ∧ bpairCounts a Y r t 1 2=1) := by
  obtain ⟨_,_,_,_,_,_,hij,hik,hjk⟩ := bpair_contact_matrix_symmetric h h3 r t hrt hB
  obtain ⟨_,hW,hUV,hc⟩ := bpair_cases_cubic_equation h h3 r t hrt hB
  obtain ⟨_,he0,he1⟩ := bpair_cases_eta_interval a h.physical
  apply bpair_cases_enumeration _ _ _ (bpairEta a) hij hik hjk he0 he1
  unfold bpairEta
  field_simp [hW.ne']
  linear_combination hc-(bpairCounts a Y r t 0 2:ℝ)*hUV

#check bpair_two_integer_patterns
#print axioms bpair_two_integer_patterns
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_exclude_six.N_frame =====================
section


noncomputable section
open Real
open SquareAntiprismVerification (crossVec crossVec_inner_left crossVec_inner_right crossVec_norm_sq)
namespace Blueprint.Thomson.Finite

def bpairE (a : ℝ) (x z : Point) : Point := (2*√a)⁻¹ • (x+z)
def bpairF (a : ℝ) (x z : Point) : Point := (2*√(1-a))⁻¹ • (x-z)
def bpairG (a : ℝ) (x z : Point) : Point := crossVec (bpairE a x z) (bpairF a x z)
def bpairFrame (a : ℝ) (x z : Point) : Fin 3 → Point := ![bpairE a x z,bpairF a x z,bpairG a x z]

theorem bpair_frame_norms (a : ℝ) (x z : Point) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : ‖x‖=1) (hz : ‖z‖=1) (hB : inner ℝ x z=2*a-1) :
    ‖bpairE a x z‖=1 ∧ ‖bpairF a x z‖=1 ∧ inner ℝ (bpairE a x z) (bpairF a x z)=0 := by
  have hsa := Real.sq_sqrt ha0.le
  have hsb := Real.sq_sqrt (show 0 ≤ 1-a by linarith)
  have hna : ‖x+z‖=2*√a := by
    have h := norm_add_sq_real x z
    rw [hx,hz,hB] at h
    nlinarith [norm_nonneg (x+z),Real.sqrt_nonneg a]
  have hnb : ‖x-z‖=2*√(1-a) := by
    have h := norm_sub_sq_real x z
    rw [hx,hz,hB] at h
    nlinarith [norm_nonneg (x-z),Real.sqrt_nonneg (1-a)]
  have hi : inner ℝ (x+z) (x-z)=0 := by
    simp only [inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq,hx,hz]
    rw [real_inner_comm z x]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [bpairE,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hna]
    exact inv_mul_cancel₀ (by positivity)
  · rw [bpairF,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hnb]
    exact inv_mul_cancel₀ (by positivity)
  · simp only [bpairE,bpairF,inner_smul_left,inner_smul_right,
      starRingEnd_apply,star_trivial,hi,mul_zero]

theorem bpairFrame_orthonormal (a : ℝ) (x z : Point) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : ‖x‖=1) (hz : ‖z‖=1) (hB : inner ℝ x z=2*a-1) :
    Orthonormal ℝ (bpairFrame a x z) := by
  obtain ⟨he,hf,hef⟩ := bpair_frame_norms a x z ha0 ha1 hx hz hB
  have hge : inner ℝ (bpairG a x z) (bpairE a x z)=0 := crossVec_inner_left _ _
  have hgf : inner ℝ (bpairG a x z) (bpairF a x z)=0 := crossVec_inner_right _ _
  have hg : ‖bpairG a x z‖=1 := by
    have h := crossVec_norm_sq (bpairE a x z) (bpairF a x z)
    rw [he,hf,hef] at h
    change ‖bpairG a x z‖^2 = _ at h
    nlinarith [norm_nonneg (bpairG a x z)]
  have hfe : inner ℝ (bpairF a x z) (bpairE a x z)=0 := by rw [real_inner_comm]; exact hef
  have heg : inner ℝ (bpairE a x z) (bpairG a x z)=0 := by rw [real_inner_comm]; exact hge
  have hfg : inner ℝ (bpairF a x z) (bpairG a x z)=0 := by rw [real_inner_comm]; exact hgf
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bpairFrame,Fin.ext_iff,he,hf,hg,hef,hfe,hge,heg,hgf,hfg]

def bpairOrthonormalBasis (a : ℝ) (x z : Point) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : ‖x‖=1) (hz : ‖z‖=1) (hB : inner ℝ x z=2*a-1) : OrthonormalBasis (Fin 3) ℝ Point :=
  let hon := bpairFrame_orthonormal a x z ha0 ha1 hx hz hB
  let b := basisOfOrthonormalOfCardEqFinrank hon (by simp [Point])
  b.toOrthonormalBasis (by simpa [b] using hon)

theorem bpairOrthonormalBasis_coe (a : ℝ) (x z : Point) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : ‖x‖=1) (hz : ‖z‖=1) (hB : inner ℝ x z=2*a-1) :
    (bpairOrthonormalBasis a x z ha0 ha1 hx hz hB : Fin 3 → Point)=bpairFrame a x z := by
  simp [bpairOrthonormalBasis]

theorem exclude_six_frame (a : ℝ) (x z : Point) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : ‖x‖=1) (hz : ‖z‖=1) (hB : inner ℝ x z=2*a-1) :
    Orthonormal ℝ (bpairFrame a x z) ∧
    ∀ w : Point, w=inner ℝ (bpairE a x z) w • bpairE a x z+
      inner ℝ (bpairF a x z) w • bpairF a x z+inner ℝ (bpairG a x z) w • bpairG a x z := by
  refine ⟨bpairFrame_orthonormal a x z ha0 ha1 hx hz hB,?_⟩
  intro w
  have he := (bpairOrthonormalBasis a x z ha0 ha1 hx hz hB).sum_repr' w
  rw [bpairOrthonormalBasis_coe] at he
  simpa [bpairFrame,Fin.sum_univ_succ,add_assoc] using he.symm

#check exclude_six_frame
#print axioms exclude_six_frame
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_AI.N_elementary_series.N_log_geometric =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.CAP
def logOddPartial (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, x^(2*k+1)/((2*k+1:ℕ):ℝ)
def LogGeometricStatement : Prop :=
  ∀ (x : ℝ) (n : ℕ), 0≤x → x<1 →
    2*logOddPartial (n+1) x ≤ Real.log ((1+x)/(1-x)) ∧
    Real.log ((1+x)/(1-x)) ≤ 2*logOddPartial (n+1) x +
      2*x^(2*n+3)/(((2*n+3:ℕ):ℝ)*(1-x^2))
theorem logHalf_remainder_upper (x : ℝ) (n : ℕ) (hx0 : 0≤x) (hx1 : x<1) :
    1/2*Real.log ((1+x)/(1-x)) ≤ logOddPartial n x +
      x^(2*n+1)/(((2*n+1:ℕ):ℝ)*(1-x^2)) := by
  let F : ℝ→ℝ := fun y => 1/2*Real.log ((1+y)/(1-y)) - logOddPartial n y
  let G : ℝ→ℝ := fun y => y^(2*n+1)/(((2*n+1:ℕ):ℝ)*(1-x^2)) - F y
  have hd : 0<1-x^2 := by nlinarith
  have hk : (0:ℝ)<((2*n+1:ℕ):ℝ) := by positivity
  have hF (y : ℝ) (hy : y∈Set.Icc 0 x) :
      HasDerivAt F ((y^2)^n/(1-y^2)) y := by
    simpa [F, logOddPartial, Nat.cast_add, Nat.cast_mul] using
      Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n
        (by linarith [hy.1]) (by linarith [hy.2])
  have hG (y : ℝ) (hy : y∈Set.Icc 0 x) :
      HasDerivAt G (y^(2*n)/(1-x^2) - (y^2)^n/(1-y^2)) y := by
    have hp : HasDerivAt
        (fun t : ℝ => t^(2*n+1)/(((2*n+1:ℕ):ℝ)*(1-x^2)))
        (y^(2*n)/(1-x^2)) y := by
      have hraw := ((hasDerivAt_id y).pow (2*n+1)).div_const
        (((2*n+1:ℕ):ℝ)*(1-x^2))
      simpa only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one,
        mul_div_mul_left _ _ (ne_of_gt hk)] using hraw
    exact hp.sub (hF y hy)
  have hmono : MonotoneOn G (Set.Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun y hy => (hG y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hG y (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    simp only [interior_Icc, Set.mem_Ioo] at hy
    apply sub_nonneg.mpr
    rw [←pow_mul]
    apply div_le_div_of_nonneg_left (pow_nonneg hy.1.le _) hd
    nlinarith
  have h := hmono ⟨le_rfl,hx0⟩ ⟨hx0,le_rfl⟩ hx0
  have hzero : G 0 = 0 := by simp [G, F, logOddPartial]
  rw [hzero] at h
  dsimp [G, F] at h
  linarith

theorem elementary_series_log_geometric : LogGeometricStatement := by
  intro x n hx0 hx1
  have hl : logOddPartial (n+1) x ≤ 1/2*Real.log ((1+x)/(1-x)) := by
    simpa [logOddPartial, Nat.cast_add, Nat.cast_mul] using
      Real.sum_range_le_log_div hx0 hx1 (n+1)
  have hu := logHalf_remainder_upper x (n+1) hx0 hx1
  have heq : 2*(n+1)+1=2*n+3 := by omega
  rw [heq] at hu
  constructor
  · linarith
  · have hu' : Real.log ((1+x)/(1-x)) ≤ 2*logOddPartial (n+1) x +
        2*(x^(2*n+3)/(((2*n+3:ℕ):ℝ)*(1-x^2))) := by linarith
    convert hu' using 1 <;> ring
#check elementary_series_log_geometric
#print LogGeometricStatement
#print axioms elementary_series_log_geometric
#print axioms logHalf_remainder_upper
end Blueprint.CAP
end
end

-- ===================== AllS.Units.N_GI.N_boundary_infeasible.N_certificate_interface =====================
section


noncomputable section
open SquareAntiprismVerification (packingMaxInner)
namespace Blueprint.Thomson.Tail.Implementation

/-- The exact residual-corrected boundary certificate must prove this proposition.
This definition is not an assumed certificate or an axiom. -/
def BoundarySOSInfeasible : Prop :=
  ¬∃y : Fin 13 → ℝ,
    3620/3721≤(∑j,boundaryDiagonal j*(y j)^2) ∧ (∑j,boundaryDiagonal j*(y j)^2)≤1 ∧
    ∀e : ContactIndex,0≤boundaryContactPolynomial e y

theorem boundary_infeasible_of_checked_polynomials (hcap : BoundarySOSInfeasible) :
    ¬∃Y,Y∈{Z : Fin 8 → Point | ∀i,‖Z i‖=1} ∧ productGauge Y=239/250 ∧
      packingMaxInner Y≤packingHeight+33/2000 := by
  rintro ⟨Y,hY,hg,hm⟩
  exact hcap (boundary_polynomials Y hY hg hm)

theorem productBoundarySpec_of_checked_polynomials (hcap : BoundarySOSInfeasible) : ProductBoundarySpec := by
  intro Y hY hb hex
  obtain ⟨U,σ,he,hmax⟩ := hex
  obtain ⟨_,_,_,_,_,_,⟨V,τ,hatt,_⟩,_⟩ := product_gauge_assemble Y hY
  have hlo : productObjective Y U σ≤productGauge Y :=
    gaugeProduct_le_productGauge Y (U.toLinearIsometry.toContinuousLinearMap,σ)
      ⟨U.norm_map,Set.mem_univ _⟩
  have hhi : productGauge Y≤productObjective Y U σ := by rw [hatt]; exact hmax V τ
  have hg : productGauge Y=239/250 := (le_antisymm hhi hlo).trans he
  have hm : packingMaxInner Y≤packingHeight+33/2000 := by
    apply (SquareAntiprismVerification.packingMaxInner_le_iff Y _).mpr
    intro i j hij
    have h := hb i j hij
    dsimp [gap] at h
    linarith
  exact boundary_infeasible_of_checked_polynomials hcap ⟨Y,hY,hg,hm⟩

#print axioms productBoundarySpec_of_checked_polynomials
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_incident_bound.N_jensen_incident =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def contactIncident (i : Fin 8) : Finset ContactIndex :=
  Finset.univ.filter (fun e=>e.1=i ∨ contactNext e=i)
def contactBi (p : ℝ) (q : TangentCoordinates) (i : Fin 8) : ℝ :=
  ∑ e∈contactIncident i, exp (-contactScaledLinear p q e)

theorem contact_exp_balanced (p : ℝ) (q : TangentCoordinates) (e : ContactIndex) :
    exp (-contactScaledLinear p q e)=balancedLambda*contactWeight e*exp (-contactLinearBalancedX p q e) := by
  have h := balancedZ_exponential e
  have he : -contactLinearBalancedX p q e=balancedZ e+(-contactScaledLinear p q e) := by
    dsimp [contactLinearBalancedX]
    ring
  rw [he,Real.exp_add]
  calc
    _ = (balancedLambda*contactWeight e*exp (balancedZ e))*exp (-contactScaledLinear p q e) := by rw [h]; ring
    _ = _ := by ring

theorem contactSubset_jensen (p : ℝ) (q : TangentCoordinates) (s : Finset ContactIndex)
    (hW : 0<∑ e∈s, contactWeight e) :
    balancedLambda*(∑ e∈s, contactWeight e)*
      exp ((∑ e∈s, contactWeight e*(-contactLinearBalancedX p q e))/(∑ e∈s, contactWeight e)) ≤
        ∑ e∈s, exp (-contactScaledLinear p q e) := by
  have h := mul_le_mul_of_nonneg_left
    (finite_weighted_exp_jensen s contactWeight (fun e=>-contactLinearBalancedX p q e)
      (fun e _=>(contactWeight_pos e).le) hW) (show 0≤balancedLambda from (Real.exp_pos _).le)
  calc
    _ ≤ balancedLambda*(∑ e∈s, contactWeight e*exp (-contactLinearBalancedX p q e)) := by simpa [mul_assoc] using h
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simpa [mul_assoc] using (contact_exp_balanced p q e).symm

theorem contactIncident_weight (i : Fin 8) :
    (∑ e∈contactIncident i, contactWeight e)=contactTotalWeight/4 := by
  simpa [contactIncident,Finset.sum_filter] using contactWeight_incident i

theorem contactIncident_complement_weight (i : Fin 8) :
    (∑ e∈(contactIncident i)ᶜ, contactWeight e)=3*contactTotalWeight/4 := by
  have h := Finset.sum_compl_add_sum (contactIncident i) contactWeight
  rw [contactIncident_weight,contactWeight_sum] at h
  linarith

theorem contactBi_complement (p : ℝ) (q : TangentCoordinates) (i : Fin 8) :
    (∑ e∈(contactIncident i)ᶜ, exp (-contactScaledLinear p q e))=contactJ p q-contactBi p q i := by
  have h := Finset.sum_compl_add_sum (contactIncident i) (fun e=>exp (-contactScaledLinear p q e))
  change (∑ e∈(contactIncident i)ᶜ, exp (-contactScaledLinear p q e))+contactBi p q i=contactJ p q at h
  linarith

theorem incident_bound_jensen_incident (p : ℝ) (q : TangentCoordinates) (i : Fin 8) :
    (27:ℝ)/256*(balancedLambda*contactTotalWeight)^4≤contactBi p q i*(contactJ p q-contactBi p q i)^3 := by
  let m : ℝ := ∑ e∈contactIncident i, contactWeight e*contactLinearBalancedX p q e
  have hi := contactSubset_jensen p q (contactIncident i) (by rw [contactIncident_weight]; exact div_pos contactTotalWeight_pos (by norm_num))
  have hc := contactSubset_jensen p q (contactIncident i)ᶜ (by
    rw [contactIncident_complement_weight]
    exact div_pos (mul_pos (by norm_num) contactTotalWeight_pos) (by norm_num))
  have hmeanI : (∑ e∈contactIncident i, contactWeight e*(-contactLinearBalancedX p q e))=-m := by
    simp [m,mul_neg,Finset.sum_neg_distrib]
  have hmeanC : (∑ e∈(contactIncident i)ᶜ, contactWeight e*(-contactLinearBalancedX p q e))=m := by
    have h := Finset.sum_compl_add_sum (contactIncident i) (fun e=>contactWeight e*contactLinearBalancedX p q e)
    rw [contactLinearBalancedX_mean] at h
    simp only [mul_neg,Finset.sum_neg_distrib]
    change _+m=0 at h
    linarith
  rw [contactIncident_weight,hmeanI] at hi
  change balancedLambda*(contactTotalWeight/4)*exp (-m/(contactTotalWeight/4))≤contactBi p q i at hi
  rw [contactIncident_complement_weight,hmeanC,contactBi_complement] at hc
  have hA : 0≤balancedLambda*(contactTotalWeight/4)*exp (-m/(contactTotalWeight/4)) := by
    have := contactTotalWeight_pos
    dsimp [balancedLambda]
    positivity
  have hB : 0≤balancedLambda*(3*contactTotalWeight/4)*exp (m/(3*contactTotalWeight/4)) := by
    have := contactTotalWeight_pos
    dsimp [balancedLambda]
    positivity
  have hm := mul_le_mul hi (pow_le_pow_left₀ hB hc 3) (pow_nonneg hB 3) (hA.trans hi)
  have hexp : exp (-m/(contactTotalWeight/4))*(exp (m/(3*contactTotalWeight/4)))^3=1 := by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    norm_num only [Nat.cast_ofNat]
    have he : -m/(contactTotalWeight/4)+(3:ℝ)*(m/(3*contactTotalWeight/4))=0 := by ring
    rw [he,Real.exp_zero]
  have hident : (balancedLambda*(contactTotalWeight/4)*exp (-m/(contactTotalWeight/4)))*
      (balancedLambda*(3*contactTotalWeight/4)*exp (m/(3*contactTotalWeight/4)))^3=
        (27:ℝ)/256*(balancedLambda*contactTotalWeight)^4 := by
    calc
      _ = ((27:ℝ)/256*(balancedLambda*contactTotalWeight)^4)*
          (exp (-m/(contactTotalWeight/4))*(exp (m/(3*contactTotalWeight/4)))^3) := by ring
      _ = _ := by rw [hexp,mul_one]
  rwa [hident] at hm

#print axioms incident_bound_jensen_incident
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_incident_bound.N_bi_upper =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem contactIncident_card : ∀ i : Fin 8, (contactIncident i).card=4 := by decide

theorem contactBi_pos_and_lt (p : ℝ) (q : TangentCoordinates) (i : Fin 8) :
    0<contactBi p q i ∧ contactBi p q i<contactJ p q := by
  have hI : (contactIncident i).Nonempty := Finset.card_pos.mp (by rw [contactIncident_card]; norm_num)
  have hC : (contactIncident i)ᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl,contactIncident_card]
    decide)
  have hc := Finset.sum_pos (fun e (_ : e∈(contactIncident i)ᶜ)=>Real.exp_pos (-contactScaledLinear p q e)) hC
  rw [contactBi_complement] at hc
  exact ⟨Finset.sum_pos (fun e _=>Real.exp_pos _) hI,by linarith⟩

theorem incident_quartic_decreasing (C b B : ℝ) (hb : 0≤b) (hCb : C≤4*b)
    (hbB : b≤B) (hBC : B≤C) : B*(C-B)^3≤b*(C-b)^3 := by
  have ht : 0≤B-b := sub_nonneg.mpr hbB
  have hu : 0≤C-B := sub_nonneg.mpr hBC
  have hd : 0≤3*b-(C-B) := by linarith
  have he : b*(C-b)^3-B*(C-B)^3=
      (B-b)*((C-B)^2*(3*b-(C-B))+3*b*(C-B)*(B-b)+b*(B-b)^2) := by ring
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem incident_bound_bi_upper (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (i : Fin 8) : contactBi p q i<(51:ℝ)/10 := by
  by_contra hn
  have hb : (51:ℝ)/10≤contactBi p q i := le_of_not_gt hn
  obtain ⟨hBP,hBJ⟩ := contactBi_pos_and_lt p q i
  have hJC : contactJ p q<(3917:ℝ)/250 := hq.2.2.trans_lt (tail_Cstar_upper p hp).2
  have hBC := hBJ.trans hJC
  have hpow := pow_le_pow_left₀ (show 0≤contactJ p q-contactBi p q i by linarith)
    (show contactJ p q-contactBi p q i≤(3917:ℝ)/250-contactBi p q i by linarith) 3
  have hupper := mul_le_mul_of_nonneg_left hpow hBP.le
  have hdec := incident_quartic_decreasing ((3917:ℝ)/250) ((51:ℝ)/10) (contactBi p q i)
    (by norm_num) (by norm_num) hb hBC.le
  have hCmin := tail_Cmin_constants.1
  have hlower := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤15457/1000) hCmin.le 4) (by norm_num : (0:ℝ)≤27/256)
  have h := hlower.trans ((incident_bound_jensen_incident p q i).trans (hupper.trans hdec))
  norm_num at h

#print axioms incident_bound_bi_upper
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_incident_bound.N_noncontacts =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def noncontactNeighbors (i : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter (fun j=>i≠j ∧ ¬IsCyclicContact i j)

theorem noncontactNeighbors_card : ∀ i : Fin 8, (noncontactNeighbors i).card=3 := by decide

theorem chart_squaredDistance_error (q : TangentCoordinates) (hq : ‖q‖<1)
    (i j : Fin 8) (hij : i≠j) :
    |squaredDistance (orthographicChart q) i j-squaredDistance packingReference i j|≤4*‖q‖ := by
  have hinner : inner ℝ (orthographicChart q i) (orthographicChart q j)-inner ℝ (packingReference i) (packingReference j)=
      inner ℝ (orthographicChart q i-packingReference i) (orthographicChart q j)+
        inner ℝ (packingReference i) (orthographicChart q j-packingReference j) := by
    simp only [inner_sub_left,inner_sub_right]
    ring
  have hi := abs_real_inner_le_norm (orthographicChart q i-packingReference i) (orthographicChart q j)
  have hj := abs_real_inner_le_norm (packingReference i) (orthographicChart q j-packingReference j)
  rw [nearest_chart_chart_unit q hq j,mul_one] at hi
  rw [packingReference_norm,one_mul] at hj
  have ht := (abs_add_le _ _).trans (add_le_add hi hj)
  rw [←hinner] at ht
  have he : squaredDistance (orthographicChart q) i j-squaredDistance packingReference i j=
      -2*(inner ℝ (orthographicChart q i) (orthographicChart q j)-inner ℝ (packingReference i) (packingReference j)) := by
    simp only [squaredDistance,norm_sub_sq_real,nearest_chart_chart_unit q hq,
      packingReference_norm]
    ring
  rw [he,abs_mul]
  norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hp := chart_deviation_pair_le q hq i j hij
  nlinarith

theorem packing_noncontact_distance (i j : Fin 8) (hij : i≠j) (hnc : ¬IsCyclicContact i j) :
    2*tau≤ squaredDistance packingReference i j := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact constants_pair_table.2.2.2.2 (i,j) (Finset.mem_sdiff.mpr
      ⟨(mem_unorderedPairs i j).mpr h,fun hmem=>hnc ((cyclicContactPairs_mem i j).mp hmem).2⟩)
  · rw [squaredDistance_symm]
    have hnc' : ¬IsCyclicContact j i := by
      simpa only [IsCyclicContact,or_assoc,or_left_comm,or_comm] using hnc
    exact constants_pair_table.2.2.2.2 (j,i) (Finset.mem_sdiff.mpr
      ⟨(mem_unorderedPairs j i).mpr h,fun hmem=>hnc' ((cyclicContactPairs_mem j i).mp hmem).2⟩)

theorem tail_radius_small_noncontact (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : ‖q‖≤contraction/p) : 4*‖q‖<tau/2 := by
  have hp0 : 0<p := by linarith
  obtain ⟨_,_,htl,_,_,_,_,_⟩ := tail_geometric_constants
  have hprod : ((147759:ℝ)/10^5)*(97/2)≤tau*p :=
    mul_le_mul htl.le hp (by norm_num) tau_pos.le
  have hr : contraction/p<tau/8 := by
    apply (div_lt_iff₀ hp0).mpr
    dsimp [contraction]
    nlinarith
  linarith [hq.trans_lt hr]

theorem noncontact_distance_lower (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (i j : Fin 8) (hij : i≠j) (hnc : ¬IsCyclicContact i j) :
    2*tau-4*‖q‖≤ squaredDistance (orthographicChart q) i j ∧
      (3/2)*tau<squaredDistance (orthographicChart q) i j := by
  have hq1 : ‖q‖<1 := by linarith [tail_small_radius p hp q hq.2.1]
  have h := (abs_le.mp (chart_squaredDistance_error q hq1 i j hij)).1
  have hP := packing_noncontact_distance i j hij hnc
  have hr := tail_radius_small_noncontact p hp q hq.2.1
  constructor <;> linarith

theorem noncontact_normalized_bound (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (i j : Fin 8) (hij : i≠j) (hnc : ¬IsCyclicContact i j) :
    (tau/squaredDistance (orthographicChart q) i j)^(p+1)≤((2:ℝ)/3)^(p+1) := by
  have h := (noncontact_distance_lower p hp q hq i j hij hnc).2
  have hd : 0<squaredDistance (orthographicChart q) i j := by linarith [tau_pos]
  have hr : tau/squaredDistance (orthographicChart q) i j≤(2:ℝ)/3 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  exact Real.rpow_le_rpow (div_nonneg tau_pos.le hd.le) hr (by linarith)

theorem noncontact_power_small (p : ℝ) (hp : (97:ℝ)/2≤p) :
    3*((2:ℝ)/3)^(p+1)<1/1000 := by
  have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<2/3)
    (by norm_num : (2:ℝ)/3≤1) (by linarith : (30:ℝ)≤p+1)
  norm_num [Real.rpow_natCast] at h
  linarith

theorem incident_bound_noncontacts (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) :
    (∀ i j, i≠j → ¬IsCyclicContact i j →
      2*tau-4*‖q‖≤ squaredDistance (orthographicChart q) i j ∧
        (3/2)*tau<squaredDistance (orthographicChart q) i j) ∧
    (∀ i, (∑ j∈noncontactNeighbors i, (tau/squaredDistance (orthographicChart q) i j)^(p+1))<1/1000) := by
  refine ⟨fun i j hij hnc=>noncontact_distance_lower p hp q hq i j hij hnc,?_⟩
  intro i
  have h := Finset.sum_le_sum (fun j (hj : j∈noncontactNeighbors i)=>by
    have hj' : i≠j ∧ ¬IsCyclicContact i j := (Finset.mem_filter.mp hj).2
    exact noncontact_normalized_bound p hp q hq i j hj'.1 hj'.2)
  simp only [Finset.sum_const,noncontactNeighbors_card,nsmul_eq_mul,Nat.cast_ofNat] at h
  exact h.trans_lt (noncontact_power_small p hp)

#print axioms incident_bound_noncontacts
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_incident_bound.N_contact_terms =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem contact_normalized_term_upper (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (e : ContactIndex) :
    (tau/squaredDistance (orthographicChart q) e.1 (contactNext e))^(p+1) ≤
      (exp ((3:ℝ)/25)/(1-3/p))*exp (-contactScaledLinear p q e) := by
  have hp0 : 0<p := by linarith
  have hd : 0<squaredDistance (orthographicChart q) e.1 (contactNext e) := by
    have hsep := (balanced_energy_distinct_chart q (tail_small_radius p hp q hq.2.1)).2 _ _ (contactNext_ne e)
    unfold squaredDistance
    nlinarith
  have hratio : 0<tau/squaredDistance (orthographicChart q) e.1 (contactNext e) := div_pos tau_pos hd
  have hden : 0<1-3/p := by rw [sub_pos]; exact (div_lt_one hp0).mpr (by linarith)
  have hy := (abs_lt.mp (contact_weights_linear_lower p hp q hq e).2).1
  have hynorm : -3/p<contactDelta q e.1 (contactNext e)/tau := by
    apply (div_lt_iff₀ hp0).mpr
    simp only [div_eq_mul_inv] at hy ⊢
    nlinarith
  have he : squaredDistance (orthographicChart q) e.1 (contactNext e)/tau=
      1+contactDelta q e.1 (contactNext e)/tau := by
    dsimp [contactDelta]
    field_simp [tau_pos.ne']
    <;> ring
  have hbase : 1-3/p ≤ squaredDistance (orthographicChart q) e.1 (contactNext e)/tau := by
    rw [he]
    rw [neg_div] at hynorm
    linarith
  have hinv : tau/squaredDistance (orthographicChart q) e.1 (contactNext e)≤1/(1-3/p) := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) hden hbase
    simpa only [one_div,inv_div] using h
  have hlog := (abs_lt.mp (contact_weights_log_error p hp q hq e)).1
  have hpow : (tau/squaredDistance (orthographicChart q) e.1 (contactNext e))^p≤
      exp ((3:ℝ)/25)*exp (-contactScaledLinear p q e) := by
    rw [Real.rpow_def_of_pos hratio,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div tau_pos.ne' hd.ne']
    rw [Real.log_div hd.ne' tau_pos.ne'] at hlog
    nlinarith
  rw [Real.rpow_add hratio,Real.rpow_one]
  have h := mul_le_mul hpow hinv hratio.le (by positivity)
  convert! h using 1 <;> ring

theorem incident_contact_sum_upper (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (i : Fin 8) :
    (∑ e∈contactIncident i, (tau/squaredDistance (orthographicChart q) e.1 (contactNext e))^(p+1)) <
      ((51:ℝ)/10)*exp ((3:ℝ)/25)/(1-3/p) := by
  have hp0 : 0<p := by linarith
  have hden : 0<1-3/p := by rw [sub_pos]; exact (div_lt_one hp0).mpr (by linarith)
  have h := Finset.sum_le_sum (fun e (_ : e∈contactIncident i)=>contact_normalized_term_upper p hp q hq e)
  rw [←Finset.mul_sum] at h
  change _≤(exp ((3:ℝ)/25)/(1-3/p))*contactBi p q i at h
  have hb := mul_lt_mul_of_pos_left (incident_bound_bi_upper p hp q hq i) (div_pos (Real.exp_pos ((3:ℝ)/25)) hden)
  convert! h.trans_lt hb using 1 <;> ring

theorem incident_exp_upper : exp ((3:ℝ)/25)<113/100 := by
  have h := Real.exp_bound (x := (3:ℝ)/25) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  obtain ⟨_,hU⟩ := abs_le.mp h
  linarith

theorem incident_total_scalar (p : ℝ) (hp : (97:ℝ)/2≤p) :
    ((51:ℝ)/10)*exp ((3:ℝ)/25)/(1-3/p)+1/1000<31/5 := by
  have hp0 : 0<p := by linarith
  have hquot : 3/p≤3/((97:ℝ)/2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  have hden : 0<1-3/p := by linarith
  have hu := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left incident_exp_upper.le (by norm_num : (0:ℝ)≤51/10)) hden.le
  have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤(51/10)*(113/100))
    (by norm_num : (0:ℝ)<1-3/(97/2)) (by linarith : 1-3/((97:ℝ)/2)≤1-3/p)
  have h := hu.trans hd
  norm_num at h
  linarith

#print axioms incident_contact_sum_upper
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_incident_bound.N_all_incident =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def contactNeighbors (i : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter (fun j=>i≠j ∧ IsCyclicContact i j)
def contactOther (i : Fin 8) (e : ContactIndex) : Fin 8 :=
  if e.1=i then contactNext e else e.1

theorem contactOther_combinatorics : ∀ i : Fin 8,
    (contactIncident i).image (contactOther i)=contactNeighbors i ∧
    ∀ e∈contactIncident i, ∀ f∈contactIncident i, contactOther i e=contactOther i f → e=f := by decide

theorem neighbor_partition : ∀ i : Fin 8,
    Disjoint (contactNeighbors i) (noncontactNeighbors i) ∧
      contactNeighbors i∪noncontactNeighbors i=Finset.univ.erase i := by decide

theorem contactOther_distance (Y : Fin 8→Point) (i : Fin 8) (e : ContactIndex)
    (he : e∈contactIncident i) :
    squaredDistance Y i (contactOther i e)=squaredDistance Y e.1 (contactNext e) := by
  have he' : e.1=i ∨ contactNext e=i := (Finset.mem_filter.mp he).2
  unfold contactOther
  by_cases hi : e.1=i
  · rw [if_pos hi,hi]
  · rw [if_neg hi,he'.resolve_left hi,squaredDistance_symm]

theorem incident_contact_reindex (p : ℝ) (q : TangentCoordinates) (i : Fin 8) :
    (∑ j∈contactNeighbors i, (tau/squaredDistance (orthographicChart q) i j)^(p+1))=
      ∑ e∈contactIncident i, (tau/squaredDistance (orthographicChart q) e.1 (contactNext e))^(p+1) := by
  rw [←(contactOther_combinatorics i).1,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro e he
    rw [contactOther_distance _ i e he]
  · exact (contactOther_combinatorics i).2

theorem incident_bound_all_incident (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) (i : Fin 8) :
    (∑ j∈Finset.univ.erase i, (tau/squaredDistance (orthographicChart q) i j)^(p+1))<(31:ℝ)/5 := by
  rw [←(neighbor_partition i).2,Finset.sum_union (neighbor_partition i).1,incident_contact_reindex]
  have h1 := incident_contact_sum_upper p hp q hq i
  have h2 := (incident_bound_noncontacts p hp q hq).2 i
  exact (add_lt_add h1 h2).trans (incident_total_scalar p hp)

#print axioms incident_bound_all_incident
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_full_hessian.N_exact_hessian =====================
section


noncomputable section
open Real Filter
namespace Blueprint.Thomson.Tail.Implementation

def energyFirst (p : ℝ) (q ξ : TangentCoordinates) : ℝ :=
  ∑ ij∈unorderedPairs, -p*(squaredDistance (orthographicChart q) ij.1 ij.2)^(-p-1)*pairDerivative q ij.1 ij.2 ξ

def energySecond (p : ℝ) (q ξ : TangentCoordinates) : ℝ :=
  ∑ ij∈unorderedPairs, (p*(p+1)*(squaredDistance (orthographicChart q) ij.1 ij.2)^(-p-2)*(pairDerivative q ij.1 ij.2 ξ)^2-
    p*(squaredDistance (orthographicChart q) ij.1 ij.2)^(-p-1)*pairSecond q ξ ij.1 ij.2)

theorem small_chart_distance_pos (q : TangentCoordinates) (hq : ‖q‖≤3/10) (i j : Fin 8) (hij : i≠j) :
    0<squaredDistance (orthographicChart q) i j := by
  have h := (balanced_energy_distinct_chart q hq).2 i j hij
  unfold squaredDistance
  nlinarith

theorem pair_distance_line_hasDerivAt (q ξ : TangentCoordinates) (t : ℝ) (hq : ‖q+t • ξ‖<1) (i j : Fin 8) :
    HasDerivAt (fun u : ℝ=>squaredDistance (orthographicChart (q+u • ξ)) i j)
      (pairDerivative (q+t • ξ) i j ξ) t := by
  have hline : HasDerivAt (fun u : ℝ=>q+u • ξ) ξ t := by
    simpa using ((hasDerivAt_id t).smul_const ξ).const_add q
  exact (pair_hasFDerivAt (q+t • ξ) hq i j).comp_hasDerivAt t hline

theorem energy_line_hasDerivAt (p : ℝ) (q ξ : TangentCoordinates) (t : ℝ) (hq : ‖q+t • ξ‖≤3/10) :
    HasDerivAt (fun u : ℝ=>squaredEnergy p (orthographicChart (q+u • ξ)))
      (energyFirst p (q+t • ξ) ξ) t := by
  have hterm (ij : Fin 8×Fin 8) (hij : ij∈unorderedPairs) :
      HasDerivAt (fun u : ℝ=>(squaredDistance (orthographicChart (q+u • ξ)) ij.1 ij.2)^(-p))
        (-p*(squaredDistance (orthographicChart (q+t • ξ)) ij.1 ij.2)^(-p-1)*pairDerivative (q+t • ξ) ij.1 ij.2 ξ) t := by
    have hd := small_chart_distance_pos _ hq ij.1 ij.2 (ne_of_lt ((mem_unorderedPairs _ _).mp hij))
    have h := (pair_distance_line_hasDerivAt q ξ t (by linarith) ij.1 ij.2).rpow_const (Or.inl hd.ne') (p := -p)
    convert! h using 1 <;> ring
  convert! HasDerivAt.sum hterm using 1 <;> first | rfl | (funext u; simp [squaredEnergy_pairs,energyFirst,Finset.sum_apply])

theorem energyFirst_line_hasDerivAt (p : ℝ) (q ξ : TangentCoordinates) (hq : ‖q‖≤3/10) :
    HasDerivAt (fun t : ℝ=>energyFirst p (q+t • ξ) ξ) (energySecond p q ξ) 0 := by
  have hterm (ij : Fin 8×Fin 8) (hij : ij∈unorderedPairs) :
      HasDerivAt (fun t : ℝ=>-p*(squaredDistance (orthographicChart (q+t • ξ)) ij.1 ij.2)^(-p-1)*
        pairDerivative (q+t • ξ) ij.1 ij.2 ξ)
      (p*(p+1)*(squaredDistance (orthographicChart q) ij.1 ij.2)^(-p-2)*(pairDerivative q ij.1 ij.2 ξ)^2-
        p*(squaredDistance (orthographicChart q) ij.1 ij.2)^(-p-1)*pairSecond q ξ ij.1 ij.2) 0 := by
    have hd := small_chart_distance_pos q hq ij.1 ij.2 (ne_of_lt ((mem_unorderedPairs _ _).mp hij))
    have hD : HasDerivAt (fun t : ℝ=>squaredDistance (orthographicChart (q+t • ξ)) ij.1 ij.2)
        (pairDerivative q ij.1 ij.2 ξ) 0 := by
      simpa using pair_distance_line_hasDerivAt q ξ 0 (by simpa using (show ‖q‖<1 by linarith)) ij.1 ij.2
    have hr := hD.rpow_const (Or.inl (by simpa using hd.ne')) (p := -p-1)
    have h := (hr.const_mul (-p)).mul (pairDerivative_line_hasDerivAt q ξ (by linarith) ij.1 ij.2)
    convert! h using 1
    simp only [zero_smul,add_zero]
    have he : -p-1-1=-p-2 := by ring
    rw [he]
    ring
  convert! HasDerivAt.sum hterm using 1 <;> first | rfl | (funext u; simp [energyFirst,energySecond,Finset.sum_apply])

theorem energy_line_second_derivative (p : ℝ) (q ξ : TangentCoordinates) (hq : ‖q‖<3/10) :
    HasDerivAt (deriv (fun t : ℝ=>squaredEnergy p (orthographicChart (q+t • ξ)))) (energySecond p q ξ) 0 := by
  apply (energyFirst_line_hasDerivAt p q ξ hq.le).congr_of_eventuallyEq
  have hc : ContinuousAt (fun t : ℝ=>‖q+t • ξ‖) 0 := by fun_prop
  have hh : ‖q+(0:ℝ) • ξ‖<3/10 := by simpa using hq
  filter_upwards [hc.eventually (isOpen_Iio.mem_nhds hh)] with t ht
  exact (energy_line_hasDerivAt p q ξ t ht.le).deriv

def hessianPositiveSum (p : ℝ) (q ξ : TangentCoordinates) : ℝ :=
  ∑ ij∈unorderedPairs, (tau/squaredDistance (orthographicChart q) ij.1 ij.2)^(p+2)*(pairDerivative q ij.1 ij.2 ξ)^2

def hessianNegativeSum (p : ℝ) (q ξ : TangentCoordinates) : ℝ :=
  ∑ ij∈unorderedPairs, (tau/squaredDistance (orthographicChart q) ij.1 ij.2)^(p+1)*pairSecond q ξ ij.1 ij.2

theorem normalized_pair_powers (p d : ℝ) (hd : 0<d) :
    tau^(p+2)*d^(-p-2)=(tau/d)^(p+2) ∧
    tau^(p+2)*d^(-p-1)=tau*(tau/d)^(p+1) := by
  constructor
  · rw [Real.rpow_def_of_pos tau_pos,Real.rpow_def_of_pos hd,Real.rpow_def_of_pos (div_pos tau_pos hd),
      ←Real.exp_add,Real.log_div tau_pos.ne' hd.ne']
    congr 1
    ring
  · calc
      _ = exp (log tau*(p+2)+log d*(-p-1)) := by
        rw [Real.rpow_def_of_pos tau_pos,Real.rpow_def_of_pos hd,Real.exp_add]
      _ = exp (log tau+(log tau-log d)*(p+1)) := by congr 1 <;> ring
      _ = _ := by rw [Real.exp_add,Real.exp_log tau_pos,Real.rpow_def_of_pos (div_pos tau_pos hd),Real.log_div tau_pos.ne' hd.ne']

theorem full_hessian_exact_hessian (p : ℝ) (hp : 0<p) (q ξ : TangentCoordinates) (hq : ‖q‖≤3/10) :
    tau^(p+2)/p*energySecond p q ξ=(p+1)*hessianPositiveSum p q ξ-tau*hessianNegativeSum p q ξ := by
  dsimp [energySecond,hessianPositiveSum,hessianNegativeSum]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hd := small_chart_distance_pos q hq ij.1 ij.2 (ne_of_lt ((mem_unorderedPairs _ _).mp hij))
  obtain ⟨h1,h2⟩ := normalized_pair_powers p _ hd
  calc
    _ = (p+1)*(tau^(p+2)*(squaredDistance (orthographicChart q) ij.1 ij.2)^(-p-2))*(pairDerivative q ij.1 ij.2 ξ)^2-
        (tau^(p+2)*(squaredDistance (orthographicChart q) ij.1 ij.2)^(-p-1))*pairSecond q ξ ij.1 ij.2 := by
      field_simp [hp.ne']
      <;> ring
    _ = _ := by rw [h1,h2];ring

#print axioms full_hessian_exact_hessian
#print axioms energy_line_second_derivative
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_full_hessian.N_positive_part =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem pairDerivative_symm (q : TangentCoordinates) (i j : Fin 8) :
    pairDerivative q i j=pairDerivative q j i := by
  ext ξ
  simp only [pairDerivative,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply,innerSL_apply_apply,inner_sub_left,inner_sub_right,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem contactPair_derivative (q ξ : TangentCoordinates) (e : ContactIndex) :
    pairDerivative q (contactPair e).1 (contactPair e).2 ξ=pairDerivative q e.1 (contactNext e) ξ := by
  unfold contactPair
  by_cases h : e.1≤contactNext e
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),pairDerivative_symm]

theorem hessian_positive_contacts_le (p : ℝ) (q ξ : TangentCoordinates) :
    (∑ e : ContactIndex, (tau/squaredDistance (orthographicChart q) e.1 (contactNext e))^(p+2)*
      (pairDerivative q e.1 (contactNext e) ξ)^2)≤hessianPositiveSum p q ξ := by
  have he : (∑ ij∈cyclicContactPairs, (tau/squaredDistance (orthographicChart q) ij.1 ij.2)^(p+2)*
      (pairDerivative q ij.1 ij.2 ξ)^2)=
      ∑ e : ContactIndex, (tau/squaredDistance (orthographicChart q) e.1 (contactNext e))^(p+2)*
        (pairDerivative q e.1 (contactNext e) ξ)^2 := by
    rw [cyclicContactPairs,Finset.sum_image]
    · simp only [contactPair_distance,contactPair_derivative]
    · exact fun a _ b _ h=>contactPair_injective h
  rw [←he]
  apply Finset.sum_le_sum_of_subset_of_nonneg cyclicContactPairs_subset
  intro ij _ _
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg tau_pos.le (sq_nonneg _)) _) (sq_nonneg _)

theorem full_hessian_positive_part (p : ℝ) (hp : (97:ℝ)/2≤p) (q ξ : TangentCoordinates)
    (hq : q∈convexTailDomain p) (hξ : ξ∈rotationSlice) :
    ((329:ℝ)/500)*(p+1)*‖ξ‖^2≤(p+1)*hessianPositiveSum p q ξ := by
  by_cases hξ0 : ξ=0
  · subst ξ
    simp [hessianPositiveSum]
  have hs := derivative_stability_singular_lower p hp q ξ hq hξ hξ0
  have hw : ((7:ℝ)/25)*(∑ e : ContactIndex, (pairDerivative q e.1 (contactNext e) ξ)^2)≤
      ∑ e : ContactIndex, (tau/squaredDistance (orthographicChart q) e.1 (contactNext e))^(p+2)*
        (pairDerivative q e.1 (contactNext e) ξ)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_right
      (contact_weights_hessian_weight p hp q hq e).le (sq_nonneg _))
  have hbase : ((329:ℝ)/500)*‖ξ‖^2≤hessianPositiveSum p q ξ := by
    have h := hw.trans (hessian_positive_contacts_le p q ξ)
    linarith
  have h := mul_le_mul_of_nonneg_left hbase (by linarith : 0≤p+1)
  convert! h using 1 <;> ring

#print axioms full_hessian_positive_part
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_full_hessian.N_negative_part =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem unordered_incident_weight_sum (f : Fin 8→Fin 8→ℝ) (hf : ∀ i j, f i j=f j i) (u : Fin 8→ℝ) :
    (∑ ij∈unorderedPairs, f ij.1 ij.2*(u ij.1+u ij.2))=
      ∑ i : Fin 8, u i*(∑ j∈Finset.univ.erase i, f i j) := by
  have he (i : Fin 8) : (∑ j∈Finset.univ.erase i, f i j)=(∑ j : Fin 8, f i j)-f i i :=
    Finset.sum_erase_eq_sub (Finset.mem_univ i)
  simp_rw [he]
  norm_num [unorderedPairs,Finset.sum_filter,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat]
  dsimp
  simp only [hf]
  ring

theorem full_hessian_negative_part (p : ℝ) (hp : (97:ℝ)/2≤p) (q ξ : TangentCoordinates)
    (hq : q∈convexTailDomain p) :
    tau*hessianNegativeSum p q ξ≤((248:ℝ)/15)*tau*‖ξ‖^2 := by
  let f : Fin 8→Fin 8→ℝ := fun i j=>(tau/squaredDistance (orthographicChart q) i j)^(p+1)
  have hf : ∀ i j, f i j=f j i := by intro i j;dsimp [f];rw [squaredDistance_symm]
  have hnonneg (i j : Fin 8) : 0≤f i j := Real.rpow_nonneg (div_nonneg tau_pos.le (sq_nonneg _)) _
  have hpair : hessianNegativeSum p q ξ≤
      ((8:ℝ)/3)*(∑ ij∈unorderedPairs, f ij.1 ij.2*(‖tangentVector ξ ij.1‖^2+‖tangentVector ξ ij.2‖^2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ij hij
    have h := mul_le_mul_of_nonneg_left
      (pair_hessian p hp q ξ hq.2.1 ij.1 ij.2 (ne_of_lt ((mem_unorderedPairs _ _).mp hij))) (hnonneg ij.1 ij.2)
    convert! h using 1 <;> ring
  rw [unordered_incident_weight_sum f hf (fun i=>‖tangentVector ξ i‖^2)] at hpair
  have hsum : (∑ i : Fin 8, ‖tangentVector ξ i‖^2*(∑ j∈Finset.univ.erase i, f i j))≤
      ((31:ℝ)/5)*‖ξ‖^2 := by
    rw [←tangentVector_sum_norm_sq ξ,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (incident_bound_all_incident p hp q hq i).le (sq_nonneg ‖tangentVector ξ i‖)
    convert! h using 1 <;> ring
  have h : hessianNegativeSum p q ξ≤((248:ℝ)/15)*‖ξ‖^2 := by linarith
  have ht := mul_le_mul_of_nonneg_left h tau_pos.le
  convert! ht using 1 <;> ring

#print axioms full_hessian_negative_part
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_full_hessian.N_strict_margin =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def hessianMargin (p : ℝ) : ℝ := (329/500)*(p+1)-(248/15)*tau

theorem hessianMargin_pos (p : ℝ) (hp : (97:ℝ)/2≤p) : 0<hessianMargin p := by
  have ht : tau<3/2 := by linarith [tail_geometric_constants.2.2.2.1]
  dsimp [hessianMargin]
  linarith

theorem full_hessian_strict_margin (p : ℝ) (hp : (97:ℝ)/2≤p) (q ξ : TangentCoordinates)
    (hq : q∈convexTailDomain p) (hξ : ξ∈rotationSlice) (hξ0 : ξ≠0) :
    hessianMargin p*‖ξ‖^2≤tau^(p+2)/p*energySecond p q ξ ∧ 0<hessianMargin p*‖ξ‖^2 := by
  have hp0 : 0<p := by linarith
  have he := full_hessian_exact_hessian p hp0 q ξ (tail_small_radius p hp q hq.2.1)
  have hP := full_hessian_positive_part p hp q ξ hq hξ
  have hN := full_hessian_negative_part p hp q ξ hq
  refine ⟨?_,mul_pos (hessianMargin_pos p hp) (sq_pos_of_pos (norm_pos_iff.mpr hξ0))⟩
  dsimp [hessianMargin]
  nlinarith

theorem convexTailDomain_norm_lt (p : ℝ) (hp : (97:ℝ)/2≤p) (q : TangentCoordinates)
    (hq : q∈convexTailDomain p) : ‖q‖<3/10 := by
  have hr := hq.2.1
  change ‖q‖≤(77/100)/p at hr
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤77/100) (by norm_num : (0:ℝ)<97/2) hp
  norm_num at h
  linarith

theorem energySecond_pos (p : ℝ) (hp : (97:ℝ)/2≤p) (q ξ : TangentCoordinates)
    (hq : q∈convexTailDomain p) (hξ : ξ∈rotationSlice) (hξ0 : ξ≠0) : 0<energySecond p q ξ := by
  obtain ⟨h,hpM⟩ := full_hessian_strict_margin p hp q ξ hq hξ hξ0
  have hp0 : 0<p := by linarith
  have hfac : 0<tau^(p+2)/p := div_pos (Real.rpow_pos_of_pos tau_pos _) hp0
  nlinarith

#print axioms full_hessian_strict_margin
#print axioms energySecond_pos
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_centered_quadratic.N_projected_form =====================
section


set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def centeredContactGram (q v : TangentCoordinates) : ℝ :=
  (∑e : ContactIndex,contactWeight e*(inner ℝ (contactM e q) (contactM e v)-
    ∑j : Fin 3,inner ℝ (normalizedRotation j) (contactM e q)*inner ℝ (normalizedRotation j) (contactM e v)))-
  (∑j : Fin 8 × Fin 2,stressH q (meanTangentRaw j)*stressH v (meanTangentRaw j)/meanScalarWeight j.1)/contactTotalWeight

def centeredContactRawGram (q v : TangentCoordinates) : ℝ :=
  (∑e : ContactIndex,contactWeight e*((∑k : Fin 4,contactMComponents e q k*contactMComponents e v k)-
    ∑j : Fin 3,contactMBilinear e (boundaryRotation j) q*contactMBilinear e (boundaryRotation j) v /
      boundaryWeight (boundaryRotationIndex j)))-
  (∑j : Fin 8 × Fin 2,stressH q (meanTangentRaw j)*stressH v (meanTangentRaw j)/meanScalarWeight j.1)/contactTotalWeight

theorem centeredContactGram_raw (q v : TangentCoordinates) : centeredContactGram q v=centeredContactRawGram q v := by
  unfold centeredContactGram centeredContactRawGram
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [contactM_pair_inner]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [normalizedRotation,boundaryNormalized,real_inner_smul_left,real_inner_smul_left]
  change (√(boundaryWeight (boundaryRotationIndex j)))⁻¹*inner ℝ (boundaryRotation j) (contactM e q)*
    ((√(boundaryWeight (boundaryRotationIndex j)))⁻¹*inner ℝ (boundaryRotation j) (contactM e v))=_
  rw [contactM_inner,contactM_inner]
  have hn := ne_of_gt (Real.sqrt_pos.mpr (boundaryWeight_pos (boundaryRotationIndex j)))
  have hs := Real.sq_sqrt (boundaryWeight_pos (boundaryRotationIndex j)).le
  ring_nf
  rw [inv_pow,hs]
  ring

theorem meanTangent_parseval (q v : TangentCoordinates) :
    inner ℝ q v=∑j : Fin 8 × Fin 2,inner ℝ q (meanTangentRaw j)*inner ℝ v (meanTangentRaw j)/meanScalarWeight j.1 := by
  rw [← meanTangentBasis.repr.inner_map_map q v,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.inner_apply,OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    meanTangentBasis_apply,meanTangentNormalized,real_inner_smul_left,real_inner_smul_left]
  rw [real_inner_comm (meanTangentRaw j) q,real_inner_comm (meanTangentRaw j) v]
  have hn := ne_of_gt (Real.sqrt_pos.mpr (meanScalarWeight_pos j.1))
  have hs := Real.sq_sqrt (meanScalarWeight_pos j.1).le
  ring_nf
  rw [inv_pow,hs]
  ring

theorem stressMap_inner_symm (q v : TangentCoordinates) : inner ℝ (stressMap q) v=stressH q v := by
  rw [real_inner_comm,stressMap_inner,stressH_symm]

theorem stressMap_norm_sq (q : TangentCoordinates) :
    ‖stressMap q‖^2=∑j : Fin 8 × Fin 2,(stressH q (meanTangentRaw j))^2/meanScalarWeight j.1 := by
  rw [← real_inner_self_eq_norm_sq,meanTangent_parseval]
  simp_rw [stressMap_inner_symm,pow_two]

theorem centeredContactGram_self (q : TangentCoordinates) : centeredContactGram q q=
    (∑e : ContactIndex,contactWeight e*‖sliceProjection (contactM e q)‖^2)-‖stressMap q‖^2/contactTotalWeight := by
  simp only [centeredContactGram,sliceProjection_norm_sq,stressMap_norm_sq]
  simp only [real_inner_self_eq_norm_sq,pow_two]

#print axioms centeredContactGram_raw
#print axioms centeredContactGram_self
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_centered_quadratic.N_stress_rotation =====================
section


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem boundaryRotation_mean (j : Fin 3) : boundaryRotation j=
    (![(-packingZHeight) • meanTangentRaw (5,0)-meanTangentRaw (6,1),
      packingZHeight • meanTangentRaw (6,0)-meanTangentRaw (5,1),
      packingRadius • meanTangentRaw (0,0)] : Fin 3 → TangentCoordinates) j := by
  fin_cases j <;> ext i <;> rcases i with ⟨i,b⟩ <;> fin_cases b <;>
    simp [boundaryRotation,boundaryRotationIndex,boundaryRaw,boundaryRawPair,meanTangentRaw,meanScalarRaw,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

theorem stressH_sub_right (q u v : TangentCoordinates) : stressH q (u-v)=stressH q u-stressH q v := by
  rw [← stressMap_inner_symm,inner_sub_right,stressMap_inner_symm,stressMap_inner_symm]

theorem stressH_raw_rotation (k : Fin 8 × Fin 2) (j : Fin 3) :
    stressH (meanTangentRaw k) (boundaryRotation j)=0 := by
  rw [boundaryRotation_mean]
  have hsm (c : ℝ) (u v : TangentCoordinates) : stressH u (c • v)=c*stressH u v := by
    rw [stressH_symm,stressH_smul_left,stressH_symm]
  fin_cases j
  all_goals
    first
    | change stressH (meanTangentRaw k) ((-packingZHeight) • meanTangentRaw (5,0)-meanTangentRaw (6,1))=0
    | change stressH (meanTangentRaw k) (packingZHeight • meanTangentRaw (6,0)-meanTangentRaw (5,1))=0
    | change stressH (meanTangentRaw k) (packingRadius • meanTangentRaw (0,0))=0
    simp only [stressH_sub_right,hsm,meanH_raw]
  all_goals
    rcases k with ⟨k,b⟩
    fin_cases k <;> fin_cases b <;>
      norm_num [meanHEntry,meanScalarWeight,meanPartner,meanPhiEigen,meanMeridianEigen,meanBetaFactor,
        meanSinSign,Fin.ext_iff] <;>
      ring_nf <;> simp [packing_parameters.2.2.1,packingHeight,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] <;> ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem stressMap_mem_rotationSlice (q : TangentCoordinates) : stressMap q∈rotationSlice := by
  rw [mem_rotationSlice_iff_normalized]
  intro j
  obtain ⟨x,rfl⟩ := meanTangentSynthesis_surjective q
  rw [stressMap_inner]
  rw [stressH_symm]
  unfold meanTangentSynthesis
  rw [stressH_sum_left]
  apply Finset.sum_eq_zero
  intro k _
  rw [stressH_smul_left,normalizedRotation,boundaryNormalized,stressH_symm,stressH_smul_left,stressH_symm]
  change x k*((√(boundaryWeight (boundaryRotationIndex j)))⁻¹*stressH (meanTangentRaw k) (boundaryRotation j))=0
  rw [stressH_raw_rotation]
  ring

#print axioms stressMap_mem_rotationSlice
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_centered_quadratic.N_projected_identity =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem sliceProjection_sub (q v : TangentCoordinates) : sliceProjection (q-v)=sliceProjection q-sliceProjection v := by
  simp [sliceProjection,rotationProjection,inner_sub_right,sub_smul,Finset.sum_sub_distrib]
  abel




def contactMeanM (q : TangentCoordinates) : TangentCoordinates := contactTotalWeight⁻¹ • stressMap q

theorem contactMeanM_mem (q : TangentCoordinates) : contactMeanM q∈rotationSlice :=
  rotationSlice.smul_mem _ (stressMap_mem_rotationSlice q)

theorem centeredContact_projected_norm (q : TangentCoordinates) :
    (∑e : ContactIndex,contactWeight e*‖sliceProjection (contactM e q-contactMeanM q)‖^2)=centeredContactGram q q := by
  have hW := contactTotalWeight_pos.ne'
  have hc (e : ContactIndex) : sliceProjection (contactM e q-contactMeanM q)=
      sliceProjection (contactM e q)-contactMeanM q := by
    rw [sliceProjection_sub,sliceProjection_eq_self _ (contactMeanM_mem q)]
  have hcross : (∑e : ContactIndex,contactWeight e*inner ℝ (sliceProjection (contactM e q)) (stressMap q))=‖stressMap q‖^2 := by
    have ht (e : ContactIndex) : inner ℝ (sliceProjection (contactM e q)) (stressMap q)=inner ℝ (stressMap q) (contactM e q) := by
      rw [real_inner_comm,sliceProjection_inner _ _ (stressMap_mem_rotationSlice q)]
    simp_rw [ht]
    change (∑e,contactWeight e*inner ℝ (stressMap q) (contactM e q))=‖stressMap q‖^2
    calc
      _ = inner ℝ (stressMap q) (stressMap q) := by
        change (∑e,contactWeight e*inner ℝ (stressMap q) (contactM e q))=
          inner ℝ (stressMap q) (∑e,contactWeight e • contactM e q)
        rw [inner_sum]
        simp only [real_inner_smul_right]
      _ = _ := real_inner_self_eq_norm_sq _
  simp_rw [hc,norm_sub_sq_real,contactMeanM,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right]
  rw [centeredContactGram_self]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,contactWeight_sum]
  have hcross' : (∑e : ContactIndex,contactWeight e*(2*(contactTotalWeight⁻¹*inner ℝ (sliceProjection (contactM e q)) (stressMap q))))=
      2*contactTotalWeight⁻¹*‖stressMap q‖^2 := by
    rw [← hcross,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hcross']
  field_simp
  ring






/-- The full-space Q of L.7, retaining its middle slice projector. -/
def centeredQMap (v : TangentCoordinates) : TangentCoordinates :=
  (∑e : ContactIndex,contactWeight e • contactM e (sliceProjection (contactM e v)))-
    contactTotalWeight⁻¹ • stressMap (stressMap v)

def centeredSliceQMap (v : TangentCoordinates) : TangentCoordinates :=
  sliceProjection (centeredQMap (sliceProjection v))






































end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_basic.N_quadratic_bridge =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem contactMeanM_quadratic (q : TangentCoordinates) :
    inner ℝ q (contactMeanM q)=contactMean (contactQuadraticArray q) := by
  simp only [contactMeanM,real_inner_smul_right,stressMap,inner_sum,real_inner_smul_right,
    contactM_quadratic,contactMean,contactQuadraticArray,div_eq_mul_inv]
  ring

theorem centered_contactM_quadratic (q : TangentCoordinates) (hq : q∈rotationSlice) (e : ContactIndex) :
    inner ℝ q (sliceProjection (contactM e q-contactMeanM q))=contactCenter (contactQuadraticArray q) e := by
  rw [sliceProjection_inner q _ hq,inner_sub_right,contactM_quadratic,contactMeanM_quadratic]
  rfl

theorem variance_quadratic_norm_of_projected_bound (q : TangentCoordinates) (hq : q∈rotationSlice)
    (hQ : (∑ e : ContactIndex,contactWeight e*‖sliceProjection (contactM e q-contactMeanM q)‖^2)≤4*‖q‖^2) :
    contactNorm (contactCenter (contactQuadraticArray q))≤2*‖q‖^2 := by
  have hpoint (e : ContactIndex) : (contactCenter (contactQuadraticArray q) e)^2≤
      ‖q‖^2*‖sliceProjection (contactM e q-contactMeanM q)‖^2 := by
    have h := real_inner_mul_inner_self_le q (sliceProjection (contactM e q-contactMeanM q))
    simpa only [centered_contactM_quadratic q hq e,real_inner_self_eq_norm_sq,←sq] using h
  have hsum : (contactNorm (contactCenter (contactQuadraticArray q)))^2≤
      ‖q‖^2*(∑ e : ContactIndex,contactWeight e*‖sliceProjection (contactM e q-contactMeanM q)‖^2) := by
    rw [contactNorm_sq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have h := mul_le_mul_of_nonneg_left (hpoint e) (contactWeight_pos e).le
    convert! h using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_left hQ (sq_nonneg ‖q‖)
  nlinarith [contactNorm_nonneg (contactCenter (contactQuadraticArray q))]

#print axioms variance_quadratic_norm_of_projected_bound
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_infeasible.N_direct_certificate =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def boundaryNormPolynomial (y : Fin 13 → ℝ) : ℝ :=
  ∑ j, boundaryDiagonal j * y j ^ 2

theorem boundaryDiagonal_one_le (j : Fin 13) : 1 ≤ boundaryDiagonal j := by
  have h : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  fin_cases j <;> dsimp [boundaryDiagonal, boundaryM, boundaryZ, boundaryT] <;> nlinarith

theorem boundary_coordinate_abs_le_one (y : Fin 13 → ℝ)
    (hy : boundaryNormPolynomial y ≤ 1) (j : Fin 13) : |y j| ≤ 1 := by
  have hterm : boundaryDiagonal j * y j ^ 2 ≤ boundaryNormPolynomial y :=
    Finset.single_le_sum (fun k _ => mul_nonneg (boundaryDiagonal_pos k).le (sq_nonneg _))
      (Finset.mem_univ j)
  have hsq : y j ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (boundaryDiagonal_one_le j) (sq_nonneg (y j))
    nlinarith
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (y j + 1)], by nlinarith [sq_nonneg (y j - 1)]⟩

/-- A checked residual bound on the actual bounded annulus suffices for the exact
boundary exclusion. Every multiplier and the residual remain explicit inputs. -/
theorem boundary_infeasible_of_bounded_residual
    (free upper lower : (Fin 13 → ℝ) → ℝ)
    (edge : ContactIndex → (Fin 13 → ℝ) → ℝ)
    (residual : (Fin 13 → ℝ) → ℝ)
    (hfree : ∀ y, 0 ≤ free y) (hupper : ∀ y, 0 ≤ upper y)
    (hlower : ∀ y, 0 ≤ lower y) (hedge : ∀ e y, 0 ≤ edge e y)
    (hidentity : ∀ y, -1 = free y + upper y * (1 - boundaryNormPolynomial y) +
      lower y * (boundaryNormPolynomial y - 3620 / 3721) +
      (∑ e, edge e y * boundaryContactPolynomial e y) + residual y)
    (hresidual : ∀ y, (∀ j, |y j| ≤ 1) → |residual y| < 1) :
    BoundarySOSInfeasible := by
  rintro ⟨y, hlo, hup, he⟩
  have hnormlo : (3620 : ℝ) / 3721 ≤ boundaryNormPolynomial y := hlo
  have hnormup : boundaryNormPolynomial y ≤ 1 := hup
  have hr := hresidual y (boundary_coordinate_abs_le_one y hnormup)
  have hu := mul_nonneg (hupper y) (sub_nonneg.mpr hnormup)
  have hl := mul_nonneg (hlower y) (sub_nonneg.mpr hnormlo)
  have hs : 0 ≤ ∑ e, edge e y * boundaryContactPolynomial e y :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (hedge e y) (he e))
  have hi := hidentity y
  have hf := hfree y
  have habs := (abs_lt.mp hr).1
  linarith

#print axioms boundary_coordinate_abs_le_one
#print axioms boundary_infeasible_of_bounded_residual
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_centered_quadratic.N_bilinear =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem contactM_sum {ι : Type*} (s : Finset ι) (q : ι → TangentCoordinates) (e : ContactIndex) :
    contactM e (∑i∈s,q i)=∑i∈s,contactM e (q i) := by
  change contactMLinear e (∑i∈s,q i)=_
  exact map_sum (contactMLinear e) q s

theorem centeredContactGram_symm (q v : TangentCoordinates) : centeredContactGram q v=centeredContactGram v q := by
  unfold centeredContactGram
  simp only [real_inner_comm (contactM _ q) (contactM _ v),mul_comm]

theorem centeredContactGram_sum_left {ι : Type*} (s : Finset ι)
    (q : ι → TangentCoordinates) (v : TangentCoordinates) :
    centeredContactGram (∑i∈s,q i) v=∑i∈s,centeredContactGram (q i) v := by
  unfold centeredContactGram
  simp_rw [contactM_sum,sum_inner,inner_sum,stressH_sum_left]
  simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm,← Finset.sum_sub_distrib,Finset.mul_sum]
  · rw [Finset.sum_comm]

theorem centeredContactGram_smul_left (c : ℝ) (q v : TangentCoordinates) :
    centeredContactGram (c • q) v=c*centeredContactGram q v := by
  simp only [centeredContactGram,contactM_smul,real_inner_smul_left,real_inner_smul_right,stressH_smul_left]
  simp [mul_assoc,mul_left_comm,mul_comm,Finset.mul_sum,mul_sub,mul_div_assoc]
  rw [← Finset.mul_sum]
  ring

theorem centeredContactGram_synthesis (x y : Fin 8 × Fin 2 → ℝ) :
    centeredContactGram (meanTangentSynthesis x) (meanTangentSynthesis y)=
      ∑j,∑k,x j*y k*centeredContactGram (meanTangentRaw j) (meanTangentRaw k) := by
  unfold meanTangentSynthesis
  rw [centeredContactGram_sum_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [centeredContactGram_smul_left,centeredContactGram_symm,centeredContactGram_sum_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [centeredContactGram_smul_left,centeredContactGram_symm]
  ring

#print axioms centeredContactGram_synthesis
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_centered_quadratic.N_spectral_data =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def centeredPhiEigen : Fin 8 → ℝ :=
  ![(139+107*√2)/196,(1370-157*√2)/784,(1370-157*√2)/784,
    (677+102*√2)/392,(677+102*√2)/392,(1058+537*√2)/784,(1058+537*√2)/784,(446+25*√2)/196]
def centeredMeridianEigen : Fin 8 → ℝ :=
  ![(4+√2)/2,(15714+1689*√2)/5488,(15714+1689*√2)/5488,
    (6845+2620*√2)/2744,(6845+2620*√2)/2744,(10282+4027*√2)/5488,(10282+4027*√2)/5488,(2721-556*√2)/1372]
def centeredBetaFactor : Fin 8 → ℝ :=
  ![0,(386+607*√2)/784,(386+607*√2)/784,(237-89*√2)/392,(237-89*√2)/392,
    (-438-181*√2)/784,(-438-181*√2)/784,0]
def centeredQEntry (j k : Fin 8 × Fin 2) : ℝ :=
  if j=k then meanScalarWeight j.1*(if j.2=0 then centeredPhiEigen j.1 else centeredMeridianEigen j.1)
  else if j.1=meanPartner k.1 ∧ j.2≠k.2 then
    meanScalarWeight j.1*packingZHeight*centeredBetaFactor j.1*meanSinSign j.1*(if j.2=0 then 1 else -1)
  else 0

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_centered_quadratic.N_spectral_inequalities =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem centeredQ_conditions (j : Fin 8) :
    0 < 4-centeredPhiEigen j ∧
    0 ≤ (4-centeredPhiEigen j)*(4-centeredMeridianEigen j)-
      (packingZHeight*centeredBetaFactor j*meanSinSign j)^2 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hs3 : (√(2:ℝ))^3=2*√2 := by rw [pow_succ,hs]
  have hlo : (141421356:ℝ)/10^8 < √2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hup : √(2:ℝ) < (141421357:ℝ)/10^8 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hH := packing_parameters.2.2.1
  fin_cases j <;> constructor <;>
    norm_num [centeredPhiEigen,centeredMeridianEigen,centeredBetaFactor,meanSinSign,mul_pow,hH,packingHeight] <;>
    ring_nf <;> norm_num [hs,hs3] <;> ring_nf <;> norm_num [hs,hs3] <;> nlinarith

theorem centeredQ_block_bound (j : Fin 8) (x y : ℝ) :
    centeredPhiEigen j*x^2+2*packingZHeight*centeredBetaFactor j*meanSinSign j*x*y+
      centeredMeridianEigen j*y^2 ≤ 4*(x^2+y^2) := by
  obtain ⟨ha,hd⟩ := centeredQ_conditions j
  have h := contactBlock_psd (4-centeredPhiEigen j) (4-centeredMeridianEigen j)
    (-(packingZHeight*centeredBetaFactor j*meanSinSign j)) x y ha (by simpa using hd)
  linarith

#print axioms centeredQ_block_bound
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_centered_quadratic.N_synthesis_helpers =====================
section


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def centeredQValue (x : Fin 8 × Fin 2 → ℝ) : ℝ :=
  ∑j,meanScalarWeight j*(centeredPhiEigen j*(x (j,0))^2+
    2*packingZHeight*centeredBetaFactor j*meanSinSign j*x (j,0)*x (meanPartner j,1)+
    centeredMeridianEigen j*(x (meanPartner j,1))^2)

theorem centeredQ_synthesis_value_of_entries
    (hentries : ∀ j k : Fin 8 × Fin 2,
      centeredContactGram (meanTangentRaw j) (meanTangentRaw k)=centeredQEntry j k) (x : Fin 8 × Fin 2 → ℝ) :
    centeredContactGram (meanTangentSynthesis x) (meanTangentSynthesis x)=centeredQValue x := by
  rw [centeredContactGram_synthesis]
  simp_rw [hentries]
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat,centeredQValue,centeredQEntry,meanScalarWeight,
    centeredPhiEigen,centeredMeridianEigen,centeredBetaFactor,meanSinSign,meanPartner]
  simp [Fin.ext_iff]
  <;> ring

theorem centeredContactGram_bound_of_entries
    (hentries : ∀ j k : Fin 8 × Fin 2,
      centeredContactGram (meanTangentRaw j) (meanTangentRaw k)=centeredQEntry j k) (q : TangentCoordinates) : centeredContactGram q q ≤ 4*‖q‖^2 := by
  obtain ⟨x,rfl⟩ := meanTangentSynthesis_surjective q
  rw [centeredQ_synthesis_value_of_entries hentries]
  unfold centeredQValue
  calc
    _ ≤ ∑j,meanScalarWeight j*(4*((x (j,0))^2+(x (meanPartner j,1))^2)) := by
      exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
        (centeredQ_block_bound j _ _) (meanScalarWeight_pos j).le)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      simp_rw [mul_left_comm (meanScalarWeight _) (4:ℝ)]
      rw [← Finset.mul_sum,← Finset.mul_sum,meanPartner_norm_sum,meanTangentSynthesis_norm_split]
      ring

#print axioms centeredContactGram_bound_of_entries
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_F.N_quotient =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- The manuscript's retained invariant coordinates, with the two deleted
coefficients recovered by the explicit triangular compatibility equations. -/
def compatible_coordinate_quotient (a : ℝ) (ha : physical a) (D : ℕ) (hD : 2≤D) :
    Compatible a D ≃ₗ[ℝ] (RetainedIndex D → ℝ) :=
  LinearEquiv.ofBijective (retainCompatible a D) (by
    constructor
    · intro f g he
      rw [← (quotient_inverse_laws a ha D hD).1 f,
        ← (quotient_inverse_laws a ha D hD).1 g,he]
    · intro x
      exact ⟨recoveryCompatible a ha D hD x,(quotient_inverse_laws a ha D hD).2 x⟩)

@[simp] theorem compatible_coordinate_quotient_apply (a : ℝ) (ha : physical a)
    (D : ℕ) (hD : 2≤D) (f : Compatible a D) :
    compatible_coordinate_quotient a ha D hD f=retainCompatible a D f := rfl


















/-- The exact lexicographic source retained-row order, not an arbitrary enumeration. -/
def retainedTagEnum (D : ℕ) : Fin (retainedTagList D).length ≃ RetainedIndex D :=
  Equiv.ofBijective
    (fun i=>⟨(retainedTagList D).get i,
      mem_RetainedTags.mpr (mem_retainedTagList.mp (List.get_mem _ i))⟩)
    (by
      constructor
      · intro i j h
        exact (List.nodup_iff_injective_get.mp (retainedTagList_nodup D))
          (congrArg Subtype.val h)
      · intro t
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp
          (mem_retainedTagList.mpr (mem_RetainedTags.mp t.property))
        exact ⟨i,Subtype.ext hi⟩)

@[simp] theorem retainedTagEnum_apply (D : ℕ) (i : Fin (retainedTagList D).length) :
    (retainedTagEnum D i).val=(retainedTagList D).get i := rfl

def retainedSourceCoordinates (D : ℕ) (f : boundedSymmetric D)
    (i : Fin (retainedTagList D).length) : ℝ := retainedCoordinates D f (retainedTagEnum D i)










#check compatible_coordinate_quotient
#print axioms compatible_coordinate_quotient


end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_exclude_six.N_type_coordinates =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

theorem bpair_e_coordinate (a : ℝ) (x z y : Point) :
    inner ℝ (bpairE a x z) y=(inner ℝ x y+inner ℝ z y)/(2*√a) := by
  simp only [bpairE,inner_smul_left,inner_add_left,starRingEnd_apply,star_trivial]
  ring

theorem bpair_f_coordinate (a : ℝ) (x z y : Point) :
    inner ℝ (bpairF a x z) y=(inner ℝ x y-inner ℝ z y)/(2*√(1-a)) := by
  simp only [bpairF,inner_smul_left,inner_sub_left,starRingEnd_apply,star_trivial]
  ring

theorem bpair_frame_inner (a : ℝ) (x z y w : Point) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : ‖x‖=1) (hz : ‖z‖=1) (hB : inner ℝ x z=2*a-1) :
    inner ℝ y w=inner ℝ (bpairE a x z) y*inner ℝ (bpairE a x z) w+
      inner ℝ (bpairF a x z) y*inner ℝ (bpairF a x z) w+
      inner ℝ (bpairG a x z) y*inner ℝ (bpairG a x z) w := by
  have he := (bpairOrthonormalBasis a x z ha0 ha1 hx hz hB).sum_inner_mul_inner y w
  rw [bpairOrthonormalBasis_coe] at he
  simpa [bpairFrame,Fin.sum_univ_succ,real_inner_comm,add_assoc] using he.symm

theorem exclude_six_type_coordinates (a : ℝ) (x z y : Point) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : ‖x‖=1) (hz : ‖z‖=1) (hy : ‖y‖=1) (hB : inner ℝ x z=2*a-1)
    (alpha beta xi : ℝ) (hxy : inner ℝ x y=alpha) (hzy : inner ℝ z y=beta)
    (hxi : inner ℝ (bpairG a x z) y=xi) :
    inner ℝ (bpairE a x z) y=(alpha+beta)/(2*√a) ∧
    inner ℝ (bpairF a x z) y=(alpha-beta)/(2*√(1-a)) ∧
    ((alpha+beta)/(2*√a))^2+((alpha-beta)/(2*√(1-a)))^2+xi^2=1 := by
  have he : inner ℝ (bpairE a x z) y=(alpha+beta)/(2*√a) := by rw [bpair_e_coordinate,hxy,hzy]
  have hf : inner ℝ (bpairF a x z) y=(alpha-beta)/(2*√(1-a)) := by rw [bpair_f_coordinate,hxy,hzy]
  refine ⟨he,hf,?_⟩
  have hp := bpair_frame_inner a x z y y ha0 ha1 hx hz hB
  rw [real_inner_self_eq_norm_sq,hy,he,hf,hxi] at hp
  nlinarith

theorem bpair_reversed_coordinate_squares (a : ℝ) (x z y w : Point) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : ‖x‖=1) (hz : ‖z‖=1) (hy : ‖y‖=1) (hw : ‖w‖=1)
    (hB : inner ℝ x z=2*a-1) (alpha beta : ℝ)
    (hxy : inner ℝ x y=alpha) (hzy : inner ℝ z y=beta)
    (hxw : inner ℝ x w=beta) (hzw : inner ℝ z w=alpha) :
    (inner ℝ (bpairG a x z) y)^2=(inner ℝ (bpairG a x z) w)^2 := by
  have hyc := (exclude_six_type_coordinates a x z y ha0 ha1 hx hz hy hB alpha beta _ hxy hzy rfl).2.2
  have hwc := (exclude_six_type_coordinates a x z w ha0 ha1 hx hz hw hB beta alpha _ hxw hzw rfl).2.2
  have hplus : ((alpha+beta)/(2*√a))^2=((beta+alpha)/(2*√a))^2 := by ring
  have hminus : ((alpha-beta)/(2*√(1-a)))^2=((beta-alpha)/(2*√(1-a)))^2 := by ring
  nlinarith

#check exclude_six_type_coordinates
#print axioms exclude_six_type_coordinates
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_exclude_six.N_linear_tensor_reduction =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

def sixTypes : Fin 6 → Fin 3 × Fin 3 := ![(0,1),(1,0),(0,2),(2,0),(1,2),(2,1)]
def sixU (a : ℝ) (k : Fin 6) : ℝ := bContacts a (sixTypes k).1
def sixV (a : ℝ) (k : Fin 6) : ℝ := bContacts a (sixTypes k).2
def bpairP (a : ℝ) : ℝ := (contacts a 0+contacts a 2)/(2*√a)
def sixFirst (a : ℝ) (k : Fin 6) : ℝ := (sixU a k+sixV a k)/(2*√a)
def sixSecond (a : ℝ) (k : Fin 6) : ℝ := (sixU a k-sixV a k)/(2*√(1-a))
def SixTypeNorms (a : ℝ) (xi : Fin 6 → ℝ) : Prop :=
  ∀ k, (sixFirst a k)^2+(sixSecond a k)^2+(xi k)^2=1

theorem bpairP_square (a : ℝ) (ha0 : 0 < a) : (bpairP a)^2=(1-a)^2/(8*a) := by
  have hs := Real.sq_sqrt ha0.le
  have hs2 : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hsum : contacts a 0+contacts a 2=(1-a)/√2 := by dsimp [contacts]; ring
  rw [bpairP,div_pow,hsum,div_pow,mul_pow,hs,hs2]
  ring

theorem bpairP_square_gap (a : ℝ) (ha : physical a) :
    a-(bpairP a)^2=(7*a^2+2*a-1)/(8*a) ∧ (bpairP a)^2 < a := by
  have ha0 : 0 < a := by have hb := packing_endpoint_bounds.1; linarith [ha.1]
  have hpos := (contact_order_packing_bounds a ha.1 ha.2).2
  have he : a-(bpairP a)^2=(7*a^2+2*a-1)/(8*a) := by
    rw [bpairP_square a ha0]
    field_simp
    ring
  exact ⟨he,by have hp : 0 < (7*a^2+2*a-1)/(8*a) := div_pos hpos (by positivity); linarith⟩

theorem sixFirst_entries (a : ℝ) (ha0 : 0 < a) :
    sixFirst a= ![bpairP a,bpairP a,-bpairP a,-bpairP a,-√a,-√a] := by
  have hs := Real.sq_sqrt ha0.le
  have hn : √a ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
  have hCD : ((-a+(1-a)/√2)+(-a-(1-a)/√2))/(2*√a)= -√a := by
    calc
      _ = (-2*a)/(2*√a) := by congr 1; ring
      _ = _ := by field_simp; nlinarith
  funext k
  fin_cases k
  all_goals dsimp [sixFirst,sixU,sixV,sixTypes,bContacts,bContactIndex,bpairP,contacts]
  all_goals ring_nf
  all_goals field_simp
  all_goals nlinarith

theorem exclude_six_linear_tensor_reduction (a : ℝ) (ha : physical a) (xi : Fin 6 → ℝ)
    (hcent : (∑ k, xi k)=0) (hmixed : (∑ k, (sixFirst a k)^2*xi k)=0) :
    xi 4+xi 5=0 ∧ (xi 0+xi 1)+(xi 2+xi 3)=0 := by
  have ha0 : 0 < a := by have hb := packing_endpoint_bounds.1; linarith [ha.1]
  have hgap := (bpairP_square_gap a ha).2
  have hs := Real.sq_sqrt ha0.le
  rw [sixFirst_entries a ha0] at hmixed
  rw [Fin.sum_univ_six] at hcent hmixed
  change (bpairP a)^2*xi 0+(bpairP a)^2*xi 1+(-bpairP a)^2*xi 2+
    (-bpairP a)^2*xi 3+(-√a)^2*xi 4+(-√a)^2*xi 5=0 at hmixed
  rw [neg_sq,neg_sq,hs] at hmixed
  have hprod : (a-(bpairP a)^2)*(xi 4+xi 5)=0 := by
    linear_combination hmixed-(bpairP a)^2*hcent
  have hz := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hgap.ne')
  exact ⟨hz,by linarith⟩

#check exclude_six_linear_tensor_reduction
#print axioms exclude_six_linear_tensor_reduction
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_exclude_six.N_cubic_tensor_reduction =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

theorem sixSecond_square_gap (a : ℝ) (ha1 : a < 1) :
    (sixSecond a 2)^2-(sixSecond a 0)^2=√2*a := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-a by linarith)
  have hn : 1-a ≠ 0 := by linarith
  have hs2 : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hn2 : √(2:ℝ) ≠ 0 := by positivity
  have hinv : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  calc
    _ = ((contacts a 0-contacts a 3)^2-(contacts a 0-contacts a 2)^2)/(4*(1-a)) := by
      change ((contacts a 0-contacts a 3)/(2*√(1-a)))^2-
        ((contacts a 0-contacts a 2)/(2*√(1-a)))^2=_
      rw [div_pow,div_pow,mul_pow,hs]
      ring
    _ = _ := by
      dsimp [contacts]
      simp only [div_eq_mul_inv,hinv]
      field_simp
      ring

theorem exclude_six_cubic_tensor_reduction (a : ℝ) (ha : physical a) (xi : Fin 6 → ℝ)
    (hnorm : SixTypeNorms a xi)
    (h01 : (xi 0)^2=(xi 1)^2) (h23 : (xi 2)^2=(xi 3)^2) (h45 : (xi 4)^2=(xi 5)^2)
    (hlin3 : xi 4+xi 5=0) (hlin12 : (xi 0+xi 1)+(xi 2+xi 3)=0)
    (hcube : (∑ k, (xi k)^3)=0) :
    xi 0+xi 1=0 ∧ xi 2+xi 3=0 ∧ xi 4+xi 5=0 := by
  have ha0 : 0 < a := by have hb := packing_endpoint_bounds.1; linarith [ha.1]
  have hrpos : 0 < √2*a := mul_pos (by positivity) ha0
  have hr : (xi 0)^2-(xi 2)^2=√2*a := by
    have hn0 := hnorm 0
    have hn2 := hnorm 2
    change (sixFirst a 0)^2+_+_=1 at hn0
    change (sixFirst a 2)^2+_+_=1 at hn2
    rw [sixFirst_entries a ha0] at hn0 hn2
    change (bpairP a)^2+(sixSecond a 0)^2+(xi 0)^2=1 at hn0
    change (-bpairP a)^2+(sixSecond a 2)^2+(xi 2)^2=1 at hn2
    have hg := sixSecond_square_gap a (by linarith [ha.2])
    nlinarith
  have hw : (xi 0)^2*(xi 0+xi 1)+(xi 2)^2*(xi 2+xi 3)+(xi 4)^2*(xi 4+xi 5)=0 := by
    rw [Fin.sum_univ_six] at hcube
    linear_combination hcube+xi 1*h01+xi 3*h23+xi 5*h45
  rw [hlin3,mul_zero,add_zero] at hw
  have hprod : ((xi 0)^2-(xi 2)^2)*(xi 0+xi 1)=0 := by
    linear_combination hw-(xi 2)^2*hlin12
  have hz : xi 0+xi 1=0 := (mul_eq_zero.mp hprod).resolve_left (by rw [hr]; exact hrpos.ne')
  exact ⟨hz,by linarith,hlin3⟩

#check exclude_six_cubic_tensor_reduction
#print axioms exclude_six_cubic_tensor_reduction
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_exclude_six.N_forbidden_inner =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

def sixForbiddenInner (a : ℝ) : ℝ := (a^2-6*a+1)/(4*a)

theorem sixForbiddenInner_bounds (a : ℝ) (ha : physical a) :
    contacts a 3 < sixForbiddenInner a ∧ sixForbiddenInner a < contacts a 1 := by
  have ha0 : 0 < a := by have hb := packing_endpoint_bounds.1; linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hsn := Real.sqrt_nonneg (2:ℝ)
  have hr0 : 1 < √(2:ℝ) := by nlinarith
  have hr1 : √(2:ℝ) < 2 := by nlinarith
  have hn : √(2:ℝ) ≠ 0 := by positivity
  have hinv : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  have hc : 1/3 < (5+2*√(2:ℝ))/17 := by linarith
  have hfac : 0 < (5-2*√(2:ℝ))*((a-1)*(a-(5+2*√2)/17)) :=
    mul_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith [ha.2]))
  have he : (a^2-6*a+1)-4*a*contacts a 3=
      (5-2*√(2:ℝ))*((a-1)*(a-(5+2*√2)/17)) := by
    change (a^2-6*a+1)-4*a*(-a-(1-a)/√2)=_
    simp only [div_eq_mul_inv,hinv]
    linear_combination (-4*(a-1)/17)*hs
  have hpoly := (contact_order_packing_bounds a ha.1 ha.2).2
  unfold sixForbiddenInner
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < 4*a)).mpr
    nlinarith
  · apply (div_lt_iff₀ (by positivity : 0 < 4*a)).mpr
    change a^2-6*a+1 < (2*a-1)*(4*a)
    nlinarith

theorem sixForbiddenInner_not_contact (a : ℝ) (ha : physical a) :
    sixForbiddenInner a ∉ Set.range (contacts a) := by
  obtain ⟨hD,hB⟩ := sixForbiddenInner_bounds a ha
  obtain ⟨_,hDB,hB0,hC,hCA,_,_,_⟩ := contact_order_ordered_contacts a ha
  rintro ⟨k,hk⟩
  fin_cases k
  · change contacts a 0=sixForbiddenInner a at hk
    linarith
  · change contacts a 1=sixForbiddenInner a at hk
    linarith
  · change contacts a 2=sixForbiddenInner a at hk
    linarith
  · change contacts a 3=sixForbiddenInner a at hk
    linarith

theorem exclude_six_forbidden_inner (a : ℝ) (ha : physical a) (x z y w : Point)
    (hx : ‖x‖=1) (hz : ‖z‖=1) (hy : ‖y‖=1) (hw : ‖w‖=1)
    (hB : inner ℝ x z=2*a-1)
    (hxy : inner ℝ x y=contacts a 0) (hzy : inner ℝ z y=contacts a 2)
    (hxw : inner ℝ x w=contacts a 2) (hzw : inner ℝ z w=contacts a 0)
    (hgsum : inner ℝ (bpairG a x z) y+inner ℝ (bpairG a x z) w=0)
    (hcontact : inner ℝ y w ∈ Set.range (contacts a)) : False := by
  have ha0 : 0 < a := by have hb := packing_endpoint_bounds.1; linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  obtain ⟨hey,hfy,hny⟩ := exclude_six_type_coordinates a x z y ha0 ha1 hx hz hy hB _ _ _ hxy hzy rfl
  obtain ⟨hew,hfw,_⟩ := exclude_six_type_coordinates a x z w ha0 ha1 hx hz hw hB _ _ _ hxw hzw rfl
  have hrevE : (contacts a 2+contacts a 0)/(2*√a)=bpairP a := by dsimp [bpairP]; ring
  have hrevF : (contacts a 2-contacts a 0)/(2*√(1-a))= -((contacts a 0-contacts a 2)/(2*√(1-a))) := by ring
  rw [hrevE] at hew
  rw [hrevF] at hfw
  change inner ℝ (bpairE a x z) y=bpairP a at hey
  change (bpairP a)^2+_+_=1 at hny
  have hp := bpair_frame_inner a x z y w ha0 ha1 hx hz hB
  rw [hey,hew,hfy,hfw] at hp
  have hgw : inner ℝ (bpairG a x z) w= -inner ℝ (bpairG a x z) y := by linarith
  rw [hgw] at hp
  have he : inner ℝ y w=2*(bpairP a)^2-1 := by nlinarith
  have hT : 2*(bpairP a)^2-1=sixForbiddenInner a := by
    rw [bpairP_square a ha0]
    unfold sixForbiddenInner
    field_simp
    ring
  rw [he,hT] at hcontact
  exact sixForbiddenInner_not_contact a ha hcontact

#check exclude_six_forbidden_inner
#print axioms exclude_six_forbidden_inner
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_exclude_six.N_realization =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

structure SixTypeRealization (a : ℝ) (Y : Fin 8 → Point) (r t : Fin 8) where
  label : Fin 6 → Fin 8
  injective : Function.Injective label
  ne_r : ∀ k, label k ≠ r
  ne_t : ∀ k, label k ≠ t
  left_type : ∀ k, inner ℝ (Y r) (Y (label k))=sixU a k
  right_type : ∀ k, inner ℝ (Y t) (Y (label k))=sixV a k

theorem sixTypes_injective : Function.Injective sixTypes := by decide

theorem six_type_realization {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h3 : oddMoment 3 Y=0) (r t : Fin 8) (hrt : r ≠ t)
    (hB : inner ℝ (Y r) (Y t)=contacts a 1)
    (h01 : bpairCounts a Y r t 0 1=1) (h02 : bpairCounts a Y r t 0 2=1)
    (h12 : bpairCounts a Y r t 1 2=1) : Nonempty (SixTypeRealization a Y r t) := by
  have hsym := bpair_balance_symmetry h h3 r t hrt hB
  have hc (k : Fin 6) : (bpairCell a Y r t (sixTypes k).1 (sixTypes k).2).Nonempty := by
    apply Finset.card_pos.mp
    have he : bpairCounts a Y r t (sixTypes k).1 (sixTypes k).2=1 := by
      fin_cases k
      · exact h01
      · exact (hsym 1 0).trans h01
      · exact h02
      · exact (hsym 2 0).trans h02
      · exact h12
      · exact (hsym 2 1).trans h12
    change 0 < bpairCounts a Y r t (sixTypes k).1 (sixTypes k).2
    omega
  choose lab hlab using hc
  have hl (k : Fin 6) := (Finset.mem_filter.mp (hlab k)).2
  refine ⟨⟨lab,?_,fun k => (hl k).1,fun k => (hl k).2.1,
    fun k => (hl k).2.2.1,fun k => (hl k).2.2.2⟩⟩
  intro i j hij
  apply sixTypes_injective
  apply Prod.ext
  · apply bContacts_injective a h.physical
    exact (hl i).2.2.1.symm.trans (by rw [hij]; exact (hl j).2.2.1)
  · apply bContacts_injective a h.physical
    exact (hl i).2.2.2.symm.trans (by rw [hij]; exact (hl j).2.2.2)

theorem SixTypeRealization.sum {a : ℝ} {Y : Fin 8 → Point} {r t : Fin 8}
    (R : SixTypeRealization a Y r t) (hrt : r ≠ t) (g : Fin 8 → ℝ) :
    (∑ l, g l)=g r+g t+∑ k, g (R.label k) := by
  classical
  have him : Finset.univ.image R.label=(Finset.univ.erase r).erase t := by
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hl
      simp [R.ne_r k,R.ne_t k]
    · rw [Finset.card_image_of_injective _ R.injective]
      simp [hrt,Ne.symm hrt]
  have he : (∑ l : Fin 8, if l ≠ r ∧ l ≠ t then g l else 0)=∑ k, g (R.label k) := by
    have hf : Finset.univ.filter (fun l : Fin 8 => l ≠ r ∧ l ≠ t)=
        (Finset.univ.erase r).erase t := by ext l; simp [and_comm]
    rw [← Finset.sum_filter,hf,← him,Finset.sum_image]
    exact fun i _ j _ hij => R.injective hij
  rw [two_indices_sum g r t hrt,he]

theorem bpair_G_endpoints (a : ℝ) (x z : Point) (ha0 : 0 < a) (ha1 : a < 1) :
    inner ℝ (bpairG a x z) x=0 ∧ inner ℝ (bpairG a x z) z=0 := by
  have hE := SquareAntiprismVerification.crossVec_inner_left (bpairE a x z) (bpairF a x z)
  have hF := SquareAntiprismVerification.crossVec_inner_right (bpairE a x z) (bpairF a x z)
  change inner ℝ (bpairG a x z) (bpairE a x z)=0 at hE
  change inner ℝ (bpairG a x z) (bpairF a x z)=0 at hF
  simp only [bpairE,inner_smul_right,inner_add_right] at hE
  simp only [bpairF,inner_smul_right,inner_sub_right] at hF
  have hnE : (2*√a)⁻¹ ≠ 0 := by positivity
  have hnF : (2*√(1-a))⁻¹ ≠ 0 := by positivity
  have he := (mul_eq_zero.mp hE).resolve_left hnE
  have hf := (mul_eq_zero.mp hF).resolve_left hnF
  exact ⟨by linarith,by linarith⟩

#print axioms six_type_realization
#print axioms SixTypeRealization.sum
#print axioms bpair_G_endpoints
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_exclude_six.N_exclude =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

theorem exclude_six_counted {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h1 : (∑ i, Y i)=0) (h3 : oddMoment 3 Y=0) (r t : Fin 8) (hrt : r ≠ t)
    (hB : inner ℝ (Y r) (Y t)=contacts a 1)
    (h01 : bpairCounts a Y r t 0 1=1) (h02 : bpairCounts a Y r t 0 2=1)
    (h12 : bpairCounts a Y r t 1 2=1) : False := by
  obtain ⟨R⟩ := six_type_realization h h3 r t hrt hB h01 h02 h12
  have ha0 : 0 < a := by have hb := packing_endpoint_bounds.1; linarith [h.physical.1]
  have ha1 : a < 1 := by linarith [h.physical.2]
  let e := bpairE a (Y r) (Y t)
  let g := bpairG a (Y r) (Y t)
  let xi : Fin 6 → ℝ := fun k => inner ℝ g (Y (R.label k))
  have hBn : inner ℝ (Y r) (Y t)=2*a-1 := hB
  have hc (k : Fin 6) := exclude_six_type_coordinates a (Y r) (Y t) (Y (R.label k))
    ha0 ha1 (h.configuration.1 r) (h.configuration.1 t) (h.configuration.1 (R.label k))
    hBn (sixU a k) (sixV a k) (xi k) (R.left_type k) (R.right_type k) rfl
  have he (k : Fin 6) : inner ℝ e (Y (R.label k))=sixFirst a k := (hc k).1
  have hn : SixTypeNorms a xi := fun k => (hc k).2.2
  obtain ⟨hgr,hgt⟩ := bpair_G_endpoints a (Y r) (Y t) ha0 ha1
  change inner ℝ g (Y r)=0 at hgr
  change inner ℝ g (Y t)=0 at hgt
  have hz : (∑ k, xi k)=0 := by
    have hs := (zero_tensors_arbitrary_moments Y h1 h3 g).1
    rw [R.sum hrt,hgr,hgt,zero_add,zero_add] at hs
    exact hs
  have hm : (∑ k, (sixFirst a k)^2*xi k)=0 := by
    have hs := oddMoment_three_mixed Y h3 e e g
    rw [R.sum hrt,hgr,hgt,mul_zero,mul_zero,zero_add,zero_add] at hs
    simp_rw [he] at hs
    simpa only [pow_two] using hs
  have hcube : (∑ k, (xi k)^3)=0 := by
    have hs := oddMoment_zero_contraction 3 Y h3 g
    rw [R.sum hrt,hgr,hgt,zero_pow (by decide : 3 ≠ 0),zero_add,zero_add] at hs
    exact hs
  have hsq01 : (xi 0)^2=(xi 1)^2 :=
    bpair_reversed_coordinate_squares a (Y r) (Y t) (Y (R.label 0)) (Y (R.label 1))
      ha0 ha1 (h.configuration.1 r) (h.configuration.1 t)
      (h.configuration.1 _) (h.configuration.1 _) hBn _ _
      (R.left_type 0) (R.right_type 0) (R.left_type 1) (R.right_type 1)
  have hsq23 : (xi 2)^2=(xi 3)^2 :=
    bpair_reversed_coordinate_squares a (Y r) (Y t) (Y (R.label 2)) (Y (R.label 3))
      ha0 ha1 (h.configuration.1 r) (h.configuration.1 t)
      (h.configuration.1 _) (h.configuration.1 _) hBn _ _
      (R.left_type 2) (R.right_type 2) (R.left_type 3) (R.right_type 3)
  have hsq45 : (xi 4)^2=(xi 5)^2 :=
    bpair_reversed_coordinate_squares a (Y r) (Y t) (Y (R.label 4)) (Y (R.label 5))
      ha0 ha1 (h.configuration.1 r) (h.configuration.1 t)
      (h.configuration.1 _) (h.configuration.1 _) hBn _ _
      (R.left_type 4) (R.right_type 4) (R.left_type 5) (R.right_type 5)
  obtain ⟨hl3,hl12⟩ := exclude_six_linear_tensor_reduction a h.physical xi hz hm
  have hxi := (exclude_six_cubic_tensor_reduction a h.physical xi hn hsq01 hsq23 hsq45 hl3 hl12 hcube).1
  exact exclude_six_forbidden_inner a h.physical (Y r) (Y t) (Y (R.label 0)) (Y (R.label 1))
    (h.configuration.1 _) (h.configuration.1 _) (h.configuration.1 _) (h.configuration.1 _) hBn
    (R.left_type 0) (R.right_type 0) (R.left_type 1) (R.right_type 1) hxi
    (h.allowed_contact _ _ (R.injective.ne (by decide)))













end Blueprint.Thomson.Finite
end
end
