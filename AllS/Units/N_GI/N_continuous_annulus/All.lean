import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import AllS.Units.N_GI.N_contact_taylor.All
import AllS.Units.N_GI.N_contact_spectrum.All
import AllS.Units.N_GI.N_minimizer_exists.All
import AllS.Units.N_GI.N_weighted_two_value.All
import AllS.Units.N_GI.N_cube_k4_noE.All
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Lean_Code.All2

/-! Amalgamation (`tools/pilot/merge.py`) of 22 modules, in this order:
  AllS.Units.N_GI.N_continuous_annulus.N_polynomial_positive
  AllS.Units.N_GI.N_variance_basic.N_centering_projection
  AllS.Units.N_GI.N_variance_basic.N_remainder_norm
  AllS.Units.N_GI.N_variance_basic.N_lower_helpers
  AllS.Units.N_GI.N_variance_basic.N_shifted_helpers
  AllS.Units.N_GI.N_continuous_annulus.N_log_derivative
  AllS.Units.N_GI.N_continuous_annulus.N_scalar_constants
  AllS.Units.N_GI.N_outer_annulus.N_concave_scalar
  AllS.Units.N_GI.N_outer_annulus.N_scalar_bounds
  AllS.Units.N_GI.N_outer_annulus.N_endpoint_exclusion
  AllS.Units.N_GI.N_continuous_annulus.N_cubic_exponential
  AllS.Units.N_GI.N_continuous_annulus.N_inner_endpoint_exclusion
  AllS.Units.N_GI.N_continuous_annulus.N_energy_bridge
  AllS.Units.N_GI.N_outer_annulus.N_energy_bridge
  AllS.Units.N_GI.N_continuous_annulus.N_rational_surrogate
  AllS.Units.N_GI.N_continuous_annulus.N_contraction_helpers
  AllS.Units.N_G.N_cycle_decomposition
  AllS.Units.N_G.N_edge_cost
  AllS.Units.N_GI.N_cycle_winding.N_angle_sum_integer
  AllS.Units.N_GI.N_cycle_winding.N_winding_cases
  AllS.Units.N_GI.N_cycle_winding.N_assemble
  AllS.Units.N_G.N_spanning_cube
-/

-- ===================== AllS.Units.N_GI.N_continuous_annulus.N_polynomial_positive =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def annulusA : ℝ := 1321/1000
def annulusB : ℝ := 621/1000
def annulusD : ℝ := 351/10000
def annulusW : ℝ := 1083/50
def annulusBeta : ℝ := 128/125
def annulusE : ℝ := 800/(1477*97)
def annulusK : ℝ := 77/100
def annulusV (x : ℝ) : ℝ := annulusA*x-annulusB-annulusD*x^2
def annulusP (x : ℝ) : ℝ :=
  (annulusA-2*annulusD*x)*annulusV x-annulusE*x*annulusW*(1+annulusBeta*annulusV x)

theorem annulus_endpoint_bounds :
    1/3<annulusP annulusK ∧ 11/50<annulusP 6 ∧ 3/8<annulusV annulusK := by
  norm_num [annulusP,annulusV,annulusA,annulusB,annulusD,annulusW,annulusBeta,annulusE,annulusK]

theorem annulus_polynomial_chord (x : ℝ) :
    annulusP x-((6-x)*annulusP annulusK+(x-annulusK)*annulusP 6)/(6-annulusK)=
    (x-annulusK)*(6-x)*(3*annulusA*annulusD+annulusE*annulusW*annulusBeta*annulusA-
      (2*annulusD^2+annulusE*annulusW*annulusBeta*annulusD)*(annulusK+6+x)) := by
  dsimp [annulusP,annulusV,annulusA,annulusB,annulusD,annulusW,annulusBeta,annulusE,annulusK]
  ring

theorem continuous_annulus_polynomial_positive (x : ℝ) (hlo : annulusK≤x) (hhi : x≤6) :
    0<annulusP x ∧ 3/8<annulusV x ∧ 0<annulusA-2*annulusD*x := by
  obtain ⟨hp0,hp1,hv0⟩ := annulus_endpoint_bounds
  have hc : 0≤3*annulusA*annulusD+annulusE*annulusW*annulusBeta*annulusA-
      (2*annulusD^2+annulusE*annulusW*annulusBeta*annulusD)*(annulusK+6+x) := by
    norm_num [annulusA,annulusB,annulusD,annulusW,annulusBeta,annulusE,annulusK]
    linarith
  have hg := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)) hc
  rw [←annulus_polynomial_chord] at hg
  have hden : 0<6-annulusK := by norm_num [annulusK]
  have hchord : 0<((6-x)*annulusP annulusK+(x-annulusK)*annulusP 6)/(6-annulusK) := by
    apply div_pos _ hden
    have h0 := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hp0.le)
    have h1 := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hp1.le)
    dsimp [annulusK] at hlo h0 h1 ⊢
    nlinarith
  have hvcoef : 0≤annulusA-annulusD*(x+annulusK) := by
    norm_num [annulusA,annulusD,annulusK]
    linarith
  have hv := mul_nonneg (sub_nonneg.mpr hlo) hvcoef
  have hveq : annulusV x-annulusV annulusK=(x-annulusK)*(annulusA-annulusD*(x+annulusK)) := by
    dsimp [annulusV]
    ring
  rw [←hveq] at hv
  refine ⟨by linarith,by linarith,?_⟩
  norm_num [annulusA,annulusD]
  linarith

#print axioms continuous_annulus_polynomial_positive
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_basic.N_centering_projection =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def contactInner (x y : ContactIndex→ℝ) : ℝ := ∑ e, contactWeight e*x e*y e
def contactNorm (x : ContactIndex→ℝ) : ℝ := √(∑ e, contactWeight e*(x e)^2)
def contactMean (x : ContactIndex→ℝ) : ℝ := (∑ e, contactWeight e*x e)/contactTotalWeight
def contactCenter (x : ContactIndex→ℝ) (e : ContactIndex) : ℝ := x e-contactMean x
def contactWeightedVector (x : ContactIndex→ℝ) : EuclideanSpace ℝ ContactIndex :=
  WithLp.toLp 2 (fun e=>√(contactWeight e)*x e)

theorem contactTotalWeight_pos : 0<contactTotalWeight := by
  dsimp [contactTotalWeight]
  positivity

theorem contactWeight_pos (e : ContactIndex) : 0<contactWeight e := by
  linarith [contactWeight_ge_one e]

theorem contactNorm_nonneg (x : ContactIndex→ℝ) : 0≤contactNorm x := Real.sqrt_nonneg _

theorem contactNorm_sq (x : ContactIndex→ℝ) :
    (contactNorm x)^2=∑ e, contactWeight e*(x e)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun e _=>mul_nonneg (contactWeight_pos e).le (sq_nonneg _)))

theorem contactNorm_eq_norm (x : ContactIndex→ℝ) : contactNorm x=‖contactWeightedVector x‖ := by
  have he : ‖contactWeightedVector x‖^2=∑ e, contactWeight e*(x e)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro e _
    change ‖√(contactWeight e)*x e‖^2=contactWeight e*(x e)^2
    rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (contactWeight_pos e).le]
  nlinarith [contactNorm_sq x,contactNorm_nonneg x,norm_nonneg (contactWeightedVector x)]

theorem contactNorm_add_le (x y : ContactIndex→ℝ) :
    contactNorm (fun e=>x e+y e)≤contactNorm x+contactNorm y := by
  have he : contactWeightedVector (fun e=>x e+y e)=contactWeightedVector x+contactWeightedVector y := by
    ext e
    simp [contactWeightedVector,mul_add]
  simp only [contactNorm_eq_norm,he]
  exact norm_add_le _ _

theorem contactNorm_smul (c : ℝ) (x : ContactIndex→ℝ) :
    contactNorm (fun e=>c*x e)=|c| *contactNorm x := by
  have he : contactWeightedVector (fun e=>c*x e)=c • contactWeightedVector x := by
    ext e
    simp [contactWeightedVector]
    ring
  rw [contactNorm_eq_norm,he,norm_smul,Real.norm_eq_abs,←contactNorm_eq_norm]

theorem contactNorm_neg (x : ContactIndex→ℝ) : contactNorm (fun e=>-x e)=contactNorm x := by
  simpa using contactNorm_smul (-1) x

theorem contactMean_add (x y : ContactIndex→ℝ) :
    contactMean (fun e=>x e+y e)=contactMean x+contactMean y := by
  simp [contactMean,mul_add,Finset.sum_add_distrib,add_div]

theorem contactMean_smul (c : ℝ) (x : ContactIndex→ℝ) :
    contactMean (fun e=>c*x e)=c*contactMean x := by
  unfold contactMean
  have he : (∑ e, contactWeight e*(c*x e))=c*(∑ e, contactWeight e*x e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _; ring
  rw [he]
  ring

theorem contactMean_const (c : ℝ) : contactMean (fun _=>c)=c := by
  simp only [contactMean,←Finset.sum_mul,contactWeight_sum]
  field_simp [contactTotalWeight_pos.ne']

theorem contactMean_center (x : ContactIndex→ℝ) : contactMean (contactCenter x)=0 := by
  unfold contactCenter
  simp only [sub_eq_add_neg,contactMean_add]
  rw [contactMean_const]
  ring





theorem contactCenter_add (x y : ContactIndex→ℝ) :
    contactCenter (fun e=>x e+y e)=fun e=>contactCenter x e+contactCenter y e := by
  funext e
  simp only [contactCenter,contactMean_add]
  ring

theorem contactCenter_smul (c : ℝ) (x : ContactIndex→ℝ) :
    contactCenter (fun e=>c*x e)=fun e=>c*contactCenter x e := by
  funext e
  simp only [contactCenter,contactMean_smul]
  ring

theorem contactCenter_of_mean_zero (x : ContactIndex→ℝ) (hx : contactMean x=0) : contactCenter x=x := by
  funext e
  simp [contactCenter,hx]

theorem contactMean_mul_total (x : ContactIndex→ℝ) :
    contactTotalWeight*contactMean x=∑ e, contactWeight e*x e := by
  unfold contactMean
  field_simp [contactTotalWeight_pos.ne']

theorem contactCenter_square_identity (x : ContactIndex→ℝ) :
    (contactNorm (contactCenter x))^2+contactTotalWeight*(contactMean x)^2=(contactNorm x)^2 := by
  simp only [contactNorm_sq,contactCenter]
  have he : (∑ e, contactWeight e*(x e-contactMean x)^2)=
      (∑ e, contactWeight e*(x e)^2)-2*contactMean x*(∑ e, contactWeight e*x e)+
        (contactMean x)^2*(∑ e, contactWeight e) := by
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [he,contactWeight_sum,←contactMean_mul_total x]
  ring

theorem contactNorm_center_le (x : ContactIndex→ℝ) : contactNorm (contactCenter x)≤contactNorm x := by
  have h := contactCenter_square_identity x
  nlinarith [contactNorm_nonneg (contactCenter x),contactNorm_nonneg x,
    mul_nonneg contactTotalWeight_pos.le (sq_nonneg (contactMean x))]






























end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_basic.N_remainder_norm =====================
section


set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def varianceSigmaH : ℝ := (11/50)*√(contactTotalWeight/4)
def varianceSigma : ℝ := 2+varianceSigmaH
def contactLinearArray (q : TangentCoordinates) (e : ContactIndex) : ℝ :=
  contactLinear q e.1 (contactNext e)
def contactQuadraticArray (q : TangentCoordinates) (e : ContactIndex) : ℝ :=
  contactQuadratic q e.1 (contactNext e)
def contactRemainderArray (q : TangentCoordinates) (e : ContactIndex) : ℝ :=
  contactRemainder q e.1 (contactNext e)
def contactDeltaArray (q : TangentCoordinates) (e : ContactIndex) : ℝ :=
  contactDelta q e.1 (contactNext e)

theorem contact_incident_sum (u : Fin 8→ℝ) :
    (∑ e : ContactIndex, contactWeight e*(u e.1+u (contactNext e)))=
      (contactTotalWeight/4)*(∑ i, u i) := by
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,contactWeight,contactNext,
    contactTotalWeight,contactKappa_formula,Fin.add_def,Fin.succ]
  ring

theorem contactArray_expansion (q : TangentCoordinates) (hq : ‖q‖≤3/10) :
    contactDeltaArray q=fun e=>contactLinearArray q e+contactQuadraticArray q e+contactRemainderArray q e := by
  funext e
  apply contact_taylor_exact_expansion q hq
  rw [packingReference_inner_cyclic,if_neg (contactNext_ne e),if_pos (contactNext_contact e)]

theorem contactRemainderArray_bound (q : TangentCoordinates) (hq : ‖q‖≤3/10) (e : ContactIndex) :
    |contactRemainderArray q e|≤(11/50)*(‖tangentVector q e.1‖^2+‖tangentVector q (contactNext e)‖^2) := by
  have hc : inner ℝ (packingReference e.1) (packingReference (contactNext e))=packingHeight := by
    rw [packingReference_inner_cyclic,if_neg (contactNext_ne e),if_pos (contactNext_contact e)]
  obtain ⟨h,hcU⟩ := contact_taylor_cubic_remainder q hq e.1 (contactNext e) hc
  exact h.trans (mul_le_mul_of_nonneg_right hcU.le (by positivity))

theorem contactRemainderArray_norm (q : TangentCoordinates) (hq : ‖q‖≤3/10) :
    contactNorm (contactRemainderArray q)≤varianceSigmaH*‖q‖^2 := by
  have hpoint (e : ContactIndex) : (contactRemainderArray q e)^2≤
      (11/50:ℝ)^2*‖q‖^2*(‖tangentVector q e.1‖^2+‖tangentVector q (contactNext e)‖^2) := by
    have h := contactRemainderArray_bound q hq e
    have hb := tangentVector_pair_norm_sq q e.1 (contactNext e) (contactNext_ne e)
    have hbP : 0≤‖tangentVector q e.1‖^2+‖tangentVector q (contactNext e)‖^2 := by positivity
    have h1 := mul_nonneg (sub_nonneg.mpr h) (by positivity : 0≤
      (11/50:ℝ)*(‖tangentVector q e.1‖^2+‖tangentVector q (contactNext e)‖^2)+|contactRemainderArray q e|)
    have h2 := mul_nonneg (sub_nonneg.mpr hb) hbP
    nlinarith [sq_abs (contactRemainderArray q e)]
  have hs : (contactNorm (contactRemainderArray q))^2≤
      (11/50:ℝ)^2*‖q‖^2*((contactTotalWeight/4)*‖q‖^2) := by
    rw [contactNorm_sq]
    calc
      _ ≤ ∑ e : ContactIndex, contactWeight e*((11/50:ℝ)^2*‖q‖^2*
          (‖tangentVector q e.1‖^2+‖tangentVector q (contactNext e)‖^2)) :=
        Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left (hpoint e) (contactWeight_pos e).le)
      _ = (11/50:ℝ)^2*‖q‖^2*(∑ e : ContactIndex, contactWeight e*
          (‖tangentVector q e.1‖^2+‖tangentVector q (contactNext e)‖^2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _; ring
      _ = _ := by rw [contact_incident_sum (fun i=>‖tangentVector q i‖^2),tangentVector_sum_norm_sq]
  have hroot : (√(contactTotalWeight/4))^2=contactTotalWeight/4 :=
    Real.sq_sqrt (div_nonneg contactTotalWeight_pos.le (by norm_num))
  have hvP : 0≤varianceSigmaH := by dsimp [varianceSigmaH]; positivity
  have hv : varianceSigmaH^2=(11/50:ℝ)^2*(contactTotalWeight/4) := by
    dsimp [varianceSigmaH]
    rw [mul_pow,hroot]
  have hsq : (contactNorm (contactRemainderArray q))^2≤(varianceSigmaH*‖q‖^2)^2 := by
    rw [mul_pow,hv]
    nlinarith [hs]
  nlinarith [contactNorm_nonneg (contactRemainderArray q),mul_nonneg hvP (sq_nonneg ‖q‖)]

theorem variance_basic_remainder_norm (q : TangentCoordinates) (hq : ‖q‖≤3/10) :
    contactNorm (contactCenter (contactRemainderArray q))≤varianceSigmaH*‖q‖^2 :=
  (contactNorm_center_le _).trans (contactRemainderArray_norm q hq)

#print axioms variance_basic_remainder_norm
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_basic.N_lower_helpers =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def varianceMu : ℝ := 59546/15625

theorem contactLinearArray_mean (q : TangentCoordinates) : contactMean (contactLinearArray q)=0 := by
  unfold contactMean contactLinearArray
  rw [contact_spectrum_stress_zero,zero_div]

theorem contactLinearArray_norm_lower (q : TangentCoordinates) (hq : q∈rotationSlice) :
    √varianceMu*‖q‖≤contactNorm (contactLinearArray q) := by
  have h := contact_spectrum_physical_weighted q hq
  have he := contactNorm_sq (contactLinearArray q)
  have hm := Real.sq_sqrt (show 0≤varianceMu by norm_num [varianceMu])
  change varianceMu*‖q‖^2≤_ at h
  change (contactNorm (contactLinearArray q))^2=∑ e, contactWeight e*(contactLinear q e.1 (contactNext e))^2 at he
  have hp : 0≤√varianceMu*‖q‖ := by positivity
  nlinarith [contactNorm_nonneg (contactLinearArray q)]

theorem contactNorm_reverse_three (x y z : ContactIndex→ℝ) :
    contactNorm x≤contactNorm (fun e=>x e+y e+z e)+contactNorm y+contactNorm z := by
  have he : x=(fun e=>(x e+y e+z e)+(-y e)+(-z e)) := by funext e;ring
  calc
    _ = contactNorm (fun e=>(x e+y e+z e)+(-y e)+(-z e)) := congrArg contactNorm he
    _ ≤ contactNorm (fun e=>(x e+y e+z e)+(-y e))+contactNorm (fun e=>-z e) := contactNorm_add_le _ _
    _ ≤ (contactNorm (fun e=>x e+y e+z e)+contactNorm (fun e=>-y e))+contactNorm (fun e=>-z e) :=
      add_le_add (contactNorm_add_le _ _) (le_refl _)
    _ = _ := by rw [contactNorm_neg,contactNorm_neg]

theorem centered_delta_expansion (q : TangentCoordinates) (hq : ‖q‖≤3/10) :
    contactCenter (contactDeltaArray q)=fun e=>contactLinearArray q e+
      contactCenter (contactQuadraticArray q) e+contactCenter (contactRemainderArray q) e := by
  rw [contactArray_expansion q hq,contactCenter_add,contactCenter_add,
    contactCenter_of_mean_zero _ (contactLinearArray_mean q)]













end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_basic.N_shifted_helpers =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem centered_balanced_expansion (p : ℝ) (q : TangentCoordinates) (hq : ‖q‖≤3/10) :
    contactCenter (balancedX p q)=fun e=>contactLinearArray ((p/tau) • q-balancedReference) e+
      (p/tau)*contactCenter (contactQuadraticArray q) e+(p/tau)*contactCenter (contactRemainderArray q) e := by
  have hX : balancedX p q=(fun e=>(p/tau)*contactDeltaArray q e+(-1)*balancedZ e) := by
    funext e
    simp [balancedX,contactDeltaArray,sub_eq_add_neg]
  have hz : contactCenter balancedZ=balancedZ := by
    apply contactCenter_of_mean_zero
    simp only [contactMean,balancedZ_mean,zero_div]
  have hl (e : ContactIndex) : contactLinearArray ((p/tau) • q-balancedReference) e=
      (p/tau)*contactLinearArray q e-balancedZ e := by
    change referencePairDerivative e.1 (contactNext e) ((p/tau) • q-balancedReference)=_
    rw [map_sub,map_smul,referencePairDerivative_apply,referencePairDerivative_apply,balancedReference_contact]
    rfl
  rw [hX,contactCenter_add,contactCenter_smul,contactCenter_smul,hz,centered_delta_expansion q hq]
  funext e
  rw [hl]
  ring

theorem shifted_variance_of_quadratic (p : ℝ) (hp : 0≤p) (q : TangentCoordinates)
    (hq : q∈rotationSlice) (hr : ‖q‖≤3/10)
    (hM : contactNorm (contactCenter (contactQuadraticArray q))≤2*‖q‖^2) :
    √varianceMu*((p*‖q‖)/tau-balancedRefNorm)-varianceSigma*p*‖q‖^2/tau≤
      contactNorm (contactCenter (balancedX p q)) := by
  have hc : 0≤p/tau := div_nonneg hp tau_pos.le
  have hslice : (p/tau) • q-balancedReference∈rotationSlice :=
    rotationSlice.sub_mem (rotationSlice.smul_mem _ hq) balancedReference_mem_slice
  have hlinear := contactLinearArray_norm_lower _ hslice
  have hnorm := norm_sub_norm_le ((p/tau) • q) balancedReference
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,balancedReference_norm] at hnorm
  have hL := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg varianceMu)
  have hR := variance_basic_remainder_norm q hr
  have h := contactNorm_reverse_three (contactLinearArray ((p/tau) • q-balancedReference))
    (fun e=>(p/tau)*contactCenter (contactQuadraticArray q) e)
    (fun e=>(p/tau)*contactCenter (contactRemainderArray q) e)
  rw [←centered_balanced_expansion p q hr,contactNorm_smul,contactNorm_smul,abs_of_nonneg hc] at h
  have hME := mul_le_mul_of_nonneg_left hM hc
  have hRE := mul_le_mul_of_nonneg_left hR hc
  dsimp [varianceSigma]
  simp only [div_eq_mul_inv] at hL hlinear h hME hRE ⊢
  nlinarith

#print axioms shifted_variance_of_quadratic
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_continuous_annulus.N_log_derivative =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def massOneBeta (W : ℝ) : ℝ := twoValueA W 1+twoValueB W 1

theorem massOne_parameters (W : ℝ) (hW : 1<W) :
    0 < twoValueA W 1 ∧ 0 < massOneBeta W ∧
    twoValueA W 1=(W-1)*twoValueB W 1 ∧
    twoValueA W 1*massOneBeta W=1 ∧ massOneBeta W=W*twoValueB W 1 := by
  obtain ⟨hA,hB,hbal,h1,h2,hC⟩ := twoValue_coefficients W 1 (by norm_num) hW
  simp only [one_mul,mul_one] at hbal h1
  refine ⟨hA,by dsimp [massOneBeta]; linarith,hbal,h1,?_⟩
  dsimp [massOneBeta]
  linarith

theorem massOne_exp_factor (W v : ℝ) :
    twoValueExp W v 1=exp (-v*twoValueA W 1)*(1+(W-1)*exp (massOneBeta W*v)) := by
  have he : exp (-v*twoValueA W 1)*exp (massOneBeta W*v)=exp (v*twoValueB W 1) := by
    rw [←Real.exp_add]
    congr 1
    dsimp [massOneBeta]
    ring
  change 1*exp (-v*twoValueA W 1)+(W-1)*exp (v*twoValueB W 1)=_
  rw [one_mul]
  rw [mul_add,mul_one]
  rw [show exp (-v*twoValueA W 1)*((W-1)*exp (massOneBeta W*v))=
    (W-1)*(exp (-v*twoValueA W 1)*exp (massOneBeta W*v)) by ring,he]

theorem massOne_log_hasDerivAt (W v : ℝ) (hW : 1<W) (hv : 0<v) :
    HasDerivAt (fun t=>log (twoValueExp W t 1))
      (twoValueA W 1*(exp (massOneBeta W*v)-1)/(1+(W-1)*exp (massOneBeta W*v))) v := by
  obtain ⟨hA,hb,hbal,hAb,hbW⟩ := massOne_parameters W hW
  have hden : 0<1+(W-1)*exp (massOneBeta W*v) := by positivity
  have hf : 0<twoValueExp W v 1 := by rw [massOne_exp_factor]; positivity
  have hd := (weighted_monotonicity_variance_derivative W v 1 hv (by norm_num) hW).1
  have hc := (twoValue_coefficients W 1 (by norm_num) hW).2.2.2.2.2
  simp only [one_mul] at hc
  have hsplit : exp (v*twoValueB W 1)=exp (-v*twoValueA W 1)*exp (massOneBeta W*v) := by
    rw [←Real.exp_add]
    congr 1
    dsimp [massOneBeta]
    ring
  convert! hd.log hf.ne' using 1
  dsimp [twoValueVarianceDeriv]
  simp only [one_mul]
  rw [←hc,hsplit,massOne_exp_factor]
  field_simp
  <;> ring

theorem massOne_log_derivative_lower (W v : ℝ) (hW : 1<W) (hv : 0<v) :
    v/(W*(1+massOneBeta W*v))≤
      twoValueA W 1*(exp (massOneBeta W*v)-1)/(1+(W-1)*exp (massOneBeta W*v)) := by
  obtain ⟨hA,hb,hbal,hAb,hbW⟩ := massOne_parameters W hW
  have hden : 0<1+(W-1)*exp (massOneBeta W*v) := by positivity
  have hden2 : 0<W*(1+massOneBeta W*v) := by positivity
  apply (div_le_div_iff₀ hden2 hden).mpr
  have he : 0≤exp (massOneBeta W*v)-1-massOneBeta W*v := by
    linarith [Real.add_one_le_exp (massOneBeta W*v)]
  have hh := mul_nonneg (show 0≤W*twoValueA W 1+v by positivity) he
  have hsq : 0 ≤ massOneBeta W*v^2 := by positivity
  have hid : twoValueA W 1*(exp (massOneBeta W*v)-1)*(W*(1+massOneBeta W*v))-
      v*(1+(W-1)*exp (massOneBeta W*v))=
      (W*twoValueA W 1+v)*(exp (massOneBeta W*v)-1-massOneBeta W*v)+massOneBeta W*v^2 := by
    linear_combination W*v*exp (massOneBeta W*v)*hAb
  linarith

#print axioms massOne_log_hasDerivAt
#print axioms massOne_log_derivative_lower
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_continuous_annulus.N_scalar_constants =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem annulus_mu_bounds : (19521:ℝ)/10000<√varianceMu ∧ √varianceMu<9761/5000 := by
  have h : (√varianceMu)^2=(59546:ℝ)/15625 := Real.sq_sqrt (show 0≤varianceMu by norm_num [varianceMu])
  constructor <;> nlinarith [Real.sqrt_nonneg varianceMu]

theorem annulus_reference_denominator : (6212:ℝ)/10000<√(2*packingHeight*(1-packingHeight)) := by
  obtain ⟨_,ha,_,ht,_,_,_,_⟩ := tail_geometric_constants
  have hl : (653:ℝ)/2500<packingHeight := by dsimp [tau] at ht; linarith
  have hm := mul_pos (sub_pos.mpr hl) (show 0<1-packingHeight-653/2500 by linarith)
  have hs := Real.sq_sqrt (show 0≤2*packingHeight*(1-packingHeight) from
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
  nlinarith [Real.sqrt_nonneg (2*packingHeight*(1-packingHeight))]

theorem annulus_sigma_bound : varianceSigma<314/125 := by
  obtain ⟨_,_,_,_,_,_,_,hW⟩ := tail_geometric_constants
  have hs := Real.sq_sqrt (div_nonneg contactTotalWeight_pos.le (by norm_num : (0:ℝ)≤4))
  have hr : √(contactTotalWeight/4)<2327/1000 := by nlinarith [Real.sqrt_nonneg (contactTotalWeight/4)]
  dsimp [varianceSigma,varianceSigmaH]
  linarith

theorem annulus_coefficient_bounds (p : ℝ) (hp : (97:ℝ)/2≤p) :
    annulusA<√varianceMu/tau ∧ √varianceMu*balancedRefNorm<annulusB ∧
    varianceSigma/(tau*p)<annulusD := by
  obtain ⟨hmL,hmU⟩ := annulus_mu_bounds
  obtain ⟨_,_,htL,htU,_,_,_,_⟩ := tail_geometric_constants
  have hden := annulus_reference_denominator
  have hs := annulus_sigma_bound
  have hpP : 0<p := by linarith
  refine ⟨?_,?_,?_⟩
  · apply (lt_div_iff₀ tau_pos).mpr
    dsimp [annulusA]
    linarith
  · obtain ⟨_,hdU,_,_,_,_⟩ := tail_d_constants
    have hdP := balancedD_pos
    have hmP : 0<√varianceMu := by linarith
    dsimp [balancedRefNorm,annulusB]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by linarith : 0<√(2*packingHeight*(1-packingHeight)))).mpr
    have hh := mul_pos (sub_pos.mpr hmU) (sub_pos.mpr hdU)
    nlinarith
  · apply (div_lt_iff₀ (mul_pos tau_pos hpP)).mpr
    have hh := mul_nonneg (sub_nonneg.mpr htL.le) (sub_nonneg.mpr hp)
    dsimp [annulusD]
    nlinarith

def annulusActualV (p x : ℝ) : ℝ := √varianceMu*(x/tau-balancedRefNorm)-varianceSigma*x^2/(tau*p)

theorem annulus_actual_surrogate (p x : ℝ) (hp : (97:ℝ)/2≤p) (hx : 0<x) :
    annulusV x<annulusActualV p x ∧
    annulusA-2*annulusD*x<√varianceMu/tau-2*(varianceSigma/(tau*p))*x := by
  obtain ⟨hA,hB,hD⟩ := annulus_coefficient_bounds p hp
  have hAx := mul_pos (sub_pos.mpr hA) hx
  have hDx := mul_pos (sub_pos.mpr hD) hx
  have hDxx := mul_pos (sub_pos.mpr hD) (sq_pos_of_pos hx)
  have he : annulusActualV p x=(√varianceMu/tau)*x-√varianceMu*balancedRefNorm-(varianceSigma/(tau*p))*x^2 := by
    dsimp [annulusActualV]
    ring
  rw [he]
  dsimp [annulusV]
  constructor <;> nlinarith

#print axioms annulus_coefficient_bounds
#print axioms annulus_actual_surrogate

theorem annulus_weight_beta_bounds :
    1<contactTotalWeight ∧ contactTotalWeight<annulusW ∧
    0 < massOneBeta contactTotalWeight ∧ massOneBeta contactTotalWeight<annulusBeta := by
  obtain ⟨_,_,_,_,_,_,hwL,hwU⟩ := tail_geometric_constants
  have hW : 1<contactTotalWeight := by linarith
  obtain ⟨hA,hb,hbal,hAb,hbW⟩ := massOne_parameters contactTotalWeight hW
  have hsq : (massOneBeta contactTotalWeight)^2*(contactTotalWeight-1)=contactTotalWeight := by
    calc
      _ = contactTotalWeight*((contactTotalWeight-1)*twoValueB contactTotalWeight 1*massOneBeta contactTotalWeight) := by rw [hbW];ring
      _ = _ := by rw [←hbal,hAb,mul_one]
  refine ⟨hW,by dsimp [annulusW];linarith,hb,?_⟩
  by_contra hh
  have hh2 : annulusBeta^2≤(massOneBeta contactTotalWeight)^2 := by
    have hh1 : annulusBeta≤ massOneBeta contactTotalWeight := le_of_not_gt hh
    nlinarith [show 0<annulusBeta by norm_num [annulusBeta]]
  have hmul := mul_nonneg (sub_nonneg.mpr hh2) (sub_nonneg.mpr hW.le)
  dsimp [annulusBeta] at hmul
  nlinarith

theorem annulus_mean_derivative_coefficient (p : ℝ) (hp : (97:ℝ)/2≤p) :
    2/(5*tau*p)<annulusE := by
  have hpP : 0<p := by linarith
  have ht := tail_geometric_constants.2.2.1
  have hm := mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hp)
  apply (div_lt_iff₀ (by positivity : 0<5*tau*p)).mpr
  dsimp [annulusE]
  nlinarith

#print axioms annulus_weight_beta_bounds
#print axioms annulus_mean_derivative_coefficient
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_outer_annulus.N_concave_scalar =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def outerRadicand (r : ℝ) : ℝ := 17/5-(15/4)*r^2
def outerF (r : ℝ) : ℝ := r*√(outerRadicand r)-varianceSigmaH*r^2
def outerAlpha : ℝ := twoValueB contactTotalWeight 1
def outerH (r : ℝ) : ℝ := outerAlpha*outerF r-r^2/5
def outerFDeriv (r : ℝ) : ℝ := √(outerRadicand r)-(15/4)*r^2/√(outerRadicand r)-2*varianceSigmaH*r
def outerFSecond (r : ℝ) : ℝ := -(45/4)*r/√(outerRadicand r)-(225/16)*r^3/(√(outerRadicand r))^3-2*varianceSigmaH

theorem outer_radical_positive (r : ℝ) (hr0 : 0≤r) (hr3 : r≤3/10) : 0<outerRadicand r := by
  dsimp [outerRadicand]
  nlinarith

theorem outer_root_hasDerivAt (r : ℝ) (hr : 0<outerRadicand r) :
    HasDerivAt (fun t=>√(outerRadicand t)) (-(15/4)*r/√(outerRadicand r)) r := by
  have h := ((hasDerivAt_const r (17/5:ℝ)).sub (((hasDerivAt_id r).pow 2).const_mul (15/4))).sqrt hr.ne'
  convert! h using 1 <;> dsimp [outerRadicand,id] <;> ring

theorem outerF_hasDerivAt (r : ℝ) (hr : 0<outerRadicand r) :
    HasDerivAt outerF (outerFDeriv r) r := by
  have h := ((hasDerivAt_id r).mul (outer_root_hasDerivAt r hr)).sub
    (((hasDerivAt_id r).pow 2).const_mul varianceSigmaH)
  convert! h using 1 <;> dsimp [outerF,outerFDeriv,id] <;> ring

theorem outerFDeriv_hasDerivAt (r : ℝ) (hr : 0<outerRadicand r) :
    HasDerivAt outerFDeriv (outerFSecond r) r := by
  have hroot := outer_root_hasDerivAt r hr
  have hrootP : 0<√(outerRadicand r) := Real.sqrt_pos.mpr hr
  have h := (hroot.sub ((((hasDerivAt_id r).pow 2).const_mul (15/4)).div hroot hrootP.ne')).sub
    ((hasDerivAt_id r).const_mul (2*varianceSigmaH))
  convert! h using 1
  dsimp [outerFSecond,id]
  field_simp [hrootP.ne']
  <;> ring

theorem outerH_hasDerivAt (r : ℝ) (hr : 0<outerRadicand r) :
    HasDerivAt outerH (outerAlpha*outerFDeriv r-2*r/5) r := by
  convert! ((outerF_hasDerivAt r hr).const_mul outerAlpha).sub
    (((hasDerivAt_id r).pow 2).div_const 5) using 1
  dsimp only [id]
  ring

theorem outerH_second_derivative (r : ℝ) (hr : 0<outerRadicand r) :
    HasDerivAt (deriv outerH) (outerAlpha*outerFSecond r-2/5) r := by
  have hd : HasDerivAt (fun t=>outerAlpha*outerFDeriv t-2*t/5) (outerAlpha*outerFSecond r-2/5) r := by
    convert! ((outerFDeriv_hasDerivAt r hr).const_mul outerAlpha).sub
      (((hasDerivAt_id r).const_mul 2).div_const 5) using 1 <;> ring
  apply hd.congr_of_eventuallyEq
  have hc : ContinuousAt outerRadicand r := by unfold outerRadicand;fun_prop
  filter_upwards [hc.eventually (isOpen_Ioi.mem_nhds hr)] with t ht
  exact (outerH_hasDerivAt t ht).deriv

theorem outerH_second_neg (r : ℝ) (hr0 : 0≤r) (hr3 : r≤3/10) : outerAlpha*outerFSecond r-2/5<0 := by
  have hroot : 0<√(outerRadicand r) := Real.sqrt_pos.mpr (outer_radical_positive r hr0 hr3)
  have hA : 0<outerAlpha := (twoValue_coefficients contactTotalWeight 1 (by norm_num) annulus_weight_beta_bounds.1).2.1
  have hsig : 0≤varianceSigmaH := by dsimp [varianceSigmaH];positivity
  have hf : outerFSecond r≤0 := by
    have h1 : 0≤(45/4:ℝ)*r/√(outerRadicand r) := by positivity
    have h2 : 0≤(225/16:ℝ)*r^3/(√(outerRadicand r))^3 := by positivity
    dsimp [outerFSecond]
    simp only [neg_mul,neg_div]
    linarith
  have hh := mul_nonpos_of_nonneg_of_nonpos hA.le hf
  linarith

theorem outerH_strictConcave : StrictConcaveOn ℝ (Set.Icc 0 (3/10)) outerH := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 (3/10))
  · intro r hr
    exact (outerH_hasDerivAt r (outer_radical_positive r hr.1 hr.2)).continuousAt.continuousWithinAt
  · intro r hr
    have hr' : r∈Set.Icc (0:ℝ) (3/10) := interior_subset hr
    have hd := outerH_second_derivative r (outer_radical_positive r hr'.1 hr'.2)
    change deriv (deriv outerH) r<0
    rw [hd.deriv]
    exact outerH_second_neg r hr'.1 hr'.2










end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_outer_annulus.N_scalar_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem outer_alpha_bounds : (47:ℝ)/1000<outerAlpha ∧ outerAlpha<1/20 := by
  obtain ⟨_,_,_,_,_,_,hWL,hWU⟩ := tail_geometric_constants
  have hW : 1<contactTotalWeight := by linarith
  have hA : 0<outerAlpha := (twoValue_coefficients contactTotalWeight 1 (by norm_num) hW).2.1
  have hs : outerAlpha^2=1/(contactTotalWeight*(contactTotalWeight-1)) := by
    exact Real.sq_sqrt (by positivity)
  have hp : 0<contactTotalWeight*(contactTotalWeight-1) := by positivity
  have hid : outerAlpha^2*(contactTotalWeight*(contactTotalWeight-1))=1 := (eq_div_iff hp.ne').mp hs
  have hprodL : (440:ℝ)<contactTotalWeight*(contactTotalWeight-1) := by nlinarith
  have hprodU : contactTotalWeight*(contactTotalWeight-1)<(450:ℝ) := by nlinarith
  have hl := mul_lt_mul_of_pos_left hprodU (sq_pos_of_pos hA)
  have hu := mul_lt_mul_of_pos_left hprodL (sq_pos_of_pos hA)
  rw [hid] at hl hu
  constructor <;> nlinarith

theorem outer_Z_bound : balancedZNorm<(121:ℝ)/100 := by
  obtain ⟨_,_,_,_,hkL,hkU,_,_⟩ := tail_geometric_constants
  obtain ⟨hdL,hdU,_,_,_,_⟩ := tail_d_constants
  have hkP : 0<contactKappa := by linarith
  have hdP := balancedD_pos
  have hs : balancedZNorm^2=8*contactKappa*(contactKappa+1)*balancedD^2 := Real.sq_sqrt (by positivity)
  have hb : 8*contactKappa*(contactKappa+1)*balancedD^2 <
      (8:ℝ)*(1708/1000)*(2708/1000)*(198/1000)^2 := by
    gcongr <;> linarith
  have hz : 0≤balancedZNorm := by dsimp [balancedZNorm];positivity
  norm_num at hb
  nlinarith

theorem outer_prefactor_bound : (147:ℝ)/10<balancedLambda*(contactTotalWeight-1) := by
  obtain ⟨_,hl,_,_⟩ := tail_lambda_constants
  obtain ⟨_,_,_,_,_,_,hw,_⟩ := tail_geometric_constants
  have hh := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hw)
  nlinarith

theorem outerF_linear_lower (r : ℝ) (hr0 : 0≤r) (hr3 : r≤3/10) : (159:ℝ)/100*r≤outerF r := by
  have hrad := outer_radical_positive r hr0 hr3
  -- Keep the same square-root expression in the identity and comparison.
  have hs : (√(outerRadicand r))^2=(17:ℝ)/5-(15/4)*r^2 := Real.sq_sqrt hrad.le
  have hroot : (7:ℝ)/4≤√(outerRadicand r) := by
    nlinarith [Real.sqrt_nonneg (outerRadicand r)]
  have hsigma : varianceSigmaH<64/125 := by
    have hh := annulus_sigma_bound
    dsimp [varianceSigma] at hh
    linarith
  have h1 := mul_nonneg (sub_nonneg.mpr hroot) hr0
  have h2 := mul_nonneg (sub_nonneg.mpr hsigma.le) (sq_nonneg r)
  have h3 := mul_nonneg hr0 (sub_nonneg.mpr hr3)
  dsimp [outerF]
  nlinarith

theorem outer_variance_scalar (p r : ℝ) (hp : (97:ℝ)/2≤p) (hrL : 6/p≤r) (hrU : r≤3/10) :
    √contactTotalWeight<(p/tau)*outerF r-balancedZNorm := by
  have hpP : 0<p := by linarith
  have hr0 : 0≤r := (div_nonneg (by norm_num) hpP.le).trans hrL
  have hF := outerF_linear_lower r hr0 hrU
  have hpr : 6≤p*r := by have h := (div_le_iff₀ hpP).mp hrL; nlinarith
  have hh := mul_le_mul_of_nonneg_left hF hpP.le
  have hZ := outer_Z_bound
  obtain ⟨_,_,htL,htU,_,_,_,hW⟩ := tail_geometric_constants
  have hroot : √contactTotalWeight<5 := by
    have hs := Real.sq_sqrt contactTotalWeight_pos.le
    nlinarith [Real.sqrt_nonneg contactTotalWeight]
  have hFprod : (159:ℝ)/100*6≤p*outerF r := by nlinarith
  have ht : tau<(148:ℝ)/100 := by linarith
  have hquot : (621:ℝ)/100<(p/tau)*outerF r := by
    have he : (p/tau)*outerF r=(p*outerF r)/tau := by ring
    rw [he]
    apply (lt_div_iff₀ tau_pos).mpr
    nlinarith
  linarith

#print axioms outer_alpha_bounds
#print axioms outer_variance_scalar
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_outer_annulus.N_endpoint_exclusion =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem outer_left_endpoint (p : ℝ) (hp : (97:ℝ)/2≤p) : (21:ℝ)/100<p*outerH (6/p) := by
  have hpP : 0<p := by linarith
  have hr3 : (6:ℝ)/p≤3/10 := (div_le_iff₀ hpP).mpr (by linarith)
  have hF := outerF_linear_lower (6/p) (by positivity) hr3
  obtain ⟨hA,hAu⟩ := outer_alpha_bounds
  have hAp : 0<outerAlpha := by linarith
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hAp.le) hpP.le
  have he : p*(outerAlpha*((159:ℝ)/100*(6/p))-(6/p)^2/5)=
      (954:ℝ)/100*outerAlpha-36/(5*p) := by
    field_simp [hpP.ne']
    <;> ring
  have hfrac : (36:ℝ)/(5*p)≤72/485 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hH : (954:ℝ)/100*outerAlpha-36/(5*p)≤p*outerH (6/p) := by
    rw [←he]
    dsimp [outerH]
    nlinarith
  linarith

theorem outer_right_endpoint (p : ℝ) (hp : (97:ℝ)/2≤p) : (21:ℝ)/100<p*outerH (3/10) := by
  have hpP : 0<p := by linarith
  have hF := outerF_linear_lower (3/10) (by norm_num) (le_refl _)
  obtain ⟨hA,hAu⟩ := outer_alpha_bounds
  have hAp : 0<outerAlpha := by linarith
  have hh := mul_le_mul_of_nonneg_left hF hAp.le
  have hH : (4419:ℝ)/10^6<outerH (3/10) := by dsimp [outerH];nlinarith
  have hh2 := mul_lt_mul_of_pos_left hH hpP
  nlinarith

theorem outerH_interval_lower (p r : ℝ) (hp : (97:ℝ)/2≤p) (hrL : 6/p≤r) (hrU : r≤3/10) :
    (21:ℝ)/100<p*outerH r := by
  have hpP : 0<p := by linarith
  have h0 : 0≤(6:ℝ)/p := by positivity
  have h3 : (6:ℝ)/p≤3/10 := hrL.trans hrU
  have hm := outerH_strictConcave.concaveOn.min_le_of_mem_Icc
    (show (6/p)∈Set.Icc (0:ℝ) (3/10) from ⟨h0,h3⟩)
    (show (3/10:ℝ)∈Set.Icc (0:ℝ) (3/10) from ⟨by norm_num,le_refl _⟩) ⟨hrL,hrU⟩
  have hl : (21:ℝ)/100/p<outerH (6/p) := (div_lt_iff₀ hpP).mpr (by nlinarith [outer_left_endpoint p hp])
  have hu : (21:ℝ)/100/p<outerH (3/10) := (div_lt_iff₀ hpP).mpr (by nlinarith [outer_right_endpoint p hp])
  have h := (div_lt_iff₀ hpP).mp ((lt_min hl hu).trans_le hm)
  nlinarith

def outerEnergyLower (p r : ℝ) : ℝ := balancedLambda*(contactTotalWeight-1)*
  exp (-outerAlpha*balancedZNorm+(p/tau)*outerH r)

theorem outer_annulus_endpoint_exclusion (p r : ℝ) (hp : (97:ℝ)/2≤p)
    (hrL : 6/p≤r) (hrU : r≤3/10) : (619:ℝ)/40<outerEnergyLower p r := by
  have hH := outerH_interval_lower p r hp hrL hrU
  obtain ⟨hA,hAu⟩ := outer_alpha_bounds
  have hZ := outer_Z_bound
  have hZp : 0≤balancedZNorm := by dsimp [balancedZNorm];positivity
  have hAZ : outerAlpha*balancedZNorm<(121:ℝ)/2000 := by
    calc
      _ ≤ (1/20:ℝ)*balancedZNorm := mul_le_mul_of_nonneg_right hAu.le hZp
      _ < (1/20:ℝ)*(121/100) := mul_lt_mul_of_pos_left hZ (by norm_num)
      _ = _ := by norm_num
  have ht : tau<(148:ℝ)/100 := by have h := tail_geometric_constants.2.2.2.1;linarith
  have hquot : (281:ℝ)/2000<(p/tau)*outerH r := by
    rw [show (p/tau)*outerH r=(p*outerH r)/tau by ring]
    apply (lt_div_iff₀ tau_pos).mpr
    nlinarith
  have he : (2:ℝ)/25< -outerAlpha*balancedZNorm+(p/tau)*outerH r := by linarith
  have hexp : (27:ℝ)/25<exp (-outerAlpha*balancedZNorm+(p/tau)*outerH r) := by
    linarith [Real.add_one_le_exp (-outerAlpha*balancedZNorm+(p/tau)*outerH r)]
  have hpre := outer_prefactor_bound
  have hm := mul_pos (sub_pos.mpr hpre) (sub_pos.mpr hexp)
  dsimp [outerEnergyLower]
  nlinarith

#print axioms outer_annulus_endpoint_exclusion
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_continuous_annulus.N_cubic_exponential =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem exp_cubic_lower (x : ℝ) : 1+x+x^2/2+x^3/6 ≤ exp x := by
  let f2 : ℝ→ℝ := fun t=>exp t-1-t-t^2/2
  let f3 : ℝ→ℝ := fun t=>exp t-1-t-t^2/2-t^3/6
  have hd2 (t : ℝ) : HasDerivAt f2 (exp t-1-t) t := by
    convert! (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).sub
      (((hasDerivAt_id t).pow 2).div_const 2) using 1 <;> dsimp [f2] <;> ring
  have hd3 (t : ℝ) : HasDerivAt f3 (f2 t) t := by
    convert! (hd2 t).sub (((hasDerivAt_id t).pow 3).div_const 6) using 1 <;> dsimp [f2,f3] <;> ring
  have hm2 : Monotone f2 := monotone_of_deriv_nonneg (fun t=>(hd2 t).differentiableAt) (by
    intro t
    rw [(hd2 t).deriv]
    linarith [Real.add_one_le_exp t])
  have hz2 : f2 0=0 := by simp [f2]
  have hz3 : f3 0=0 := by simp [f3]
  have hmin : 0≤f3 x := by
    rcases le_total 0 x with hx|hx
    · have hm : MonotoneOn f3 (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _=>(hd3 t).continuousAt.continuousWithinAt)
        (fun t _=>(hd3 t).differentiableAt.differentiableWithinAt) (by
          intro t ht
          rw [interior_Ici] at ht
          rw [(hd3 t).deriv]
          have h := hm2 ht.le
          rwa [hz2] at h)
      have h := hm (by simp) hx hx
      rwa [hz3] at h
    · have hm : AntitoneOn f3 (Set.Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun t _=>(hd3 t).continuousAt.continuousWithinAt)
        (fun t _=>(hd3 t).differentiableAt.differentiableWithinAt) (by
          intro t ht
          rw [interior_Iic] at ht
          rw [(hd3 t).deriv]
          have h := hm2 ht.le
          rwa [hz2] at h)
      have h := hm hx (by simp) hx
      rwa [hz3] at h
  dsimp [f3] at hmin
  linarith

theorem massOne_cubic_lower (W v : ℝ) (hW : 1<W) (hv : 0≤v) :
    W+v^2/2-v^3/6 ≤ twoValueExp W v 1 := by
  obtain ⟨hA,hB,hbal,h1,h2,hC⟩ := twoValue_coefficients W 1 (by norm_num) hW
  simp only [one_mul,mul_one] at hbal h1
  have hsum : (twoValueA W 1)^2+(W-1)*(twoValueB W 1)^2=1 := by
    linear_combination h1-twoValueB W 1*hbal
  have hAs : (twoValueA W 1)^2=(W-1)/W := by
    unfold twoValueA
    simp only [mul_one]
    exact Real.sq_sqrt (by positivity)
  have hAle : twoValueA W 1≤1 := by
    have hdiv : (W-1)/W<1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  have hAcube : (twoValueA W 1)^3≤1 := by
    calc
      _ ≤ (1:ℝ)^3 := by gcongr
      _ = _ := by norm_num
  have hl := exp_cubic_lower (-v*twoValueA W 1)
  have hu := mul_le_mul_of_nonneg_left (exp_cubic_lower (v*twoValueB W 1)) (by linarith : 0≤W-1)
  have hc := mul_nonneg (sub_nonneg.mpr hAcube) (pow_nonneg hv 3)
  have hpos : 0≤(W-1)*(v*twoValueB W 1)^3 := by positivity
  change W+v^2/2-v^3/6≤1*exp (-v*twoValueA W 1)+(W-1)*exp (v*twoValueB W 1)
  have hs := congrArg (fun t : ℝ=>t*v^2) hsum
  have hb := congrArg (fun t : ℝ=>t*v) hbal
  nlinarith

#print axioms exp_cubic_lower
#print axioms massOne_cubic_lower
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_continuous_annulus.N_inner_endpoint_exclusion =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def annulusEnergyLower (p x : ℝ) : ℝ := balancedLambda*
  twoValueExp contactTotalWeight (annulusActualV p x) 1*exp (-x^2/(5*tau*p))

theorem annulus_endpoint_exponential (p : ℝ) (hp : (97:ℝ)/2≤p) :
    1-annulusE*annulusK^2/2<exp (-annulusK^2/(5*tau*p)) := by
  have h := annulus_mean_derivative_coefficient p hp
  have hk : 0<annulusK^2 := by norm_num [annulusK]
  have hh := mul_lt_mul_of_pos_right h hk
  have he := Real.add_one_le_exp (-annulusK^2/(5*tau*p))
  dsimp [annulusK] at hh he ⊢
  simp only [div_eq_mul_inv] at hh he ⊢
  nlinarith

theorem annulus_endpoint_F (p : ℝ) (hp : (97:ℝ)/2≤p) :
    (15457:ℝ)/1000*(1+(63/1024)/annulusW)<
      balancedLambda*twoValueExp contactTotalWeight (annulusActualV p annulusK) 1 := by
  obtain ⟨hW,hWup,_,_⟩ := annulus_weight_beta_bounds
  have hv : (3:ℝ)/8<annulusActualV p annulusK :=
    annulus_endpoint_bounds.2.2.trans (annulus_actual_surrogate p annulusK hp (by norm_num [annulusK])).1
  have hF := (twoValueExp_strictMono_variance contactTotalWeight 1 (by norm_num) hW)
    (by norm_num : (0:ℝ)<3/8) (show 0<annulusActualV p annulusK by linarith) hv
  have hT := massOne_cubic_lower contactTotalWeight (3/8) hW (by norm_num)
  norm_num at hT
  have hLam : 0<balancedLambda := by dsimp [balancedLambda]; positivity
  have hFL : balancedLambda*(contactTotalWeight+63/1024)<
      balancedLambda*twoValueExp contactTotalWeight (annulusActualV p annulusK) 1 := by
    apply mul_lt_mul_of_pos_left _ hLam
    linarith
  have hC := tail_Cmin_constants.1
  have hLamLower : (15457:ℝ)/1000/annulusW<balancedLambda := by
    apply (div_lt_iff₀ (by norm_num [annulusW])).mpr
    have h := mul_lt_mul_of_pos_left hWup hLam
    linarith
  have hh := mul_lt_mul_of_pos_right hLamLower (by norm_num : (0:ℝ)<63/1024)
  dsimp [annulusW] at hh ⊢
  nlinarith

theorem continuous_annulus_inner_endpoint_exclusion (p : ℝ) (hp : (97:ℝ)/2≤p) :
    (619:ℝ)/40<annulusEnergyLower p annulusK := by
  have hF := annulus_endpoint_F p hp
  have hE := annulus_endpoint_exponential p hp
  have hFp : 0<(15457:ℝ)/1000*(1+(63/1024)/annulusW) := by norm_num [annulusW]
  have hEp : 0<1-annulusE*annulusK^2/2 := by norm_num [annulusE,annulusK]
  have hh := mul_lt_mul hF hE.le hEp (hFp.trans hF).le
  have hr : (619:ℝ)/40<((15457:ℝ)/1000*(1+(63/1024)/annulusW))*(1-annulusE*annulusK^2/2) := by
    norm_num [annulusW,annulusE,annulusK]
  exact hr.trans hh

#print axioms continuous_annulus_inner_endpoint_exclusion
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_continuous_annulus.N_energy_bridge =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem contact_massOne_lower (x : ContactIndex→ℝ) (v : ℝ) (hv : 0<v)
    (hn : v≤contactNorm (contactCenter x)) :
    twoValueExp contactTotalWeight v 1≤∑ e : ContactIndex, contactWeight e*exp (-contactCenter x e) := by
  let e : Fin 16≃ContactIndex := (finProdFinEquiv : (Fin 8×Fin 2)≃Fin (8*2)).symm
  let w : Fin 16→ℝ := fun i=>contactWeight (e i)
  let z : Fin 16→ℝ := fun i=>-contactCenter x (e i)
  have hre (f : ContactIndex→ℝ) : (∑ i : Fin 16, f (e i))=∑ j : ContactIndex,f j := e.sum_comp f
  have hw (i : Fin 16) : 1≤w i := contactWeight_ge_one (e i)
  have hs : (∑ i : Fin 16, w i)=contactTotalWeight := (hre contactWeight).trans contactWeight_sum
  have hm : weightedMean w z=0 := by
    have hc := contactMean_center x
    unfold contactMean at hc
    have hzero : (∑ e : ContactIndex,contactWeight e*contactCenter x e)=0 :=
      (div_eq_zero_iff.mp hc).resolve_right contactTotalWeight_pos.ne'
    change (∑ i : Fin 16,contactWeight (e i)*(-contactCenter x (e i)))=0
    rw [hre (fun j=>contactWeight j*(-contactCenter x j))]
    simp only [mul_neg,Finset.sum_neg_distrib,hzero,neg_zero]
  have hq : weightedSquare w z=(contactNorm (contactCenter x))^2 := by
    change (∑ i : Fin 16,contactWeight (e i)*(-contactCenter x (e i))^2)=_
    rw [hre (fun j=>contactWeight j*(-contactCenter x j)^2)]
    simp only [neg_sq]
    exact (contactNorm_sq (contactCenter x)).symm
  have hqs : v^2≤weightedSquare w z := by
    rw [hq]
    nlinarith [contactNorm_nonneg (contactCenter x)]
  have h := weighted_monotonicity_mass_one (by norm_num : 2≤16) w z hw v hv hm hqs
  rw [hs] at h
  change twoValueExp contactTotalWeight v 1≤∑ i : Fin 16,contactWeight (e i)*exp (-contactCenter x (e i)) at h
  rwa [hre (fun j=>contactWeight j*exp (-contactCenter x j))] at h

theorem annulus_energy_lower_of_quadratic_mean (p : ℝ) (hp : (97:ℝ)/2≤p)
    (q : TangentCoordinates) (hq : q∈rotationSlice) (hr : ‖q‖≤3/10)
    (hM : contactNorm (contactCenter (contactQuadraticArray q))≤2*‖q‖^2)
    (hmean : balancedMean p q≤p*‖q‖^2/(5*tau))
    (hv : 0<annulusActualV p (p*‖q‖)) :
    annulusEnergyLower p (p*‖q‖)≤tau^p*squaredEnergy p (orthographicChart q) := by
  have hpP : 0<p := by linarith
  have hvar := shifted_variance_of_quadratic p hpP.le q hq hr hM
  have hval : annulusActualV p (p*‖q‖)=
      √varianceMu*((p*‖q‖)/tau-balancedRefNorm)-varianceSigma*p*‖q‖^2/tau := by
    dsimp [annulusActualV]
    field_simp [hpP.ne',tau_pos.ne']
    <;> ring
  have hnorm : annulusActualV p (p*‖q‖)≤contactNorm (contactCenter (balancedX p q)) := by rwa [hval]
  have hF := contact_massOne_lower (balancedX p q) _ hv hnorm
  have hscale : (p*‖q‖)^2/(5*tau*p)=p*‖q‖^2/(5*tau) := by
    field_simp [hpP.ne',tau_pos.ne']
    <;> ring
  have he : exp (-(p*‖q‖)^2/(5*tau*p))≤exp (-balancedMean p q) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div,hscale]
    linarith
  have hS : 0≤∑ e : ContactIndex,contactWeight e*exp (-contactCenter (balancedX p q) e) :=
    Finset.sum_nonneg (fun e _=>mul_nonneg (contactWeight_pos e).le (Real.exp_pos _).le)
  have hh := mul_le_mul hF he (Real.exp_pos _).le hS
  have hLam : 0≤balancedLambda := by dsimp [balancedLambda];positivity
  have hb := mul_le_mul_of_nonneg_left hh hLam
  have henergy := balanced_energy_exponential_lower p hpP q hr
  change balancedLambda*exp (-balancedMean p q)*
    (∑ e : ContactIndex,contactWeight e*exp (-contactCenter (balancedX p q) e))≤_ at henergy
  dsimp [annulusEnergyLower]
  calc
    _ = balancedLambda*(twoValueExp contactTotalWeight (annulusActualV p (p*‖q‖)) 1*
        exp (-(p*‖q‖)^2/(5*tau*p))) := by ring
    _ ≤ balancedLambda*((∑ e : ContactIndex,contactWeight e*exp (-contactCenter (balancedX p q) e))*
        exp (-balancedMean p q)) := hb
    _ = balancedLambda*exp (-balancedMean p q)*
        (∑ e : ContactIndex,contactWeight e*exp (-contactCenter (balancedX p q) e)) := by ring
    _ ≤ _ := henergy

#print axioms contact_massOne_lower
#print axioms annulus_energy_lower_of_quadratic_mean
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_outer_annulus.N_energy_bridge =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem contactNorm_balancedZ : contactNorm balancedZ=balancedZNorm := by
  have hs := contactNorm_sq balancedZ
  rw [balancedZ_square] at hs
  have hz : 0≤balancedZNorm := by dsimp [balancedZNorm];positivity
  nlinarith [contactNorm_nonneg balancedZ]

theorem balanced_variance_of_sharp (p : ℝ) (hp : 0≤p) (q : TangentCoordinates)
    (hsharp : outerF ‖q‖≤contactNorm (contactCenter (contactDeltaArray q))) :
    (p/tau)*outerF ‖q‖-balancedZNorm≤contactNorm (contactCenter (balancedX p q)) := by
  have hc : 0≤p/tau := div_nonneg hp tau_pos.le
  have hz : contactCenter balancedZ=balancedZ := by
    apply contactCenter_of_mean_zero
    simp only [contactMean,balancedZ_mean,zero_div]
  have hx : balancedX p q=(fun e=>(p/tau)*contactDeltaArray q e+(-1)*balancedZ e) := by
    funext e
    simp [balancedX,contactDeltaArray,sub_eq_add_neg]
  have he : (fun e=>contactCenter (balancedX p q) e+balancedZ e)=
      (fun e=>(p/tau)*contactCenter (contactDeltaArray q) e) := by
    rw [hx,contactCenter_add,contactCenter_smul,contactCenter_smul,hz]
    funext e
    ring
  have ht := contactNorm_add_le (contactCenter (balancedX p q)) balancedZ
  rw [he,contactNorm_smul,abs_of_nonneg hc,contactNorm_balancedZ] at ht
  have h := mul_le_mul_of_nonneg_left hsharp hc
  linarith

theorem outer_energy_lower_of_sharp_mean (p : ℝ) (hp : (97:ℝ)/2≤p)
    (q : TangentCoordinates) (hr : ‖q‖≤3/10) (hrL : 6/p≤‖q‖)
    (hsharp : outerF ‖q‖≤contactNorm (contactCenter (contactDeltaArray q)))
    (hmean : balancedMean p q≤p*‖q‖^2/(5*tau)) :
    outerEnergyLower p ‖q‖≤tau^p*squaredEnergy p (orthographicChart q) := by
  have hpP : 0<p := by linarith
  let v : ℝ := (p/tau)*outerF ‖q‖-balancedZNorm
  have hv : 0<v := (Real.sqrt_nonneg contactTotalWeight).trans_lt (outer_variance_scalar p ‖q‖ hp hrL hr)
  have hF := contact_massOne_lower (balancedX p q) v hv (balanced_variance_of_sharp p hpP.le q hsharp)
  have hdrop : (contactTotalWeight-1)*exp (v*outerAlpha)≤twoValueExp contactTotalWeight v 1 := by
    dsimp [twoValueExp,outerAlpha,twoValueB]
    exact le_add_of_nonneg_left (by positivity)
  have he : exp (-(p*‖q‖^2/(5*tau)))≤exp (-balancedMean p q) := Real.exp_le_exp.mpr (by linarith)
  have hS : 0≤∑ e : ContactIndex,contactWeight e*exp (-contactCenter (balancedX p q) e) :=
    Finset.sum_nonneg (fun e _=>mul_nonneg (contactWeight_pos e).le (Real.exp_pos _).le)
  have hh := mul_le_mul (hdrop.trans hF) he (Real.exp_pos _).le hS
  have hLam : 0≤balancedLambda := by dsimp [balancedLambda];positivity
  have hb := mul_le_mul_of_nonneg_left hh hLam
  have henergy := balanced_energy_exponential_lower p hpP q hr
  change balancedLambda*exp (-balancedMean p q)*
    (∑ e : ContactIndex,contactWeight e*exp (-contactCenter (balancedX p q) e))≤_ at henergy
  have hid : outerEnergyLower p ‖q‖=balancedLambda*((contactTotalWeight-1)*exp (v*outerAlpha)*
      exp (-(p*‖q‖^2/(5*tau)))) := by
    dsimp [outerEnergyLower,outerH,v]
    rw [show balancedLambda*((contactTotalWeight-1)*exp (((p/tau)*outerF ‖q‖-balancedZNorm)*outerAlpha)*
        exp (-(p*‖q‖^2/(5*tau))))=
      balancedLambda*(contactTotalWeight-1)*(exp (((p/tau)*outerF ‖q‖-balancedZNorm)*outerAlpha)*
        exp (-(p*‖q‖^2/(5*tau)))) by ring,←Real.exp_add]
    congr 2
    ring
  rw [hid]
  calc
    _ ≤ balancedLambda*((∑ e : ContactIndex,contactWeight e*exp (-contactCenter (balancedX p q) e))*
        exp (-balancedMean p q)) := hb
    _ = balancedLambda*exp (-balancedMean p q)*
        (∑ e : ContactIndex,contactWeight e*exp (-contactCenter (balancedX p q) e)) := by ring
    _ ≤ _ := henergy

theorem outer_annulus_of_sharp_mean (p : ℝ) (hp : (97:ℝ)/2≤p)
    (q : TangentCoordinates) (hr : ‖q‖≤3/10)
    (hsharp : outerF ‖q‖≤contactNorm (contactCenter (contactDeltaArray q)))
    (hmean : balancedMean p q≤p*‖q‖^2/(5*tau))
    (henergy : tau^p*squaredEnergy p (orthographicChart q)≤ceiling) : ‖q‖<6/p := by
  by_contra hh
  have hrL := le_of_not_gt hh
  have hE := outer_energy_lower_of_sharp_mean p hp q hr hrL hsharp hmean
  have hx := outer_annulus_endpoint_exclusion p ‖q‖ hp hrL hr
  dsimp [ceiling] at henergy
  linarith

#print axioms balanced_variance_of_sharp
#print axioms outer_annulus_of_sharp_mean
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_continuous_annulus.N_rational_surrogate =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem massOne_contact_surrogate (u v : ℝ) (hu : 0<u) (huv : u≤v) :
    u/(annulusW*(1+annulusBeta*u))≤
      twoValueA contactTotalWeight 1*(exp (massOneBeta contactTotalWeight*v)-1)/
        (1+(contactTotalWeight-1)*exp (massOneBeta contactTotalWeight*v)) := by
  obtain ⟨hW,hWup,hb,hbup⟩ := annulus_weight_beta_bounds
  have hv : 0<v := hu.trans_le huv
  have hden1 : 0<contactTotalWeight*(1+massOneBeta contactTotalWeight*u) := by positivity
  have hden2 : 0<contactTotalWeight*(1+massOneBeta contactTotalWeight*v) := by positivity
  have hden : contactTotalWeight*(1+massOneBeta contactTotalWeight*u)≤annulusW*(1+annulusBeta*u) := by
    gcongr
    norm_num [annulusW]
  have h1 := div_le_div_of_nonneg_left hu.le hden1 hden
  have h2 : u/(contactTotalWeight*(1+massOneBeta contactTotalWeight*u))≤
      v/(contactTotalWeight*(1+massOneBeta contactTotalWeight*v)) := by
    apply (div_le_div_iff₀ hden1 hden2).mpr
    have h := mul_nonneg contactTotalWeight_pos.le (sub_nonneg.mpr huv)
    nlinarith
  exact h1.trans (h2.trans (massOne_log_derivative_lower contactTotalWeight v hW hv))

def annulusLogDeriv (p x : ℝ) : ℝ :=
  (√varianceMu/tau-2*(varianceSigma/(tau*p))*x)*
    (twoValueA contactTotalWeight 1*(exp (massOneBeta contactTotalWeight*annulusActualV p x)-1)/
      (1+(contactTotalWeight-1)*exp (massOneBeta contactTotalWeight*annulusActualV p x)))-2*x/(5*tau*p)

theorem annulusActualV_hasDerivAt (p x : ℝ) :
    HasDerivAt (annulusActualV p) (√varianceMu/tau-2*(varianceSigma/(tau*p))*x) x := by
  have h := (((hasDerivAt_id x).div_const tau).sub_const balancedRefNorm).const_mul (√varianceMu)
  convert! h.sub ((((hasDerivAt_id x).pow 2).const_mul varianceSigma).div_const (tau*p)) using 1
  dsimp only [id]
  ring

theorem annulusEnergyLower_pos (p x : ℝ) : 0<annulusEnergyLower p x := by
  have hW := annulus_weight_beta_bounds.1
  dsimp [annulusEnergyLower,twoValueExp,balancedLambda]
  positivity

theorem annulusLog_hasDerivAt (p x : ℝ) (hv : 0<annulusActualV p x) :
    HasDerivAt (fun t=>log (annulusEnergyLower p t)) (annulusLogDeriv p x) x := by
  have hF (t : ℝ) : 0<twoValueExp contactTotalWeight (annulusActualV p t) 1 := by
    have hW := annulus_weight_beta_bounds.1
    dsimp [twoValueExp]
    positivity
  have hLam : 0<balancedLambda := by dsimp [balancedLambda]; positivity
  have heq : (fun t=>log (annulusEnergyLower p t))=
      (fun t=>log balancedLambda+log (twoValueExp contactTotalWeight (annulusActualV p t) 1)-t^2/(5*tau*p)) := by
    funext t
    rw [annulusEnergyLower,Real.log_mul (mul_pos hLam (hF t)).ne' (Real.exp_pos _).ne',
      Real.log_mul hLam.ne' (hF t).ne',Real.log_exp]
    ring
  rw [heq]
  have h := (massOne_log_hasDerivAt contactTotalWeight (annulusActualV p x)
    annulus_weight_beta_bounds.1 hv).comp x (annulusActualV_hasDerivAt p x)
  convert! ((hasDerivAt_const x (log balancedLambda)).add h).sub
    (((hasDerivAt_id x).pow 2).div_const (5*tau*p)) using 1
  dsimp [annulusLogDeriv]
  ring

theorem continuous_annulus_rational_surrogate (p x : ℝ) (hp : (97:ℝ)/2≤p)
    (hlo : annulusK≤x) (hhi : x≤6) :
    annulusV x<annulusActualV p x ∧
    HasDerivAt (fun t=>log (annulusEnergyLower p t)) (annulusLogDeriv p x) x ∧
    annulusP x/(annulusW*(1+annulusBeta*annulusV x))<annulusLogDeriv p x := by
  have hx : 0<x := by dsimp [annulusK] at hlo;linarith
  obtain ⟨hpP,hvU,hds⟩ := continuous_annulus_polynomial_positive x hlo hhi
  obtain ⟨hv,hder⟩ := annulus_actual_surrogate p x hp hx
  have hu : 0<annulusV x := by linarith
  have hF := massOne_contact_surrogate (annulusV x) (annulusActualV p x) hu hv.le
  have hden : 0<annulusW*(1+annulusBeta*annulusV x) := by
    have hw : 0<annulusW := by norm_num [annulusW]
    have hb : 0<annulusBeta := by norm_num [annulusBeta]
    positivity
  have hr : 0<annulusV x/(annulusW*(1+annulusBeta*annulusV x)) := div_pos hu hden
  have hm1 := mul_lt_mul_of_pos_right hder hr
  have hm2 := mul_le_mul_of_nonneg_left hF (hds.trans hder).le
  have hmean := mul_lt_mul_of_pos_right (annulus_mean_derivative_coefficient p hp) hx
  have hmean2 : 2*x/(5*tau*p)<annulusE*x := by convert! hmean using 1 <;> ring
  have hwne : annulusW≠0 := by norm_num [annulusW]
  have hdne : 1+annulusBeta*annulusV x≠0 := by
    apply ne_of_gt
    have hb : 0<annulusBeta := by norm_num [annulusBeta]
    positivity
  have hpoly : annulusP x/(annulusW*(1+annulusBeta*annulusV x))=
      (annulusA-2*annulusD*x)*(annulusV x/(annulusW*(1+annulusBeta*annulusV x)))-annulusE*x := by
    dsimp [annulusP]
    rw [sub_div]
    have he : annulusE*x*annulusW*(1+annulusBeta*annulusV x)=
        (annulusE*x)*(annulusW*(1+annulusBeta*annulusV x)) := by ring
    rw [he,mul_div_cancel_right₀ _ hden.ne']
    ring
  refine ⟨hv,annulusLog_hasDerivAt p x (hu.trans hv),?_⟩
  rw [hpoly]
  dsimp [annulusLogDeriv]
  linarith

#print axioms continuous_annulus_rational_surrogate
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_continuous_annulus.N_contraction_helpers =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem annulusEnergyLower_strictMonoOn (p : ℝ) (hp : (97:ℝ)/2≤p) :
    StrictMonoOn (annulusEnergyLower p) (Set.Icc annulusK 6) := by
  have hder (x : ℝ) (hx : x∈Set.Icc annulusK 6) :
      HasDerivAt (fun t=>log (annulusEnergyLower p t)) (annulusLogDeriv p x) x ∧ 0<annulusLogDeriv p x := by
    obtain ⟨_,hd,hbound⟩ := continuous_annulus_rational_surrogate p x hp hx.1 hx.2
    obtain ⟨hP,hV,_⟩ := continuous_annulus_polynomial_positive x hx.1 hx.2
    have hden : 0<annulusW*(1+annulusBeta*annulusV x) := by
      have hw : 0<annulusW := by norm_num [annulusW]
      have hb : 0<annulusBeta := by norm_num [annulusBeta]
      have hv : 0<annulusV x := by linarith
      positivity
    exact ⟨hd,(div_pos hP hden).trans hbound⟩
  have hlog : StrictMonoOn (fun t=>log (annulusEnergyLower p t)) (Set.Icc annulusK 6) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc annulusK 6)
    · intro x hx
      exact (hder x hx).1.continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x∈Set.Icc annulusK 6 := interior_subset hx
      rw [(hder x hx').1.deriv]
      exact (hder x hx').2
  intro x hx y hy hxy
  have h := Real.exp_lt_exp.mpr (hlog hx hy hxy)
  simpa only [Real.exp_log (annulusEnergyLower_pos p x),Real.exp_log (annulusEnergyLower_pos p y)] using h

theorem continuous_annulus_of_quadratic_mean (p : ℝ) (hp : (97:ℝ)/2≤p)
    (q : TangentCoordinates) (hq : q∈rotationSlice) (hr : ‖q‖≤3/10)
    (hr6 : ‖q‖<6/p)
    (hM : contactNorm (contactCenter (contactQuadraticArray q))≤2*‖q‖^2)
    (hmean : balancedMean p q≤p*‖q‖^2/(5*tau))
    (henergy : tau^p*squaredEnergy p (orthographicChart q)≤ceiling) :
    ‖q‖<contraction/p := by
  have hpP : 0<p := by linarith
  by_contra hnot
  have hx : annulusK≤p*‖q‖ := by
    have h := (div_le_iff₀ hpP).mp (le_of_not_gt hnot)
    dsimp [annulusK,contraction] at h ⊢
    nlinarith
  have hxhi : p*‖q‖≤6 := by
    have h := (lt_div_iff₀ hpP).mp hr6
    nlinarith
  obtain ⟨_,hv,_⟩ := continuous_annulus_polynomial_positive (p*‖q‖) hx hxhi
  have hxP : 0<p*‖q‖ := by dsimp [annulusK] at hx;linarith
  have hvar := (annulus_actual_surrogate p (p*‖q‖) hp hxP).1
  have hE := annulus_energy_lower_of_quadratic_mean p hp q hq hr hM hmean (by linarith)
  have hmono := (annulusEnergyLower_strictMonoOn p hp).monotoneOn
    (show annulusK∈Set.Icc annulusK 6 from ⟨le_refl _,by norm_num [annulusK]⟩) ⟨hx,hxhi⟩ hx
  have hend := continuous_annulus_inner_endpoint_exclusion p hp
  dsimp [ceiling] at henergy
  linarith

#print axioms annulusEnergyLower_strictMonoOn
#print axioms continuous_annulus_of_quadratic_mean
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_G.N_cycle_decomposition =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem cycle_decomposition (f : Fin 8 → Fin 8 → ℝ)
    (hf : NonnegativeCirculation f) :
    ∃ L : List (ℝ × FlowCycle),
      (∀ b ∈ L, 0 < b.1 ∧ b.2.Positive f) ∧
      (∀ i j, f i j=(L.map (fun b => b.1*b.2.unitFlow i j)).sum) :=
  cycle_decomposition_assemble f hf

#check cycle_decomposition
#print axioms cycle_decomposition
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_G.N_edge_cost =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem edge_cost (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ : Fin 8) (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y)
    (hne : i₀ ≠ j₀) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j) :
    let u := forceAxis Y i₀ j₀ m
    (∀ i j, 0 < forceFlow p u Y i j → PositiveEdgeCostData Y u m i j) ∧
    normalizedEdgeCost m u Y i₀ j₀=1 ∧
    (∀ i j, projectionRadius u (Y i)=0 ∨ projectionRadius u (Y j)=0 ∨ Y j= -Y i →
      forceFlow p u Y i j=0) :=
  edge_cost_assemble Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin

#check edge_cost
#print axioms edge_cost
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_GI.N_cycle_winding.N_angle_sum_integer =====================
section


noncomputable section
open Real
open scoped BigOperators
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem cross_norm_projectionRadius (u x : Point) (hu : ‖u‖=1) (hx : ‖x‖=1) :
    ‖crossVec u x‖=projectionRadius u x := by
  have hc := crossVec_norm_sq u x
  rw [hu,hx] at hc
  have hr := projectionRadius_sq u x hu hx
  dsimp [projectionHeight] at hr
  have hn : 0 ≤ projectionRadius u x := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (crossVec u x)]

theorem projection_phase_triple (u x y : Point) (hu : ‖u‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hrx : 0 < projectionRadius u x) (hry : 0 < projectionRadius u y) :
    inner ℝ u (crossVec x y)=projectionRadius u x*projectionRadius u y*
      sin (contactPhase u y-contactPhase u x) := by
  have hxn : crossVec u x ≠ 0 := norm_ne_zero_iff.mp (by rw [cross_norm_projectionRadius u x hu hx]; exact hrx.ne')
  have hyn : crossVec u y ≠ 0 := norm_ne_zero_iff.mp (by rw [cross_norm_projectionRadius u y hu hy]; exact hry.ne')
  have ht := tangentPhase_triple u (sphereTangent u x) (sphereTangent u y) hu
    (sphereTangent_unit u x hu hx hxn) (sphereTangent_unit u y hu hy hyn)
    (sphereTangent_perp u x hu) (sphereTangent_perp u y hu)
  change inner ℝ (crossVec (sphereTangent u x) (sphereTangent u y)) u=
    sin (contactPhase u y-contactPhase u x) at ht
  simp only [sphereTangent,crossVec_smul_left,crossVec_smul_right,inner_smul_left,
    starRingEnd_apply,star_trivial,cross_projection_triple,
    cross_norm_projectionRadius u x hu hx,cross_norm_projectionRadius u y hu hy] at ht
  rw [← real_inner_comm u (crossVec x y)]
  calc
    _ = projectionRadius u x*projectionRadius u y*
      ((projectionRadius u y)⁻¹*((projectionRadius u x)⁻¹*inner ℝ (crossVec x y) u)) := by
      field_simp [hrx.ne',hry.ne']
    _ = _ := congrArg (fun t => projectionRadius u x*projectionRadius u y*t) ht

theorem projection_phase_inner (u x y : Point) (hu : ‖u‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hrx : 0 < projectionRadius u x) (hry : 0 < projectionRadius u y) :
    inner ℝ x y-projectionHeight u x*projectionHeight u y=
      projectionRadius u x*projectionRadius u y*cos (contactPhase u y-contactPhase u x) := by
  have hxn : crossVec u x ≠ 0 := norm_ne_zero_iff.mp (by rw [cross_norm_projectionRadius u x hu hx]; exact hrx.ne')
  have hyn : crossVec u y ≠ 0 := norm_ne_zero_iff.mp (by rw [cross_norm_projectionRadius u y hu hy]; exact hry.ne')
  have ht := tangentPhase_inner u (sphereTangent u x) (sphereTangent u y) hu
    (sphereTangent_unit u x hu hx hxn) (sphereTangent_unit u y hu hy hyn)
    (sphereTangent_perp u x hu) (sphereTangent_perp u y hu)
  change inner ℝ (sphereTangent u x) (sphereTangent u y)=cos (contactPhase u x-contactPhase u y) at ht
  have hc : cos (contactPhase u x-contactPhase u y)=cos (contactPhase u y-contactPhase u x) := by
    rw [Real.cos_sub,Real.cos_sub]
    ring
  rw [hc] at ht
  rw [← ht]
  simp only [sphereTangent,inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial,
    cross_norm_projectionRadius u x hu hx,cross_norm_projectionRadius u y hu hy,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial]
  rw [real_inner_self_eq_norm_sq,hu]
  rw [← real_inner_comm x u]
  dsimp [projectionHeight]
  field_simp [hrx.ne',hry.ne']
  ring

theorem projection_angle_phase_integer (u x y : Point) (hu : ‖u‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (harea : 0 < inner ℝ u (crossVec x y)) :
    ∃ q : ℤ, (q:ℝ)*(2*π)=contactPhase u y-contactPhase u x-projectionAngle u x y := by
  obtain ⟨hrx,hry,ha0,hapi,hs,hc⟩ := projected_angle_spec u x y hu hx hy harea
  have ht := projection_phase_triple u x y hu hx hy hrx hry
  have hi := projection_phase_inner u x y hu hx hy hrx hry
  have hr : projectionRadius u x*projectionRadius u y ≠ 0 := mul_ne_zero hrx.ne' hry.ne'
  have hsin : sin (contactPhase u y-contactPhase u x)=sin (projectionAngle u x y) := by
    apply mul_left_cancel₀ hr
    exact ht.symm.trans hs
  have hcos : cos (contactPhase u y-contactPhase u x)=cos (projectionAngle u x y) := by
    apply mul_left_cancel₀ hr
    linarith
  apply (Real.cos_eq_one_iff _).mp
  rw [Real.cos_sub,hsin,hcos]
  nlinarith [Real.sin_sq_add_cos_sq (projectionAngle u x y)]

def cycleProjectedAngle (Y : Fin 8 → Point) (u : Point) (C : FlowCycle)
    (i : Fin (C.size+1)) : ℝ := projectionAngle u (Y (C.point i)) (Y (C.point (i+1)))

theorem cycle_winding_angle_sum_integer (Y : Fin 8 → Point) (u : Point) (p : ℝ)
    (hY : IsConfiguration Y) (hu : ‖u‖=1) (C : FlowCycle) (hC : C.Positive (forceFlow p u Y)) :
    ∃ q : ℤ, 1 ≤ q ∧ (∑ i,cycleProjectedAngle Y u C i)=2*π*q := by
  have he (i : Fin (C.size+1)) : ∃ q : ℤ, (q:ℝ)*(2*π)=
      contactPhase u (Y (C.point (i+1)))-contactPhase u (Y (C.point i))-cycleProjectedAngle Y u C i :=
    projection_angle_phase_integer u _ _ hu (hY.1 _) (hY.1 _)
      (forceFlow_pos_area Y u p _ _ (hC i))
  choose q hq using he
  have hsum := congrArg (fun f : Fin (C.size+1) → ℝ => ∑ i,f i) (funext hq)
  have hshift : (∑ i : Fin (C.size+1),contactPhase u (Y (C.point (i+1))))=
      ∑ i : Fin (C.size+1),contactPhase u (Y (C.point i)) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (C.size+1))) (fun i => contactPhase u (Y (C.point i)))
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,hshift,sub_self,zero_sub] at hsum
  have hangle : (∑ i,cycleProjectedAngle Y u C i)=2*π*(-∑ i,q i : ℤ) := by
    push_cast
    linarith
  have hpos : 0 < ∑ i,cycleProjectedAngle Y u C i := by
    apply Finset.sum_pos
    · intro i hi
      exact (projected_angle_spec u _ _ hu (hY.1 _) (hY.1 _)
        (forceFlow_pos_area Y u p _ _ (hC i))).2.2.1
    · exact Finset.univ_nonempty
  refine ⟨-∑ i,q i,?_,hangle⟩
  have hp : (0:ℝ) < (-∑ i,q i : ℤ) := by nlinarith [Real.pi_pos]
  have hpz : (0:ℤ) < -∑ i,q i := by exact_mod_cast hp
  omega

#check cycle_winding_angle_sum_integer
#print axioms cycle_winding_angle_sum_integer
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle_winding.N_winding_cases =====================
section


noncomputable section
open Real
open scoped BigOperators
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail.Implementation

theorem closest_projection_angle (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (m : ℝ) (i j : Fin 8) (hd : squaredDistance Y i j=m) :
    projectionAngle (forceAxis Y i j m) (Y i) (Y j)=forceAngle m := by
  have hx : projectionHeight (forceAxis Y i j m) (Y i)=0 := by
    simp [projectionHeight,forceAxis,inner_smul_left,crossVec_inner_left]
  have hy : projectionHeight (forceAxis Y i j m) (Y j)=0 := by
    simp [projectionHeight,forceAxis,inner_smul_left,crossVec_inner_right]
  have hi : inner ℝ (Y i) (Y j)=1-m/2 := by
    rw [squaredDistance_inner Y hY] at hd
    linarith
  simp [projectionAngle,projectionRadius,hx,hy,hi,forceAngle]

theorem cycle_angle_sum_lt (Y : Fin 8 → Point) (u : Point) (p : ℝ)
    (hY : IsConfiguration Y) (hu : ‖u‖=1) (C : FlowCycle) (hC : C.Positive (forceFlow p u Y)) :
    (∑ i,cycleProjectedAngle Y u C i) < (C.size+1 : ℕ)*π := by
  calc
    _ < ∑ _i : Fin (C.size+1),π := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i hi
      exact (projected_angle_spec u _ _ hu (hY.1 _) (hY.1 _)
        (forceFlow_pos_area Y u p _ _ (hC i))).2.2.2.1
    _ = _ := by simp

theorem cycle_winding_cases_of_sum (Y : Fin 8 → Point) (u : Point) (p : ℝ)
    (hY : IsConfiguration Y) (hu : ‖u‖=1) (C : FlowCycle) (hC : C.Positive (forceFlow p u Y))
    (q : ℤ) (hq : 1 ≤ q) (hsum : (∑ i,cycleProjectedAngle Y u C i)=2*π*q) :
    ((C.size+1=3 ∨ C.size+1=4) → q=1) ∧ (C.size+1=5 → q=1 ∨ q=2) := by
  have hb := cycle_angle_sum_lt Y u p hY hu C hC
  rw [hsum] at hb
  constructor
  · intro hk
    have hqr : (q:ℝ)<2 := by
      rcases hk with hk|hk <;> rw [hk] at hb <;> norm_num at hb <;> nlinarith [Real.pi_pos]
    have hqz : q<2 := by exact_mod_cast hqr
    omega
  · intro hk
    rw [hk] at hb
    norm_num at hb
    have hqr : (q:ℝ)<3 := by nlinarith [Real.pi_pos]
    have hqz : q<3 := by exact_mod_cast hqr
    omega

theorem cycle_winding_winding_cases (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ : Fin 8) (hY : IsConfiguration Y) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (C : FlowCycle)
    (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y)) (q : ℤ) (hq : 1 ≤ q)
    (hsum : (∑ i,cycleProjectedAngle Y (forceAxis Y i₀ j₀ m) C i)=2*π*q) :
    ((C.size+1=3 ∨ C.size+1=4) → q=1) ∧ (C.size+1=5 → q=1 ∨ q=2) ∧
    (∀ k, C.point k=i₀ → C.point (k+1)=j₀ →
      cycleProjectedAngle Y (forceAxis Y i₀ j₀ m) C k=2*(forceAngle m/2)) := by
  obtain ⟨ha,hb⟩ := cycle_winding_cases_of_sum Y _ p hY
    (forceAxis_spec Y hY m hm hmmax i₀ j₀ hd).2.2.1 C hC q hq hsum
  refine ⟨ha,hb,?_⟩
  intro k hk hj
  dsimp [cycleProjectedAngle]
  rw [hk,hj,closest_projection_angle Y hY m i₀ j₀ hd]
  ring

#check cycle_winding_winding_cases
#print axioms cycle_winding_winding_cases
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle_winding.N_assemble =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem cycle_winding_assemble (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ : Fin 8) (hY : IsConfiguration Y) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (C : FlowCycle)
    (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y)) :
    let u := forceAxis Y i₀ j₀ m
    ∃ q : ℤ, 1 ≤ q ∧ (∑ i,cycleProjectedAngle Y u C i)=2*π*q ∧
    (∀ i, 0 < cycleProjectedAngle Y u C i ∧ cycleProjectedAngle Y u C i < π) ∧
    ((C.size+1=3 ∨ C.size+1=4) → q=1) ∧ (C.size+1=5 → q=1 ∨ q=2) ∧
    (∀ k, C.point k=i₀ → C.point (k+1)=j₀ →
      cycleProjectedAngle Y u C k=2*(forceAngle m/2)) := by
  have hu := (forceAxis_spec Y hY m hm hmmax i₀ j₀ hd).2.2.1
  obtain ⟨q,hq,hs⟩ := cycle_winding_angle_sum_integer Y _ p hY hu C hC
  obtain ⟨h34,h5,he⟩ := cycle_winding_winding_cases Y p m i₀ j₀ hY hm hmmax hd C hC q hq hs
  refine ⟨q,hq,hs,?_,h34,h5,he⟩
  intro i
  have h := projected_angle_spec _ _ _ hu (hY.1 _) (hY.1 _)
    (forceFlow_pos_area Y _ p _ _ (hC i))
  exact ⟨h.2.2.1,h.2.2.2.1⟩

#check cycle_winding_assemble
#print axioms cycle_winding_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_G.N_spanning_cube =====================
section


noncomputable section
open SquareAntiprismVerification
namespace Blueprint.Thomson.Tail
open Implementation (HasSpanningCube actualContactGraph)

theorem spanning_cube (Y : Fin 8 → Point) (c : ℝ)
    (hY : IsConfiguration Y) (hc : 0<c) (hcupper : c<3/10)
    (hirr : PackingIrreducible c Y) (hbound : PackingInnerBound c Y)
    (hne : (packingContacts c Y).Nonempty) : HasSpanningCube (actualContactGraph Y c) :=
  Implementation.spanning_cube_assemble Y c hY hc hcupper hirr hbound hne

#print axioms spanning_cube
end Blueprint.Thomson.Tail
end
end
