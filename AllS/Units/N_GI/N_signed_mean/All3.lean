import AllS.Units.N_GI.N_signed_mean.N_gram_mirror
import AllS.Units.N_GI.N_signed_mean.All2
import AllS.Units.N_GI.N_signed_mean.All1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Blueprint.All

/-! Amalgamation (`tools/pilot/merge.py`) of 14 modules, in this order:
  AllS.Units.N_GI.N_signed_mean.N_gram_exact
  AllS.Units.N_GI.N_signed_mean.N_physical_bounds
  AllS.Units.N_GI.N_signed_mean.N_quartic_error
  AllS.Units.N_GI.N_signed_mean.N_scalar_mean
  AllS.Units.N_GI.N_cubic_absorption.N_square_completion
  AllS.Units.N_GI.N_cubic_absorption.N_tensor_norm
  AllS.Units.N_GI.N_cubic_absorption.N_diagonal_pair
  AllS.Units.N_GI.N_signed_mean.N_cubic_tensor
  AllS.Units.N_GI.N_signed_mean.N_absorption_operator
  AllS.Units.N_GI.N_signed_mean.N_tensor_symmetrization
  AllS.Units.N_GI.N_signed_mean.N_dual_gram_bound
  AllS.Units.N_FI.N_height_upper.N_root_lower
  AllS.Units.N_FI.N_height_upper.N_third_positive
  AllS.Units.N_FI.N_height_upper.N_physical
-/

-- ===================== AllS.Units.N_GI.N_signed_mean.N_gram_exact =====================
section


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

/-! `meanH_raw`, `meanB_raw` and `meanD_raw` are proved in `N_gram_mirror.lean`. -/

def meanHValue (x : Fin 8 × Fin 2 → ℝ) : ℝ :=
  ∑j,meanScalarWeight j*(meanPhiEigen j*(x (j,0))^2+
    2*packingZHeight*meanBetaFactor j*meanSinSign j*x (j,0)*x (meanPartner j,1)+
    meanMeridianEigen j*(x (meanPartner j,1))^2)

def meanBOutput (x : Fin 8 × Fin 2 → ℝ) (j : Fin 8) : ℝ :=
  packingRadius*(meanBetaFactor j*meanSinSign j*x (meanPartner j,0)+
    packingZHeight*meanRadialFactor j*x (j,1))

theorem meanH_synthesis_value (x : Fin 8 × Fin 2 → ℝ) :
    stressH (meanTangentSynthesis x) (meanTangentSynthesis x)=meanHValue x := by
  rw [stressH_synthesis]
  simp_rw [meanH_raw]
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat,meanHValue,meanHEntry,meanScalarWeight,
    meanPhiEigen,meanMeridianEigen,meanBetaFactor,meanSinSign,meanPartner]
  simp [Fin.ext_iff]
  <;> ring

theorem meanB_synthesis_value (x : Fin 8 × Fin 2 → ℝ) (y : Fin 8 → ℝ) :
    stressB (meanTangentSynthesis x) (meanScalarSynthesis y)=
      ∑j,meanScalarWeight j*meanBOutput x j*y j := by
  rw [stressB_synthesis]
  simp_rw [meanB_raw]
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat,meanBOutput,meanBEntry,meanScalarWeight,
    meanRadialFactor,meanBetaFactor,meanSinSign,meanPartner]
  simp [Fin.ext_iff]
  <;> ring

theorem meanD_synthesis_value (y : Fin 8 → ℝ) :
    stressD (meanScalarSynthesis y) (meanScalarSynthesis y)=∑j,meanScalarWeight j*meanDEigen j*(y j)^2 := by
  rw [stressD_synthesis]
  simp_rw [meanD_raw]
  simp [meanDEntry,pow_two,mul_assoc,mul_comm,mul_left_comm]

#print axioms meanH_synthesis_value
#print axioms meanB_synthesis_value
#print axioms meanD_synthesis_value
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_physical_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem meanPartner_norm_sum (x : Fin 8 × Fin 2 → ℝ) (b : Fin 2) :
    (∑j,meanScalarWeight j*(x (meanPartner j,b))^2)=∑j,meanScalarWeight j*(x (j,b))^2 := by
  norm_num [Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat,meanPartner,meanScalarWeight]
  simp [Fin.ext_iff]
  <;> ring

theorem meanTangentSynthesis_norm_split (x : Fin 8 × Fin 2 → ℝ) :
    ‖meanTangentSynthesis x‖^2=(∑j,meanScalarWeight j*(x (j,0))^2)+
      ∑j,meanScalarWeight j*(x (j,1))^2 := by
  rw [meanTangentSynthesis_norm_sq]
  simp [Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib]

theorem stressH_upper (q : TangentCoordinates) : stressH q q ≤ meanHCeiling*‖q‖^2 := by
  obtain ⟨x,rfl⟩ := meanTangentSynthesis_surjective q
  rw [meanH_synthesis_value]
  unfold meanHValue
  calc
    _ ≤ ∑j,meanScalarWeight j*(meanHCeiling*((x (j,0))^2+(x (meanPartner j,1))^2)) := by
      exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
        (meanH_block_bound j _ _) (meanScalarWeight_pos j).le)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      simp_rw [mul_left_comm (meanScalarWeight _) meanHCeiling]
      rw [← Finset.mul_sum,← Finset.mul_sum,meanPartner_norm_sum,meanTangentSynthesis_norm_split]
      ring

theorem stressH_strict_upper (q : TangentCoordinates) (hq : q≠0) :
    stressH q q < (413:ℝ)/100*‖q‖^2 := by
  have hp : 0 < ‖q‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq)
  have h := stressH_upper q
  unfold meanHCeiling at h
  nlinarith

theorem meanBOutput_bound (x : Fin 8 × Fin 2 → ℝ) :
    (∑j,meanScalarWeight j*(meanBOutput x j)^2) ≤ ((399:ℝ)/100)^2*‖meanTangentSynthesis x‖^2 := by
  calc
    _ ≤ ∑j,meanScalarWeight j*(((399:ℝ)/100)^2*((x (meanPartner j,0))^2+(x (j,1))^2)) := by
      exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
        (meanB_block_bound j _ _) (meanScalarWeight_pos j).le)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      simp_rw [mul_left_comm (meanScalarWeight _) (((399:ℝ)/100)^2)]
      rw [← Finset.mul_sum,← Finset.mul_sum,meanPartner_norm_sum,meanTangentSynthesis_norm_split]
      ring

theorem finite_weighted_cauchy {ι : Type*} [Fintype ι] (w f g : ι → ℝ) (hw : ∀i,0 ≤ w i) :
    (∑i,w i*f i*g i)^2 ≤ (∑i,w i*(f i)^2)*(∑i,w i*(g i)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · intro i _
    exact mul_nonneg (hw i) (sq_nonneg _)
  · intro i _
    exact mul_nonneg (hw i) (sq_nonneg _)
  · intro i _
    ring

theorem stressB_bound (q : TangentCoordinates) (b : Fin 8 → ℝ) :
    |stressB q b| ≤ (399:ℝ)/100*‖q‖*‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 8))‖ := by
  obtain ⟨x,rfl⟩ := meanTangentSynthesis_surjective q
  obtain ⟨y,rfl⟩ := meanScalarSynthesis_surjective b
  rw [meanB_synthesis_value]
  have hc := finite_weighted_cauchy meanScalarWeight (meanBOutput x) y (fun j=>(meanScalarWeight_pos j).le)
  rw [← meanScalarSynthesis_norm_sq y] at hc
  have hm := mul_le_mul_of_nonneg_right (meanBOutput_bound x)
    (sq_nonneg ‖(WithLp.toLp 2 (meanScalarSynthesis y) : EuclideanSpace ℝ (Fin 8))‖)
  have ha := sq_abs (∑j,meanScalarWeight j*meanBOutput x j*y j)
  have hn := norm_nonneg (meanTangentSynthesis x)
  have hb := norm_nonneg (WithLp.toLp 2 (meanScalarSynthesis y) : EuclideanSpace ℝ (Fin 8))
  have ht : 0 ≤ (399:ℝ)/100*‖meanTangentSynthesis x‖*
      ‖(WithLp.toLp 2 (meanScalarSynthesis y) : EuclideanSpace ℝ (Fin 8))‖ := by positivity
  nlinarith

theorem stressD_nonneg (b : Fin 8 → ℝ) : 0 ≤ stressD b b := by
  obtain ⟨y,rfl⟩ := meanScalarSynthesis_surjective b
  rw [meanD_synthesis_value]
  exact Finset.sum_nonneg (fun j _=>mul_nonneg
    (mul_nonneg (meanScalarWeight_pos j).le (meanD_conditions j).1) (sq_nonneg _))

theorem stressD_upper (b : Fin 8 → ℝ) :
    stressD b b ≤ (2309:ℝ)/1000*‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 8))‖^2 := by
  obtain ⟨y,rfl⟩ := meanScalarSynthesis_surjective b
  rw [meanD_synthesis_value,meanScalarSynthesis_norm_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_right (meanD_conditions j).2
    (mul_nonneg (meanScalarWeight_pos j).le (sq_nonneg (y j)))
  nlinarith

#print axioms stressH_strict_upper
#print axioms stressB_bound
#print axioms stressD_upper
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_quartic_error =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def stressCubic (q : TangentCoordinates) : ℝ := -stressB q (fun i=>‖tangentVector q i‖^2)

theorem stress_cubic_split (q : TangentCoordinates) (hq : ‖q‖ < 1) :
    2*stressB q (chartNormalDisplacement q)=stressCubic q+2*stressB q (chartQuarticError q) := by
  have hb : chartNormalDisplacement q=(fun i=> -‖tangentVector q i‖^2/2+chartQuarticError q i) :=
    funext (chartNormalDisplacement_split q hq)
  rw [hb]
  unfold stressCubic stressB
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem signed_mean_quartic_error (q : TangentCoordinates) (hq : ‖q‖ < 1) :
    |2*stressB q (chartQuarticError q)+stressD (chartNormalDisplacement q) (chartNormalDisplacement q)| ≤
      (4*‖q‖+231/100)*‖q‖^4/(1+√(1-‖q‖^2))^2 := by
  let bn := ‖(WithLp.toLp 2 (chartNormalDisplacement q) : EuclideanSpace ℝ (Fin 8))‖
  let cn := ‖(WithLp.toLp 2 (chartQuarticError q) : EuclideanSpace ℝ (Fin 8))‖
  have hb := chartNormalDisplacement_norm q hq
  have hc := chartQuarticError_norm q hq
  have hB : |stressB q (chartQuarticError q)| ≤ 4*‖q‖*cn := by
    have h := stressB_bound q (chartQuarticError q)
    dsimp [cn]
    exact h.trans (by gcongr; norm_num)
  have hD : stressD (chartNormalDisplacement q) (chartNormalDisplacement q) ≤ (231:ℝ)/100*bn^2 := by
    have h := stressD_upper (chartNormalDisplacement q)
    dsimp [bn]
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num : (2309:ℝ)/1000 ≤ 231/100) (sq_nonneg _))
  have hd := stressD_nonneg (chartNormalDisplacement q)
  have hden : 0 < 1+√(1-‖q‖^2) := by positivity
  calc
    _ ≤ |2*stressB q (chartQuarticError q)|+
        |stressD (chartNormalDisplacement q) (chartNormalDisplacement q)| := abs_add_le _ _
    _ = 2*|stressB q (chartQuarticError q)|+
        stressD (chartNormalDisplacement q) (chartNormalDisplacement q) := by
      rw [abs_mul,abs_of_nonneg hd]
      norm_num
    _ ≤ 2*(4*‖q‖*cn)+(231:ℝ)/100*bn^2 := by gcongr
    _ ≤ 2*(4*‖q‖*(‖q‖^4/(2*(1+√(1-‖q‖^2))^2)))+
        (231:ℝ)/100*(‖q‖^2/(1+√(1-‖q‖^2)))^2 := by
      gcongr
    _ = _ := by field_simp <;> ring

/-- The sole remaining tensor input to the signed mean argument. This is
stated as a hypothesis here, not asserted or registered as a completed proof. -/
def MeanCubicAbsorption : Prop := ∀q : TangentCoordinates,
  stressH q q+stressCubic q ≤ (829:ℝ)/200*‖q‖^2+(11:ℝ)/10*‖q‖^4

theorem signed_mean_after_cubic (hC : MeanCubicAbsorption) (q : TangentCoordinates) (hq : ‖q‖ ≤ 3/10) :
    contactWeightedDelta q ≤ ((829:ℝ)/200+(11:ℝ)/10*‖q‖^2+
      (4*‖q‖+231/100)*‖q‖^2/(1+√(1-‖q‖^2))^2)*‖q‖^2 := by
  rw [signed_mean_stress_identity q hq]
  have hs := stress_cubic_split q (by linarith : ‖q‖ < 1)
  have he := (le_abs_self _).trans (signed_mean_quartic_error q (by linarith))
  have hc := hC q
  calc
    _ = (stressH q q+stressCubic q)+
        (2*stressB q (chartQuarticError q)+stressD (chartNormalDisplacement q) (chartNormalDisplacement q)) := by linarith
    _ ≤ ((829:ℝ)/200*‖q‖^2+(11:ℝ)/10*‖q‖^4)+
        (4*‖q‖+231/100)*‖q‖^4/(1+√(1-‖q‖^2))^2 := add_le_add hc he
    _ = _ := by ring

#print axioms signed_mean_quartic_error
#print axioms signed_mean_after_cubic
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_scalar_mean =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem signed_mean_coefficient (r : ℝ) (hr : 0 ≤ r) (hrho : r ≤ 3/10) :
    (829:ℝ)/200+(11:ℝ)/10*r^2+(4*r+231/100)*r^2/(1+√(1-r^2))^2 ≤ 14063/3250 := by
  have hr2 : r^2 ≤ (9:ℝ)/100 := by nlinarith
  have hs : (19:ℝ)/20 ≤ √(1-r^2) := by
    apply (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 19/20) (by nlinarith : 0 ≤ 1-r^2)).mpr
    nlinarith
  have hd : (39:ℝ)/20 ≤ 1+√(1-r^2) := by linarith
  have hfrac : (4*r+231/100)*r^2/(1+√(1-r^2))^2 ≤
      ((351:ℝ)/100)*(9/100)/((39:ℝ)/20)^2 := by
    gcongr <;> nlinarith
  nlinarith

theorem signed_mean_coefficient_strict : (14063:ℝ)/3250 < contactTotalWeight/5 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hlo : (1414:ℝ)/1000 < √2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  unfold contactTotalWeight
  linarith

theorem signed_mean_bound_of_cubic (hC : MeanCubicAbsorption) (q : TangentCoordinates) (hq : ‖q‖ ≤ 3/10) :
    contactMeanDelta q ≤ ‖q‖^2/5 ∧ (q≠0 → contactMeanDelta q < ‖q‖^2/5) := by
  have hc := signed_mean_after_cubic hC q hq
  have hcoef := signed_mean_coefficient ‖q‖ (norm_nonneg q) hq
  have hsmall := signed_mean_coefficient_strict
  have hW : 0 < contactTotalWeight := by unfold contactTotalWeight; positivity
  have hu : contactWeightedDelta q ≤ (14063:ℝ)/3250*‖q‖^2 :=
    hc.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  unfold contactMeanDelta
  constructor
  · apply (div_le_iff₀ hW).mpr
    have hh := mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg ‖q‖)
    nlinarith
  · intro hq0
    apply (div_lt_iff₀ hW).mpr
    have hh := mul_lt_mul_of_pos_right hsmall (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq0))
    nlinarith

#print axioms signed_mean_coefficient
#print axioms signed_mean_bound_of_cubic
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cubic_absorption.N_square_completion =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

/-- Completion of both signed squares.  Positive semidefiniteness is enough;
no square root or diagonalization of the operator is needed for this step. -/
theorem cubic_square_completion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →ₗ[ℝ] E)
    (hA : ∀ x, 0 ≤ inner ℝ x (A x))
    (hsym : ∀ x y, inner ℝ x (A y)=inner ℝ y (A x))
    (q u : E) (C K : ℝ) (hc : inner ℝ q (A u)=C)
    (hu : inner ℝ u (A u) ≤ K) :
    -inner ℝ q (A q)+C ≤ K/4 ∧ -K/4 ≤ inner ℝ q (A q)+C := by
  have hminus := hA (q-(1/2:ℝ) • u)
  have hplus := hA (q+(1/2:ℝ) • u)
  simp only [map_sub,map_add,map_smul,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hsym u q,hc] at hminus hplus
  constructor <;> nlinarith

#print axioms cubic_square_completion
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cubic_absorption.N_tensor_norm =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

/-- Ordered tensor coordinates, with no symmetric-array multiplicities. -/
def orderedSquare {ι : Type*} [Fintype ι] (q : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 (fun ij => q ij.1*q ij.2)

theorem orderedSquare_norm_sq {ι : Type*} [Fintype ι] (q : EuclideanSpace ℝ ι) :
    ‖orderedSquare q‖^2=‖q‖^4 := by
  simp only [EuclideanSpace.real_norm_sq_eq,orderedSquare,Fintype.sum_prod_type,
    mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [← EuclideanSpace.real_norm_sq_eq q]
  ring
























#print axioms orderedSquare_norm_sq

end Blueprint.Thomson.Tail.Implementation

noncomputable section
namespace Blueprint.Thomson.Tail.Implementation










end Blueprint.Thomson.Tail.Implementation
end
end
end

-- ===================== AllS.Units.N_GI.N_cubic_absorption.N_diagonal_pair =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

abbrev OrderedTensor (ι : Type*) := ι → ι → ι → ℝ

def diagonalPairU {ι : Type*} (eig : ι → ℝ) (T : OrderedTensor ι) : OrderedTensor ι :=
  fun i j k => ((eig i+eig j)⁻¹+(eig i+eig k)⁻¹)*T i j k

def tensorCubic {ι : Type*} [Fintype ι] (T : OrderedTensor ι) (q : ι → ℝ) : ℝ :=
  ∑i,∑j,∑k,T i j k*q i*q j*q k

def pairFirstContraction {ι : Type*} [Fintype ι] (eig : ι → ℝ)
    (T : OrderedTensor ι) (q : ι → ℝ) : ℝ :=
  ∑i,∑j,∑k,eig i*(eig i+eig j)⁻¹*T i j k*q i*q j*q k



























































end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_cubic_tensor =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def meanOrderedCubic (q v z : TangentCoordinates) : ℝ :=
  -stressB q (fun i=>inner ℝ (tangentVector v i) (tangentVector z i))

theorem meanOrderedCubic_diagonal (q : TangentCoordinates) : meanOrderedCubic q q q=stressCubic q := by
  simp [meanOrderedCubic,stressCubic,real_inner_self_eq_norm_sq]

theorem meanOrderedCubic_swap (q v z : TangentCoordinates) : meanOrderedCubic q v z=meanOrderedCubic q z v := by
  unfold meanOrderedCubic
  simp only [real_inner_comm (tangentVector v _) (tangentVector z _)]

theorem meanOrderedCubic_sum_first {ι : Type*} (s : Finset ι) (q : ι → TangentCoordinates) (v z : TangentCoordinates) :
    meanOrderedCubic (∑i∈s,q i) v z=∑i∈s,meanOrderedCubic (q i) v z := by
  simp only [meanOrderedCubic,stressB_sum_left,Finset.sum_neg_distrib]

theorem meanOrderedCubic_smul_first (c : ℝ) (q v z : TangentCoordinates) :
    meanOrderedCubic (c • q) v z=c*meanOrderedCubic q v z := by
  simp [meanOrderedCubic,stressB_smul_left]

theorem meanOrderedCubic_sum_second {ι : Type*} (s : Finset ι) (v : ι → TangentCoordinates) (q z : TangentCoordinates) :
    meanOrderedCubic q (∑i∈s,v i) z=∑i∈s,meanOrderedCubic q (v i) z := by
  simp only [meanOrderedCubic,tangentVector_sum,sum_inner,stressB_sum_right,Finset.sum_neg_distrib]

theorem meanOrderedCubic_smul_second (c : ℝ) (q v z : TangentCoordinates) :
    meanOrderedCubic q (c • v) z=c*meanOrderedCubic q v z := by
  simp only [meanOrderedCubic,tangentVector_smul,real_inner_smul_left,stressB_smul_right]
  ring

theorem meanOrderedCubic_sum_third {ι : Type*} (s : Finset ι) (z : ι → TangentCoordinates) (q v : TangentCoordinates) :
    meanOrderedCubic q v (∑i∈s,z i)=∑i∈s,meanOrderedCubic q v (z i) := by
  rw [meanOrderedCubic_swap,meanOrderedCubic_sum_second]
  simp only [meanOrderedCubic_swap q v]

theorem meanOrderedCubic_smul_third (c : ℝ) (q v z : TangentCoordinates) :
    meanOrderedCubic q v (c • z)=c*meanOrderedCubic q v z := by
  rw [meanOrderedCubic_swap,meanOrderedCubic_smul_second,meanOrderedCubic_swap q z v]

section Coordinates
variable {ι : Type*} [Fintype ι]

def meanPhysicalTensor (b : ι → TangentCoordinates) : OrderedTensor ι := fun i j k=>
  (meanOrderedCubic (b i) (b j) (b k)+meanOrderedCubic (b j) (b i) (b k)+
    meanOrderedCubic (b k) (b i) (b j))/3













theorem meanOrderedCubic_coordinates (b : ι → TangentCoordinates) (x : ι → ℝ) :
    stressCubic (∑i,x i • b i)=∑i,∑j,∑k,meanOrderedCubic (b i) (b j) (b k)*x i*x j*x k := by
  rw [← meanOrderedCubic_diagonal,meanOrderedCubic_sum_first]
  apply Finset.sum_congr rfl
  intro i _
  rw [meanOrderedCubic_smul_first,meanOrderedCubic_sum_second,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [meanOrderedCubic_smul_second,meanOrderedCubic_sum_third,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [meanOrderedCubic_smul_third]
  ring
theorem meanPhysicalTensor_coordinates (b : ι → TangentCoordinates) (x : ι → ℝ) :
    tensorCubic (meanPhysicalTensor b) x=stressCubic (∑i,x i • b i) := by
  rw [meanOrderedCubic_coordinates]
  have h12 : (∑i,∑j,∑k,meanOrderedCubic (b j) (b i) (b k)*x i*x j*x k)=
      ∑i,∑j,∑k,meanOrderedCubic (b i) (b j) (b k)*x i*x j*x k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h13 : (∑i,∑j,∑k,meanOrderedCubic (b k) (b i) (b j)*x i*x j*x k)=
      ∑i,∑j,∑k,meanOrderedCubic (b i) (b j) (b k)*x i*x j*x k := by
    have hi (i : ι) : (∑j,∑k,meanOrderedCubic (b k) (b i) (b j)*x i*x j*x k)=
        ∑k,∑j,meanOrderedCubic (b k) (b i) (b j)*x i*x j*x k := Finset.sum_comm
    simp_rw [hi]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold tensorCubic meanPhysicalTensor
  simp only [add_div,add_mul,Finset.sum_add_distrib,div_mul_eq_mul_div,← Finset.sum_div]
  rw [h12,h13]
  ring

theorem meanPhysicalTensor_contraction (b : OrthonormalBasis ι ℝ TangentCoordinates) (q : TangentCoordinates) :
    tensorCubic (meanPhysicalTensor b) (b.repr q)=stressCubic q := by
  rw [meanPhysicalTensor_coordinates]
  have he : (∑i,b.repr q i • b i)=q := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr' q
  rw [he]
end Coordinates


#print axioms meanOrderedCubic_coordinates
#print axioms meanPhysicalTensor_contraction
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_absorption_operator =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def stressLinearMap : TangentCoordinates →ₗ[ℝ] TangentCoordinates where
  toFun := stressMap
  map_add' q v := by simp [stressMap,contactM_add,smul_add,Finset.sum_add_distrib]
  map_smul' c q := by
    simp [stressMap,contactM_smul,Finset.smul_sum,smul_smul,mul_comm]

def meanAbsorptionOperator : TangentCoordinates →ₗ[ℝ] TangentCoordinates :=
  (829/200:ℝ) • LinearMap.id-stressLinearMap

theorem meanAbsorptionOperator_inner (q v : TangentCoordinates) :
    inner ℝ q (meanAbsorptionOperator v)=(829:ℝ)/200*inner ℝ q v-stressH q v := by
  change inner ℝ q (((829:ℝ)/200) • v-stressMap v)=_
  rw [inner_sub_right,real_inner_smul_right,stressMap_inner]

theorem meanAbsorptionOperator_symmetric : meanAbsorptionOperator.IsSymmetric := by
  intro q v
  rw [real_inner_comm,meanAbsorptionOperator_inner,meanAbsorptionOperator_inner,stressH_symm,
    real_inner_comm q v]

theorem meanAbsorptionOperator_positive (q : TangentCoordinates) (hq : q≠0) :
    0 < inner ℝ q (meanAbsorptionOperator q) := by
  rw [meanAbsorptionOperator_inner,real_inner_self_eq_norm_sq]
  have hs := stressH_strict_upper q hq
  have hn := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq)
  nlinarith

theorem meanAbsorptionOperator_nonnegative (q : TangentCoordinates) :
    0 ≤ inner ℝ q (meanAbsorptionOperator q) := by
  by_cases hq : q=0
  · simp [hq]
  · exact (meanAbsorptionOperator_positive q hq).le

#print axioms meanAbsorptionOperator_symmetric
#print axioms meanAbsorptionOperator_positive
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_tensor_symmetrization =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def tensorSymSix {ι : Type*} (T : OrderedTensor ι) : OrderedTensor ι := fun i j k=>
  (T i j k+T i k j+T j i k+T j k i+T k i j+T k j i)/6

theorem tensorCubic_swap12 {ι : Type*} [Fintype ι] (T : OrderedTensor ι) (x : ι → ℝ) :
    tensorCubic (fun i j k=>T j i k) x=tensorCubic T x := by
  unfold tensorCubic
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem tensorCubic_swap23 {ι : Type*} [Fintype ι] (T : OrderedTensor ι) (x : ι → ℝ) :
    tensorCubic (fun i j k=>T i k j) x=tensorCubic T x := by
  unfold tensorCubic
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem tensorCubic_symSix {ι : Type*} [Fintype ι] (T : OrderedTensor ι) (x : ι → ℝ) :
    tensorCubic (tensorSymSix T) x=tensorCubic T x := by
  have h123 := tensorCubic_swap23 T x
  have h213 := tensorCubic_swap12 T x
  have h231 : tensorCubic (fun i j k=>T j k i) x=tensorCubic T x :=
    (tensorCubic_swap12 (fun i j k=>T i k j) x).trans h123
  have h312 : tensorCubic (fun i j k=>T k i j) x=tensorCubic T x :=
    (tensorCubic_swap23 (fun i j k=>T j i k) x).trans h213
  have h321 : tensorCubic (fun i j k=>T k j i) x=tensorCubic T x :=
    (tensorCubic_swap12 (fun i j k=>T k i j) x).trans h312
  unfold tensorCubic at h123 h213 h231 h312 h321 ⊢
  unfold tensorSymSix
  simp only [add_div,add_mul,Finset.sum_add_distrib,div_mul_eq_mul_div,← Finset.sum_div]
  rw [h123,h213,h231,h312,h321]
  ring

#print axioms tensorCubic_symSix
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_dual_gram_bound =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

/-- A dual Gram certificate controls an operator in the positive quadratic metric. -/
theorem tensorMap_bound_of_dual_gram {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E) (c : ι → E) (B : ℝ)
    (hA : ∀v,0 ≤ inner ℝ v (A v)) (hB : 0 ≤ B)
    (hgram : ∀v,(∑i,(inner ℝ (A v) (c i))^2) ≤ B*inner ℝ v (A v))
    (z : ι → ℝ) :
    inner ℝ (∑i,z i • c i) (A (∑i,z i • c i)) ≤ B*(∑i,(z i)^2) := by
  let u := ∑i,z i • c i
  let v := inner ℝ u (A u)
  have hv : 0 ≤ v := hA u
  have he : (∑i,z i*inner ℝ (A u) (c i))=v := by
    dsimp [v,u]
    rw [sum_inner]
    simp only [real_inner_smul_left,real_inner_comm (A _) (c _)]
  have hc := finite_weighted_cauchy (fun _ : ι=>(1:ℝ)) z
    (fun i=>inner ℝ (A u) (c i)) (fun _=>by norm_num)
  simp only [one_mul,he] at hc
  have hz : 0 ≤ ∑i,(z i)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_left (hgram u) hz
  change v ≤ B*(∑i,(z i)^2)
  by_cases hv0 : v=0
  · rw [hv0]
    exact mul_nonneg hB hz
  · have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have hp : v*v ≤ (B*(∑i,(z i)^2))*v := by
      dsimp [v] at ht ⊢
      nlinarith [hc,ht]
    exact (mul_le_mul_iff_left₀ hvp).mp hp

#print axioms tensorMap_bound_of_dual_gram
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_FI.N_height_upper.N_root_lower =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem height_upper_root_lower (s a : ℝ) (hs : 0 ≤ s) (ha : 0 < a)
    (ha1 : a < 1) (hF : F s a = 0) : aInf < a := by
  change SquareAntiprismVerification.aInf < a
  change SquareAntiprismVerification.F s a = 0 at hF
  by_contra h
  have hle : a ≤ SquareAntiprismVerification.aInf := le_of_not_gt h
  have hmem := SquareAntiprismVerification.aInf_mem_Ioo
  have hmono := (SquareAntiprismVerification.F_strictMonoOn s hs).monotoneOn
    (show a ∈ Set.Ico (0 : ℝ) 1 from ⟨ha.le, ha1⟩)
    (show SquareAntiprismVerification.aInf ∈ Set.Ico (0 : ℝ) 1 from ⟨hmem.1.le, hmem.2⟩) hle
  have hneg := SquareAntiprismVerification.F_aInf_neg s hs
  linarith

#check height_upper_root_lower
#print axioms height_upper_root_lower
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_height_upper.N_third_positive =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

private theorem negative_power_ratio (u v p : ℝ) (hu : 0 < u) (hv : 0 < v) :
    v ^ (-p) = u ^ (-p) * (u/v)^p := by
  rw [Real.div_rpow hu.le hv.le, Real.rpow_neg hu.le, Real.rpow_neg hv.le]
  have hn : u ^ p ≠ 0 := (Real.rpow_pos_of_pos hu p).ne'
  field_simp

theorem height_upper_third_positive (s : ℝ) (hs : 0 ≤ s) : 0 < F s (1/3) := by
  let p : ℝ := 1+s/2
  let x : ℝ := (4+√2)/7
  let y : ℝ := (4-√2)/7
  let α : ℝ := (2+√2)/2
  let β : ℝ := (2-√2)/2
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hr0 := Real.sqrt_nonneg (2 : ℝ)
  have hr1 : (1 : ℝ) < √2 := by nlinarith
  have hr2 : √(2 : ℝ) < 3/2 := by nlinarith
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hx0 : (1/2 : ℝ) < x := by dsimp [x]; linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy1 : y < (1/2 : ℝ) := by dsimp [y]; linarith
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; linarith
  have hsum : α+β=2 := by dsimp [α,β]; ring
  have hK : α*(2*x-1) < 1 := by dsimp [α,x]; nlinarith
  have hchord := (convexOn_rpow hp).2
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1/2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show 0 ≤ 2*x-1 by linarith)
    (show 0 ≤ 2-2*x by linarith)
    (show (2*x-1)+(2-2*x)=1 by ring)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hchord
  rw [show 2*x-1+(2-2*x)*(1/2)=x by ring] at hchord
  have hybound := Real.rpow_le_rpow hy0.le hy1.le (by linarith : 0 ≤ p)
  have hhalf := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1) (by linarith : 0 < p)
  have hprod := mul_pos (sub_pos.mpr hK) (sub_pos.mpr hhalf)
  have hαbound := mul_le_mul_of_nonneg_left hchord hα.le
  have hβbound := mul_le_mul_of_nonneg_left hybound hβ.le
  have hE : 0 < 1+(1/2 : ℝ)^p-α*x^p-β*y^p := by
    calc
      0 < (1-α*(2*x-1))*(1-(1/2 : ℝ)^p) := hprod
      _ = 1+(1/2 : ℝ)^p-α*((2*x-1)+(2-2*x)*(1/2 : ℝ)^p)-β*(1/2 : ℝ)^p := by
        have hβeq : β=2-α := by linarith
        rw [hβeq]
        ring
      _ ≤ _ := by linarith only [hαbound,hβbound]
  have hA : 0 < dA (1/3) := by norm_num [dA]
  have hB : 0 < dB (1/3) := by norm_num [dB]
  have hC : 0 < dC (1/3) := by dsimp [dC]; nlinarith
  have hD : 0 < dD (1/3) := by dsimp [dD]; nlinarith
  have hAB : dA (1/3)/dB (1/3) = (1/2 : ℝ) := by norm_num [dA,dB]
  have hAC : dA (1/3)/dC (1/3) = x := by
    apply (div_eq_iff hC.ne').2
    dsimp [dA,dC,x]
    nlinarith
  have hAD : dA (1/3)/dD (1/3) = y := by
    apply (div_eq_iff hD.ne').2
    dsimp [dA,dD,y]
    nlinarith
  have hBp := negative_power_ratio _ _ p hA hB
  have hCp := negative_power_ratio _ _ p hA hC
  have hDp := negative_power_ratio _ _ p hA hD
  rw [hAB] at hBp
  rw [hAC] at hCp
  rw [hAD] at hDp
  have hfact : F s (1/3) = 16*dA (1/3)^(-p) *
      (1+(1/2 : ℝ)^p-α*x^p-β*y^p) := by
    change 16*dA (1/3)^(-p)+16*dB (1/3)^(-p)-
      8*(2+√2)*dC (1/3)^(-p)-8*(2-√2)*dD (1/3)^(-p)=_
    rw [hBp,hCp,hDp]
    dsimp [α,β]
    ring
  rw [hfact]
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hA _)) hE

#check height_upper_third_positive
#print axioms height_upper_third_positive
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_height_upper.N_physical =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem height_upper_physical (s a : ℝ) (hs : 0 ≤ s) (ha : 0 < a)
    (ha1 : a < 1) (hF : F s a = 0) : physical a := by
  refine ⟨height_upper_root_lower s a hs ha ha1 hF, ?_⟩
  by_contra h
  have hle : (1/3 : ℝ) ≤ a := le_of_not_gt h
  have hpos := height_upper_third_positive s hs
  change SquareAntiprismVerification.F s (1/3) > 0 at hpos
  change SquareAntiprismVerification.F s a = 0 at hF
  have hmono := (SquareAntiprismVerification.F_strictMonoOn s hs).monotoneOn
    (show (1/3 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num)
    (show a ∈ Set.Ico (0 : ℝ) 1 from ⟨ha.le,ha1⟩) hle
  linarith

#check height_upper_physical
#print axioms height_upper_physical
end Blueprint.Thomson.Finite
end
end
