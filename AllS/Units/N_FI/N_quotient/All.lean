import AllS.Units.N_F.N_compatibility
import AllS.Units.N_GI.N_matching_delete.All
import Blueprint.All
import AllS.Units.N_FI.N_newton_hermite.All
import AllS.Units.N_FI.N_gram_map.All
import MathPart

/-! Amalgamation (`tools/pilot/merge.py`) of 6 modules, in this order:
  AllS.Units.N_FI.N_quotient.N_recover
  AllS.Units.N_FI.N_quotient.N_inverse_laws
  AllS.Units.N_FI.N_raw_projection.N_power_recurrences
  AllS.Units.N_FI.N_raw_projection.N_target_directions
  AllS.Units.N_FI.N_compatibility.N_normalized_target
  Direct8.Abstract
-/

-- ===================== AllS.Units.N_FI.N_quotient.N_recover =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
set_option maxHeartbeats 0

abbrev RetainedIndex (D : ℕ) := {t : Tag // t ∈ RetainedTags D}

theorem mem_RetainedTags {D : ℕ} {t : Tag} :
    t∈RetainedTags D ↔ tagWeight t≤D ∧ t≠(0,0,0) ∧ t≠(2,0,0) := by
  simp only [RetainedTags,Finset.mem_erase,mem_InvariantTags]
  tauto

def retainedInclusion (D : ℕ) (t : RetainedIndex D) : TagIndex D :=
  ⟨t.val,mem_InvariantTags.mpr (mem_RetainedTags.mp t.property).1⟩

def extendRetained (D : ℕ) : (RetainedIndex D → ℝ) →ₗ[ℝ] (TagIndex D → ℝ) where
  toFun x t := if h : t.val∈RetainedTags D then x ⟨t.val,h⟩ else 0
  map_add' x y := by
    funext t
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext t
    simp only [Pi.smul_apply]
    split_ifs <;> simp

def retainedSynthesis (D : ℕ) : (RetainedIndex D → ℝ) →ₗ[ℝ] Poly3 :=
  (invariantSynthesis D).comp (extendRetained D)

def recoverySigmaCoefficient (a : ℝ) (D : ℕ) (x : RetainedIndex D → ℝ) : ℝ :=
  -ell1 a (retainedSynthesis D x)/(128*(3*a-1))

def recoveryConstantCoefficient (a : ℝ) (D : ℕ) (x : RetainedIndex D → ℝ) : ℝ :=
  -(ell0 a (retainedSynthesis D x)+(192*a^2-128*a+56)*recoverySigmaCoefficient a D x)/56

def recoveredPolynomial (a : ℝ) (D : ℕ) (x : RetainedIndex D → ℝ) : Poly3 :=
  retainedSynthesis D x+recoverySigmaCoefficient a D x • sigma^2+
    recoveryConstantCoefficient a D x • (1 : Poly3)

def zeroTag (D : ℕ) : TagIndex D := ⟨(0,0,0),mem_InvariantTags.mpr (by simp [tagWeight])⟩
def squareTag (D : ℕ) (hD : 2≤D) : TagIndex D :=
  ⟨(2,0,0),mem_InvariantTags.mpr (by simpa [tagWeight] using hD)⟩

theorem invariantSynthesis_single (D : ℕ) (t : TagIndex D) (c : ℝ) :
    invariantSynthesis D (Pi.single t c)=c • invariantMonomial t.val := by
  classical
  rw [invariantSynthesis_eq]
  simp [Pi.single_apply]

@[simp] theorem invariantMonomial_zero : invariantMonomial (0,0,0)=1 := by
  simp [invariantMonomial]
@[simp] theorem invariantMonomial_square : invariantMonomial (2,0,0)=sigma^2 := by
  simp [invariantMonomial]

def recoveredCoordinates (a : ℝ) (D : ℕ) (hD : 2≤D) (x : RetainedIndex D → ℝ) : TagIndex D → ℝ :=
  extendRetained D x+Pi.single (squareTag D hD) (recoverySigmaCoefficient a D x)+
    Pi.single (zeroTag D) (recoveryConstantCoefficient a D x)

theorem invariantSynthesis_recoveredCoordinates (a : ℝ) (D : ℕ) (hD : 2≤D)
    (x : RetainedIndex D → ℝ) :
    invariantSynthesis D (recoveredCoordinates a D hD x)=recoveredPolynomial a D x := by
  simp only [recoveredCoordinates,map_add,invariantSynthesis_single,squareTag,zeroTag,
    invariantMonomial_square,invariantMonomial_zero,recoveredPolynomial]
  rfl

theorem recoveredPolynomial_bounded (a : ℝ) (D : ℕ) (hD : 2≤D)
    (x : RetainedIndex D → ℝ) : recoveredPolynomial a D x∈boundedSymmetric D := by
  rw [← invariantSynthesis_recoveredCoordinates a D hD x]
  exact invariantSynthesis_mem D _

theorem recoveredPolynomial_ell (a : ℝ) (ha : physical a) (D : ℕ) (x : RetainedIndex D → ℝ) :
    ell0 a (recoveredPolynomial a D x)=0 ∧ ell1 a (recoveredPolynomial a D x)=0 := by
  rcases compatibility_low_values a ha with ⟨h01,h11,h02,h12,hn,_⟩
  have hden : 128*(3*a-1)≠0 := by nlinarith [ha.2]
  simp only [recoveredPolynomial,map_add,map_smul,smul_eq_mul,h01,h11,h02,h12,
    mul_zero,add_zero,recoveryConstantCoefficient,recoverySigmaCoefficient]
  constructor <;> field_simp [show 3*a-1≠0 by nlinarith [ha.2]] <;> ring

theorem quotient_recover (a : ℝ) (ha : physical a) (D : ℕ) (hD : 2≤D)
    (x : RetainedIndex D → ℝ) : recoveredPolynomial a D x∈Compatible a D := by
  rw [mem_Compatible]
  have h := (mem_boundedSymmetric D _).mp (recoveredPolynomial_bounded a D hD x)
  have he := recoveredPolynomial_ell a ha D x
  simp only [ell0,ell1,LinearMap.smul_apply,smul_eq_mul] at he
  exact ⟨h.1,h.2,by linarith [he.1],by linarith [he.2]⟩

#check quotient_recover
#print axioms quotient_recover
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_quotient.N_inverse_laws =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
set_option maxHeartbeats 0

def restrictRetained (D : ℕ) : (TagIndex D → ℝ) →ₗ[ℝ] (RetainedIndex D → ℝ) where
  toFun c t := c (retainedInclusion D t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def retainedCoordinates (D : ℕ) : boundedSymmetric D →ₗ[ℝ] (RetainedIndex D → ℝ) :=
  (restrictRetained D).comp (sympoly_finite_equivalence D).symm.toLinearMap

def compatibleToBounded (a : ℝ) (D : ℕ) : Compatible a D →ₗ[ℝ] boundedSymmetric D :=
  Submodule.inclusion (by
    intro f hf
    exact (mem_boundedSymmetric D f).mpr ⟨((mem_Compatible a D f).mp hf).1,
      ((mem_Compatible a D f).mp hf).2.1⟩)

def retainCompatible (a : ℝ) (D : ℕ) : Compatible a D →ₗ[ℝ] (RetainedIndex D → ℝ) :=
  (retainedCoordinates D).comp (compatibleToBounded a D)

@[simp] theorem restrict_extendRetained (D : ℕ) (x : RetainedIndex D → ℝ) :
    restrictRetained D (extendRetained D x)=x := by
  funext t
  simp only [restrictRetained,extendRetained,LinearMap.coe_mk,AddHom.coe_mk,retainedInclusion]
  exact dif_pos t.property

theorem retainedInclusion_ne_zero (D : ℕ) (t : RetainedIndex D) :
    retainedInclusion D t≠zeroTag D := by
  intro h
  exact (mem_RetainedTags.mp t.property).2.1 (congrArg Subtype.val h)

theorem retainedInclusion_ne_square (D : ℕ) (hD : 2≤D) (t : RetainedIndex D) :
    retainedInclusion D t≠squareTag D hD := by
  intro h
  exact (mem_RetainedTags.mp t.property).2.2 (congrArg Subtype.val h)

@[simp] theorem restrict_single_zero (D : ℕ) (c : ℝ) :
    restrictRetained D (Pi.single (zeroTag D) c)=0 := by
  classical
  funext t
  simp [restrictRetained,Pi.single_apply,retainedInclusion_ne_zero]

@[simp] theorem restrict_single_square (D : ℕ) (hD : 2≤D) (c : ℝ) :
    restrictRetained D (Pi.single (squareTag D hD) c)=0 := by
  classical
  funext t
  simp [restrictRetained,Pi.single_apply,retainedInclusion_ne_square]

theorem restrict_recoveredCoordinates (a : ℝ) (D : ℕ) (hD : 2≤D)
    (x : RetainedIndex D → ℝ) :
    restrictRetained D (recoveredCoordinates a D hD x)=x := by
  simp [recoveredCoordinates]

theorem coordinates_decomposition (D : ℕ) (hD : 2≤D) (c : TagIndex D → ℝ) :
    extendRetained D (restrictRetained D c)+Pi.single (squareTag D hD) (c (squareTag D hD))+
      Pi.single (zeroTag D) (c (zeroTag D))=c := by
  classical
  funext t
  by_cases h0 : t=zeroTag D
  · subst t
    simp [extendRetained,zeroTag,mem_RetainedTags,Pi.single_apply,squareTag]
  by_cases h2 : t=squareTag D hD
  · subst t
    simp [extendRetained,zeroTag,mem_RetainedTags,Pi.single_apply,squareTag]
  have hv0 : t.val≠(0,0,0) := fun h=>h0 (Subtype.ext h)
  have hv2 : t.val≠(2,0,0) := fun h=>h2 (Subtype.ext h)
  have hr : t.val∈RetainedTags D := mem_RetainedTags.mpr
    ⟨mem_InvariantTags.mp t.property,hv0,hv2⟩
  simp [extendRetained,restrictRetained,retainedInclusion,hr,Pi.single_apply,h0,h2]

theorem bounded_polynomial_decomposition (D : ℕ) (hD : 2≤D) (f : boundedSymmetric D) :
    retainedSynthesis D (retainedCoordinates D f)+
      ((sympoly_finite_equivalence D).symm f) (squareTag D hD) • sigma^2+
      ((sympoly_finite_equivalence D).symm f) (zeroTag D) • (1 : Poly3)=f.val := by
  have he := congrArg (invariantSynthesis D)
    (coordinates_decomposition D hD ((sympoly_finite_equivalence D).symm f))
  simp only [map_add,invariantSynthesis_single,squareTag,zeroTag,
    invariantMonomial_square,invariantMonomial_zero] at he
  refine he.trans ?_
  exact congrArg Subtype.val ((sympoly_finite_equivalence D).apply_symm_apply f)

theorem recoveredPolynomial_retain (a : ℝ) (ha : physical a) (D : ℕ) (hD : 2≤D)
    (f : Compatible a D) : recoveredPolynomial a D (retainCompatible a D f)=f.val := by
  let fB := compatibleToBounded a D f
  let x := retainedCoordinates D fB
  let c := (sympoly_finite_equivalence D).symm fB
  have he : retainedSynthesis D x+c (squareTag D hD) • sigma^2+
      c (zeroTag D) • (1 : Poly3)=f.val := bounded_polynomial_decomposition D hD fB
  have hf := (mem_Compatible a D f.val).mp f.property
  have h0 : ell0 a f.val=0 := by simp [ell0,hf.2.2.1]
  have h1 : ell1 a f.val=0 := by simp [ell1,hf.2.2.2]
  rcases compatibility_low_values a ha with ⟨h01,h11,h02,h12,hn,_⟩
  have hz0 := congrArg (ell0 a) he
  have hz1 := congrArg (ell1 a) he
  simp only [map_add,map_smul,smul_eq_mul,h01,h11,h02,h12,h0,h1,mul_zero,add_zero] at hz0 hz1
  have hc2 : recoverySigmaCoefficient a D x=c (squareTag D hD) := by
    unfold recoverySigmaCoefficient
    apply (div_eq_iff (by nlinarith [ha.2] : 128*(3*a-1)≠0)).mpr
    linarith
  have hc0 : recoveryConstantCoefficient a D x=c (zeroTag D) := by
    unfold recoveryConstantCoefficient
    rw [hc2]
    apply (div_eq_iff (by norm_num : (56 : ℝ)≠0)).mpr
    linarith
  change recoveredPolynomial a D x=f.val
  rw [recoveredPolynomial,hc2,hc0]
  exact he

theorem retainedCoordinates_recoveredPolynomial (a : ℝ) (D : ℕ) (hD : 2≤D)
    (x : RetainedIndex D → ℝ) :
    retainedCoordinates D ⟨recoveredPolynomial a D x,recoveredPolynomial_bounded a D hD x⟩=x := by
  have he : (⟨recoveredPolynomial a D x,recoveredPolynomial_bounded a D hD x⟩ : boundedSymmetric D)=
      sympoly_finite_equivalence D (recoveredCoordinates a D hD x) := by
    apply Subtype.ext
    exact (invariantSynthesis_recoveredCoordinates a D hD x).symm
  rw [he]
  change restrictRetained D ((sympoly_finite_equivalence D).symm
    (sympoly_finite_equivalence D (recoveredCoordinates a D hD x)))=x
  rw [LinearEquiv.symm_apply_apply]
  exact restrict_recoveredCoordinates a D hD x

def recoveryLinearMap (a : ℝ) (D : ℕ) : (RetainedIndex D → ℝ) →ₗ[ℝ] Poly3 where
  toFun := recoveredPolynomial a D
  map_add' x y := by
    have hs : recoverySigmaCoefficient a D (x+y)=recoverySigmaCoefficient a D x+recoverySigmaCoefficient a D y := by
      simp only [recoverySigmaCoefficient,map_add]
      ring
    have hc : recoveryConstantCoefficient a D (x+y)=recoveryConstantCoefficient a D x+recoveryConstantCoefficient a D y := by
      simp only [recoveryConstantCoefficient,hs,map_add]
      ring
    simp only [recoveredPolynomial,hs,hc,map_add,add_smul]
    module
  map_smul' r x := by
    have hs : recoverySigmaCoefficient a D (r • x)=r*recoverySigmaCoefficient a D x := by
      simp only [recoverySigmaCoefficient,map_smul,smul_eq_mul]
      ring
    have hc : recoveryConstantCoefficient a D (r • x)=r*recoveryConstantCoefficient a D x := by
      simp only [recoveryConstantCoefficient,hs,map_smul,smul_eq_mul]
      ring
    simp only [recoveredPolynomial,hs,hc,map_smul,mul_smul,smul_add]
    rfl

def recoveryCompatible (a : ℝ) (ha : physical a) (D : ℕ) (hD : 2≤D) :
    (RetainedIndex D → ℝ) →ₗ[ℝ] Compatible a D :=
  (recoveryLinearMap a D).codRestrict (Compatible a D) (quotient_recover a ha D hD)

theorem quotient_inverse_laws (a : ℝ) (ha : physical a) (D : ℕ) (hD : 2≤D) :
    (∀ f : Compatible a D,recoveryCompatible a ha D hD (retainCompatible a D f)=f) ∧
    (∀ x : RetainedIndex D → ℝ,retainCompatible a D (recoveryCompatible a ha D hD x)=x) := by
  constructor
  · intro f
    apply Subtype.ext
    exact recoveredPolynomial_retain a ha D hD f
  · intro x
    exact retainedCoordinates_recoveredPolynomial a D hD x

#check quotient_inverse_laws
#print axioms quotient_inverse_laws
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_raw_projection.N_power_recurrences =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

/-- The two Newton power sums used by the exact retained-coordinate tensors. -/
def rawPowerSum (n : ℕ) : Poly3 :=
  MvPolynomial.X 0^n+MvPolynomial.X 1^n+MvPolynomial.X 2^n
def rawPairPowerSum (n : ℕ) : Poly3 :=
  (MvPolynomial.X 0*MvPolynomial.X 1)^n+
    (MvPolynomial.X 0*MvPolynomial.X 2)^n+(MvPolynomial.X 1*MvPolynomial.X 2)^n

theorem rawPowerSum_initial :
    rawPowerSum 0=3 ∧ rawPowerSum 1=sigma ∧ rawPowerSum 2=sigma^2-2*e2 := by
  refine ⟨?_,?_,?_⟩ <;> simp [rawPowerSum,sigma,e2] <;> ring






theorem rawPowerSum_recurrence (n : ℕ) :
    rawPowerSum (n+3)=sigma*rawPowerSum (n+2)-e2*rawPowerSum (n+1)+e3*rawPowerSum n := by
  simp only [rawPowerSum,sigma,e2,e3,pow_add]
  ring







def RawPowerRecurrencesContract : Prop :=
  (rawPowerSum 0=3 ∧ rawPowerSum 1=sigma ∧ rawPowerSum 2=sigma^2-2*e2) ∧
  (rawPairPowerSum 0=3 ∧ rawPairPowerSum 1=e2 ∧ rawPairPowerSum 2=e2^2-2*sigma*e3) ∧
  ∀ n : ℕ,3≤n →
    rawPowerSum n=sigma*rawPowerSum (n-1)-e2*rawPowerSum (n-2)+e3*rawPowerSum (n-3) ∧
    rawPairPowerSum n=e2*rawPairPowerSum (n-1)-
      sigma*e3*rawPairPowerSum (n-2)+e3^2*rawPairPowerSum (n-3)








end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_raw_projection.N_target_directions =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
set_option maxHeartbeats 0

/-- Newton power-sum polynomial in the invariant-coordinate variables σ,b,c. -/
def rawInvariantPowerSum : ℕ → Poly3
  | 0 => 3
  | 1 => MvPolynomial.X 0
  | 2 => MvPolynomial.X 0^2-2*MvPolynomial.X 1
  | n+3 => MvPolynomial.X 0*rawInvariantPowerSum (n+2)-
      MvPolynomial.X 1*rawInvariantPowerSum (n+1)+MvPolynomial.X 2*rawInvariantPowerSum n

theorem rawInvariantPowerSum_subst (n : ℕ) :
    invariantSubst (rawInvariantPowerSum n)=rawPowerSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n
    · simp only [rawInvariantPowerSum,rawPowerSum,map_ofNat,pow_zero]
      ring
    · simp [rawInvariantPowerSum,rawPowerSum,invariantSubst,sigma]
    · simp only [rawInvariantPowerSum,map_sub,map_mul,map_pow,map_ofNat]
      simpa [invariantSubst] using rawPowerSum_initial.2.2.symm
    · rw [rawInvariantPowerSum,map_add,map_sub,map_mul,map_mul,map_mul,
        ih (n+2) (by omega),ih (n+1) (by omega),ih n (by omega)]
      simpa [invariantSubst] using (rawPowerSum_recurrence n).symm





















def rawInvariantAverage (H : Polynomial ℝ) : Poly3 :=
  ∑ n ∈ Finset.range (H.natDegree+1),(H.coeff n/3) • rawInvariantPowerSum n

theorem averagedPolynomial_powerSum (H : Polynomial ℝ) :
    averagedPolynomial H=∑ n ∈ Finset.range (H.natDegree+1),(H.coeff n/3) • rawPowerSum n := by
  unfold averagedPolynomial univariateLift
  simp only [Polynomial.aeval_eq_sum_range]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply MvPolynomial.funext
  intro x
  simp [rawPowerSum,Algebra.smul_def]
  ring

theorem rawInvariantAverage_subst (H : Polynomial ℝ) :
    invariantSubst (rawInvariantAverage H)=averagedPolynomial H := by
  rw [averagedPolynomial_powerSum]
  simp only [rawInvariantAverage,map_sum,map_smul,rawInvariantPowerSum_subst]

def rawInvariantTarget (H : Polynomial ℝ) (β energy : ℝ) : Poly3 :=
  β • rawInvariantAverage H-MvPolynomial.C (β*energy/28)

theorem rawInvariantTarget_subst (H : Polynomial ℝ) (β energy : ℝ) :
    invariantSubst (rawInvariantTarget H β energy)=MvPolynomial.C β*centeredPolynomial H energy := by
  simp only [rawInvariantTarget,map_sub,map_smul,rawInvariantAverage_subst]
  simp only [invariantSubst,MvPolynomial.aeval_C]
  apply MvPolynomial.funext
  intro x
  simp [centeredPolynomial,Algebra.smul_def]
  ring

theorem rawPowerSum_degree (n : ℕ) : (rawPowerSum n).totalDegree≤n := by
  have hx (i : Fin 3) : ((MvPolynomial.X i:Poly3)^n).totalDegree≤n := by
    simpa using (MvPolynomial.totalDegree_pow (MvPolynomial.X i:Poly3) n)
  exact polyDegree_add_le _ _ n (polyDegree_add_le _ _ n (hx 0) (hx 1)) (hx 2)

theorem averagedPolynomial_degree (H : Polynomial ℝ) :
    (averagedPolynomial H).totalDegree≤H.natDegree := by
  rw [averagedPolynomial_powerSum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro n hn
  exact ((MvPolynomial.totalDegree_smul_le _ _).trans (rawPowerSum_degree n)).trans
    (by have := Finset.mem_range.mp hn;omega)

def boundedNormalizedPolynomial (D : ℕ) (H : Polynomial ℝ) (hd : H.natDegree≤D)
    (β energy : ℝ) : boundedSymmetric D :=
  ⟨MvPolynomial.C β*centeredPolynomial H energy,(mem_boundedSymmetric D _).mpr ⟨by
    rw [← rawInvariantTarget_subst]
    exact invariantSubst_symmetric _,by
    apply (polyDegree_C_mul_le _ _).trans
    exact polyDegree_sub_le _ _ D ((averagedPolynomial_degree H).trans hd) (by simp)⟩⟩







def RawTargetDirectionsContract : Prop := ∀ (D : ℕ) (H : Polynomial ℝ) (hd : H.natDegree≤D)
    (β energy : ℝ) (t : RetainedIndex D),
  retainedCoordinates D (boundedNormalizedPolynomial D H hd β energy) t=
    ∑ n ∈ Finset.range (H.natDegree+1),β*H.coeff n/3*
      MvPolynomial.coeff (tagExponent t.val) (rawInvariantPowerSum n)


















































end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_compatibility.N_normalized_target =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

theorem hermitePolynomial_natDegree_le (s a : ℝ) (D : ℕ) (m : Fin 5 → ℕ)
    (hm : Profile.Valid D m) : (hermitePolynomial s a m).natDegree≤D := by
  by_cases hz : hermitePolynomial s a m=0
  · simp [hz]
  · apply Nat.le_of_lt_succ
    apply (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
    simpa only [hm.1] using hermitePolynomial_degree s a m

/-- The exact Hermite target lies in the same compatible polynomial space as
every Gram polynomial, whenever the height solves the stationarity equation. -/
theorem normalizedTarget_compatible (s a β : ℝ) (D : ℕ) (m : Fin 5 → ℕ)
    (hs : 0 ≤ s) (ha : physical a) (hroot : F s a = 0) (hm : Profile.Valid D m) :
    normalizedTarget s a β m ∈ Compatible a D := by
  have hb := (mem_boundedSymmetric D _).mp
    (boundedNormalizedPolynomial D (hermitePolynomial s a m)
      (hermitePolynomial_natDegree_le s a D m hm) β (Ehat s (X a))).property
  apply (mem_Compatible a D _).mpr
  exact ⟨hb.1,hb.2,compatibility_target_annihilation s a D m hs ha hroot hm β⟩

#print axioms hermitePolynomial_natDegree_le
#print axioms normalizedTarget_compatible
end Blueprint.Thomson.Finite
end
end

-- ===================== Direct8.Abstract =====================
section


/-!
# The mathematical core of the direct check (no computation)

* `Direct8.scaled_bound`: a square system `D⁻¹ c + G c = r` with scaled row sums `∑ⱼ dⱼ |Gᵢⱼ| ≤ q < 1`.
* `Direct8.correction_exists`: **the correction lemma.** `V` is a space of dimension `n`, `g₁, …, gₙ ∈ V`,
  `Λ : V → ℝⁿ` linear, `Ĉ` a square matrix with `∑ⱼ dⱼ |(Ĉ Λ(g))ᵢⱼ - δᵢⱼ / dᵢ| ≤ q < 1`. Then the `gⱼ` are a basis
  of `V`, and every `f ∈ V` is `∑ cⱼ gⱼ` with `|cⱼ| ≤ dⱼ ‖Ĉ Λ f‖ / (1 - q)`. No inverse is computed and no
  solution is needed: the left witness `Ĉ` gives existence and the bound.
* `Direct8.posDef_factor`: `L (1 + Δ) Lᵀ` is positive definite if `L` is invertible and `Δ` is symmetric with
  absolute row sums below one.

`posDef_of_dominant` is the statement of `CAP.PSD.posDef_of_dominant` of the repository Lean4CAP, with its
proof.
-/

set_option autoImplicit false

namespace Direct8

open Finset Matrix

/-- A system `cᵢ / dᵢ + ∑ⱼ Gᵢⱼ cⱼ = rᵢ` with `∑ⱼ dⱼ |Gᵢⱼ| ≤ q < 1`: `|cᵢ| ≤ dᵢ E / (1 - q)` if `|rᵢ| ≤ E`. -/
theorem scaled_bound {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (hd : ∀ j, 0 < d j) (q : ℝ)
    (hq : q < 1) (hG : ∀ i, ∑ j, d j * |G i j| ≤ q) (c r : Fin n → ℝ) (E : ℝ) (hr : ∀ i, |r i| ≤ E)
    (hc : ∀ i, c i / d i + ∑ j, G i j * c j = r i) : ∀ i, |c i| ≤ d i * (E / (1 - q)) := by
  intro i
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |c i| / d i) ⟨i, Finset.mem_univ i⟩
  set m := |c i0| / d i0 with hm
  have hm0 : 0 ≤ m := div_nonneg (abs_nonneg _) (hd i0).le
  have key : m ≤ E + q * m := by
    have h1 : c i0 / d i0 = r i0 - ∑ j, G i0 j * c j := by linarith [hc i0]
    have h2 : m = |c i0 / d i0| := by rw [abs_div, abs_of_pos (hd i0)]
    have h3 : |∑ j, G i0 j * c j| ≤ q * m := by
      calc |∑ j, G i0 j * c j| ≤ ∑ j, |G i0 j * c j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, (d j * |G i0 j|) * (|c j| / d j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have := (hd j).ne'
            rw [abs_mul]
            field_simp
        _ ≤ ∑ j, (d j * |G i0 j|) * m := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (mul_nonneg (hd j).le (abs_nonneg _))
        _ = (∑ j, d j * |G i0 j|) * m := by rw [Finset.sum_mul]
        _ ≤ q * m := mul_le_mul_of_nonneg_right (hG i0) hm0
    calc m = |r i0 - ∑ j, G i0 j * c j| := by rw [h2, h1]
      _ ≤ |r i0| + |∑ j, G i0 j * c j| := abs_sub _ _
      _ ≤ E + q * m := add_le_add (hr i0) h3
  have hmB : m ≤ E / (1 - q) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hi := hmax i (Finset.mem_univ i)
  have hdi := (hd i).ne'
  calc |c i| = d i * (|c i| / d i) := by field_simp
    _ ≤ d i * m := mul_le_mul_of_nonneg_left hi (hd i).le
    _ ≤ d i * (E / (1 - q)) := mul_le_mul_of_nonneg_left hmB (hd i).le

/-- **The correction lemma.** -/
theorem correction_exists {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    (hV : Module.finrank ℝ V = n) (g : Fin n → V) (Λ : V →ₗ[ℝ] (Fin n → ℝ))
    (Ch : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (hd : ∀ j, 0 < d j) (q : ℝ) (hq : q < 1)
    (hG : ∀ i, ∑ j, d j * |∑ l, Ch i l * Λ (g j) l - (if i = j then (d i)⁻¹ else 0)| ≤ q)
    (f : V) (E : ℝ) (hE : ∀ i, |∑ l, Ch i l * Λ f l| ≤ E) :
    ∃ c : Fin n → ℝ, f = ∑ j, c j • g j ∧ ∀ j, |c j| ≤ d j * (E / (1 - q)) := by
  set G : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑ l, Ch i l * Λ (g j) l - (if i = j then (d i)⁻¹ else 0) with hGdef
  -- the functionals of a combination
  have hcomb : ∀ (c : Fin n → ℝ) (i : Fin n),
      c i / d i + ∑ j, G i j * c j = ∑ l, Ch i l * Λ (∑ j, c j • g j) l := by
    intro c i
    have h1 : ∀ l, Λ (∑ j, c j • g j) l = ∑ j, c j * Λ (g j) l := by
      intro l
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have h2 : ∑ l, Ch i l * Λ (∑ j, c j • g j) l = ∑ j, (∑ l, Ch i l * Λ (g j) l) * c j := by
      simp only [h1, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    have h3 : ∑ j, G i j * c j = ∑ j, (∑ l, Ch i l * Λ (g j) l) * c j - c i / d i := by
      simp only [hGdef, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), zero_mul])
        (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]
      ring
    rw [h2, h3]
    ring
  -- linear independence
  have hli : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 i
    have h := scaled_bound G d hd q hq hG c (fun _ => 0) 0 (fun _ => by simp)
      (fun i => by rw [hcomb c i, hc0]; simp) i
    simpa using h
  have hspan : Submodule.span ℝ (Set.range g) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hV])
  have hf : f ∈ Submodule.span ℝ (Set.range g) := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
  refine ⟨c, hc.symm, ?_⟩
  exact scaled_bound G d hd q hq hG c (fun i => ∑ l, Ch i l * Λ f l) E hE (fun i => by rw [hcomb c i, hc])

/-- For real numbers, `2 r a b + |r| (a² + b²) ≥ 0`. -/
theorem two_mul_abs_nonneg (r a b : ℝ) : 0 ≤ 2 * (r * a * b) + |r| * (a ^ 2 + b ^ 2) := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (sq_nonneg (a + b))]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (a - b))]

/-- A real symmetric matrix that is strictly diagonally dominant with positive diagonal is positive
definite. -/
theorem posDef_of_dominant {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hsymm : ∀ i j, R i j = R j i)
    (hdom : ∀ i, (∑ j, if j = i then 0 else |R i j|) < R i i) : R.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp [conjTranspose_apply, hsymm j i]
  · intro x hx
    set d : Fin n → ℝ := fun i => R i i - ∑ j, if j = i then 0 else |R i j| with hd
    have hdpos : ∀ i, 0 < d i := fun i => sub_pos.mpr (hdom i)
    set g : Fin n → Fin n → ℝ := fun i j => if j = i then 0 else R i j * x i * x j + |R i j| * x i ^ 2 with hg
    have hquad : star x ⬝ᵥ (R *ᵥ x) = ∑ i, d i * x i ^ 2 + ∑ i, ∑ j, g i j := by
      have h1 : star x ⬝ᵥ (R *ᵥ x) = ∑ i, ∑ j, R i j * x i * x j := by
        simp only [dotProduct, mulVec, star_trivial, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∑ j, R i j * x i * x j = R i i * x i ^ 2 + ∑ j, if j = i then 0 else R i j * x i * x j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · ring
        · rw [← Finset.add_sum_erase (s := Finset.univ) (a := i)
            (f := fun j => if j = i then 0 else R i j * x i * x j) (Finset.mem_univ i)]
          simp only [if_true, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_neg (Finset.ne_of_mem_erase hj)]
      have h3 : (∑ j, g i j) = (∑ j, if j = i then 0 else R i j * x i * x j)
          + (∑ j, if j = i then 0 else |R i j|) * x i ^ 2 := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hg]
        split_ifs <;> ring
      rw [h2, h3, hd]
      ring
    have hswap : ∑ i, ∑ j, g i j = ∑ i, ∑ j, g j i := Finset.sum_comm
    have hnonneg : 0 ≤ ∑ i, ∑ j, g i j := by
      have h2 : 0 ≤ ∑ i, ∑ j, (g i j + g j i) := by
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        simp only [hg]
        by_cases hij : j = i
        · simp [hij]
        · have hji : ¬ i = j := fun h => hij h.symm
          rw [if_neg hij, if_neg hji, hsymm j i]
          have := two_mul_abs_nonneg (R i j) (x i) (x j)
          nlinarith [this]
      have h3 : ∑ i, ∑ j, (g i j + g j i) = 2 * ∑ i, ∑ j, g i j := by
        simp only [Finset.sum_add_distrib]
        rw [← hswap]
        ring
      linarith
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := Function.ne_iff.mp hx
    have hpos : 0 < ∑ i, d i * x i ^ 2 := by
      refine Finset.sum_pos' (fun i _ => mul_nonneg (hdpos i).le (sq_nonneg _)) ⟨k, Finset.mem_univ k, ?_⟩
      exact mul_pos (hdpos k) (by positivity)
    rw [hquad]
    linarith

/-- `1 + Δ` is positive definite if `Δ` is symmetric with absolute row sums below one. -/
theorem posDef_one_add {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j, Δ i j = Δ j i)
    (hrow : ∀ i, ∑ j, |Δ i j| < 1) : (1 + Δ).PosDef := by
  refine posDef_of_dominant _ ?_ ?_
  · intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp [Matrix.add_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), hs i j]
  · intro i
    have h1 : (∑ j, if j = i then 0 else |(1 + Δ) i j|) + |Δ i i| = ∑ j, |Δ i j| := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => |Δ i j|) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => if j = i then 0 else |(1 + Δ) i j|) (Finset.mem_univ i)]
      simp only [if_true, zero_add]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne := Finset.ne_of_mem_erase hj
      rw [if_neg hne]
      simp [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hne)]
    have h2 := hrow i
    have h3 := neg_abs_le (Δ i i)
    have h4 : (1 + Δ) i i = 1 + Δ i i := by simp [Matrix.add_apply]
    rw [h4]
    linarith

/-- `L (1 + Δ) Lᵀ` is positive definite for an invertible `L`. -/
theorem posDef_factor {n : ℕ} (L Δ : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L) (hs : ∀ i j, Δ i j = Δ j i)
    (hrow : ∀ i, ∑ j, |Δ i j| < 1) : (L * (1 + Δ) * Lᵀ).PosDef := by
  have h := (Matrix.IsUnit.posDef_star_right_conjugate_iff hL).mpr (posDef_one_add Δ hs hrow)
  simpa [Matrix.star_eq_conjTranspose] using h

end Direct8

end
