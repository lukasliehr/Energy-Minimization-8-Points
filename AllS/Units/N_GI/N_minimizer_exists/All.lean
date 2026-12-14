import AllS.Units.N_GI.N_contact_taylor.All
import AllS.Units.N_GI.N_boundary_basis.All
import AllS.Units.N_GI.N_signed_mean.All3

/-! Amalgamation (`tools/pilot/merge.py`) of 13 modules, in this order:
  AllS.Units.N_GI.N_balanced_energy.N_reference_data
  AllS.Units.N_GI.N_balanced_energy.N_reference_direction
  AllS.Units.N_GI.N_balanced_energy.N_distinct_chart
  AllS.Units.N_GI.N_minimizer_exists.N_separation_threshold
  AllS.Units.N_GI.N_balanced_energy.N_energy_inequality
  AllS.Units.N_GI.N_minimizer_exists.N_compact_set
  AllS.Units.N_GI.N_minimizer_exists.N_continuous_energy
  AllS.Units.N_GI.N_minimizer_exists.N_attained_minimum
  AllS.Units.N_GI.N_minimizer_exists.N_outside_comparison
  AllS.Units.N_GI.N_minimizer_exists.N_strict_separation_at_minimum
  AllS.Units.N_GI.N_minimizer_exists.N_stationarity
  AllS.Units.N_GI.N_minimizer_exists.N_assemble
  AllS.Units.N_GI.N_balanced_energy.N_mean_bridge
-/

-- ===================== AllS.Units.N_GI.N_balanced_energy.N_reference_data =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def balancedD : ℝ := log contactKappa/(contactKappa+1)
def balancedLambda : ℝ := exp (-contactKappa*balancedD)
def balancedZ (e : ContactIndex) : ℝ := if e.2=0 then contactKappa*balancedD else -balancedD
def balancedZNorm : ℝ := √(8*contactKappa*(contactKappa+1)*balancedD^2)
def balancedRefNorm : ℝ := balancedD/√(2*packingHeight*(1-packingHeight))
def balancedReference : TangentCoordinates :=
  (balancedD/(4*packingZHeight*packingRadius)) • boundaryRaw 0

theorem balancedD_pos : 0<balancedD := by
  have hκ : 1<contactKappa := by rw [contactKappa_formula]; linarith [Real.sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)]
  exact div_pos (Real.log_pos hκ) (by linarith)

theorem balancedZ_mean : (∑ e : ContactIndex, contactWeight e*balancedZ e)=0 := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_succ,balancedZ,contactWeight]

theorem balancedZ_square : (∑ e : ContactIndex, contactWeight e*(balancedZ e)^2)=balancedZNorm^2 := by
  rw [balancedZNorm,Real.sq_sqrt (by have hκ := (contactWeight_ge_one (0,1)); simp [contactWeight] at hκ; positivity)]
  simp [Fintype.sum_prod_type,Fin.sum_univ_succ,balancedZ,contactWeight]
  ring

theorem balancedZ_exponential (e : ContactIndex) :
    balancedLambda*contactWeight e*exp (balancedZ e)=1 := by
  have hκ : 0<contactKappa := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (contactWeight_ge_one (0,1))
  have hd : (contactKappa+1)*balancedD=log contactKappa := by
    unfold balancedD
    field_simp
  rcases e with ⟨i,k⟩
  fin_cases k
  · simp only [contactWeight,balancedZ,Prod.snd,Fin.zero_eta,ite_true,balancedLambda,mul_one]
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  · have he : -contactKappa*balancedD-balancedD= -log contactKappa := by nlinarith [hd]
    simp only [contactWeight,balancedZ,Prod.snd,show (1:Fin 2)≠0 by decide,ite_false,balancedLambda]
    calc
      _ = contactKappa*exp (-contactKappa*balancedD-balancedD) := by rw [Real.exp_sub]; simp [Real.exp_neg]; ring
      _ = 1 := by rw [he,Real.exp_neg,Real.exp_log hκ]; field_simp

#print axioms balancedZ_exponential
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_balanced_energy.N_reference_direction =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem uniform_meridian_mem_slice : boundaryRaw 0∈rotationSlice := by
  rw [mem_rotationSlice_iff]
  intro j
  fin_cases j <;> norm_num [boundaryRotation,boundaryRaw_gram,boundaryRotationIndex]

theorem balancedReference_mem_slice : balancedReference∈rotationSlice :=
  Submodule.smul_mem _ _ uniform_meridian_mem_slice

theorem uniform_meridian_tangent (i : Fin 8) : tangentVector (boundaryRaw 0) i=meridianFrame i := by
  simp [tangentVector,boundaryRaw,boundaryRawPair]

theorem uniform_meridian_contact (e : ContactIndex) :
    contactLinear (boundaryRaw 0) e.1 (contactNext e)=
      if e.2=0 then 4*packingZHeight*packingRadius*contactKappa else -4*packingZHeight*packingRadius := by
  rcases e with ⟨i,k⟩
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √(2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hinv : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  simp only [contactLinear,uniform_meridian_tangent,packingReference_formula,meridianFrame,PiLp.inner_apply]
  fin_cases i <;> fin_cases k <;>
    norm_num [contactNext,Fin.sum_univ_succ,angularCos,angularSin,layerSign,Fin.val_add,
      contactKappa_formula,div_eq_mul_inv,hinv] <;> ring_nf <;> simp [hs] <;> ring

theorem contactLinear_smul (c : ℝ) (q : TangentCoordinates) (i j : Fin 8) :
    contactLinear (c • q) i j=c*contactLinear q i j := by
  simp only [contactLinear,tangentVector_smul,real_inner_smul_right]
  ring

theorem balancedReference_contact (e : ContactIndex) :
    contactLinear balancedReference e.1 (contactNext e)=balancedZ e := by
  rw [balancedReference,contactLinear_smul,uniform_meridian_contact]
  have hH := ne_of_gt packing_parameters.1
  have hR := ne_of_gt packing_parameters.2.1
  unfold balancedZ
  split_ifs <;> field_simp <;> ring

theorem balancedReference_norm : ‖balancedReference‖=balancedRefNorm := by
  have hH := packing_parameters.1
  have hR := packing_parameters.2.1
  have hraw : ‖boundaryRaw 0‖^2=8 := by
    rw [← real_inner_self_eq_norm_sq,boundaryRaw_gram]
    norm_num [boundaryWeight]
  have hn : ‖balancedReference‖^2=balancedD^2/(2*packingHeight*(1-packingHeight)) := by
    rw [balancedReference,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hraw]
    have hHs := packing_parameters.2.2.1
    have hRs := packing_parameters.2.2.2
    rw [div_pow]
    simp only [mul_pow,hHs,hRs]
    have ha : packingHeight ≠ 0 := by rw [←hHs]; positivity
    have hb : 1-packingHeight ≠ 0 := by rw [←hRs]; positivity
    field_simp
    ring
  have hbase : 0<2*packingHeight*(1-packingHeight) := by
    have hHa := packing_parameters.2.2.1
    have hRa := packing_parameters.2.2.2
    rw [←hRa,←hHa]
    positivity
  have hroot : (√(2*packingHeight*(1-packingHeight)))^2=2*packingHeight*(1-packingHeight) := Real.sq_sqrt hbase.le
  have hnorm : 0≤balancedRefNorm := (div_pos balancedD_pos (Real.sqrt_pos.mpr hbase)).le
  have hsq : balancedRefNorm^2=balancedD^2/(2*packingHeight*(1-packingHeight)) := by
    rw [balancedRefNorm,div_pow,hroot]
  nlinarith [norm_nonneg balancedReference]










end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_balanced_energy.N_distinct_chart =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem chart_deviation_sq (q : TangentCoordinates) (hq : ‖q‖ < 1) (i : Fin 8) :
    ‖orthographicChart q i-packingReference i‖^2=2*(1-chartRoot q i) := by
  have hi : inner ℝ (orthographicChart q i) (packingReference i)=chartRoot q i := by
    change inner ℝ (chartRoot q i • packingReference i+tangentVector q i) (packingReference i)=_
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      packingReference_norm,tangentVector_orthogonal]
    ring
  rw [norm_sub_sq_real,nearest_chart_chart_unit q hq i,packingReference_norm,hi]
  ring

theorem chart_deviation_sq_le (q : TangentCoordinates) (hq : ‖q‖ < 1) (i : Fin 8) :
    ‖orthographicChart q i-packingReference i‖^2 ≤ 2*‖tangentVector q i‖^2 := by
  rw [chart_deviation_sq q hq i]
  obtain ⟨hs,hi,hupper⟩ := chartRoot_bounds q hq i
  have hroot := chartRoot_sq q hq i
  have hprod : 0 ≤ chartRoot q i*(1-chartRoot q i) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem chart_deviation_pair_le (q : TangentCoordinates) (hq : ‖q‖ < 1)
    (i j : Fin 8) (hij : i ≠ j) :
    ‖orthographicChart q i-packingReference i‖+‖orthographicChart q j-packingReference j‖ ≤ 2*‖q‖ := by
  have hi := chart_deviation_sq_le q hq i
  have hj := chart_deviation_sq_le q hq j
  have hp := tangentVector_pair_norm_sq q i j hij
  have hdiff := sq_nonneg (‖orthographicChart q i-packingReference i‖-‖orthographicChart q j-packingReference j‖)
  nlinarith [norm_nonneg q,norm_nonneg (orthographicChart q i-packingReference i),
    norm_nonneg (orthographicChart q j-packingReference j)]

theorem packingReference_distance_gt_one (i j : Fin 8) (hij : i ≠ j) :
    1 < ‖packingReference i-packingReference j‖ := by
  have hsq := norm_sub_sq_real (packingReference i) (packingReference j)
  rw [packingReference_norm,packingReference_norm,packingReference_inner_cyclic,if_neg hij] at hsq
  have ha := constants_algebra
  split_ifs at hsq <;> nlinarith [norm_nonneg (packingReference i-packingReference j)]

theorem balanced_energy_distinct_chart (q : TangentCoordinates) (hq : ‖q‖ ≤ 3/10) :
    IsConfiguration (orthographicChart q) ∧
    ∀ i j : Fin 8, i ≠ j → 2/5 < ‖orthographicChart q i-orthographicChart q j‖ := by
  have hq1 : ‖q‖ < 1 := by linarith
  have hsep : ∀ i j : Fin 8, i ≠ j → 2/5 < ‖orthographicChart q i-orthographicChart q j‖ := by
    intro i j hij
    have hP := packingReference_distance_gt_one i j hij
    have he := chart_deviation_pair_le q hq1 i j hij
    have ht : ‖packingReference i-packingReference j‖ ≤
        ‖orthographicChart q i-packingReference i‖+
        ‖orthographicChart q i-orthographicChart q j‖+
        ‖orthographicChart q j-packingReference j‖ := by
      calc
        _ = ‖(packingReference i-orthographicChart q i)+
          (orthographicChart q i-orthographicChart q j)+(orthographicChart q j-packingReference j)‖ := by congr 1 <;> module
        _ ≤ (‖packingReference i-orthographicChart q i‖+
            ‖orthographicChart q i-orthographicChart q j‖)+
            ‖orthographicChart q j-packingReference j‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
        _ = _ := by rw [norm_sub_rev (packingReference i) (orthographicChart q i)]
    linarith
  refine ⟨⟨nearest_chart_chart_unit q hq1,?_⟩,hsep⟩
  intro i j he
  by_contra hij
  have h := hsep i j hij
  rw [he,sub_self,norm_zero] at h
  norm_num at h

#print axioms balanced_energy_distinct_chart
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_minimizer_exists.N_separation_threshold =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def separationBudget (p : ℝ) (Z : Fin 8 → Point) : ℝ := squaredEnergy p Z+1
def separationThreshold (p : ℝ) (Z : Fin 8 → Point) : ℝ := (separationBudget p Z)^(-1/p)
def separatedConfigurations (ε : ℝ) : Set (Fin 8 → Point) :=
  {Y | (∀ i, ‖Y i‖=1) ∧ ∀ i j, i ≠ j → ε ≤ squaredDistance Y i j}

theorem squaredEnergy_pairs (p : ℝ) (Y : Fin 8 → Point) :
    squaredEnergy p Y=∑ ij ∈ unorderedPairs, (squaredDistance Y ij.1 ij.2)^(-p) := by
  simp [squaredEnergy,unorderedPairs,Finset.sum_filter,Fintype.sum_prod_type]

theorem squaredEnergy_nonneg (p : ℝ) (Y : Fin 8 → Point) : 0 ≤ squaredEnergy p Y := by
  rw [squaredEnergy_pairs]
  exact Finset.sum_nonneg (fun ij _ => Real.rpow_nonneg (squaredDistance_nonneg Y ij.1 ij.2) _)

theorem squaredEnergy_term_le (p : ℝ) (Y : Fin 8 → Point) (i j : Fin 8) (hij : i ≠ j) :
    (squaredDistance Y i j)^(-p) ≤ squaredEnergy p Y := by
  have one (i j : Fin 8) (hij : i < j) : (squaredDistance Y i j)^(-p) ≤ squaredEnergy p Y := by
    rw [squaredEnergy_pairs]
    exact Finset.single_le_sum (fun ij _ => Real.rpow_nonneg (squaredDistance_nonneg Y ij.1 ij.2) _)
      (mem_unorderedPairs i j |>.mpr hij)
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact one i j hij
  · rw [squaredDistance_symm]
    exact one j i hij

theorem minimizer_exists_separation_threshold (p : ℝ) (Z : Fin 8 → Point) (hp : 0 < p)
    (hZ : IsConfiguration Z) :
    0 < separationBudget p Z ∧ 0 < separationThreshold p Z ∧
      (separationThreshold p Z)^(-p)=separationBudget p Z ∧
      ∀ i j, i ≠ j → separationThreshold p Z < squaredDistance Z i j := by
  have hB : 0 < separationBudget p Z := by dsimp [separationBudget]; linarith [squaredEnergy_nonneg p Z]
  have he : 0 < separationThreshold p Z := Real.rpow_pos_of_pos hB _
  have heq : (separationThreshold p Z)^(-p)=separationBudget p Z := by
    unfold separationThreshold
    rw [← Real.rpow_mul hB.le]
    have hx : (-1/p)*(-p)=(1:ℝ) := by field_simp
    rw [hx,Real.rpow_one]
  refine ⟨hB,he,heq,?_⟩
  intro i j hij
  apply (Real.rpow_lt_rpow_iff_of_neg (setup_positive_distance Z hZ i j hij) he (show -p < 0 by linarith)).mp
  rw [heq]
  have ht := squaredEnergy_term_le p Z i j hij
  dsimp [separationBudget]
  linarith

#check minimizer_exists_separation_threshold
#print axioms minimizer_exists_separation_threshold
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_balanced_energy.N_energy_inequality =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def balancedX (p : ℝ) (q : TangentCoordinates) (e : ContactIndex) : ℝ :=
  (p/tau)*contactDelta q e.1 (contactNext e)-balancedZ e

def balancedMean (p : ℝ) (q : TangentCoordinates) : ℝ :=
  (∑ e : ContactIndex, contactWeight e*balancedX p q e)/contactTotalWeight

theorem rpow_exp_linear_lower (p d : ℝ) (hp : 0<p) (hd : 0<d) :
    exp (-(p/tau)*(d-tau)) ≤ tau^p*d^(-p) := by
  have ht := tau_pos
  have hratio : 0<d/tau := div_pos hd ht
  have hl := Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div hd.ne' ht.ne'] at hl
  rw [Real.rpow_def_of_pos ht,Real.rpow_def_of_pos hd,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left hl hp.le
  calc
    _ = -p*(d/tau-1) := by field_simp <;> ring
    _ ≤ _ := by nlinarith

theorem contactPair_injective : Function.Injective contactPair := by decide

theorem contactPair_distance (Y : Fin 8 → Point) (e : ContactIndex) :
    squaredDistance Y (contactPair e).1 (contactPair e).2=squaredDistance Y e.1 (contactNext e) := by
  unfold contactPair
  by_cases h : e.1 ≤ contactNext e
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),squaredDistance_symm]

theorem contact_sum_le_energy (p : ℝ) (Y : Fin 8 → Point) :
    (∑ e : ContactIndex, (squaredDistance Y e.1 (contactNext e))^(-p)) ≤ squaredEnergy p Y := by
  have hi : (∑ ij ∈ cyclicContactPairs, (squaredDistance Y ij.1 ij.2)^(-p))=
      ∑ e : ContactIndex, (squaredDistance Y e.1 (contactNext e))^(-p) := by
    rw [cyclicContactPairs,Finset.sum_image]
    · simp only [contactPair_distance]
    · exact fun a _ b _ h=>contactPair_injective h
  rw [←hi,squaredEnergy_pairs]
  apply Finset.sum_le_sum_of_subset_of_nonneg cyclicContactPairs_subset
  intro ij _ _
  exact Real.rpow_nonneg (sq_nonneg _) _

theorem balanced_energy_exponential_lower (p : ℝ) (hp : 0<p) (q : TangentCoordinates) (hq : ‖q‖≤3/10) :
    balancedLambda*exp (-balancedMean p q)*
      (∑ e : ContactIndex, contactWeight e*exp (-(balancedX p q e-balancedMean p q))) ≤
        tau^p*squaredEnergy p (orthographicChart q) := by
  have heq (e : ContactIndex) :
      balancedLambda*exp (-balancedMean p q)*contactWeight e*exp (-(balancedX p q e-balancedMean p q))=
      exp (-(p/tau)*contactDelta q e.1 (contactNext e)) := by
    have hbal := balancedZ_exponential e
    calc
      _ = balancedLambda*contactWeight e*(exp (-balancedMean p q)*
          exp (-(balancedX p q e-balancedMean p q))) := by ring
      _ = balancedLambda*contactWeight e*exp (balancedZ e-(p/tau)*contactDelta q e.1 (contactNext e)) := by
        rw [←Real.exp_add]
        congr 2
        unfold balancedX
        ring
      _ = (balancedLambda*contactWeight e*exp (balancedZ e))*
          exp (-(p/tau)*contactDelta q e.1 (contactNext e)) := by
        rw [Real.exp_sub,neg_mul,Real.exp_neg]
        ring
      _ = _ := by rw [hbal,one_mul]
  rw [Finset.mul_sum]
  have hsum : (∑ e : ContactIndex, exp (-(p/tau)*contactDelta q e.1 (contactNext e))) ≤
      ∑ e : ContactIndex, tau^p*(squaredDistance (orthographicChart q) e.1 (contactNext e))^(-p) := by
    apply Finset.sum_le_sum
    intro e _
    have hsep := (balanced_energy_distinct_chart q hq).2 _ _ (contactNext_ne e)
    have hd : 0<squaredDistance (orthographicChart q) e.1 (contactNext e) := by
      unfold squaredDistance
      nlinarith
    exact rpow_exp_linear_lower p _ hp hd
  have hleft : (∑ e : ContactIndex, balancedLambda*exp (-balancedMean p q)*
      (contactWeight e*exp (-(balancedX p q e-balancedMean p q))))=
      ∑ e : ContactIndex, exp (-(p/tau)*contactDelta q e.1 (contactNext e)) := by
    apply Finset.sum_congr rfl
    intro e _
    simpa only [mul_assoc] using heq e
  rw [hleft]
  refine hsum.trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (contact_sum_le_energy p _) (Real.rpow_nonneg tau_pos.le p)

#print axioms balanced_energy_exponential_lower
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_minimizer_exists.N_compact_set =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem squaredDistance_continuous (i j : Fin 8) : Continuous (fun Y : Fin 8 → Point => squaredDistance Y i j) := by
  unfold squaredDistance
  fun_prop

theorem separatedConfigurations_compact (ε : ℝ) : IsCompact (separatedConfigurations ε) := by
  have hu : IsCompact {Y : Fin 8 → Point | ∀ i, ‖Y i‖=1} := by
    simpa [Set.pi,Metric.mem_sphere,dist_zero_right] using
      (isCompact_univ_pi (fun _ : Fin 8 => isCompact_sphere (0:Point) 1))
  have hc : IsClosed {Y : Fin 8 → Point | ∀ i j, i ≠ j → ε ≤ squaredDistance Y i j} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ =>
      isClosed_le continuous_const (squaredDistance_continuous i j))))
  exact hu.inter_right hc

theorem separatedConfigurations_configuration (ε : ℝ) (he : 0 < ε)
    (Y : Fin 8 → Point) (hY : Y ∈ separatedConfigurations ε) : IsConfiguration Y := by
  refine ⟨hY.1,?_⟩
  intro i j hij
  by_contra hne
  have hd := hY.2 i j hne
  simp [squaredDistance,hij] at hd
  linarith

theorem minimizer_exists_compact_set (p : ℝ) (Z : Fin 8 → Point) (hp : 0 < p)
    (hZ : IsConfiguration Z) :
    Z ∈ separatedConfigurations (separationThreshold p Z) ∧
      IsCompact (separatedConfigurations (separationThreshold p Z)) := by
  have hs := (minimizer_exists_separation_threshold p Z hp hZ).2.2.2
  exact ⟨⟨hZ.1,fun i j hij => (hs i j hij).le⟩,separatedConfigurations_compact _⟩

#check minimizer_exists_compact_set
#print axioms minimizer_exists_compact_set
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_minimizer_exists.N_continuous_energy =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem squaredEnergy_continuousOn (p ε : ℝ) (he : 0 < ε) :
    ContinuousOn (squaredEnergy p) (separatedConfigurations ε) := by
  unfold squaredEnergy
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j hj
  apply (squaredDistance_continuous i j).continuousOn.rpow_const
  intro Y hY
  exact Or.inl (ne_of_gt (lt_of_lt_of_le he (hY.2 i j (ne_of_lt (Finset.mem_filter.mp hj).2))))

theorem minimizer_exists_continuous_energy (p : ℝ) (Z : Fin 8 → Point) (hp : 0 < p)
    (hZ : IsConfiguration Z) :
    ContinuousOn (squaredEnergy p) (separatedConfigurations (separationThreshold p Z)) :=
  squaredEnergy_continuousOn p _ (minimizer_exists_separation_threshold p Z hp hZ).2.1

#check minimizer_exists_continuous_energy
#print axioms minimizer_exists_continuous_energy
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_minimizer_exists.N_attained_minimum =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem minimizer_exists_attained_minimum (p : ℝ) (Z : Fin 8 → Point) (hp : 0 < p)
    (hZ : IsConfiguration Z) :
    ∃ Y ∈ separatedConfigurations (separationThreshold p Z),
      IsMinOn (squaredEnergy p) (separatedConfigurations (separationThreshold p Z)) Y ∧
      squaredEnergy p Y ≤ squaredEnergy p Z := by
  obtain ⟨hZK,hK⟩ := minimizer_exists_compact_set p Z hp hZ
  obtain ⟨Y,hYK,hmin⟩ := hK.exists_isMinOn ⟨Z,hZK⟩ (minimizer_exists_continuous_energy p Z hp hZ)
  exact ⟨Y,hYK,hmin,hmin hZK⟩

#check minimizer_exists_attained_minimum
#print axioms minimizer_exists_attained_minimum
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_minimizer_exists.N_outside_comparison =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem minimizer_exists_outside_comparison (p : ℝ) (Z : Fin 8 → Point) (hp : 0 < p)
    (hZ : IsConfiguration Z) (Y W : Fin 8 → Point) (hY : squaredEnergy p Y ≤ squaredEnergy p Z)
    (hW : IsConfiguration W) (hWK : W ∉ separatedConfigurations (separationThreshold p Z)) :
    squaredEnergy p Y < separationBudget p Z ∧ separationBudget p Z < squaredEnergy p W := by
  obtain ⟨_,_,heq,_⟩ := minimizer_exists_separation_threshold p Z hp hZ
  have hnot : ¬∀ i j, i ≠ j → separationThreshold p Z ≤ squaredDistance W i j :=
    fun hh => hWK ⟨hW.1,hh⟩
  push_neg at hnot
  obtain ⟨i,j,hij,hd⟩ := hnot
  have ht := Real.rpow_lt_rpow_of_neg (setup_positive_distance W hW i j hij) hd (show -p < 0 by linarith)
  rw [heq] at ht
  refine ⟨?_,lt_of_lt_of_le ht (squaredEnergy_term_le p W i j hij)⟩
  dsimp [separationBudget]
  linarith

#check minimizer_exists_outside_comparison
#print axioms minimizer_exists_outside_comparison
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_minimizer_exists.N_strict_separation_at_minimum =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem minimizer_exists_strict_separation_at_minimum (p : ℝ) (Z : Fin 8 → Point) (hp : 0 < p)
    (hZ : IsConfiguration Z) (Y : Fin 8 → Point)
    (hYK : Y ∈ separatedConfigurations (separationThreshold p Z))
    (hmin : IsMinOn (squaredEnergy p) (separatedConfigurations (separationThreshold p Z)) Y) :
    IsConfiguration Y ∧ (∀ i j, i ≠ j → separationThreshold p Z < squaredDistance Y i j) ∧
      ∀ W, IsConfiguration W → squaredEnergy p Y ≤ squaredEnergy p W := by
  obtain ⟨_,he,heq,_⟩ := minimizer_exists_separation_threshold p Z hp hZ
  have hY := separatedConfigurations_configuration _ he Y hYK
  have hZK := (minimizer_exists_compact_set p Z hp hZ).1
  have hEY : squaredEnergy p Y ≤ squaredEnergy p Z := hmin hZK
  refine ⟨hY,?_,?_⟩
  · intro i j hij
    apply (Real.rpow_lt_rpow_iff_of_neg (setup_positive_distance Y hY i j hij) he (show -p < 0 by linarith)).mp
    rw [heq]
    have ht := squaredEnergy_term_le p Y i j hij
    dsimp [separationBudget]
    linarith
  · intro W hW
    by_cases hWK : W ∈ separatedConfigurations (separationThreshold p Z)
    · exact hmin hWK
    · have hout := minimizer_exists_outside_comparison p Z hp hZ Y W hEY hW hWK
      exact (lt_trans hout.1 hout.2).le

#check minimizer_exists_strict_separation_at_minimum
#print axioms minimizer_exists_strict_separation_at_minimum
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_minimizer_exists.N_stationarity =====================
section


noncomputable section
open Filter
namespace Blueprint.Thomson.Tail.Implementation

theorem configuration_eventually_of_curve (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (γ : ℝ → Fin 8 → Point) (hγ0 : γ 0=Y)
    (hcont : ∀ i, ContinuousAt (fun t => γ t i) 0)
    (hunit : ∀ᶠ t in nhds (0:ℝ), ∀ i, ‖γ t i‖=1) :
    ∀ᶠ t in nhds (0:ℝ), IsConfiguration (γ t) := by
  have hpair (i j : Fin 8) : ∀ᶠ t in nhds (0:ℝ), i ≠ j → γ t i ≠ γ t j := by
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (by intro t h; exact (h hij).elim)
    · have hc := ((hcont i).sub (hcont j)).norm
      have hp : 0 < ‖γ 0 i-γ 0 j‖ := by
        rw [hγ0]
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (hY.2.ne hij))
      have hn := hc.eventually (isOpen_Ioi.mem_nhds hp)
      filter_upwards [hn] with t ht
      exact fun _ => sub_ne_zero.mp (norm_pos_iff.mp ht)
  have hall : ∀ᶠ t in nhds (0:ℝ), ∀ i j, i ≠ j → γ t i ≠ γ t j :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hpair i))
  filter_upwards [hunit,hall] with t hu ht
  refine ⟨hu,?_⟩
  intro i j he
  by_contra hne
  exact ht i j hne he

theorem squaredEnergy_curve_differentiable (p : ℝ) (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (γ : ℝ → Fin 8 → Point) (hγ0 : γ 0=Y)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun t => γ t i) 0) :
    DifferentiableAt ℝ (fun t => squaredEnergy p (γ t)) 0 := by
  unfold squaredEnergy
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j hj
  have hd := ((hdiff i).sub (hdiff j)).norm_sq ℝ
  apply hd.rpow_const
  left
  change squaredDistance (γ 0) i j ≠ 0
  rw [hγ0]
  exact (setup_positive_distance Y hY i j (ne_of_lt (Finset.mem_filter.mp hj).2)).ne'

theorem minimizer_exists_stationarity (p : ℝ) (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (hmin : ∀ W, IsConfiguration W → squaredEnergy p Y ≤ squaredEnergy p W) : Stationary p Y := by
  intro γ hγ0 hdiff hunit
  have hcfg := configuration_eventually_of_curve Y hY γ hγ0 (fun i => (hdiff i).continuousAt) hunit
  have hlocal : IsLocalMin (fun t => squaredEnergy p (γ t)) 0 := by
    filter_upwards [hcfg] with t ht
    rw [hγ0]
    exact hmin _ ht
  have hd := (squaredEnergy_curve_differentiable p Y hY γ hγ0 hdiff).hasDerivAt
  have hz := hlocal.hasDerivAt_eq_zero hd
  rw [hz] at hd
  exact hd

#check minimizer_exists_stationarity
#print axioms minimizer_exists_stationarity
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_minimizer_exists.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem minimizer_exists_assemble (p : ℝ) (Z : Fin 8 → Point) (hp : 0 < p)
    (hZ : IsConfiguration Z) :
    ∃ Y, IsConfiguration Y ∧ Stationary p Y ∧
      squaredEnergy p Y ≤ squaredEnergy p Z ∧
      (∀ W, IsConfiguration W → squaredEnergy p Y ≤ squaredEnergy p W) ∧
      Y ∈ separatedConfigurations (separationThreshold p Z) ∧
      IsMinOn (squaredEnergy p) (separatedConfigurations (separationThreshold p Z)) Y ∧
      (∀ i j, i ≠ j → separationThreshold p Z < squaredDistance Y i j) := by
  obtain ⟨Y,hYK,hmin,hYZ⟩ := minimizer_exists_attained_minimum p Z hp hZ
  obtain ⟨hY,hsep,hglobal⟩ :=
    minimizer_exists_strict_separation_at_minimum p Z hp hZ Y hYK hmin
  exact ⟨Y,hY,minimizer_exists_stationarity p Y hY hglobal,hYZ,hglobal,hYK,hmin,hsep⟩

#check minimizer_exists_assemble
#print axioms minimizer_exists_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_balanced_energy.N_mean_bridge =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem balancedMean_eq_scaled (p : ℝ) (q : TangentCoordinates) :
    balancedMean p q=(p/tau)*contactMeanDelta q := by
  unfold balancedMean balancedX contactMeanDelta contactWeightedDelta
  simp only [mul_sub,Finset.sum_sub_distrib,balancedZ_mean,sub_zero]
  have hh : (∑ e : ContactIndex,contactWeight e*((p/tau)*contactDelta q e.1 (contactNext e)))=
      (p/tau)*(∑ e : ContactIndex,contactWeight e*contactDelta q e.1 (contactNext e)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hh]
  ring

theorem balancedMean_bound_of_cubic (hC : MeanCubicAbsorption) (p : ℝ) (hp : 0≤p)
    (q : TangentCoordinates) (hq : ‖q‖≤3/10) : balancedMean p q≤p*‖q‖^2/(5*tau) := by
  have h := mul_le_mul_of_nonneg_left (signed_mean_bound_of_cubic hC q hq).1 (div_nonneg hp tau_pos.le)
  rw [balancedMean_eq_scaled]
  convert! h using 1 <;> ring

#print axioms balancedMean_bound_of_cubic
end Blueprint.Thomson.Tail.Implementation
end
end
