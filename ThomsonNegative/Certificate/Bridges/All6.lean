import ThomsonNegative.Certificate.Bridges.All1
import ThomsonNegative.Certificate.Bridges.All3
import ThomsonNegative.Certificate.All
import ThomsonNegative.Certificate.Bridges.All5

/-! Amalgamation (`tools/pilot/merge.py`) of 6 modules, in this order:
  ThomsonNegative.Certificate.Bridges.RawBridge
  ThomsonNegative.Certificate.Bridges.ProgramBridge
  ThomsonNegative.Certificate.Bridges.FunctionalRows04
  ThomsonNegative.Certificate.Bridges.FunctionalRows05
  ThomsonNegative.Certificate.Bridges.FunctionalRows06
  ThomsonNegative.Certificate.Bridges.FunctionalRows07
-/

-- ===================== ThomsonNegative.Certificate.Bridges.RawBridge =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem rawCoefficientVector_physical (b : Block) (r s : Fin (rawSize b)) :
    physicalSynthesize (rawCoefficientVector b r s)=rawPhysical b r s := by
  change invariantSubst (rawCoordinate b.val r.val s.val)=rawPhysical b r s
  fin_cases b
  · exact rawBlock0_physical r s
  · exact rawBlock1_physical r s
  · exact rawBlock2_physical r s
  · exact rawBlock3_physical r s
  · exact rawBlock4_physical r s
  · exact rawBlock5_physical r s
  · exact rawBlock6_physical r s
  · exact rawBlock7_physical r s

theorem mixedCoefficient_physical (B : CanonicalBasis) (b : Block) (i j : Fin (blockSize b)) :
    physicalSynthesize (mixedCoefficient B b i j)=canonicalPolynomialFamily B b i j := by
  simp only [mixedCoefficient,map_sum,map_smul,rawCoefficientVector_physical]
  rw [canonicalPolynomialFamily_mix]
  simp only [quadraticMix,MvPolynomial.smul_eq_C_mul]

theorem coefficientMap_physical (a : ℝ) (W : GramFamily) :
    physicalSynthesize (coefficientMap a W)=gramPolynomial (sourcePolynomialFamily a) W := by
  change physicalSynthesize (∑ b, ∑ i, ∑ j, W b i j • mixedCoefficient (sourceBasis.eval a) b i j)=_
  simp only [map_sum,map_smul,mixedCoefficient_physical,MvPolynomial.smul_eq_C_mul]
  rfl

#print axioms rawCoefficientVector_physical
#print axioms coefficientMap_physical
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.ProgramBridge =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
open ThomsonNegative.Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

lemma rawSize_layout (b : Block) : RawData.size b.val=rawSize b := by fin_cases b <;> rfl
lemma freeSize_layout (b : Block) : BasisLayout.freeOrder b.val=blockSize b := by fin_cases b <;> rfl
lemma fullRow_layout (r : Fin 68) : BasisLayout.fullRow r.val=(chartIndex r).val := by fin_cases r <;> rfl

lemma matrix_contraction_comm {m n : Nat} (B : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin m) ℝ) :
    (∑ r, ∑ s, C r s*(∑ j, (∑ i,B r i*W i j)*B s j))=
      ∑ i, ∑ j,W i j*∑ r, ∑ s,B r i*B s j*C r s := by
  calc
    _ = ∑ r, ∑ s, ∑ i, ∑ j,W i j*(B r i*B s j*C r s) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      simp_rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ r, ∑ i, ∑ s, ∑ j,W i j*(B r i*B s j*C r s) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ r, ∑ s, ∑ j,W i j*(B r i*B s j*C r s) := by rw [Finset.sum_comm]
    _ = ∑ i, ∑ r, ∑ j, ∑ s,W i j*(B r i*B s j*C r s) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ r, ∑ s,W i j*(B r i*B s j*C r s) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by simp only [Finset.mul_sum]

theorem imageFunction_block (a : ℝ → ℝ) (W : ℝ → GramFamily)
    (g : Nat → Nat → Nat → ℝ → ℝ)
    (hg : ∀ (b : Block) (i j : Fin (blockSize b)) t,g b.val i.val j.val t=W t b i j)
    (b : Block) (r : Fin 68) (t : ℝ) :
    imageFunction b.val r.val (basisFunction a b.val) (g b.val) t=
      ∑ i, ∑ j,W t b i j*mixedCoefficient (sourceBasis.eval (a t)) b i j (chartIndex r) := by
  unfold imageFunction multiplyFunction
  rw [rawSize_layout,freeSize_layout,fullRow_layout]
  simp only [← Fin.sum_univ_eq_sum_range]
  simp only [basisFunction,← blockBasis_encoded_entry,hg]
  change (∑ u : Fin (rawSize b),∑ v : Fin (rawSize b),
    rawCoefficient b (chartIndex r) u v *
      (∑ j : Fin (blockSize b),(∑ i : Fin (blockSize b),
        blockBasis (sourceBasis.eval (a t)) b u i*W t b i j)*
        blockBasis (sourceBasis.eval (a t)) b v j))=_
  erw [matrix_contraction_comm]
  simp only [mixedCoefficient,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rawCoefficientVector]

theorem imageFunction_sum (a : ℝ → ℝ) (W : ℝ → GramFamily)
    (g : Nat → Nat → Nat → ℝ → ℝ)
    (hg : ∀ (b : Block) (i j : Fin (blockSize b)) t,g b.val i.val j.val t=W t b i j)
    (r : Fin 68) (t : ℝ) :
    (∑ b ∈ Finset.range 8,imageFunction b r.val (basisFunction a b) (g b) t)=
      retain (coefficientMap (a t) (W t)) r := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [imageFunction_block a W g hg]
  rfl

def targetNumerator (r : Fin 68) : Int :=
  signedNumerator ((TargetData.entry r.val).2.1,(TargetData.entry r.val).2.2,3)

lemma targetPower_row : ∀ (n : Fin 8) (r : Fin 68),
    sparseCoefficient (targetPowerEntry n) (chartIndex r)=
      if n.val=(TargetData.entry r.val).1 then targetNumerator r else 0 := by decide +kernel

theorem targetFunction_retained (H : Polynomial ℝ) (e : ℝ) (r : Fin 68) (t : ℝ) :
    targetFunction (fun n _ => H.coeff n) r.val t=retain (targetCoefficients H e) r := by
  have hn : chartIndex r≠0 := chartIndex_ne_zero r
  simp only [targetFunction,qval_signedNumerator]
  change (targetNumerator r:ℝ)/3*H.coeff (TargetData.entry r.val).1=_
  simp only [retain,targetCoefficients,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul,targetPowerVector,targetPower_row,Int.cast_ite,Int.cast_zero]
  simp only [Pi.single_apply,hn,if_false,mul_zero,sub_zero]
  by_cases hz : (TargetData.entry r.val).2.2=0
  · have hc : targetNumerator r=0 := by simp [targetNumerator,signedNumerator,hz]
    simp [hc]
  · have hd := target_degree_lt r.val r.isLt hz
    have he (n : Fin 8) : (n.val=(TargetData.entry r.val).1) ↔ n=⟨_,hd⟩ := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    simp only [he,ite_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring







theorem residualFunction_retained (a e : ℝ → ℝ) (H : ℝ → Polynomial ℝ)
    (W : ℝ → GramFamily) (g : Nat → Nat → Nat → ℝ → ℝ)
    (hg : ∀ (b : Block) (i j : Fin (blockSize b)) t,g b.val i.val j.val t=W t b i j)
    (r : Fin 68) (t : ℝ) :
    targetFunction (fun n t => (H t).coeff n) r.val t-
        (∑ b ∈ Finset.range 8,imageFunction b r.val (basisFunction a b) (g b) t)=
      retain (targetCoefficients (H t) (e t)-coefficientMap (a t) (W t)) r := by
  change targetFunction (fun n _ => (H t).coeff n) r.val t-_= _
  rw [targetFunction_retained (H t) (e t),imageFunction_sum a W g hg]
  rfl

#print axioms imageFunction_sum
#print axioms targetFunction_retained
#print axioms residualFunction_retained
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalRows04 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRow040_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 40)=[280,-2304,14336,-64512,219520,-562688,1006208,-1091840,533536] := by decide +kernel

theorem functionalRow040_den : Factored.FunctionalData.denominator 40=1 := by decide +kernel
theorem functionalRow040_polynomial : familyPolynomial (invariantMonomial (fullTag (40:Fin 102)))=functionalPolynomial 40 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (40:Fin 102)=(8,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow040_decode,functionalRow040_den]
  norm_num [functionalRow040_decode,functionalRow040_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow041_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 41)=[2,-24,114,-260,246,120,-506,588,-504,280] := by decide +kernel

theorem functionalRow041_den : Factored.FunctionalData.denominator 41=1 := by decide +kernel
theorem functionalRow041_polynomial : familyPolynomial (invariantMonomial (fullTag (41:Fin 102)))=functionalPolynomial 41 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (41:Fin 102)=(0,0,3) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow041_decode,functionalRow041_den]
  norm_num [functionalRow041_decode,functionalRow041_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow042_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 42)=[-1,24,-220,1092,-3238,5844,-6364,4428,-2681,1284] := by decide +kernel

theorem functionalRow042_den : Factored.FunctionalData.denominator 42=1 := by decide +kernel
theorem functionalRow042_polynomial : familyPolynomial (invariantMonomial (fullTag (42:Fin 102)))=functionalPolynomial 42 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (42:Fin 102)=(0,3,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow042_decode,functionalRow042_den]
  norm_num [functionalRow042_decode,functionalRow042_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow043_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 43)=[2,-28,154,-432,630,-420,14,472,-1000,728] := by decide +kernel

theorem functionalRow043_den : Factored.FunctionalData.denominator 43=1 := by decide +kernel
theorem functionalRow043_polynomial : familyPolynomial (invariantMonomial (fullTag (43:Fin 102)))=functionalPolynomial 43 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (43:Fin 102)=(1,1,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow043_decode,functionalRow043_den]
  norm_num [functionalRow043_decode,functionalRow043_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow044_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 44)=[-1,22,-228,1312,-4630,11180,-21572,35088,-39193,19918] := by decide +kernel

theorem functionalRow044_den : Factored.FunctionalData.denominator 44=1 := by decide +kernel
theorem functionalRow044_polynomial : familyPolynomial (invariantMonomial (fullTag (44:Fin 102)))=functionalPolynomial 44 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (44:Fin 102)=(1,4,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow044_decode,functionalRow044_den]
  norm_num [functionalRow044_decode,functionalRow044_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow045_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 45)=[2,-28,170,-516,718,96,-2898,8140,-11440,6452] := by decide +kernel

theorem functionalRow045_den : Factored.FunctionalData.denominator 45=1 := by decide +kernel
theorem functionalRow045_polynomial : familyPolynomial (invariantMonomial (fullTag (45:Fin 102)))=functionalPolynomial 45 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (45:Fin 102)=(2,2,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow045_decode,functionalRow045_den]
  norm_num [functionalRow045_decode,functionalRow045_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow046_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 46)=[-4,32,-88,-8,548,-1760,3024,-2328,-336,1088] := by decide +kernel

theorem functionalRow046_den : Factored.FunctionalData.denominator 46=1 := by decide +kernel
theorem functionalRow046_polynomial : familyPolynomial (invariantMonomial (fullTag (46:Fin 102)))=functionalPolynomial 46 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (46:Fin 102)=(3,0,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow046_decode,functionalRow046_den]
  norm_num [functionalRow046_decode,functionalRow046_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow047_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 47)=[2,-48,354,-1136,798,8388,-42138,100440,-124848,64068] := by decide +kernel

theorem functionalRow047_den : Factored.FunctionalData.denominator 47=1 := by decide +kernel
theorem functionalRow047_polynomial : familyPolynomial (invariantMonomial (fullTag (47:Fin 102)))=functionalPolynomial 47 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (47:Fin 102)=(3,3,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow047_decode,functionalRow047_den]
  norm_num [functionalRow047_decode,functionalRow047_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow048_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 48)=[-4,56,-264,816,-2316,6224,-15712,31488,-38464,20072] := by decide +kernel

theorem functionalRow048_den : Factored.FunctionalData.denominator 48=1 := by decide +kernel
theorem functionalRow048_polynomial : familyPolynomial (invariantMonomial (fullTag (48:Fin 102)))=functionalPolynomial 48 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (48:Fin 102)=(4,1,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow048_decode,functionalRow048_den]
  norm_num [functionalRow048_decode,functionalRow048_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow049_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 49)=[-4,-32,408,-864,-5676,48072,-175648,366560,-419968,204600] := by decide +kernel

theorem functionalRow049_den : Factored.FunctionalData.denominator 49=1 := by decide +kernel
theorem functionalRow049_polynomial : familyPolynomial (invariantMonomial (fullTag (49:Fin 102)))=functionalPolynomial 49 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (49:Fin 102)=(5,2,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow049_decode,functionalRow049_den]
  norm_num [functionalRow049_decode,functionalRow049_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalRows05 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRow050_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 50)=[8,32,-496,3392,-14144,41680,-92224,148576,-151104,70160] := by decide +kernel

theorem functionalRow050_den : Factored.FunctionalData.denominator 50=1 := by decide +kernel
theorem functionalRow050_polynomial : familyPolynomial (invariantMonomial (fullTag (50:Fin 102)))=functionalPolynomial 50 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (50:Fin 102)=(6,0,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow050_decode,functionalRow050_den]
  norm_num [functionalRow050_decode,functionalRow050_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow051_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 51)=[8,-480,3152,-6272,-22848,200144,-680512,1315104,-1413056,657296] := by decide +kernel

theorem functionalRow051_den : Factored.FunctionalData.denominator 51=1 := by decide +kernel
theorem functionalRow051_polynomial : familyPolynomial (invariantMonomial (fullTag (51:Fin 102)))=functionalPolynomial 51 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (51:Fin 102)=(7,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow051_decode,functionalRow051_den]
  norm_num [functionalRow051_decode,functionalRow051_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow052_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 52)=[-24,-2016,13824,-32256,-64512,701568,-2376192,4443264,-4601088,2074848] := by decide +kernel

theorem functionalRow052_den : Factored.FunctionalData.denominator 52=1 := by decide +kernel
theorem functionalRow052_polynomial : familyPolynomial (invariantMonomial (fullTag (52:Fin 102)))=functionalPolynomial 52 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (52:Fin 102)=(9,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow052_decode,functionalRow052_den]
  norm_num [functionalRow052_decode,functionalRow052_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow053_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 53)=[1,-20,170,-784,2118,-3304,2512,-208,-263,-1124,1022] := by decide +kernel

theorem functionalRow053_den : Factored.FunctionalData.denominator 53=1 := by decide +kernel
theorem functionalRow053_polynomial : familyPolynomial (invariantMonomial (fullTag (53:Fin 102)))=functionalPolynomial 53 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (53:Fin 102)=(0,2,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow053_decode,functionalRow053_den]
  norm_num [functionalRow053_decode,functionalRow053_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow054_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 54)=[-1,30,-415,3160,-15090,47444,-96870,116760,-57005,-27170,32949] := by decide +kernel

theorem functionalRow054_den : Factored.FunctionalData.denominator 54=2 := by decide +kernel
theorem functionalRow054_polynomial : familyPolynomial (invariantMonomial (fullTag (54:Fin 102)))=functionalPolynomial 54 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (54:Fin 102)=(0,5,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow054_decode,functionalRow054_den]
  norm_num [functionalRow054_decode,functionalRow054_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow055_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 55)=[-2,24,-114,260,-270,96,-374,1316,-1728,992,-224] := by decide +kernel

theorem functionalRow055_den : Factored.FunctionalData.denominator 55=1 := by decide +kernel
theorem functionalRow055_polynomial : familyPolynomial (invariantMonomial (fullTag (55:Fin 102)))=functionalPolynomial 55 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (55:Fin 102)=(1,0,3) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow055_decode,functionalRow055_den]
  norm_num [functionalRow055_decode,functionalRow055_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow056_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 56)=[1,-22,198,-988,2982,-5512,6400,-6756,11241,-14882,8034] := by decide +kernel

theorem functionalRow056_den : Factored.FunctionalData.denominator 56=1 := by decide +kernel
theorem functionalRow056_polynomial : familyPolynomial (invariantMonomial (fullTag (56:Fin 102)))=functionalPolynomial 56 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (56:Fin 102)=(1,3,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow056_decode,functionalRow056_den]
  norm_num [functionalRow056_decode,functionalRow056_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow057_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 57)=[-2,28,-150,384,-350,-500,1770,-2872,4224,-4720,2356] := by decide +kernel

theorem functionalRow057_den : Factored.FunctionalData.denominator 57=1 := by decide +kernel
theorem functionalRow057_polynomial : familyPolynomial (invariantMonomial (fullTag (57:Fin 102)))=functionalPolynomial 57 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (57:Fin 102)=(2,1,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow057_decode,functionalRow057_den]
  norm_num [functionalRow057_decode,functionalRow057_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow058_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 58)=[3,-44,320,-1496,4818,-11888,29188,-75464,148555,-168196,80084] := by decide +kernel

theorem functionalRow058_den : Factored.FunctionalData.denominator 58=1 := by decide +kernel
theorem functionalRow058_polynomial : familyPolynomial (invariantMonomial (fullTag (58:Fin 102)))=functionalPolynomial 58 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (58:Fin 102)=(2,4,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow058_decode,functionalRow058_den]
  norm_num [functionalRow058_decode,functionalRow058_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow059_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 59)=[-2,32,-230,860,-1710,1272,3874,-19700,44608,-52608,25500] := by decide +kernel

theorem functionalRow059_den : Factored.FunctionalData.denominator 59=1 := by decide +kernel
theorem functionalRow059_polynomial : familyPolynomial (invariantMonomial (fullTag (59:Fin 102)))=functionalPolynomial 59 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (59:Fin 102)=(3,2,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow059_decode,functionalRow059_den]
  norm_num [functionalRow059_decode,functionalRow059_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalRows06 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRow060_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 60)=[4,-32,104,-208,924,-3984,11176,-21600,29408,-25600,10504] := by decide +kernel

theorem functionalRow060_den : Factored.FunctionalData.denominator 60=1 := by decide +kernel
theorem functionalRow060_polynomial : familyPolynomial (invariantMonomial (fullTag (60:Fin 102)))=functionalPolynomial 60 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (60:Fin 102)=(4,0,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow060_decode,functionalRow060_den]
  norm_num [functionalRow060_decode,functionalRow060_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow061_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 61)=[6,-44,78,104,658,-13644,81458,-269920,526056,-563216,255912] := by decide +kernel

theorem functionalRow061_den : Factored.FunctionalData.denominator 61=1 := by decide +kernel
theorem functionalRow061_polynomial : familyPolynomial (invariantMonomial (fullTag (61:Fin 102)))=functionalPolynomial 61 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (61:Fin 102)=(4,3,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow061_decode,functionalRow061_den]
  norm_num [functionalRow061_decode,functionalRow061_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow062_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 62)=[4,-40,-8,960,-3876,5672,10072,-69344,157344,-177792,82888] := by decide +kernel

theorem functionalRow062_den : Factored.FunctionalData.denominator 62=1 := by decide +kernel
theorem functionalRow062_polynomial : familyPolynomial (invariantMonomial (fullTag (62:Fin 102)))=functionalPolynomial 62 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (62:Fin 102)=(5,1,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow062_decode,functionalRow062_den]
  norm_num [functionalRow062_decode,functionalRow062_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow063_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 63)=[36,-368,1784,-6000,21060,-94224,380048,-1064832,1879416,-1884016,819632] := by decide +kernel

theorem functionalRow063_den : Factored.FunctionalData.denominator 63=1 := by decide +kernel
theorem functionalRow063_polynomial : familyPolynomial (invariantMonomial (fullTag (63:Fin 102)))=functionalPolynomial 63 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (63:Fin 102)=(6,2,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow063_decode,functionalRow063_den]
  norm_num [functionalRow063_decode,functionalRow063_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow064_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 64)=[-8,32,-720,5376,-21280,44352,-17136,-162624,453376,-534912,250992] := by decide +kernel

theorem functionalRow064_den : Factored.FunctionalData.denominator 64=1 := by decide +kernel
theorem functionalRow064_polynomial : familyPolynomial (invariantMonomial (fullTag (64:Fin 102)))=functionalPolynomial 64 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (64:Fin 102)=(7,0,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow064_decode,functionalRow064_den]
  norm_num [functionalRow064_decode,functionalRow064_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow065_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 65)=[120,-1248,7792,-36096,143808,-540288,1744512,-4187136,6688192,-6279040,2616800] := by decide +kernel

theorem functionalRow065_den : Factored.FunctionalData.denominator 65=1 := by decide +kernel
theorem functionalRow065_polynomial : familyPolynomial (invariantMonomial (fullTag (65:Fin 102)))=functionalPolynomial 65 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (65:Fin 102)=(8,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow065_decode,functionalRow065_den]
  norm_num [functionalRow065_decode,functionalRow065_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow066_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 66)=[536,-5440,40320,-215040,887040,-2999808,8211840,-17026560,24423840,-21286720,8442432] := by decide +kernel

theorem functionalRow066_den : Factored.FunctionalData.denominator 66=1 := by decide +kernel
theorem functionalRow066_polynomial : familyPolynomial (invariantMonomial (fullTag (66:Fin 102)))=functionalPolynomial 66 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (66:Fin 102)=(10,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow066_decode,functionalRow066_den]
  norm_num [functionalRow066_decode,functionalRow066_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow067_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 67)=[-1,18,-136,558,-1318,1704,-868,-288,7,918,-780,162] := by decide +kernel

theorem functionalRow067_den : Factored.FunctionalData.denominator 67=1 := by decide +kernel
theorem functionalRow067_polynomial : familyPolynomial (invariantMonomial (fullTag (67:Fin 102)))=functionalPolynomial 67 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (67:Fin 102)=(0,1,3) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow067_decode,functionalRow067_den]
  norm_num [functionalRow067_decode,functionalRow067_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow068_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 68)=[1,-28,343,-2426,10866,-31984,61782,-73292,37869,24668,-51293,24886] := by decide +kernel

theorem functionalRow068_den : Factored.FunctionalData.denominator 68=2 := by decide +kernel
theorem functionalRow068_polynomial : familyPolynomial (invariantMonomial (fullTag (68:Fin 102)))=functionalPolynomial 68 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (68:Fin 102)=(0,4,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow068_decode,functionalRow068_den]
  norm_num [functionalRow068_decode,functionalRow068_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow069_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 69)=[-1,20,-168,758,-1974,2872,-1788,-244,-889,5284,-6852,3150] := by decide +kernel

theorem functionalRow069_den : Factored.FunctionalData.denominator 69=1 := by decide +kernel
theorem functionalRow069_polynomial : familyPolynomial (invariantMonomial (fullTag (69:Fin 102)))=functionalPolynomial 69 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (69:Fin 102)=(1,2,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow069_decode,functionalRow069_den]
  norm_num [functionalRow069_decode,functionalRow069_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalRows07 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRow070_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 70)=[1,-30,395,-2980,14370,-45764,92142,-87840,-74275,349490,-433993,200244] := by decide +kernel

theorem functionalRow070_den : Factored.FunctionalData.denominator 70=2 := by decide +kernel
theorem functionalRow070_polynomial : familyPolynomial (invariantMonomial (fullTag (70:Fin 102)))=functionalPolynomial 70 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (70:Fin 102)=(1,5,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow070_decode,functionalRow070_den]
  norm_num [functionalRow070_decode,functionalRow070_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow071_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 71)=[2,-24,114,-256,214,328,-1450,3556,-6648,8360,-6256,2180] := by decide +kernel

theorem functionalRow071_den : Factored.FunctionalData.denominator 71=1 := by decide +kernel
theorem functionalRow071_polynomial : familyPolynomial (invariantMonomial (fullTag (71:Fin 102)))=functionalPolynomial 71 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (71:Fin 102)=(2,0,3) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow071_decode,functionalRow071_den]
  norm_num [functionalRow071_decode,functionalRow071_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow072_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 72)=[-1,24,-224,1128,-3382,6132,-7092,10228,-29577,63172,-70468,31956] := by decide +kernel

theorem functionalRow072_den : Factored.FunctionalData.denominator 72=1 := by decide +kernel
theorem functionalRow072_polynomial : familyPolynomial (invariantMonomial (fullTag (72:Fin 102)))=functionalPolynomial 72 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (72:Fin 102)=(2,3,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow072_decode,functionalRow072_den]
  norm_num [functionalRow072_decode,functionalRow072_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow073_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 73)=[2,-28,154,-460,886,-1556,2942,-2896,-4360,17960,-22672,10724] := by decide +kernel

theorem functionalRow073_den : Factored.FunctionalData.denominator 73=1 := by decide +kernel
theorem functionalRow073_polynomial : familyPolynomial (invariantMonomial (fullTag (73:Fin 102)))=functionalPolynomial 73 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (73:Fin 102)=(3,1,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow073_decode,functionalRow073_den]
  norm_num [functionalRow073_decode,functionalRow073_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow074_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 74)=[-1,18,-184,1144,-4390,12276,-38460,143408,-415273,750826,-751828,319912] := by decide +kernel

theorem functionalRow074_den : Factored.FunctionalData.denominator 74=1 := by decide +kernel
theorem functionalRow074_polynomial : familyPolynomial (invariantMonomial (fullTag (74:Fin 102)))=functionalPolynomial 74 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (74:Fin 102)=(3,4,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow074_decode,functionalRow074_den]
  norm_num [functionalRow074_decode,functionalRow074_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow075_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 75)=[2,-24,122,-204,-546,3432,-11442,40860,-121120,227528,-235344,102616] := by decide +kernel

theorem functionalRow075_den : Factored.FunctionalData.denominator 75=1 := by decide +kernel
theorem functionalRow075_polynomial : familyPolynomial (invariantMonomial (fullTag (75:Fin 102)))=functionalPolynomial 75 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (75:Fin 102)=(4,2,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow075_decode,functionalRow075_den]
  norm_num [functionalRow075_decode,functionalRow075_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow076_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 76)=[-4,32,-88,-128,1684,-7616,21296,-35448,25440,17728,-48192,27192] := by decide +kernel

theorem functionalRow076_den : Factored.FunctionalData.denominator 76=1 := by decide +kernel
theorem functionalRow076_polynomial : familyPolynomial (invariantMonomial (fullTag (76:Fin 102)))=functionalPolynomial 76 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (76:Fin 102)=(5,0,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow076_decode,functionalRow076_den]
  norm_num [functionalRow076_decode,functionalRow076_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow077_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 77)=[2,-76,658,-2472,3246,16236,-141754,602984,-1608992,2667224,-2508656,1024136] := by decide +kernel

theorem functionalRow077_den : Factored.FunctionalData.denominator 77=1 := by decide +kernel
theorem functionalRow077_polynomial : familyPolynomial (invariantMonomial (fullTag (77:Fin 102)))=functionalPolynomial 77 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (77:Fin 102)=(5,3,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow077_decode,functionalRow077_den]
  norm_num [functionalRow077_decode,functionalRow077_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow078_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 78)=[-4,72,-456,2256,-9324,29648,-81872,219024,-504704,818488,-781040,325360] := by decide +kernel

theorem functionalRow078_den : Factored.FunctionalData.denominator 78=1 := by decide +kernel
theorem functionalRow078_polynomial : familyPolynomial (invariantMonomial (fullTag (78:Fin 102)))=functionalPolynomial 78 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (78:Fin 102)=(6,1,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow078_decode,functionalRow078_den]
  norm_num [functionalRow078_decode,functionalRow078_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow079_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 79)=[-4,-176,2008,-8352,8564,94584,-681744,2562272,-6159296,9419448,-8355696,3275808] := by decide +kernel

theorem functionalRow079_den : Factored.FunctionalData.denominator 79=1 := by decide +kernel
theorem functionalRow079_polynomial : familyPolynomial (invariantMonomial (fullTag (79:Fin 102)))=functionalPolynomial 79 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (79:Fin 102)=(7,2,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow079_decode,functionalRow079_den]
  norm_num [functionalRow079_decode,functionalRow079_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







end ThomsonNegative.Certificate.Bridges
end
end
