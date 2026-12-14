import ThomsonNegative.Certificate.Bridges.All5
import ThomsonNegative.Certificate.Bridges.All6
import ThomsonNegative.Certificate.Bridges.FunctionalRows09

/-! Amalgamation (`tools/pilot/merge.py`) of 2 modules, in this order:
  ThomsonNegative.Certificate.Bridges.FunctionalRows08
  ThomsonNegative.Certificate.Bridges.FunctionalBridge
-/

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalRows08 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRow080_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 80)=[8,96,-1264,10144,-52224,190400,-540288,1262464,-2373632,3251136,-2769792,1075488] := by decide +kernel

theorem functionalRow080_den : Factored.FunctionalData.denominator 80=1 := by decide +kernel
theorem functionalRow080_polynomial : familyPolynomial (invariantMonomial (fullTag (80:Fin 102)))=functionalPolynomial 80 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (80:Fin 102)=(8,0,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow080_decode,functionalRow080_den]
  norm_num [functionalRow080_decode,functionalRow080_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow081_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 81)=[8,-1184,10960,-44256,53760,409920,-2932608,10317312,-23053824,33039168,-27823744,10496928] := by decide +kernel

theorem functionalRow081_den : Factored.FunctionalData.denominator 81=1 := by decide +kernel
theorem functionalRow081_polynomial : familyPolynomial (invariantMonomial (fullTag (81:Fin 102)))=functionalPolynomial 81 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (81:Fin 102)=(9,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow081_decode,functionalRow081_den]
  norm_num [functionalRow081_decode,functionalRow081_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow082_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 82)=[-24,-5280,49280,-211200,337920,1360128,-10999296,38206080,-82199040,112891680,-91437632,33424512] := by decide +kernel

theorem functionalRow082_den : Factored.FunctionalData.denominator 82=1 := by decide +kernel
theorem functionalRow082_polynomial : familyPolynomial (invariantMonomial (fullTag (82:Fin 102)))=functionalPolynomial 82 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (82:Fin 102)=(11,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow082_decode,functionalRow082_den]
  norm_num [functionalRow082_decode,functionalRow082_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow083_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 83)=[1,-16,108,-392,792,-760,12,344,917,-2680,3072,-2064,722] := by decide +kernel

theorem functionalRow083_den : Factored.FunctionalData.denominator 83=1 := by decide +kernel
theorem functionalRow083_polynomial : familyPolynomial (invariantMonomial (fullTag (83:Fin 102)))=functionalPolynomial 83 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (83:Fin 102)=(0,0,4) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow083_decode,functionalRow083_den]
  norm_num [functionalRow083_decode,functionalRow083_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow084_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 84)=[-1,26,-295,1916,-7834,20812,-35446,35392,-12605,-14806,24909,-18316,6584] := by decide +kernel

theorem functionalRow084_den : Factored.FunctionalData.denominator 84=2 := by decide +kernel
theorem functionalRow084_polynomial : familyPolynomial (invariantMonomial (fullTag (84:Fin 102)))=functionalPolynomial 84 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (84:Fin 102)=(0,3,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow084_decode,functionalRow084_den]
  norm_num [functionalRow084_decode,functionalRow084_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow085_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 85)=[3,-60,714,-6020,36405,-157560,491692,-1124136,1931325,-2563020,2603754,-1807956,618379] := by decide +kernel

theorem functionalRow085_den : Factored.FunctionalData.denominator 85=4 := by decide +kernel
theorem functionalRow085_polynomial : familyPolynomial (invariantMonomial (fullTag (85:Fin 102)))=functionalPolynomial 85 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (85:Fin 102)=(0,6,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow085_decode,functionalRow085_den]
  norm_num [functionalRow085_decode,functionalRow085_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow086_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 86)=[1,-18,136,-556,1288,-1512,140,2052,-2603,794,1812,-2936,1522] := by decide +kernel

theorem functionalRow086_den : Factored.FunctionalData.denominator 86=1 := by decide +kernel
theorem functionalRow086_polynomial : familyPolynomial (invariantMonomial (fullTag (86:Fin 102)))=functionalPolynomial 86 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (86:Fin 102)=(1,1,3) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow086_decode,functionalRow086_den]
  norm_num [functionalRow086_decode,functionalRow086_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow087_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 87)=[-1,28,-347,2454,-10906,31776,-60814,70580,-24141,-84140,192185,-192794,79912] := by decide +kernel

theorem functionalRow087_den : Factored.FunctionalData.denominator 87=2 := by decide +kernel
theorem functionalRow087_polynomial : familyPolynomial (invariantMonomial (fullTag (87:Fin 102)))=functionalPolynomial 87 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (87:Fin 102)=(1,4,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow087_decode,functionalRow087_den]
  norm_num [functionalRow087_decode,functionalRow087_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow088_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 88)=[1,-20,170,-788,2178,-3656,3568,-2168,3825,-13412,27390,-29300,12908] := by decide +kernel

theorem functionalRow088_den : Factored.FunctionalData.denominator 88=1 := by decide +kernel
theorem functionalRow088_polynomial : familyPolynomial (invariantMonomial (fullTag (88:Fin 102)))=functionalPolynomial 88 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (88:Fin 102)=(2,2,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow088_decode,functionalRow088_den]
  norm_num [functionalRow088_decode,functionalRow088_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow089_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 89)=[1,6,-283,2760,-14380,46660,-92046,56664,301505,-1178170,2111641,-1999216,799754] := by decide +kernel

theorem functionalRow089_den : Factored.FunctionalData.denominator 89=2 := by decide +kernel
theorem functionalRow089_polynomial : familyPolynomial (invariantMonomial (fullTag (89:Fin 102)))=functionalPolynomial 89 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (89:Fin 102)=(2,5,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow089_decode,functionalRow089_den]
  norm_num [functionalRow089_decode,functionalRow089_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalBridge =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRows_polynomial (i : Fin 102) :
    familyPolynomial (invariantMonomial (fullTag i))=functionalPolynomial i := by
  fin_cases i
  · exact functionalRow000_polynomial
  · exact functionalRow001_polynomial
  · exact functionalRow002_polynomial
  · exact functionalRow003_polynomial
  · exact functionalRow004_polynomial
  · exact functionalRow005_polynomial
  · exact functionalRow006_polynomial
  · exact functionalRow007_polynomial
  · exact functionalRow008_polynomial
  · exact functionalRow009_polynomial
  · exact functionalRow010_polynomial
  · exact functionalRow011_polynomial
  · exact functionalRow012_polynomial
  · exact functionalRow013_polynomial
  · exact functionalRow014_polynomial
  · exact functionalRow015_polynomial
  · exact functionalRow016_polynomial
  · exact functionalRow017_polynomial
  · exact functionalRow018_polynomial
  · exact functionalRow019_polynomial
  · exact functionalRow020_polynomial
  · exact functionalRow021_polynomial
  · exact functionalRow022_polynomial
  · exact functionalRow023_polynomial
  · exact functionalRow024_polynomial
  · exact functionalRow025_polynomial
  · exact functionalRow026_polynomial
  · exact functionalRow027_polynomial
  · exact functionalRow028_polynomial
  · exact functionalRow029_polynomial
  · exact functionalRow030_polynomial
  · exact functionalRow031_polynomial
  · exact functionalRow032_polynomial
  · exact functionalRow033_polynomial
  · exact functionalRow034_polynomial
  · exact functionalRow035_polynomial
  · exact functionalRow036_polynomial
  · exact functionalRow037_polynomial
  · exact functionalRow038_polynomial
  · exact functionalRow039_polynomial
  · exact functionalRow040_polynomial
  · exact functionalRow041_polynomial
  · exact functionalRow042_polynomial
  · exact functionalRow043_polynomial
  · exact functionalRow044_polynomial
  · exact functionalRow045_polynomial
  · exact functionalRow046_polynomial
  · exact functionalRow047_polynomial
  · exact functionalRow048_polynomial
  · exact functionalRow049_polynomial
  · exact functionalRow050_polynomial
  · exact functionalRow051_polynomial
  · exact functionalRow052_polynomial
  · exact functionalRow053_polynomial
  · exact functionalRow054_polynomial
  · exact functionalRow055_polynomial
  · exact functionalRow056_polynomial
  · exact functionalRow057_polynomial
  · exact functionalRow058_polynomial
  · exact functionalRow059_polynomial
  · exact functionalRow060_polynomial
  · exact functionalRow061_polynomial
  · exact functionalRow062_polynomial
  · exact functionalRow063_polynomial
  · exact functionalRow064_polynomial
  · exact functionalRow065_polynomial
  · exact functionalRow066_polynomial
  · exact functionalRow067_polynomial
  · exact functionalRow068_polynomial
  · exact functionalRow069_polynomial
  · exact functionalRow070_polynomial
  · exact functionalRow071_polynomial
  · exact functionalRow072_polynomial
  · exact functionalRow073_polynomial
  · exact functionalRow074_polynomial
  · exact functionalRow075_polynomial
  · exact functionalRow076_polynomial
  · exact functionalRow077_polynomial
  · exact functionalRow078_polynomial
  · exact functionalRow079_polynomial
  · exact functionalRow080_polynomial
  · exact functionalRow081_polynomial
  · exact functionalRow082_polynomial
  · exact functionalRow083_polynomial
  · exact functionalRow084_polynomial
  · exact functionalRow085_polynomial
  · exact functionalRow086_polynomial
  · exact functionalRow087_polynomial
  · exact functionalRow088_polynomial
  · exact functionalRow089_polynomial
  · exact functionalRow090_polynomial
  · exact functionalRow091_polynomial
  · exact functionalRow092_polynomial
  · exact functionalRow093_polynomial
  · exact functionalRow094_polynomial
  · exact functionalRow095_polynomial
  · exact functionalRow096_polynomial
  · exact functionalRow097_polynomial
  · exact functionalRow098_polynomial
  · exact functionalRow099_polynomial
  · exact functionalRow100_polynomial
  · exact functionalRow101_polynomial









































































































lemma physicalSynthesize_sum (v : FullSpace) :
    physicalSynthesize v=∑ i : Fin 102,v i • invariantMonomial (fullTag i) := by
  change invariantSubst (∑ i : Fin 102,MvPolynomial.C (v i)*coordinateMonomial (fullTag i))=_
  simp only [map_sum,map_mul,invariantSubst_coordinateMonomial,MvPolynomial.smul_eq_C_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp [invariantSubst]

theorem familyPolynomial_fullCoordinates (v : FullSpace) :
    familyPolynomial (physicalSynthesize v)=∑ i : Fin 102,v i • functionalPolynomial i := by
  rw [physicalSynthesize_sum,map_sum]
  simp only [map_smul,functionalRows_polynomial]

theorem coefficientEll0_rows (a : ℝ) (v : FullSpace) :
    coefficientEll0 a v=∑ i : Fin 102,v i*
      (Packed.evalZ (Exact.recCoeffs (Factored.FunctionalData.numerator i.val)) a /
        Factored.FunctionalData.denominator i.val) := by
  change Polynomial.eval a (familyPolynomial (physicalSynthesize v))=_
  rw [familyPolynomial_fullCoordinates]
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_smul,functionalPolynomial,
    Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring














#print axioms coefficientEll0_rows

end ThomsonNegative.Certificate.Bridges
end
end
