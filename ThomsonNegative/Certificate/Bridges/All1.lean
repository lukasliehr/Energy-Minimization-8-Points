import ThomsonNegative.Certificate.Bridges.RFChecks08
import ThomsonNegative.Certificate.BasisData
import ThomsonNegative.Certificate.Bridges.BasisSource
import ThomsonNegative.Certificate.Bridges.All
import ThomsonNegative.Certificate.Bridges.RFChecks09
import ThomsonNegative.Certificate.Bridges.RFChecks10
import ThomsonNegative.Certificate.Bridges.RFChecks11
import ThomsonNegative.Certificate.Bridges.RFChecks12
import ThomsonNegative.Certificate.Bridges.RFChecks13
import ThomsonNegative.Certificate.BasisLayout
import ThomsonNegative.Structure.All1
import ThomsonNegative.Certificate.Bridges.RawData
import ThomsonNegative.Structure.All

/-! Amalgamation (`tools/pilot/merge.py`) of 11 modules, in this order:
  ThomsonNegative.Certificate.Bridges.RFTranslations08
  ThomsonNegative.Certificate.Bridges.RFTranslations09
  ThomsonNegative.Certificate.Bridges.RFTranslations10
  ThomsonNegative.Certificate.Bridges.RFTranslations11
  ThomsonNegative.Certificate.Bridges.RFTranslations12
  ThomsonNegative.Certificate.Bridges.RFTranslations13
  ThomsonNegative.Certificate.Bridges.Basis
  ThomsonNegative.Certificate.Bridges.RawScalar
  ThomsonNegative.Certificate.Bridges.RawMix
  ThomsonNegative.Certificate.Bridges.RawSynthesis
  ThomsonNegative.Certificate.Bridges.RawInterface
-/

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations08 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf80_translation (a : ℝ) :
    (BasisData.rf80).eval (a-83/256)=(SourceBasis.rf80).eval a := by
  apply translated_rf_of_scaled (BasisData.rf80) (SourceBasis.rf80) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e80n.sound RFChecks.e80n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e80n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e80n.left 0)=integerCoefficients (BasisData.rf80).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e80n.target0=affineShift (SourceBasis.rf80).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf80).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf80).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ))=(2213609288845146193920:ℝ) by simp [evalZ,horner]),(show evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ))=(4323455642275676160:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf80] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf80).numerator.denominator = 4323455642275676160 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf80).numerator) (a-(83/256:ℝ)) /
      (4323455642275676160:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf80).numerator a
    simp only [SourceBasis.rf80]
    nlinarith [hh]
  · have hh := RFChecks.e80d.sound RFChecks.e80d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e80d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e80d.left 0)=factorCoefficients (BasisData.rf80).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e80d.target0=affineShift (SourceBasis.rf80).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf80).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf80).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ))=(26388279066624:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf80] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf80).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf80).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf80).denominator a
    simp only [SourceBasis.rf80]
    nlinarith [hh]
  · norm_num [BasisData.rf80,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf81_translation (a : ℝ) :
    (BasisData.rf81).eval (a-83/256)=(SourceBasis.rf81).eval a := by
  apply translated_rf_of_scaled (BasisData.rf81) (SourceBasis.rf81) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e81n.sound RFChecks.e81n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e81n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e81n.left 0)=integerCoefficients (BasisData.rf81).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e81n.target0=affineShift (SourceBasis.rf81).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf81).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf81).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2161727821137838080:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ))=(2213609288845146193920:ℝ) by simp [evalZ,horner]),(show evalZ [(2161727821137838080:ℤ)] (a-(83/256:ℝ))=(2161727821137838080:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf81] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf81).numerator.denominator = 2161727821137838080 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf81).numerator) (a-(83/256:ℝ)) /
      (2161727821137838080:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf81).numerator a
    simp only [SourceBasis.rf81]
    nlinarith [hh]
  · have hh := RFChecks.e81d.sound RFChecks.e81d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e81d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e81d.left 0)=factorCoefficients (BasisData.rf81).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e81d.target0=affineShift (SourceBasis.rf81).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf81).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf81).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ))=(26388279066624:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf81] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf81).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf81).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf81).denominator a
    simp only [SourceBasis.rf81]
    nlinarith [hh]
  · norm_num [BasisData.rf81,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf82_translation (a : ℝ) :
    (BasisData.rf82).eval (a-83/256)=(SourceBasis.rf82).eval a := by
  apply translated_rf_of_scaled (BasisData.rf82) (SourceBasis.rf82) (1/3:ℝ) (1/3:ℝ) a (83/256)
  · have hh := RFChecks.e82n.sound RFChecks.e82n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e82n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e82n.left 0)=integerCoefficients (BasisData.rf82).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e82n.target0=affineShift (SourceBasis.rf82).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf82).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(3298534883328:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf82).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(12884901888:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(3298534883328:ℤ)] (a-(83/256:ℝ))=(3298534883328:ℝ) by simp [evalZ,horner]),(show evalZ [(12884901888:ℤ)] (a-(83/256:ℝ))=(12884901888:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf82] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf82).numerator.denominator = 12884901888 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf82).numerator) (a-(83/256:ℝ)) /
      (12884901888:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf82).numerator a
    simp only [SourceBasis.rf82]
    nlinarith [hh]
  · have hh := RFChecks.e82d.sound RFChecks.e82d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e82d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e82d.left 0)=factorCoefficients (BasisData.rf82).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e82d.target0=affineShift (SourceBasis.rf82).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf82).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(196608:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf82).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(196608:ℤ)] (a-(83/256:ℝ))=(196608:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf82] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf82).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf82).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf82).denominator a
    simp only [SourceBasis.rf82]
    nlinarith [hh]
  · norm_num [BasisData.rf82,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf83_translation (a : ℝ) :
    (BasisData.rf83).eval (a-83/256)=(SourceBasis.rf83).eval a := by
  apply translated_rf_of_scaled (BasisData.rf83) (SourceBasis.rf83) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e83n.sound RFChecks.e83n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e83n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e83n.left 0)=integerCoefficients (BasisData.rf83).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e83n.target0=affineShift (SourceBasis.rf83).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf83).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33776997205278720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf83).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(131941395333120:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33776997205278720:ℤ)] (a-(83/256:ℝ))=(33776997205278720:ℝ) by simp [evalZ,horner]),(show evalZ [(131941395333120:ℤ)] (a-(83/256:ℝ))=(131941395333120:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf83] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf83).numerator.denominator = 131941395333120 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf83).numerator) (a-(83/256:ℝ)) /
      (131941395333120:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf83).numerator a
    simp only [SourceBasis.rf83]
    nlinarith [hh]
  · have hh := RFChecks.e83d.sound RFChecks.e83d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e83d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e83d.left 0)=factorCoefficients (BasisData.rf83).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e83d.target0=affineShift (SourceBasis.rf83).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf83).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf83).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ))=(26388279066624:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf83] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf83).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf83).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf83).denominator a
    simp only [SourceBasis.rf83]
    nlinarith [hh]
  · norm_num [BasisData.rf83,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf84_translation (a : ℝ) :
    (BasisData.rf84).eval (a-83/256)=(SourceBasis.rf84).eval a := by
  apply translated_rf_of_scaled (BasisData.rf84) (SourceBasis.rf84) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e84n.sound RFChecks.e84n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e84n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e84n.left 0)=integerCoefficients (BasisData.rf84).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e84n.target0=affineShift (SourceBasis.rf84).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf84).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf84).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(16888498602639360:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ))=(8646911284551352320:ℝ) by simp [evalZ,horner]),(show evalZ [(16888498602639360:ℤ)] (a-(83/256:ℝ))=(16888498602639360:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf84] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf84).numerator.denominator = 16888498602639360 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf84).numerator) (a-(83/256:ℝ)) /
      (16888498602639360:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf84).numerator a
    simp only [SourceBasis.rf84]
    nlinarith [hh]
  · have hh := RFChecks.e84d.sound RFChecks.e84d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e84d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e84d.left 0)=factorCoefficients (BasisData.rf84).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e84d.target0=affineShift (SourceBasis.rf84).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf84).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf84).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ))=(26388279066624:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf84] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf84).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf84).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf84).denominator a
    simp only [SourceBasis.rf84]
    nlinarith [hh]
  · norm_num [BasisData.rf84,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf85_translation (a : ℝ) :
    (BasisData.rf85).eval (a-83/256)=(SourceBasis.rf85).eval a := by
  apply translated_rf_of_scaled (BasisData.rf85) (SourceBasis.rf85) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e85n.sound RFChecks.e85n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e85n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e85n.left 0)=integerCoefficients (BasisData.rf85).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e85n.target0=affineShift (SourceBasis.rf85).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf85).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf85).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(4222124650659840:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ))=(8646911284551352320:ℝ) by simp [evalZ,horner]),(show evalZ [(4222124650659840:ℤ)] (a-(83/256:ℝ))=(4222124650659840:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf85] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf85).numerator.denominator = 4222124650659840 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf85).numerator) (a-(83/256:ℝ)) /
      (4222124650659840:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf85).numerator a
    simp only [SourceBasis.rf85]
    nlinarith [hh]
  · have hh := RFChecks.e85d.sound RFChecks.e85d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e85d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e85d.left 0)=factorCoefficients (BasisData.rf85).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e85d.target0=affineShift (SourceBasis.rf85).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf85).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf85).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ))=(26388279066624:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf85] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf85).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf85).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf85).denominator a
    simp only [SourceBasis.rf85]
    nlinarith [hh]
  · norm_num [BasisData.rf85,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf86_translation (a : ℝ) :
    (BasisData.rf86).eval (a-83/256)=(SourceBasis.rf86).eval a := by
  apply translated_rf_of_scaled (BasisData.rf86) (SourceBasis.rf86) (1/240:ℝ) (1/48:ℝ) a (83/256)
  · have hh := RFChecks.e86n.sound RFChecks.e86n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e86n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e86n.left 0)=integerCoefficients (BasisData.rf86).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e86n.target0=affineShift (SourceBasis.rf86).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf86).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4427218577690292387840:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf86).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(17293822569102704640:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4427218577690292387840:ℤ)] (a-(83/256:ℝ))=(4427218577690292387840:ℝ) by simp [evalZ,horner]),(show evalZ [(17293822569102704640:ℤ)] (a-(83/256:ℝ))=(17293822569102704640:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf86] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf86).numerator.denominator = 17293822569102704640 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf86).numerator) (a-(83/256:ℝ)) /
      (17293822569102704640:ℝ) = (1/240:ℝ)*evalZ (SourceBasis.rf86).numerator a
    simp only [SourceBasis.rf86]
    nlinarith [hh]
  · have hh := RFChecks.e86d.sound RFChecks.e86d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e86d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e86d.left 0)=factorCoefficients (BasisData.rf86).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e86d.target0=affineShift (SourceBasis.rf86).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf86).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(52776558133248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf86).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(52776558133248:ℤ)] (a-(83/256:ℝ))=(52776558133248:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf86] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf86).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf86).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/48:ℝ)*evalZ (SourceBasis.rf86).denominator a
    simp only [SourceBasis.rf86]
    nlinarith [hh]
  · norm_num [BasisData.rf86,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf87_translation (a : ℝ) :
    (BasisData.rf87).eval (a-83/256)=(SourceBasis.rf87).eval a := by
  apply translated_rf_of_scaled (BasisData.rf87) (SourceBasis.rf87) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e87n.sound RFChecks.e87n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e87n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e87n.left 0)=integerCoefficients (BasisData.rf87).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e87n.target0=affineShift (SourceBasis.rf87).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf87).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf87).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(540431955284459520:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ))=(2213609288845146193920:ℝ) by simp [evalZ,horner]),(show evalZ [(540431955284459520:ℤ)] (a-(83/256:ℝ))=(540431955284459520:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf87] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf87).numerator.denominator = 540431955284459520 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf87).numerator) (a-(83/256:ℝ)) /
      (540431955284459520:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf87).numerator a
    simp only [SourceBasis.rf87]
    nlinarith [hh]
  · have hh := RFChecks.e87d.sound RFChecks.e87d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e87d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e87d.left 0)=factorCoefficients (BasisData.rf87).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e87d.target0=affineShift (SourceBasis.rf87).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf87).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf87).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ))=(26388279066624:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf87] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf87).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf87).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf87).denominator a
    simp only [SourceBasis.rf87]
    nlinarith [hh]
  · norm_num [BasisData.rf87,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf88_translation (a : ℝ) :
    (BasisData.rf88).eval (a-83/256)=(SourceBasis.rf88).eval a := by
  apply translated_rf_of_scaled (BasisData.rf88) (SourceBasis.rf88) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e88n.sound RFChecks.e88n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e88n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e88n.left 0)=integerCoefficients (BasisData.rf88).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e88n.target0=affineShift (SourceBasis.rf88).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf88).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf88).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1080863910568919040:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ))=(2213609288845146193920:ℝ) by simp [evalZ,horner]),(show evalZ [(1080863910568919040:ℤ)] (a-(83/256:ℝ))=(1080863910568919040:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf88] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf88).numerator.denominator = 1080863910568919040 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf88).numerator) (a-(83/256:ℝ)) /
      (1080863910568919040:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf88).numerator a
    simp only [SourceBasis.rf88]
    nlinarith [hh]
  · have hh := RFChecks.e88d.sound RFChecks.e88d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e88d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e88d.left 0)=factorCoefficients (BasisData.rf88).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e88d.target0=affineShift (SourceBasis.rf88).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf88).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf88).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ))=(26388279066624:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf88] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf88).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf88).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf88).denominator a
    simp only [SourceBasis.rf88]
    nlinarith [hh]
  · norm_num [BasisData.rf88,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf89_translation (a : ℝ) :
    (BasisData.rf89).eval (a-83/256)=(SourceBasis.rf89).eval a := by
  apply translated_rf_of_scaled (BasisData.rf89) (SourceBasis.rf89) (1/3:ℝ) (1/3:ℝ) a (83/256)
  · have hh := RFChecks.e89n.sound RFChecks.e89n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e89n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e89n.left 0)=integerCoefficients (BasisData.rf89).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e89n.target0=affineShift (SourceBasis.rf89).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf89).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(3298534883328:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf89).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(6442450944:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(3298534883328:ℤ)] (a-(83/256:ℝ))=(3298534883328:ℝ) by simp [evalZ,horner]),(show evalZ [(6442450944:ℤ)] (a-(83/256:ℝ))=(6442450944:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf89] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf89).numerator.denominator = 6442450944 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf89).numerator) (a-(83/256:ℝ)) /
      (6442450944:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf89).numerator a
    simp only [SourceBasis.rf89]
    nlinarith [hh]
  · have hh := RFChecks.e89d.sound RFChecks.e89d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e89d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e89d.left 0)=factorCoefficients (BasisData.rf89).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e89d.target0=affineShift (SourceBasis.rf89).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf89).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(196608:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf89).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(196608:ℤ)] (a-(83/256:ℝ))=(196608:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf89] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf89).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf89).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf89).denominator a
    simp only [SourceBasis.rf89]
    nlinarith [hh]
  · norm_num [BasisData.rf89,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf80_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations09 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf90_translation (a : ℝ) :
    (BasisData.rf90).eval (a-83/256)=(SourceBasis.rf90).eval a := by
  apply translated_rf_of_scaled (BasisData.rf90) (SourceBasis.rf90) (1/360:ℝ) (1/72:ℝ) a (83/256)
  · have hh := RFChecks.e90n.sound RFChecks.e90n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e90n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e90n.left 0)=integerCoefficients (BasisData.rf90).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e90n.target0=affineShift (SourceBasis.rf90).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf90).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(25940733853654056960:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf90).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(101330991615836160:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(25940733853654056960:ℤ)] (a-(83/256:ℝ))=(25940733853654056960:ℝ) by simp [evalZ,horner]),(show evalZ [(101330991615836160:ℤ)] (a-(83/256:ℝ))=(101330991615836160:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf90] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf90).numerator.denominator = 101330991615836160 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf90).numerator) (a-(83/256:ℝ)) /
      (101330991615836160:ℝ) = (1/360:ℝ)*evalZ (SourceBasis.rf90).numerator a
    simp only [SourceBasis.rf90]
    nlinarith [hh]
  · have hh := RFChecks.e90d.sound RFChecks.e90d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e90d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e90d.left 0)=factorCoefficients (BasisData.rf90).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e90d.target0=affineShift (SourceBasis.rf90).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf90).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(79164837199872:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf90).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(79164837199872:ℤ)] (a-(83/256:ℝ))=(79164837199872:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf90] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf90).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf90).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/72:ℝ)*evalZ (SourceBasis.rf90).denominator a
    simp only [SourceBasis.rf90]
    nlinarith [hh]
  · norm_num [BasisData.rf90,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf91_translation (a : ℝ) :
    (BasisData.rf91).eval (a-83/256)=(SourceBasis.rf91).eval a := by
  apply translated_rf_of_scaled (BasisData.rf91) (SourceBasis.rf91) (1/360:ℝ) (1/72:ℝ) a (83/256)
  · have hh := RFChecks.e91n.sound RFChecks.e91n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e91n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e91n.left 0)=integerCoefficients (BasisData.rf91).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e91n.target0=affineShift (SourceBasis.rf91).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf91).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6640827866535438581760:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf91).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(12970366926827028480:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6640827866535438581760:ℤ)] (a-(83/256:ℝ))=(6640827866535438581760:ℝ) by simp [evalZ,horner]),(show evalZ [(12970366926827028480:ℤ)] (a-(83/256:ℝ))=(12970366926827028480:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf91] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf91).numerator.denominator = 12970366926827028480 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf91).numerator) (a-(83/256:ℝ)) /
      (12970366926827028480:ℝ) = (1/360:ℝ)*evalZ (SourceBasis.rf91).numerator a
    simp only [SourceBasis.rf91]
    nlinarith [hh]
  · have hh := RFChecks.e91d.sound RFChecks.e91d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e91d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e91d.left 0)=factorCoefficients (BasisData.rf91).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e91d.target0=affineShift (SourceBasis.rf91).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf91).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(79164837199872:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf91).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(79164837199872:ℤ)] (a-(83/256:ℝ))=(79164837199872:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf91] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf91).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf91).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/72:ℝ)*evalZ (SourceBasis.rf91).denominator a
    simp only [SourceBasis.rf91]
    nlinarith [hh]
  · norm_num [BasisData.rf91,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf92_translation (a : ℝ) :
    (BasisData.rf92).eval (a-83/256)=(SourceBasis.rf92).eval a := by
  apply translated_rf_of_scaled (BasisData.rf92) (SourceBasis.rf92) (1/360:ℝ) (1/72:ℝ) a (83/256)
  · have hh := RFChecks.e92n.sound RFChecks.e92n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e92n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e92n.left 0)=integerCoefficients (BasisData.rf92).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e92n.target0=affineShift (SourceBasis.rf92).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf92).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6640827866535438581760:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf92).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(6485183463413514240:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6640827866535438581760:ℤ)] (a-(83/256:ℝ))=(6640827866535438581760:ℝ) by simp [evalZ,horner]),(show evalZ [(6485183463413514240:ℤ)] (a-(83/256:ℝ))=(6485183463413514240:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf92] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf92).numerator.denominator = 6485183463413514240 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf92).numerator) (a-(83/256:ℝ)) /
      (6485183463413514240:ℝ) = (1/360:ℝ)*evalZ (SourceBasis.rf92).numerator a
    simp only [SourceBasis.rf92]
    nlinarith [hh]
  · have hh := RFChecks.e92d.sound RFChecks.e92d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e92d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e92d.left 0)=factorCoefficients (BasisData.rf92).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e92d.target0=affineShift (SourceBasis.rf92).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf92).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(79164837199872:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf92).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(79164837199872:ℤ)] (a-(83/256:ℝ))=(79164837199872:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf92] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf92).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf92).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/72:ℝ)*evalZ (SourceBasis.rf92).denominator a
    simp only [SourceBasis.rf92]
    nlinarith [hh]
  · norm_num [BasisData.rf92,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf93_translation (a : ℝ) :
    (BasisData.rf93).eval (a-83/256)=(SourceBasis.rf93).eval a := by
  apply translated_rf_of_scaled (BasisData.rf93) (SourceBasis.rf93) (1/9:ℝ) (1/9:ℝ) a (83/256)
  · have hh := RFChecks.e93n.sound RFChecks.e93n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e93n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e93n.left 0)=integerCoefficients (BasisData.rf93).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e93n.target0=affineShift (SourceBasis.rf93).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf93).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(9895604649984:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf93).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(38654705664:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(9895604649984:ℤ)] (a-(83/256:ℝ))=(9895604649984:ℝ) by simp [evalZ,horner]),(show evalZ [(38654705664:ℤ)] (a-(83/256:ℝ))=(38654705664:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf93] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf93).numerator.denominator = 38654705664 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf93).numerator) (a-(83/256:ℝ)) /
      (38654705664:ℝ) = (1/9:ℝ)*evalZ (SourceBasis.rf93).numerator a
    simp only [SourceBasis.rf93]
    nlinarith [hh]
  · have hh := RFChecks.e93d.sound RFChecks.e93d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e93d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e93d.left 0)=factorCoefficients (BasisData.rf93).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e93d.target0=affineShift (SourceBasis.rf93).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf93).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(589824:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf93).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(589824:ℤ)] (a-(83/256:ℝ))=(589824:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf93] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf93).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf93).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1/9:ℝ)*evalZ (SourceBasis.rf93).denominator a
    simp only [SourceBasis.rf93]
    nlinarith [hh]
  · norm_num [BasisData.rf93,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf94_translation (a : ℝ) :
    (BasisData.rf94).eval (a-83/256)=(SourceBasis.rf94).eval a := by
  apply translated_rf_of_scaled (BasisData.rf94) (SourceBasis.rf94) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e94n.sound RFChecks.e94n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e94n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e94n.left 0)=integerCoefficients (BasisData.rf94).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e94n.target0=affineShift (SourceBasis.rf94).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf94).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33776997205278720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf94).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(65970697666560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33776997205278720:ℤ)] (a-(83/256:ℝ))=(33776997205278720:ℝ) by simp [evalZ,horner]),(show evalZ [(65970697666560:ℤ)] (a-(83/256:ℝ))=(65970697666560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf94] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf94).numerator.denominator = 65970697666560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf94).numerator) (a-(83/256:ℝ)) /
      (65970697666560:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf94).numerator a
    simp only [SourceBasis.rf94]
    nlinarith [hh]
  · have hh := RFChecks.e94d.sound RFChecks.e94d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e94d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e94d.left 0)=factorCoefficients (BasisData.rf94).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e94d.target0=affineShift (SourceBasis.rf94).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf94).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf94).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ))=(6755399441055744:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf94] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf94).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf94).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf94).denominator a
    simp only [SourceBasis.rf94]
    nlinarith [hh]
  · norm_num [BasisData.rf94,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf95_translation (a : ℝ) :
    (BasisData.rf95).eval (a-83/256)=(SourceBasis.rf95).eval a := by
  apply translated_rf_of_scaled (BasisData.rf95) (SourceBasis.rf95) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e95n.sound RFChecks.e95n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e95n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e95n.left 0)=integerCoefficients (BasisData.rf95).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e95n.target0=affineShift (SourceBasis.rf95).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf95).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf95).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1055531162664960:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ))=(8646911284551352320:ℝ) by simp [evalZ,horner]),(show evalZ [(1055531162664960:ℤ)] (a-(83/256:ℝ))=(1055531162664960:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf95] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf95).numerator.denominator = 1055531162664960 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf95).numerator) (a-(83/256:ℝ)) /
      (1055531162664960:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf95).numerator a
    simp only [SourceBasis.rf95]
    nlinarith [hh]
  · have hh := RFChecks.e95d.sound RFChecks.e95d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e95d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e95d.left 0)=factorCoefficients (BasisData.rf95).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e95d.target0=affineShift (SourceBasis.rf95).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf95).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf95).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ))=(6755399441055744:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf95] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf95).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf95).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf95).denominator a
    simp only [SourceBasis.rf95]
    nlinarith [hh]
  · norm_num [BasisData.rf95,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf96_translation (a : ℝ) :
    (BasisData.rf96).eval (a-83/256)=(SourceBasis.rf96).eval a := by
  apply translated_rf_of_scaled (BasisData.rf96) (SourceBasis.rf96) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e96n.sound RFChecks.e96n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e96n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e96n.left 0)=integerCoefficients (BasisData.rf96).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e96n.target0=affineShift (SourceBasis.rf96).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf96).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf96).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(4222124650659840:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ))=(8646911284551352320:ℝ) by simp [evalZ,horner]),(show evalZ [(4222124650659840:ℤ)] (a-(83/256:ℝ))=(4222124650659840:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf96] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf96).numerator.denominator = 4222124650659840 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf96).numerator) (a-(83/256:ℝ)) /
      (4222124650659840:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf96).numerator a
    simp only [SourceBasis.rf96]
    nlinarith [hh]
  · have hh := RFChecks.e96d.sound RFChecks.e96d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e96d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e96d.left 0)=factorCoefficients (BasisData.rf96).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e96d.target0=affineShift (SourceBasis.rf96).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf96).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf96).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ))=(6755399441055744:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf96] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf96).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf96).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf96).denominator a
    simp only [SourceBasis.rf96]
    nlinarith [hh]
  · norm_num [BasisData.rf96,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf97_translation (a : ℝ) :
    (BasisData.rf97).eval (a-83/256)=(SourceBasis.rf97).eval a := by
  apply translated_rf_of_scaled (BasisData.rf97) (SourceBasis.rf97) (1/240:ℝ) (1/48:ℝ) a (83/256)
  · have hh := RFChecks.e97n.sound RFChecks.e97n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e97n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e97n.left 0)=integerCoefficients (BasisData.rf97).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e97n.target0=affineShift (SourceBasis.rf97).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf97).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4427218577690292387840:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf97).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4427218577690292387840:ℤ)] (a-(83/256:ℝ))=(4427218577690292387840:ℝ) by simp [evalZ,horner]),(show evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ))=(8646911284551352320:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf97] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf97).numerator.denominator = 8646911284551352320 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf97).numerator) (a-(83/256:ℝ)) /
      (8646911284551352320:ℝ) = (1/240:ℝ)*evalZ (SourceBasis.rf97).numerator a
    simp only [SourceBasis.rf97]
    nlinarith [hh]
  · have hh := RFChecks.e97d.sound RFChecks.e97d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e97d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e97d.left 0)=factorCoefficients (BasisData.rf97).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e97d.target0=affineShift (SourceBasis.rf97).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf97).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(13510798882111488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf97).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(13510798882111488:ℤ)] (a-(83/256:ℝ))=(13510798882111488:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf97] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf97).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf97).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/48:ℝ)*evalZ (SourceBasis.rf97).denominator a
    simp only [SourceBasis.rf97]
    nlinarith [hh]
  · norm_num [BasisData.rf97,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf98_translation (a : ℝ) :
    (BasisData.rf98).eval (a-83/256)=(SourceBasis.rf98).eval a := by
  apply translated_rf_of_scaled (BasisData.rf98) (SourceBasis.rf98) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e98n.sound RFChecks.e98n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e98n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e98n.left 0)=integerCoefficients (BasisData.rf98).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e98n.target0=affineShift (SourceBasis.rf98).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf98).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf98).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(270215977642229760:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ))=(2213609288845146193920:ℝ) by simp [evalZ,horner]),(show evalZ [(270215977642229760:ℤ)] (a-(83/256:ℝ))=(270215977642229760:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf98] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf98).numerator.denominator = 270215977642229760 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf98).numerator) (a-(83/256:ℝ)) /
      (270215977642229760:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf98).numerator a
    simp only [SourceBasis.rf98]
    nlinarith [hh]
  · have hh := RFChecks.e98d.sound RFChecks.e98d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e98d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e98d.left 0)=factorCoefficients (BasisData.rf98).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e98d.target0=affineShift (SourceBasis.rf98).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf98).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf98).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ))=(6755399441055744:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf98] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf98).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf98).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf98).denominator a
    simp only [SourceBasis.rf98]
    nlinarith [hh]
  · norm_num [BasisData.rf98,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf99_translation (a : ℝ) :
    (BasisData.rf99).eval (a-83/256)=(SourceBasis.rf99).eval a := by
  apply translated_rf_of_scaled (BasisData.rf99) (SourceBasis.rf99) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e99n.sound RFChecks.e99n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e99n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e99n.left 0)=integerCoefficients (BasisData.rf99).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e99n.target0=affineShift (SourceBasis.rf99).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf99).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf99).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2161727821137838080:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2213609288845146193920:ℤ)] (a-(83/256:ℝ))=(2213609288845146193920:ℝ) by simp [evalZ,horner]),(show evalZ [(2161727821137838080:ℤ)] (a-(83/256:ℝ))=(2161727821137838080:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf99] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf99).numerator.denominator = 2161727821137838080 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf99).numerator) (a-(83/256:ℝ)) /
      (2161727821137838080:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf99).numerator a
    simp only [SourceBasis.rf99]
    nlinarith [hh]
  · have hh := RFChecks.e99d.sound RFChecks.e99d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e99d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e99d.left 0)=factorCoefficients (BasisData.rf99).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e99d.target0=affineShift (SourceBasis.rf99).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf99).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf99).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ))=(6755399441055744:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf99] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf99).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf99).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf99).denominator a
    simp only [SourceBasis.rf99]
    nlinarith [hh]
  · norm_num [BasisData.rf99,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf90_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations10 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf100_translation (a : ℝ) :
    (BasisData.rf100).eval (a-83/256)=(SourceBasis.rf100).eval a := by
  apply translated_rf_of_scaled (BasisData.rf100) (SourceBasis.rf100) (1/3:ℝ) (1/3:ℝ) a (83/256)
  · have hh := RFChecks.e100n.sound RFChecks.e100n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e100n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e100n.left 0)=integerCoefficients (BasisData.rf100).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e100n.target0=affineShift (SourceBasis.rf100).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf100).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(12884901888:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf100).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(50331648:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(12884901888:ℤ)] (a-(83/256:ℝ))=(12884901888:ℝ) by simp [evalZ,horner]),(show evalZ [(50331648:ℤ)] (a-(83/256:ℝ))=(50331648:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf100] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf100).numerator.denominator = 50331648 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf100).numerator) (a-(83/256:ℝ)) /
      (50331648:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf100).numerator a
    simp only [SourceBasis.rf100]
    nlinarith [hh]
  · have hh := RFChecks.e100d.sound RFChecks.e100d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e100d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e100d.left 0)=factorCoefficients (BasisData.rf100).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e100d.target0=affineShift (SourceBasis.rf100).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf100).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(196608:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf100).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(196608:ℤ)] (a-(83/256:ℝ))=(196608:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf100] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf100).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf100).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf100).denominator a
    simp only [SourceBasis.rf100]
    nlinarith [hh]
  · norm_num [BasisData.rf100,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf101_translation (a : ℝ) :
    (BasisData.rf101).eval (a-83/256)=(SourceBasis.rf101).eval a := by
  apply translated_rf_of_scaled (BasisData.rf101) (SourceBasis.rf101) (1/360:ℝ) (1/72:ℝ) a (83/256)
  · have hh := RFChecks.e101n.sound RFChecks.e101n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e101n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e101n.left 0)=integerCoefficients (BasisData.rf101).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e101n.target0=affineShift (SourceBasis.rf101).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf101).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(25940733853654056960:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf101).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(50665495807918080:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(25940733853654056960:ℤ)] (a-(83/256:ℝ))=(25940733853654056960:ℝ) by simp [evalZ,horner]),(show evalZ [(50665495807918080:ℤ)] (a-(83/256:ℝ))=(50665495807918080:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf101] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf101).numerator.denominator = 50665495807918080 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf101).numerator) (a-(83/256:ℝ)) /
      (50665495807918080:ℝ) = (1/360:ℝ)*evalZ (SourceBasis.rf101).numerator a
    simp only [SourceBasis.rf101]
    nlinarith [hh]
  · have hh := RFChecks.e101d.sound RFChecks.e101d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e101d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e101d.left 0)=factorCoefficients (BasisData.rf101).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e101d.target0=affineShift (SourceBasis.rf101).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf101).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf101).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ))=(20266198323167232:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf101] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf101).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf101).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/72:ℝ)*evalZ (SourceBasis.rf101).denominator a
    simp only [SourceBasis.rf101]
    nlinarith [hh]
  · norm_num [BasisData.rf101,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf102_translation (a : ℝ) :
    (BasisData.rf102).eval (a-83/256)=(SourceBasis.rf102).eval a := by
  apply translated_rf_of_scaled (BasisData.rf102) (SourceBasis.rf102) (1/360:ℝ) (1/72:ℝ) a (83/256)
  · have hh := RFChecks.e102n.sound RFChecks.e102n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e102n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e102n.left 0)=integerCoefficients (BasisData.rf102).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e102n.target0=affineShift (SourceBasis.rf102).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf102).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6640827866535438581760:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf102).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(6485183463413514240:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6640827866535438581760:ℤ)] (a-(83/256:ℝ))=(6640827866535438581760:ℝ) by simp [evalZ,horner]),(show evalZ [(6485183463413514240:ℤ)] (a-(83/256:ℝ))=(6485183463413514240:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf102] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf102).numerator.denominator = 6485183463413514240 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf102).numerator) (a-(83/256:ℝ)) /
      (6485183463413514240:ℝ) = (1/360:ℝ)*evalZ (SourceBasis.rf102).numerator a
    simp only [SourceBasis.rf102]
    nlinarith [hh]
  · have hh := RFChecks.e102d.sound RFChecks.e102d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e102d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e102d.left 0)=factorCoefficients (BasisData.rf102).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e102d.target0=affineShift (SourceBasis.rf102).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf102).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf102).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ))=(20266198323167232:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf102] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf102).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf102).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/72:ℝ)*evalZ (SourceBasis.rf102).denominator a
    simp only [SourceBasis.rf102]
    nlinarith [hh]
  · norm_num [BasisData.rf102,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf103_translation (a : ℝ) :
    (BasisData.rf103).eval (a-83/256)=(SourceBasis.rf103).eval a := by
  apply translated_rf_of_scaled (BasisData.rf103) (SourceBasis.rf103) (1/360:ℝ) (1/72:ℝ) a (83/256)
  · have hh := RFChecks.e103n.sound RFChecks.e103n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e103n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e103n.left 0)=integerCoefficients (BasisData.rf103).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e103n.target0=affineShift (SourceBasis.rf103).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf103).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6640827866535438581760:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf103).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(6485183463413514240:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6640827866535438581760:ℤ)] (a-(83/256:ℝ))=(6640827866535438581760:ℝ) by simp [evalZ,horner]),(show evalZ [(6485183463413514240:ℤ)] (a-(83/256:ℝ))=(6485183463413514240:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf103] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf103).numerator.denominator = 6485183463413514240 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf103).numerator) (a-(83/256:ℝ)) /
      (6485183463413514240:ℝ) = (1/360:ℝ)*evalZ (SourceBasis.rf103).numerator a
    simp only [SourceBasis.rf103]
    nlinarith [hh]
  · have hh := RFChecks.e103d.sound RFChecks.e103d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e103d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e103d.left 0)=factorCoefficients (BasisData.rf103).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e103d.target0=affineShift (SourceBasis.rf103).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf103).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf103).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ))=(20266198323167232:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf103] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf103).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf103).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/72:ℝ)*evalZ (SourceBasis.rf103).denominator a
    simp only [SourceBasis.rf103]
    nlinarith [hh]
  · norm_num [BasisData.rf103,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf104_translation (a : ℝ) :
    (BasisData.rf104).eval (a-83/256)=(SourceBasis.rf104).eval a := by
  apply translated_rf_of_scaled (BasisData.rf104) (SourceBasis.rf104) (1/9:ℝ) (1/9:ℝ) a (83/256)
  · have hh := RFChecks.e104n.sound RFChecks.e104n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e104n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e104n.left 0)=integerCoefficients (BasisData.rf104).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e104n.target0=affineShift (SourceBasis.rf104).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf104).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(38654705664:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf104).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(150994944:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(38654705664:ℤ)] (a-(83/256:ℝ))=(38654705664:ℝ) by simp [evalZ,horner]),(show evalZ [(150994944:ℤ)] (a-(83/256:ℝ))=(150994944:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf104] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf104).numerator.denominator = 150994944 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf104).numerator) (a-(83/256:ℝ)) /
      (150994944:ℝ) = (1/9:ℝ)*evalZ (SourceBasis.rf104).numerator a
    simp only [SourceBasis.rf104]
    nlinarith [hh]
  · have hh := RFChecks.e104d.sound RFChecks.e104d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e104d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e104d.left 0)=factorCoefficients (BasisData.rf104).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e104d.target0=affineShift (SourceBasis.rf104).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf104).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(589824:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf104).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(589824:ℤ)] (a-(83/256:ℝ))=(589824:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf104] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf104).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf104).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1/9:ℝ)*evalZ (SourceBasis.rf104).denominator a
    simp only [SourceBasis.rf104]
    nlinarith [hh]
  · norm_num [BasisData.rf104,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf105_translation (a : ℝ) :
    (BasisData.rf105).eval (a-83/256)=(SourceBasis.rf105).eval a := by
  apply translated_rf_of_scaled (BasisData.rf105) (SourceBasis.rf105) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e105n.sound RFChecks.e105n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e105n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e105n.left 0)=integerCoefficients (BasisData.rf105).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e105n.target0=affineShift (SourceBasis.rf105).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf105).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(131941395333120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf105).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(515396075520:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(131941395333120:ℤ)] (a-(83/256:ℝ))=(131941395333120:ℝ) by simp [evalZ,horner]),(show evalZ [(515396075520:ℤ)] (a-(83/256:ℝ))=(515396075520:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf105] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf105).numerator.denominator = 515396075520 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf105).numerator) (a-(83/256:ℝ)) /
      (515396075520:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf105).numerator a
    simp only [SourceBasis.rf105]
    nlinarith [hh]
  · have hh := RFChecks.e105d.sound RFChecks.e105d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e105d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e105d.left 0)=factorCoefficients (BasisData.rf105).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e105d.target0=affineShift (SourceBasis.rf105).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf105).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf105).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ))=(6755399441055744:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf105] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf105).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf105).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf105).denominator a
    simp only [SourceBasis.rf105]
    nlinarith [hh]
  · norm_num [BasisData.rf105,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf106_translation (a : ℝ) :
    (BasisData.rf106).eval (a-83/256)=(SourceBasis.rf106).eval a := by
  apply translated_rf_of_scaled (BasisData.rf106) (SourceBasis.rf106) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e106n.sound RFChecks.e106n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e106n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e106n.left 0)=integerCoefficients (BasisData.rf106).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e106n.target0=affineShift (SourceBasis.rf106).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf106).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33776997205278720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf106).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(65970697666560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33776997205278720:ℤ)] (a-(83/256:ℝ))=(33776997205278720:ℝ) by simp [evalZ,horner]),(show evalZ [(65970697666560:ℤ)] (a-(83/256:ℝ))=(65970697666560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf106] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf106).numerator.denominator = 65970697666560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf106).numerator) (a-(83/256:ℝ)) /
      (65970697666560:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf106).numerator a
    simp only [SourceBasis.rf106]
    nlinarith [hh]
  · have hh := RFChecks.e106d.sound RFChecks.e106d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e106d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e106d.left 0)=factorCoefficients (BasisData.rf106).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e106d.target0=affineShift (SourceBasis.rf106).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf106).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf106).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ))=(6755399441055744:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf106] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf106).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf106).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf106).denominator a
    simp only [SourceBasis.rf106]
    nlinarith [hh]
  · norm_num [BasisData.rf106,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf107_translation (a : ℝ) :
    (BasisData.rf107).eval (a-83/256)=(SourceBasis.rf107).eval a := by
  apply translated_rf_of_scaled (BasisData.rf107) (SourceBasis.rf107) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e107n.sound RFChecks.e107n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e107n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e107n.left 0)=integerCoefficients (BasisData.rf107).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e107n.target0=affineShift (SourceBasis.rf107).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf107).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33776997205278720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf107).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(32985348833280:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33776997205278720:ℤ)] (a-(83/256:ℝ))=(33776997205278720:ℝ) by simp [evalZ,horner]),(show evalZ [(32985348833280:ℤ)] (a-(83/256:ℝ))=(32985348833280:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf107] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf107).numerator.denominator = 32985348833280 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf107).numerator) (a-(83/256:ℝ)) /
      (32985348833280:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf107).numerator a
    simp only [SourceBasis.rf107]
    nlinarith [hh]
  · have hh := RFChecks.e107d.sound RFChecks.e107d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e107d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e107d.left 0)=factorCoefficients (BasisData.rf107).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e107d.target0=affineShift (SourceBasis.rf107).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf107).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf107).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ))=(6755399441055744:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf107] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf107).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf107).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf107).denominator a
    simp only [SourceBasis.rf107]
    nlinarith [hh]
  · norm_num [BasisData.rf107,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf108_translation (a : ℝ) :
    (BasisData.rf108).eval (a-83/256)=(SourceBasis.rf108).eval a := by
  apply translated_rf_of_scaled (BasisData.rf108) (SourceBasis.rf108) (1/240:ℝ) (1/48:ℝ) a (83/256)
  · have hh := RFChecks.e108n.sound RFChecks.e108n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e108n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e108n.left 0)=integerCoefficients (BasisData.rf108).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e108n.target0=affineShift (SourceBasis.rf108).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf108).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(17293822569102704640:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf108).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(67553994410557440:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(17293822569102704640:ℤ)] (a-(83/256:ℝ))=(17293822569102704640:ℝ) by simp [evalZ,horner]),(show evalZ [(67553994410557440:ℤ)] (a-(83/256:ℝ))=(67553994410557440:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf108] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf108).numerator.denominator = 67553994410557440 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf108).numerator) (a-(83/256:ℝ)) /
      (67553994410557440:ℝ) = (1/240:ℝ)*evalZ (SourceBasis.rf108).numerator a
    simp only [SourceBasis.rf108]
    nlinarith [hh]
  · have hh := RFChecks.e108d.sound RFChecks.e108d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e108d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e108d.left 0)=factorCoefficients (BasisData.rf108).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e108d.target0=affineShift (SourceBasis.rf108).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf108).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(13510798882111488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf108).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(13510798882111488:ℤ)] (a-(83/256:ℝ))=(13510798882111488:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf108] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf108).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf108).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/48:ℝ)*evalZ (SourceBasis.rf108).denominator a
    simp only [SourceBasis.rf108]
    nlinarith [hh]
  · norm_num [BasisData.rf108,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf109_translation (a : ℝ) :
    (BasisData.rf109).eval (a-83/256)=(SourceBasis.rf109).eval a := by
  apply translated_rf_of_scaled (BasisData.rf109) (SourceBasis.rf109) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e109n.sound RFChecks.e109n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e109n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e109n.left 0)=integerCoefficients (BasisData.rf109).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e109n.target0=affineShift (SourceBasis.rf109).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf109).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf109).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(8444249301319680:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ))=(8646911284551352320:ℝ) by simp [evalZ,horner]),(show evalZ [(8444249301319680:ℤ)] (a-(83/256:ℝ))=(8444249301319680:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf109] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf109).numerator.denominator = 8444249301319680 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf109).numerator) (a-(83/256:ℝ)) /
      (8444249301319680:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf109).numerator a
    simp only [SourceBasis.rf109]
    nlinarith [hh]
  · have hh := RFChecks.e109d.sound RFChecks.e109d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e109d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e109d.left 0)=factorCoefficients (BasisData.rf109).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e109d.target0=affineShift (SourceBasis.rf109).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf109).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf109).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ))=(6755399441055744:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf109] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf109).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf109).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf109).denominator a
    simp only [SourceBasis.rf109]
    nlinarith [hh]
  · norm_num [BasisData.rf109,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf100_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations11 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf110_translation (a : ℝ) :
    (BasisData.rf110).eval (a-83/256)=(SourceBasis.rf110).eval a := by
  apply translated_rf_of_scaled (BasisData.rf110) (SourceBasis.rf110) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e110n.sound RFChecks.e110n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e110n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e110n.left 0)=integerCoefficients (BasisData.rf110).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e110n.target0=affineShift (SourceBasis.rf110).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf110).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf110).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2111062325329920:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ))=(8646911284551352320:ℝ) by simp [evalZ,horner]),(show evalZ [(2111062325329920:ℤ)] (a-(83/256:ℝ))=(2111062325329920:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf110] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf110).numerator.denominator = 2111062325329920 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf110).numerator) (a-(83/256:ℝ)) /
      (2111062325329920:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf110).numerator a
    simp only [SourceBasis.rf110]
    nlinarith [hh]
  · have hh := RFChecks.e110d.sound RFChecks.e110d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e110d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e110d.left 0)=factorCoefficients (BasisData.rf110).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e110d.target0=affineShift (SourceBasis.rf110).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf110).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf110).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(6755399441055744:ℤ)] (a-(83/256:ℝ))=(6755399441055744:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf110] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf110).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf110).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf110).denominator a
    simp only [SourceBasis.rf110]
    nlinarith [hh]
  · norm_num [BasisData.rf110,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf111_translation (a : ℝ) :
    (BasisData.rf111).eval (a-83/256)=(SourceBasis.rf111).eval a := by
  apply translated_rf_of_scaled (BasisData.rf111) (SourceBasis.rf111) (1/3:ℝ) (1/3:ℝ) a (83/256)
  · have hh := RFChecks.e111n.sound RFChecks.e111n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e111n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e111n.left 0)=integerCoefficients (BasisData.rf111).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e111n.target0=affineShift (SourceBasis.rf111).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf111).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(50331648:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf111).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(98304:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(50331648:ℤ)] (a-(83/256:ℝ))=(50331648:ℝ) by simp [evalZ,horner]),(show evalZ [(98304:ℤ)] (a-(83/256:ℝ))=(98304:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf111] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf111).numerator.denominator = 98304 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf111).numerator) (a-(83/256:ℝ)) /
      (98304:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf111).numerator a
    simp only [SourceBasis.rf111]
    nlinarith [hh]
  · have hh := RFChecks.e111d.sound RFChecks.e111d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e111d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e111d.left 0)=factorCoefficients (BasisData.rf111).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e111d.target0=affineShift (SourceBasis.rf111).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf111).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(196608:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf111).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(196608:ℤ)] (a-(83/256:ℝ))=(196608:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf111] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf111).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf111).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf111).denominator a
    simp only [SourceBasis.rf111]
    nlinarith [hh]
  · norm_num [BasisData.rf111,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf112_translation (a : ℝ) :
    (BasisData.rf112).eval (a-83/256)=(SourceBasis.rf112).eval a := by
  apply translated_rf_of_scaled (BasisData.rf112) (SourceBasis.rf112) (1/360:ℝ) (1/72:ℝ) a (83/256)
  · have hh := RFChecks.e112n.sound RFChecks.e112n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e112n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e112n.left 0)=integerCoefficients (BasisData.rf112).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e112n.target0=affineShift (SourceBasis.rf112).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf112).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(101330991615836160:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf112).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(395824185999360:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(101330991615836160:ℤ)] (a-(83/256:ℝ))=(101330991615836160:ℝ) by simp [evalZ,horner]),(show evalZ [(395824185999360:ℤ)] (a-(83/256:ℝ))=(395824185999360:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf112] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf112).numerator.denominator = 395824185999360 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf112).numerator) (a-(83/256:ℝ)) /
      (395824185999360:ℝ) = (1/360:ℝ)*evalZ (SourceBasis.rf112).numerator a
    simp only [SourceBasis.rf112]
    nlinarith [hh]
  · have hh := RFChecks.e112d.sound RFChecks.e112d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e112d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e112d.left 0)=factorCoefficients (BasisData.rf112).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e112d.target0=affineShift (SourceBasis.rf112).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf112).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf112).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ))=(20266198323167232:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf112] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf112).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf112).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/72:ℝ)*evalZ (SourceBasis.rf112).denominator a
    simp only [SourceBasis.rf112]
    nlinarith [hh]
  · norm_num [BasisData.rf112,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf113_translation (a : ℝ) :
    (BasisData.rf113).eval (a-83/256)=(SourceBasis.rf113).eval a := by
  apply translated_rf_of_scaled (BasisData.rf113) (SourceBasis.rf113) (1/360:ℝ) (1/72:ℝ) a (83/256)
  · have hh := RFChecks.e113n.sound RFChecks.e113n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e113n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e113n.left 0)=integerCoefficients (BasisData.rf113).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e113n.target0=affineShift (SourceBasis.rf113).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf113).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(25940733853654056960:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf113).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(50665495807918080:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(25940733853654056960:ℤ)] (a-(83/256:ℝ))=(25940733853654056960:ℝ) by simp [evalZ,horner]),(show evalZ [(50665495807918080:ℤ)] (a-(83/256:ℝ))=(50665495807918080:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf113] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf113).numerator.denominator = 50665495807918080 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf113).numerator) (a-(83/256:ℝ)) /
      (50665495807918080:ℝ) = (1/360:ℝ)*evalZ (SourceBasis.rf113).numerator a
    simp only [SourceBasis.rf113]
    nlinarith [hh]
  · have hh := RFChecks.e113d.sound RFChecks.e113d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e113d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e113d.left 0)=factorCoefficients (BasisData.rf113).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e113d.target0=affineShift (SourceBasis.rf113).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf113).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf113).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ))=(20266198323167232:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf113] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf113).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf113).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/72:ℝ)*evalZ (SourceBasis.rf113).denominator a
    simp only [SourceBasis.rf113]
    nlinarith [hh]
  · norm_num [BasisData.rf113,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf114_translation (a : ℝ) :
    (BasisData.rf114).eval (a-83/256)=(SourceBasis.rf114).eval a := by
  apply translated_rf_of_scaled (BasisData.rf114) (SourceBasis.rf114) (1/360:ℝ) (1/72:ℝ) a (83/256)
  · have hh := RFChecks.e114n.sound RFChecks.e114n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e114n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e114n.left 0)=integerCoefficients (BasisData.rf114).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e114n.target0=affineShift (SourceBasis.rf114).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf114).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(25940733853654056960:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf114).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(12666373951979520:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(25940733853654056960:ℤ)] (a-(83/256:ℝ))=(25940733853654056960:ℝ) by simp [evalZ,horner]),(show evalZ [(12666373951979520:ℤ)] (a-(83/256:ℝ))=(12666373951979520:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf114] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf114).numerator.denominator = 12666373951979520 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf114).numerator) (a-(83/256:ℝ)) /
      (12666373951979520:ℝ) = (1/360:ℝ)*evalZ (SourceBasis.rf114).numerator a
    simp only [SourceBasis.rf114]
    nlinarith [hh]
  · have hh := RFChecks.e114d.sound RFChecks.e114d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e114d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e114d.left 0)=factorCoefficients (BasisData.rf114).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e114d.target0=affineShift (SourceBasis.rf114).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf114).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf114).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(20266198323167232:ℤ)] (a-(83/256:ℝ))=(20266198323167232:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf114] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf114).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf114).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/72:ℝ)*evalZ (SourceBasis.rf114).denominator a
    simp only [SourceBasis.rf114]
    nlinarith [hh]
  · norm_num [BasisData.rf114,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf115_translation (a : ℝ) :
    (BasisData.rf115).eval (a-83/256)=(SourceBasis.rf115).eval a := by
  apply translated_rf_of_scaled (BasisData.rf115) (SourceBasis.rf115) (1/9:ℝ) (1/9:ℝ) a (83/256)
  · have hh := RFChecks.e115n.sound RFChecks.e115n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e115n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e115n.left 0)=integerCoefficients (BasisData.rf115).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e115n.target0=affineShift (SourceBasis.rf115).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf115).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(150994944:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf115).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(294912:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(150994944:ℤ)] (a-(83/256:ℝ))=(150994944:ℝ) by simp [evalZ,horner]),(show evalZ [(294912:ℤ)] (a-(83/256:ℝ))=(294912:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf115] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf115).numerator.denominator = 294912 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf115).numerator) (a-(83/256:ℝ)) /
      (294912:ℝ) = (1/9:ℝ)*evalZ (SourceBasis.rf115).numerator a
    simp only [SourceBasis.rf115]
    nlinarith [hh]
  · have hh := RFChecks.e115d.sound RFChecks.e115d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e115d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e115d.left 0)=factorCoefficients (BasisData.rf115).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e115d.target0=affineShift (SourceBasis.rf115).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf115).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(589824:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf115).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(589824:ℤ)] (a-(83/256:ℝ))=(589824:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf115] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf115).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf115).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1/9:ℝ)*evalZ (SourceBasis.rf115).denominator a
    simp only [SourceBasis.rf115]
    nlinarith [hh]
  · norm_num [BasisData.rf115,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf116_translation (a : ℝ) :
    (BasisData.rf116).eval (a-83/256)=(SourceBasis.rf116).eval a := by
  apply translated_rf_of_scaled (BasisData.rf116) (SourceBasis.rf116) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e116n.sound RFChecks.e116n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e116n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e116n.left 0)=integerCoefficients (BasisData.rf116).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e116n.target0=affineShift (SourceBasis.rf116).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf116).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(21990232555520:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf116).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(85899345920:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(21990232555520:ℤ)] (a-(83/256:ℝ))=(21990232555520:ℝ) by simp [evalZ,horner]),(show evalZ [(85899345920:ℤ)] (a-(83/256:ℝ))=(85899345920:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf116] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf116).numerator.denominator = 85899345920 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf116).numerator) (a-(83/256:ℝ)) /
      (85899345920:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf116).numerator a
    simp only [SourceBasis.rf116]
    nlinarith [hh]
  · have hh := RFChecks.e116d.sound RFChecks.e116d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e116d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e116d.left 0)=factorCoefficients (BasisData.rf116).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e116d.target0=affineShift (SourceBasis.rf116).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf116).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4398046511104:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf116).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4398046511104:ℤ)] (a-(83/256:ℝ))=(4398046511104:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf116] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf116).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf116).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf116).denominator a
    simp only [SourceBasis.rf116]
    nlinarith [hh]
  · norm_num [BasisData.rf116,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf117_translation (a : ℝ) :
    (BasisData.rf117).eval (a-83/256)=(SourceBasis.rf117).eval a := by
  apply translated_rf_of_scaled (BasisData.rf117) (SourceBasis.rf117) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e117n.sound RFChecks.e117n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e117n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e117n.left 0)=integerCoefficients (BasisData.rf117).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e117n.target0=affineShift (SourceBasis.rf117).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf117).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(5629499534213120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf117).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(10995116277760:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(5629499534213120:ℤ)] (a-(83/256:ℝ))=(5629499534213120:ℝ) by simp [evalZ,horner]),(show evalZ [(10995116277760:ℤ)] (a-(83/256:ℝ))=(10995116277760:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf117] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf117).numerator.denominator = 10995116277760 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf117).numerator) (a-(83/256:ℝ)) /
      (10995116277760:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf117).numerator a
    simp only [SourceBasis.rf117]
    nlinarith [hh]
  · have hh := RFChecks.e117d.sound RFChecks.e117d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e117d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e117d.left 0)=factorCoefficients (BasisData.rf117).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e117d.target0=affineShift (SourceBasis.rf117).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf117).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4398046511104:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf117).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4398046511104:ℤ)] (a-(83/256:ℝ))=(4398046511104:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf117] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf117).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf117).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf117).denominator a
    simp only [SourceBasis.rf117]
    nlinarith [hh]
  · norm_num [BasisData.rf117,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf118_translation (a : ℝ) :
    (BasisData.rf118).eval (a-83/256)=(SourceBasis.rf118).eval a := by
  apply translated_rf_of_scaled (BasisData.rf118) (SourceBasis.rf118) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e118n.sound RFChecks.e118n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e118n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e118n.left 0)=integerCoefficients (BasisData.rf118).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e118n.target0=affineShift (SourceBasis.rf118).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf118).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(5629499534213120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf118).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1374389534720:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(5629499534213120:ℤ)] (a-(83/256:ℝ))=(5629499534213120:ℝ) by simp [evalZ,horner]),(show evalZ [(1374389534720:ℤ)] (a-(83/256:ℝ))=(1374389534720:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf118] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf118).numerator.denominator = 1374389534720 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf118).numerator) (a-(83/256:ℝ)) /
      (1374389534720:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf118).numerator a
    simp only [SourceBasis.rf118]
    nlinarith [hh]
  · have hh := RFChecks.e118d.sound RFChecks.e118d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e118d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e118d.left 0)=factorCoefficients (BasisData.rf118).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e118d.target0=affineShift (SourceBasis.rf118).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf118).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4398046511104:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf118).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4398046511104:ℤ)] (a-(83/256:ℝ))=(4398046511104:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf118] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf118).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf118).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf118).denominator a
    simp only [SourceBasis.rf118]
    nlinarith [hh]
  · norm_num [BasisData.rf118,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf119_translation (a : ℝ) :
    (BasisData.rf119).eval (a-83/256)=(SourceBasis.rf119).eval a := by
  apply translated_rf_of_scaled (BasisData.rf119) (SourceBasis.rf119) (1/40:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e119n.sound RFChecks.e119n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e119n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e119n.left 0)=integerCoefficients (BasisData.rf119).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e119n.target0=affineShift (SourceBasis.rf119).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf119).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2882303761517117440:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf119).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(11258999068426240:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2882303761517117440:ℤ)] (a-(83/256:ℝ))=(2882303761517117440:ℝ) by simp [evalZ,horner]),(show evalZ [(11258999068426240:ℤ)] (a-(83/256:ℝ))=(11258999068426240:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf119] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf119).numerator.denominator = 11258999068426240 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf119).numerator) (a-(83/256:ℝ)) /
      (11258999068426240:ℝ) = (1/40:ℝ)*evalZ (SourceBasis.rf119).numerator a
    simp only [SourceBasis.rf119]
    nlinarith [hh]
  · have hh := RFChecks.e119d.sound RFChecks.e119d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e119d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e119d.left 0)=factorCoefficients (BasisData.rf119).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e119d.target0=affineShift (SourceBasis.rf119).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf119).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf119).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ))=(8796093022208:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf119] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf119).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf119).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf119).denominator a
    simp only [SourceBasis.rf119]
    nlinarith [hh]
  · norm_num [BasisData.rf119,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf110_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations12 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf120_translation (a : ℝ) :
    (BasisData.rf120).eval (a-83/256)=(SourceBasis.rf120).eval a := by
  apply translated_rf_of_scaled (BasisData.rf120) (SourceBasis.rf120) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e120n.sound RFChecks.e120n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e120n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e120n.left 0)=integerCoefficients (BasisData.rf120).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e120n.target0=affineShift (SourceBasis.rf120).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf120).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf120).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(351843720888320:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ))=(1441151880758558720:ℝ) by simp [evalZ,horner]),(show evalZ [(351843720888320:ℤ)] (a-(83/256:ℝ))=(351843720888320:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf120] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf120).numerator.denominator = 351843720888320 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf120).numerator) (a-(83/256:ℝ)) /
      (351843720888320:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf120).numerator a
    simp only [SourceBasis.rf120]
    nlinarith [hh]
  · have hh := RFChecks.e120d.sound RFChecks.e120d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e120d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e120d.left 0)=factorCoefficients (BasisData.rf120).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e120d.target0=affineShift (SourceBasis.rf120).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf120).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4398046511104:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf120).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4398046511104:ℤ)] (a-(83/256:ℝ))=(4398046511104:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf120] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf120).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf120).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf120).denominator a
    simp only [SourceBasis.rf120]
    nlinarith [hh]
  · norm_num [BasisData.rf120,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf121_translation (a : ℝ) :
    (BasisData.rf121).eval (a-83/256)=(SourceBasis.rf121).eval a := by
  apply translated_rf_of_scaled (BasisData.rf121) (SourceBasis.rf121) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e121n.sound RFChecks.e121n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e121n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e121n.left 0)=integerCoefficients (BasisData.rf121).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e121n.target0=affineShift (SourceBasis.rf121).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf121).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf121).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1407374883553280:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ))=(1441151880758558720:ℝ) by simp [evalZ,horner]),(show evalZ [(1407374883553280:ℤ)] (a-(83/256:ℝ))=(1407374883553280:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf121] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf121).numerator.denominator = 1407374883553280 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf121).numerator) (a-(83/256:ℝ)) /
      (1407374883553280:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf121).numerator a
    simp only [SourceBasis.rf121]
    nlinarith [hh]
  · have hh := RFChecks.e121d.sound RFChecks.e121d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e121d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e121d.left 0)=factorCoefficients (BasisData.rf121).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e121d.target0=affineShift (SourceBasis.rf121).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf121).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4398046511104:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf121).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4398046511104:ℤ)] (a-(83/256:ℝ))=(4398046511104:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf121] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf121).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf121).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf121).denominator a
    simp only [SourceBasis.rf121]
    nlinarith [hh]
  · norm_num [BasisData.rf121,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf122_translation (a : ℝ) :
    (BasisData.rf122).eval (a-83/256)=(SourceBasis.rf122).eval a := by
  apply translated_rf_of_scaled (BasisData.rf122) (SourceBasis.rf122) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e122n.sound RFChecks.e122n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e122n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e122n.left 0)=integerCoefficients (BasisData.rf122).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e122n.target0=affineShift (SourceBasis.rf122).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf122).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4294967296:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf122).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(8388608:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),(show evalZ [(8388608:ℤ)] (a-(83/256:ℝ))=(8388608:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf122] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf122).numerator.denominator = 8388608 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf122).numerator) (a-(83/256:ℝ)) /
      (8388608:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf122).numerator a
    simp only [SourceBasis.rf122]
    nlinarith [hh]
  · have hh := RFChecks.e122d.sound RFChecks.e122d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e122d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e122d.left 0)=factorCoefficients (BasisData.rf122).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e122d.target0=affineShift (SourceBasis.rf122).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf122).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(65536:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf122).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf122] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf122).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf122).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf122).denominator a
    simp only [SourceBasis.rf122]
    nlinarith [hh]
  · norm_num [BasisData.rf122,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf123_translation (a : ℝ) :
    (BasisData.rf123).eval (a-83/256)=(SourceBasis.rf123).eval a := by
  apply translated_rf_of_scaled (BasisData.rf123) (SourceBasis.rf123) (1/60:ℝ) (1/12:ℝ) a (83/256)
  · have hh := RFChecks.e123n.sound RFChecks.e123n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e123n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e123n.left 0)=integerCoefficients (BasisData.rf123).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e123n.target0=affineShift (SourceBasis.rf123).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf123).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf123).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(8444249301319680:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ))=(4323455642275676160:ℝ) by simp [evalZ,horner]),(show evalZ [(8444249301319680:ℤ)] (a-(83/256:ℝ))=(8444249301319680:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf123] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf123).numerator.denominator = 8444249301319680 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf123).numerator) (a-(83/256:ℝ)) /
      (8444249301319680:ℝ) = (1/60:ℝ)*evalZ (SourceBasis.rf123).numerator a
    simp only [SourceBasis.rf123]
    nlinarith [hh]
  · have hh := RFChecks.e123d.sound RFChecks.e123d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e123d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e123d.left 0)=factorCoefficients (BasisData.rf123).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e123d.target0=affineShift (SourceBasis.rf123).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf123).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(13194139533312:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf123).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(13194139533312:ℤ)] (a-(83/256:ℝ))=(13194139533312:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf123] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf123).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf123).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/12:ℝ)*evalZ (SourceBasis.rf123).denominator a
    simp only [SourceBasis.rf123]
    nlinarith [hh]
  · norm_num [BasisData.rf123,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf124_translation (a : ℝ) :
    (BasisData.rf124).eval (a-83/256)=(SourceBasis.rf124).eval a := by
  apply translated_rf_of_scaled (BasisData.rf124) (SourceBasis.rf124) (1/60:ℝ) (1/12:ℝ) a (83/256)
  · have hh := RFChecks.e124n.sound RFChecks.e124n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e124n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e124n.left 0)=integerCoefficients (BasisData.rf124).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e124n.target0=affineShift (SourceBasis.rf124).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf124).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1106804644422573096960:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf124).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1080863910568919040:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1106804644422573096960:ℤ)] (a-(83/256:ℝ))=(1106804644422573096960:ℝ) by simp [evalZ,horner]),(show evalZ [(1080863910568919040:ℤ)] (a-(83/256:ℝ))=(1080863910568919040:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf124] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf124).numerator.denominator = 1080863910568919040 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf124).numerator) (a-(83/256:ℝ)) /
      (1080863910568919040:ℝ) = (1/60:ℝ)*evalZ (SourceBasis.rf124).numerator a
    simp only [SourceBasis.rf124]
    nlinarith [hh]
  · have hh := RFChecks.e124d.sound RFChecks.e124d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e124d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e124d.left 0)=factorCoefficients (BasisData.rf124).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e124d.target0=affineShift (SourceBasis.rf124).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf124).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(13194139533312:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf124).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(13194139533312:ℤ)] (a-(83/256:ℝ))=(13194139533312:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf124] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf124).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf124).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/12:ℝ)*evalZ (SourceBasis.rf124).denominator a
    simp only [SourceBasis.rf124]
    nlinarith [hh]
  · norm_num [BasisData.rf124,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf125_translation (a : ℝ) :
    (BasisData.rf125).eval (a-83/256)=(SourceBasis.rf125).eval a := by
  apply translated_rf_of_scaled (BasisData.rf125) (SourceBasis.rf125) (1/60:ℝ) (1/12:ℝ) a (83/256)
  · have hh := RFChecks.e125n.sound RFChecks.e125n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e125n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e125n.left 0)=integerCoefficients (BasisData.rf125).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e125n.target0=affineShift (SourceBasis.rf125).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf125).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf125).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2111062325329920:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ))=(4323455642275676160:ℝ) by simp [evalZ,horner]),(show evalZ [(2111062325329920:ℤ)] (a-(83/256:ℝ))=(2111062325329920:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf125] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf125).numerator.denominator = 2111062325329920 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf125).numerator) (a-(83/256:ℝ)) /
      (2111062325329920:ℝ) = (1/60:ℝ)*evalZ (SourceBasis.rf125).numerator a
    simp only [SourceBasis.rf125]
    nlinarith [hh]
  · have hh := RFChecks.e125d.sound RFChecks.e125d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e125d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e125d.left 0)=factorCoefficients (BasisData.rf125).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e125d.target0=affineShift (SourceBasis.rf125).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf125).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(13194139533312:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf125).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(13194139533312:ℤ)] (a-(83/256:ℝ))=(13194139533312:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf125] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf125).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf125).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/12:ℝ)*evalZ (SourceBasis.rf125).denominator a
    simp only [SourceBasis.rf125]
    nlinarith [hh]
  · norm_num [BasisData.rf125,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf126_translation (a : ℝ) :
    (BasisData.rf126).eval (a-83/256)=(SourceBasis.rf126).eval a := by
  apply translated_rf_of_scaled (BasisData.rf126) (SourceBasis.rf126) (1/3:ℝ) (1/3:ℝ) a (83/256)
  · have hh := RFChecks.e126n.sound RFChecks.e126n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e126n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e126n.left 0)=integerCoefficients (BasisData.rf126).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e126n.target0=affineShift (SourceBasis.rf126).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf126).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(12884901888:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf126).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(50331648:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(12884901888:ℤ)] (a-(83/256:ℝ))=(12884901888:ℝ) by simp [evalZ,horner]),(show evalZ [(50331648:ℤ)] (a-(83/256:ℝ))=(50331648:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf126] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf126).numerator.denominator = 50331648 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf126).numerator) (a-(83/256:ℝ)) /
      (50331648:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf126).numerator a
    simp only [SourceBasis.rf126]
    nlinarith [hh]
  · have hh := RFChecks.e126d.sound RFChecks.e126d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e126d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e126d.left 0)=factorCoefficients (BasisData.rf126).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e126d.target0=affineShift (SourceBasis.rf126).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf126).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(196608:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf126).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(196608:ℤ)] (a-(83/256:ℝ))=(196608:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf126] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf126).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf126).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf126).denominator a
    simp only [SourceBasis.rf126]
    nlinarith [hh]
  · norm_num [BasisData.rf126,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf127_translation (a : ℝ) :
    (BasisData.rf127).eval (a-83/256)=(SourceBasis.rf127).eval a := by
  apply translated_rf_of_scaled (BasisData.rf127) (SourceBasis.rf127) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e127n.sound RFChecks.e127n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e127n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e127n.left 0)=integerCoefficients (BasisData.rf127).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e127n.target0=affineShift (SourceBasis.rf127).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf127).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(5629499534213120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf127).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(21990232555520:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(5629499534213120:ℤ)] (a-(83/256:ℝ))=(5629499534213120:ℝ) by simp [evalZ,horner]),(show evalZ [(21990232555520:ℤ)] (a-(83/256:ℝ))=(21990232555520:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf127] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf127).numerator.denominator = 21990232555520 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf127).numerator) (a-(83/256:ℝ)) /
      (21990232555520:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf127).numerator a
    simp only [SourceBasis.rf127]
    nlinarith [hh]
  · have hh := RFChecks.e127d.sound RFChecks.e127d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e127d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e127d.left 0)=factorCoefficients (BasisData.rf127).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e127d.target0=affineShift (SourceBasis.rf127).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf127).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf127).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ))=(1125899906842624:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf127] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf127).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf127).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf127).denominator a
    simp only [SourceBasis.rf127]
    nlinarith [hh]
  · norm_num [BasisData.rf127,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf128_translation (a : ℝ) :
    (BasisData.rf128).eval (a-83/256)=(SourceBasis.rf128).eval a := by
  apply translated_rf_of_scaled (BasisData.rf128) (SourceBasis.rf128) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e128n.sound RFChecks.e128n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e128n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e128n.left 0)=integerCoefficients (BasisData.rf128).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e128n.target0=affineShift (SourceBasis.rf128).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf128).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf128).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2814749767106560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ))=(1441151880758558720:ℝ) by simp [evalZ,horner]),(show evalZ [(2814749767106560:ℤ)] (a-(83/256:ℝ))=(2814749767106560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf128] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf128).numerator.denominator = 2814749767106560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf128).numerator) (a-(83/256:ℝ)) /
      (2814749767106560:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf128).numerator a
    simp only [SourceBasis.rf128]
    nlinarith [hh]
  · have hh := RFChecks.e128d.sound RFChecks.e128d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e128d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e128d.left 0)=factorCoefficients (BasisData.rf128).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e128d.target0=affineShift (SourceBasis.rf128).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf128).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf128).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ))=(1125899906842624:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf128] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf128).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf128).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf128).denominator a
    simp only [SourceBasis.rf128]
    nlinarith [hh]
  · norm_num [BasisData.rf128,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf129_translation (a : ℝ) :
    (BasisData.rf129).eval (a-83/256)=(SourceBasis.rf129).eval a := by
  apply translated_rf_of_scaled (BasisData.rf129) (SourceBasis.rf129) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e129n.sound RFChecks.e129n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e129n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e129n.left 0)=integerCoefficients (BasisData.rf129).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e129n.target0=affineShift (SourceBasis.rf129).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf129).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf129).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(351843720888320:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ))=(1441151880758558720:ℝ) by simp [evalZ,horner]),(show evalZ [(351843720888320:ℤ)] (a-(83/256:ℝ))=(351843720888320:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf129] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf129).numerator.denominator = 351843720888320 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf129).numerator) (a-(83/256:ℝ)) /
      (351843720888320:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf129).numerator a
    simp only [SourceBasis.rf129]
    nlinarith [hh]
  · have hh := RFChecks.e129d.sound RFChecks.e129d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e129d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e129d.left 0)=factorCoefficients (BasisData.rf129).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e129d.target0=affineShift (SourceBasis.rf129).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf129).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf129).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ))=(1125899906842624:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf129] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf129).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf129).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf129).denominator a
    simp only [SourceBasis.rf129]
    nlinarith [hh]
  · norm_num [BasisData.rf129,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf120_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations13 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf130_translation (a : ℝ) :
    (BasisData.rf130).eval (a-83/256)=(SourceBasis.rf130).eval a := by
  apply translated_rf_of_scaled (BasisData.rf130) (SourceBasis.rf130) (1/40:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e130n.sound RFChecks.e130n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e130n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e130n.left 0)=integerCoefficients (BasisData.rf130).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e130n.target0=affineShift (SourceBasis.rf130).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf130).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(737869762948382064640:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf130).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2882303761517117440:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(737869762948382064640:ℤ)] (a-(83/256:ℝ))=(737869762948382064640:ℝ) by simp [evalZ,horner]),(show evalZ [(2882303761517117440:ℤ)] (a-(83/256:ℝ))=(2882303761517117440:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf130] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf130).numerator.denominator = 2882303761517117440 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf130).numerator) (a-(83/256:ℝ)) /
      (2882303761517117440:ℝ) = (1/40:ℝ)*evalZ (SourceBasis.rf130).numerator a
    simp only [SourceBasis.rf130]
    nlinarith [hh]
  · have hh := RFChecks.e130d.sound RFChecks.e130d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e130d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e130d.left 0)=factorCoefficients (BasisData.rf130).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e130d.target0=affineShift (SourceBasis.rf130).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf130).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf130).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf130] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf130).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf130).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf130).denominator a
    simp only [SourceBasis.rf130]
    nlinarith [hh]
  · norm_num [BasisData.rf130,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf131_translation (a : ℝ) :
    (BasisData.rf131).eval (a-83/256)=(SourceBasis.rf131).eval a := by
  apply translated_rf_of_scaled (BasisData.rf131) (SourceBasis.rf131) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e131n.sound RFChecks.e131n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e131n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e131n.left 0)=integerCoefficients (BasisData.rf131).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e131n.target0=affineShift (SourceBasis.rf131).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf131).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(368934881474191032320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf131).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(90071992547409920:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(368934881474191032320:ℤ)] (a-(83/256:ℝ))=(368934881474191032320:ℝ) by simp [evalZ,horner]),(show evalZ [(90071992547409920:ℤ)] (a-(83/256:ℝ))=(90071992547409920:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf131] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf131).numerator.denominator = 90071992547409920 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf131).numerator) (a-(83/256:ℝ)) /
      (90071992547409920:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf131).numerator a
    simp only [SourceBasis.rf131]
    nlinarith [hh]
  · have hh := RFChecks.e131d.sound RFChecks.e131d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e131d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e131d.left 0)=factorCoefficients (BasisData.rf131).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e131d.target0=affineShift (SourceBasis.rf131).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf131).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf131).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ))=(1125899906842624:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf131] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf131).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf131).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf131).denominator a
    simp only [SourceBasis.rf131]
    nlinarith [hh]
  · norm_num [BasisData.rf131,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf132_translation (a : ℝ) :
    (BasisData.rf132).eval (a-83/256)=(SourceBasis.rf132).eval a := by
  apply translated_rf_of_scaled (BasisData.rf132) (SourceBasis.rf132) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e132n.sound RFChecks.e132n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e132n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e132n.left 0)=integerCoefficients (BasisData.rf132).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e132n.target0=affineShift (SourceBasis.rf132).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf132).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(368934881474191032320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf132).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(360287970189639680:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(368934881474191032320:ℤ)] (a-(83/256:ℝ))=(368934881474191032320:ℝ) by simp [evalZ,horner]),(show evalZ [(360287970189639680:ℤ)] (a-(83/256:ℝ))=(360287970189639680:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf132] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf132).numerator.denominator = 360287970189639680 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf132).numerator) (a-(83/256:ℝ)) /
      (360287970189639680:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf132).numerator a
    simp only [SourceBasis.rf132]
    nlinarith [hh]
  · have hh := RFChecks.e132d.sound RFChecks.e132d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e132d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e132d.left 0)=factorCoefficients (BasisData.rf132).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e132d.target0=affineShift (SourceBasis.rf132).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf132).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf132).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ))=(1125899906842624:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf132] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf132).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf132).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf132).denominator a
    simp only [SourceBasis.rf132]
    nlinarith [hh]
  · norm_num [BasisData.rf132,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf133_translation (a : ℝ) :
    (BasisData.rf133).eval (a-83/256)=(SourceBasis.rf133).eval a := by
  apply translated_rf_of_scaled (BasisData.rf133) (SourceBasis.rf133) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e133n.sound RFChecks.e133n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e133n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e133n.left 0)=integerCoefficients (BasisData.rf133).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e133n.target0=affineShift (SourceBasis.rf133).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf133).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4294967296:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf133).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(8388608:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),(show evalZ [(8388608:ℤ)] (a-(83/256:ℝ))=(8388608:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf133] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf133).numerator.denominator = 8388608 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf133).numerator) (a-(83/256:ℝ)) /
      (8388608:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf133).numerator a
    simp only [SourceBasis.rf133]
    nlinarith [hh]
  · have hh := RFChecks.e133d.sound RFChecks.e133d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e133d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e133d.left 0)=factorCoefficients (BasisData.rf133).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e133d.target0=affineShift (SourceBasis.rf133).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf133).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(65536:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf133).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf133] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf133).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf133).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf133).denominator a
    simp only [SourceBasis.rf133]
    nlinarith [hh]
  · norm_num [BasisData.rf133,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf134_translation (a : ℝ) :
    (BasisData.rf134).eval (a-83/256)=(SourceBasis.rf134).eval a := by
  apply translated_rf_of_scaled (BasisData.rf134) (SourceBasis.rf134) (1/60:ℝ) (1/12:ℝ) a (83/256)
  · have hh := RFChecks.e134n.sound RFChecks.e134n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e134n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e134n.left 0)=integerCoefficients (BasisData.rf134).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e134n.target0=affineShift (SourceBasis.rf134).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf134).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf134).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(16888498602639360:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ))=(4323455642275676160:ℝ) by simp [evalZ,horner]),(show evalZ [(16888498602639360:ℤ)] (a-(83/256:ℝ))=(16888498602639360:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf134] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf134).numerator.denominator = 16888498602639360 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf134).numerator) (a-(83/256:ℝ)) /
      (16888498602639360:ℝ) = (1/60:ℝ)*evalZ (SourceBasis.rf134).numerator a
    simp only [SourceBasis.rf134]
    nlinarith [hh]
  · have hh := RFChecks.e134d.sound RFChecks.e134d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e134d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e134d.left 0)=factorCoefficients (BasisData.rf134).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e134d.target0=affineShift (SourceBasis.rf134).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf134).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf134).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ))=(3377699720527872:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf134] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf134).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf134).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/12:ℝ)*evalZ (SourceBasis.rf134).denominator a
    simp only [SourceBasis.rf134]
    nlinarith [hh]
  · norm_num [BasisData.rf134,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf135_translation (a : ℝ) :
    (BasisData.rf135).eval (a-83/256)=(SourceBasis.rf135).eval a := by
  apply translated_rf_of_scaled (BasisData.rf135) (SourceBasis.rf135) (1/60:ℝ) (1/12:ℝ) a (83/256)
  · have hh := RFChecks.e135n.sound RFChecks.e135n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e135n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e135n.left 0)=integerCoefficients (BasisData.rf135).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e135n.target0=affineShift (SourceBasis.rf135).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf135).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1106804644422573096960:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf135).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2161727821137838080:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1106804644422573096960:ℤ)] (a-(83/256:ℝ))=(1106804644422573096960:ℝ) by simp [evalZ,horner]),(show evalZ [(2161727821137838080:ℤ)] (a-(83/256:ℝ))=(2161727821137838080:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf135] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf135).numerator.denominator = 2161727821137838080 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf135).numerator) (a-(83/256:ℝ)) /
      (2161727821137838080:ℝ) = (1/60:ℝ)*evalZ (SourceBasis.rf135).numerator a
    simp only [SourceBasis.rf135]
    nlinarith [hh]
  · have hh := RFChecks.e135d.sound RFChecks.e135d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e135d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e135d.left 0)=factorCoefficients (BasisData.rf135).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e135d.target0=affineShift (SourceBasis.rf135).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf135).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf135).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ))=(3377699720527872:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf135] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf135).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf135).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/12:ℝ)*evalZ (SourceBasis.rf135).denominator a
    simp only [SourceBasis.rf135]
    nlinarith [hh]
  · norm_num [BasisData.rf135,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf136_translation (a : ℝ) :
    (BasisData.rf136).eval (a-83/256)=(SourceBasis.rf136).eval a := by
  apply translated_rf_of_scaled (BasisData.rf136) (SourceBasis.rf136) (1/60:ℝ) (1/12:ℝ) a (83/256)
  · have hh := RFChecks.e136n.sound RFChecks.e136n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e136n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e136n.left 0)=integerCoefficients (BasisData.rf136).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e136n.target0=affineShift (SourceBasis.rf136).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf136).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1106804644422573096960:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf136).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2161727821137838080:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1106804644422573096960:ℤ)] (a-(83/256:ℝ))=(1106804644422573096960:ℝ) by simp [evalZ,horner]),(show evalZ [(2161727821137838080:ℤ)] (a-(83/256:ℝ))=(2161727821137838080:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf136] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf136).numerator.denominator = 2161727821137838080 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf136).numerator) (a-(83/256:ℝ)) /
      (2161727821137838080:ℝ) = (1/60:ℝ)*evalZ (SourceBasis.rf136).numerator a
    simp only [SourceBasis.rf136]
    nlinarith [hh]
  · have hh := RFChecks.e136d.sound RFChecks.e136d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e136d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e136d.left 0)=factorCoefficients (BasisData.rf136).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e136d.target0=affineShift (SourceBasis.rf136).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf136).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf136).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ))=(3377699720527872:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf136] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf136).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf136).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/12:ℝ)*evalZ (SourceBasis.rf136).denominator a
    simp only [SourceBasis.rf136]
    nlinarith [hh]
  · norm_num [BasisData.rf136,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf137_translation (a : ℝ) :
    (BasisData.rf137).eval (a-83/256)=(SourceBasis.rf137).eval a := by
  apply translated_rf_of_scaled (BasisData.rf137) (SourceBasis.rf137) (1/3:ℝ) (1/3:ℝ) a (83/256)
  · have hh := RFChecks.e137n.sound RFChecks.e137n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e137n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e137n.left 0)=integerCoefficients (BasisData.rf137).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e137n.target0=affineShift (SourceBasis.rf137).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf137).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(12884901888:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf137).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(50331648:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(12884901888:ℤ)] (a-(83/256:ℝ))=(12884901888:ℝ) by simp [evalZ,horner]),(show evalZ [(50331648:ℤ)] (a-(83/256:ℝ))=(50331648:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf137] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf137).numerator.denominator = 50331648 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf137).numerator) (a-(83/256:ℝ)) /
      (50331648:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf137).numerator a
    simp only [SourceBasis.rf137]
    nlinarith [hh]
  · have hh := RFChecks.e137d.sound RFChecks.e137d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e137d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e137d.left 0)=factorCoefficients (BasisData.rf137).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e137d.target0=affineShift (SourceBasis.rf137).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf137).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(196608:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf137).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(196608:ℤ)] (a-(83/256:ℝ))=(196608:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf137] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf137).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf137).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf137).denominator a
    simp only [SourceBasis.rf137]
    nlinarith [hh]
  · norm_num [BasisData.rf137,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf138_translation (a : ℝ) :
    (BasisData.rf138).eval (a-83/256)=(SourceBasis.rf138).eval a := by
  apply translated_rf_of_scaled (BasisData.rf138) (SourceBasis.rf138) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e138n.sound RFChecks.e138n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e138n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e138n.left 0)=integerCoefficients (BasisData.rf138).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e138n.target0=affineShift (SourceBasis.rf138).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf138).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(21990232555520:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf138).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(85899345920:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(21990232555520:ℤ)] (a-(83/256:ℝ))=(21990232555520:ℝ) by simp [evalZ,horner]),(show evalZ [(85899345920:ℤ)] (a-(83/256:ℝ))=(85899345920:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf138] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf138).numerator.denominator = 85899345920 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf138).numerator) (a-(83/256:ℝ)) /
      (85899345920:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf138).numerator a
    simp only [SourceBasis.rf138]
    nlinarith [hh]
  · have hh := RFChecks.e138d.sound RFChecks.e138d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e138d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e138d.left 0)=factorCoefficients (BasisData.rf138).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e138d.target0=affineShift (SourceBasis.rf138).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf138).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf138).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ))=(1125899906842624:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf138] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf138).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf138).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf138).denominator a
    simp only [SourceBasis.rf138]
    nlinarith [hh]
  · norm_num [BasisData.rf138,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf139_translation (a : ℝ) :
    (BasisData.rf139).eval (a-83/256)=(SourceBasis.rf139).eval a := by
  apply translated_rf_of_scaled (BasisData.rf139) (SourceBasis.rf139) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e139n.sound RFChecks.e139n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e139n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e139n.left 0)=integerCoefficients (BasisData.rf139).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e139n.target0=affineShift (SourceBasis.rf139).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf139).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(5629499534213120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf139).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(10995116277760:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(5629499534213120:ℤ)] (a-(83/256:ℝ))=(5629499534213120:ℝ) by simp [evalZ,horner]),(show evalZ [(10995116277760:ℤ)] (a-(83/256:ℝ))=(10995116277760:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf139] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf139).numerator.denominator = 10995116277760 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf139).numerator) (a-(83/256:ℝ)) /
      (10995116277760:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf139).numerator a
    simp only [SourceBasis.rf139]
    nlinarith [hh]
  · have hh := RFChecks.e139d.sound RFChecks.e139d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e139d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e139d.left 0)=factorCoefficients (BasisData.rf139).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e139d.target0=affineShift (SourceBasis.rf139).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf139).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf139).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ))=(1125899906842624:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf139] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf139).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf139).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf139).denominator a
    simp only [SourceBasis.rf139]
    nlinarith [hh]
  · norm_num [BasisData.rf139,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf130_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.Basis =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
theorem record_translation (i : Fin 149) (a : ℝ) :
    (BasisData.record i.val).eval (a-83/256)=(SourceBasis.record i.val).eval a := by
  fin_cases i
  · exact rf0_translation a
  · exact rf1_translation a
  · exact rf2_translation a
  · exact rf3_translation a
  · exact rf4_translation a
  · exact rf5_translation a
  · exact rf6_translation a
  · exact rf7_translation a
  · exact rf8_translation a
  · exact rf9_translation a
  · exact rf10_translation a
  · exact rf11_translation a
  · exact rf12_translation a
  · exact rf13_translation a
  · exact rf14_translation a
  · exact rf15_translation a
  · exact rf16_translation a
  · exact rf17_translation a
  · exact rf18_translation a
  · exact rf19_translation a
  · exact rf20_translation a
  · exact rf21_translation a
  · exact rf22_translation a
  · exact rf23_translation a
  · exact rf24_translation a
  · exact rf25_translation a
  · exact rf26_translation a
  · exact rf27_translation a
  · exact rf28_translation a
  · exact rf29_translation a
  · exact rf30_translation a
  · exact rf31_translation a
  · exact rf32_translation a
  · exact rf33_translation a
  · exact rf34_translation a
  · exact rf35_translation a
  · exact rf36_translation a
  · exact rf37_translation a
  · exact rf38_translation a
  · exact rf39_translation a
  · exact rf40_translation a
  · exact rf41_translation a
  · exact rf42_translation a
  · exact rf43_translation a
  · exact rf44_translation a
  · exact rf45_translation a
  · exact rf46_translation a
  · exact rf47_translation a
  · exact rf48_translation a
  · exact rf49_translation a
  · exact rf50_translation a
  · exact rf51_translation a
  · exact rf52_translation a
  · exact rf53_translation a
  · exact rf54_translation a
  · exact rf55_translation a
  · exact rf56_translation a
  · exact rf57_translation a
  · exact rf58_translation a
  · exact rf59_translation a
  · exact rf60_translation a
  · exact rf61_translation a
  · exact rf62_translation a
  · exact rf63_translation a
  · exact rf64_translation a
  · exact rf65_translation a
  · exact rf66_translation a
  · exact rf67_translation a
  · exact rf68_translation a
  · exact rf69_translation a
  · exact rf70_translation a
  · exact rf71_translation a
  · exact rf72_translation a
  · exact rf73_translation a
  · exact rf74_translation a
  · exact rf75_translation a
  · exact rf76_translation a
  · exact rf77_translation a
  · exact rf78_translation a
  · exact rf79_translation a
  · exact rf80_translation a
  · exact rf81_translation a
  · exact rf82_translation a
  · exact rf83_translation a
  · exact rf84_translation a
  · exact rf85_translation a
  · exact rf86_translation a
  · exact rf87_translation a
  · exact rf88_translation a
  · exact rf89_translation a
  · exact rf90_translation a
  · exact rf91_translation a
  · exact rf92_translation a
  · exact rf93_translation a
  · exact rf94_translation a
  · exact rf95_translation a
  · exact rf96_translation a
  · exact rf97_translation a
  · exact rf98_translation a
  · exact rf99_translation a
  · exact rf100_translation a
  · exact rf101_translation a
  · exact rf102_translation a
  · exact rf103_translation a
  · exact rf104_translation a
  · exact rf105_translation a
  · exact rf106_translation a
  · exact rf107_translation a
  · exact rf108_translation a
  · exact rf109_translation a
  · exact rf110_translation a
  · exact rf111_translation a
  · exact rf112_translation a
  · exact rf113_translation a
  · exact rf114_translation a
  · exact rf115_translation a
  · exact rf116_translation a
  · exact rf117_translation a
  · exact rf118_translation a
  · exact rf119_translation a
  · exact rf120_translation a
  · exact rf121_translation a
  · exact rf122_translation a
  · exact rf123_translation a
  · exact rf124_translation a
  · exact rf125_translation a
  · exact rf126_translation a
  · exact rf127_translation a
  · exact rf128_translation a
  · exact rf129_translation a
  · exact rf130_translation a
  · exact rf131_translation a
  · exact rf132_translation a
  · exact rf133_translation a
  · exact rf134_translation a
  · exact rf135_translation a
  · exact rf136_translation a
  · exact rf137_translation a
  · exact rf138_translation a
  · exact rf139_translation a
  · exact rf140_translation a
  · exact rf141_translation a
  · exact rf142_translation a
  · exact rf143_translation a
  · exact rf144_translation a
  · exact rf145_translation a
  · exact rf146_translation a
  · exact rf147_translation a
  · exact rf148_translation a
theorem moment_index_bound : ∀ (k : Fin 6) (i : Fin (7-k.val)) (j : Fin (6-k.val)),
    BasisLayout.index k.val i.val j.val < 149 := by decide +kernel

theorem plus_index_bound : ∀ (i : Fin 16) (j : Fin 11),
    BasisLayout.index 6 i.val j.val < 149 := by decide +kernel

theorem standard_index_bound : ∀ (i : Fin 18) (j : Fin 11),
    BasisLayout.index 7 i.val j.val < 149 := by decide +kernel

def sourceBasis : RFBasis where
  moment := fun k i j => SourceBasis.record (BasisLayout.index k.val i.val j.val)
  plus := fun i j => SourceBasis.record (BasisLayout.index 6 i.val j.val)
  standard := fun i j => SourceBasis.record (BasisLayout.index 7 i.val j.val)

def encodedBasis (a : ℝ) : CanonicalBasis where
  moment := fun k i j => (BasisData.record (BasisLayout.index k.val i.val j.val)).eval (a-83/256)
  plus := fun i j => (BasisData.record (BasisLayout.index 6 i.val j.val)).eval (a-83/256)
  standard := fun i j => (BasisData.record (BasisLayout.index 7 i.val j.val)).eval (a-83/256)

theorem encodedBasis_eq_source (a : ℝ) : encodedBasis a=sourceBasis.eval a := by
  have hm : (encodedBasis a).moment=(sourceBasis.eval a).moment := by
    funext k i j
    exact record_translation ⟨_,moment_index_bound k i j⟩ a
  have hp : (encodedBasis a).plus=(sourceBasis.eval a).plus := by
    funext i j
    exact record_translation ⟨_,plus_index_bound i j⟩ a
  have hs : (encodedBasis a).standard=(sourceBasis.eval a).standard := by
    funext i j
    exact record_translation ⟨_,standard_index_bound i j⟩ a
  cases h1 : encodedBasis a
  cases h2 : sourceBasis.eval a
  simp_all

def sourcePolynomialFamily (a : ℝ) : PolynomialFamily := canonicalPolynomialFamily (sourceBasis.eval a)

theorem sourcePolynomialFamily_realization (a : ℝ) (b : Block) :
    ThomsonNegative.Geometry.BlockRealization (sourcePolynomialFamily a b) :=
  canonicalPolynomialFamily_realization (sourceBasis.eval a) b






#print axioms record_translation
#print axioms encodedBasis_eq_source
#print axioms sourcePolynomialFamily_realization
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawScalar =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure

def addTag (t u : Tag) : Tag := (t.1+u.1,t.2.1+u.2.1,t.2.2+u.2.2)

lemma invariantMonomial_mul (t u : Tag) :
    invariantMonomial t*invariantMonomial u=invariantMonomial (addTag t u) := by
  simp only [invariantMonomial,addTag,pow_add]
  ring

lemma invariant_generator_rename (r : Fin 6) (i : Fin 3) :
    MvPolynomial.rename (coordinatePerm r) (invariantSubst (MvPolynomial.X i))=
      invariantSubst (MvPolynomial.X i) := by
  fin_cases r <;> fin_cases i <;>
    simp [invariantSubst,coordinatePerm,sigma,e2,e3] <;> ring

lemma invariantSubst_rename (r : Fin 6) (p : Poly3) :
    MvPolynomial.rename (coordinatePerm r) (invariantSubst p)=invariantSubst p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [invariantSubst]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,invariant_generator_rename]

lemma reynolds_invariant (p : Poly3) : reynoldsPolynomial (invariantSubst p)=invariantSubst p := by
  simp only [reynoldsPolynomial,invariantSubst_rename,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  apply MvPolynomial.funext
  intro x
  simp

lemma reynolds_add (p q : Poly3) : reynoldsPolynomial (p+q)=reynoldsPolynomial p+reynoldsPolynomial q := by
  simp [reynoldsPolynomial,Finset.sum_add_distrib,smul_add]

lemma reynolds_C_mul (c : ℝ) (p : Poly3) :
    reynoldsPolynomial (MvPolynomial.C c*p)=MvPolynomial.C c*reynoldsPolynomial p := by
  simp only [reynoldsPolynomial,map_mul,MvPolynomial.rename_C]
  rw [← Finset.mul_sum,mul_smul_comm]

lemma reynolds_sum {ι : Type*} [Fintype ι] (p : ι → Poly3) :
    reynoldsPolynomial (∑ i,p i)=∑ i,reynoldsPolynomial (p i) := by
  simp only [reynoldsPolynomial,map_sum]
  rw [Finset.sum_comm,Finset.smul_sum]

def standardPairCoordinates (p q : Bool) : Poly3 :=
  if p && q then
    MvPolynomial.C (4/81:ℝ)*MvPolynomial.X 0^4-
      MvPolynomial.C (8/27:ℝ)*MvPolynomial.X 0^2*MvPolynomial.X 1+
      MvPolynomial.C (4/9:ℝ)*MvPolynomial.X 1^2
  else if p || q then
    MvPolynomial.C (4/27:ℝ)*MvPolynomial.X 0^3-
      MvPolynomial.C (2/3:ℝ)*MvPolynomial.X 0*MvPolynomial.X 1+MvPolynomial.C 2*MvPolynomial.X 2
  else MvPolynomial.C (4/9:ℝ)*MvPolynomial.X 0^2-MvPolynomial.C (4/3:ℝ)*MvPolynomial.X 1

def standardPairPhysical (p q : Bool) : Poly3 :=
  (if p then covariantQ 0 else covariantP 0)*(if q then covariantQ 0 else covariantP 0)+
    MvPolynomial.C (1/3:ℝ)*(if p then covariantQ 1-covariantQ 2 else covariantP 1-covariantP 2)*
      (if q then covariantQ 1-covariantQ 2 else covariantP 1-covariantP 2)

lemma standardPair_subst (p q : Bool) :
    invariantSubst (standardPairCoordinates p q)=standardPairPhysical p q := by
  cases p <;> cases q <;> apply MvPolynomial.funext <;> intro x <;>
    simp [standardPairCoordinates,standardPairPhysical,invariantSubst,covariantP,covariantQ,
      sigma,e2,e3,Fin.sum_univ_succ] <;> ring

def rawPlusCoordinates (r s : Fin 16) : Poly3 := coordinateMonomial (addTag (plusTag r) (plusTag s))

def rawPlusPolynomial (r s : Fin 16) : Poly3 :=
  reynoldsPolynomial (invariantMonomial (plusTag r)*invariantMonomial (plusTag s))

def rawStandardCoordinates (r s : Fin 18) : Poly3 :=
  standardPairCoordinates (standardTag r).1 (standardTag s).1*
    coordinateMonomial (addTag (standardTag r).2 (standardTag s).2)

def rawStandardPolynomial (r s : Fin 18) : Poly3 :=
  reynoldsPolynomial (standardRawA r*standardRawA s+
    MvPolynomial.C (1/3:ℝ)*standardRawB r*standardRawB s)

lemma rawPlus_subst (r s : Fin 16) : invariantSubst (rawPlusCoordinates r s)=rawPlusPolynomial r s := by
  rw [rawPlusCoordinates,rawPlusPolynomial,invariantMonomial_mul,
    ← invariantSubst_coordinateMonomial,reynolds_invariant]

lemma rawStandard_subst (r s : Fin 18) :
    invariantSubst (rawStandardCoordinates r s)=rawStandardPolynomial r s := by
  have hf : standardRawA r*standardRawA s+MvPolynomial.C (1/3:ℝ)*standardRawB r*standardRawB s =
      standardPairPhysical (standardTag r).1 (standardTag s).1*
        (invariantMonomial (standardTag r).2*invariantMonomial (standardTag s).2) := by
    unfold standardRawA standardRawB standardPairPhysical
    ring
  rw [rawStandardPolynomial,hf,invariantMonomial_mul,← standardPair_subst,
    ← invariantSubst_coordinateMonomial,← map_mul,reynolds_invariant]
  rfl

#print axioms rawPlus_subst
#print axioms rawStandard_subst
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawMix =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
open MvPolynomial

def linearFeature {n m : Nat} (B : Matrix (Fin n) (Fin m) ℝ) (f : Fin n → Poly3) (i : Fin m) : Poly3 :=
  ∑ r, C (B r i)*f r

def quadraticMix {n m : Nat} (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) Poly3) (i j : Fin m) : Poly3 :=
  ∑ r, ∑ s, C (B r i*B s j)*P r s

lemma reynolds_features {n m : Nat} (B : Matrix (Fin n) (Fin m) ℝ)
    (f g : Fin n → Poly3) (i j : Fin m) :
    reynoldsPolynomial (linearFeature B f i*linearFeature B g j)=
      quadraticMix B (fun r s => reynoldsPolynomial (f r*g s)) i j := by
  simp only [linearFeature,Finset.sum_mul_sum,reynolds_sum,quadraticMix]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  have hh : C (B r i)*f r*(C (B s j)*g s)=C (B r i*B s j)*(f r*g s) := by rw [map_mul]; ring
  rw [hh,reynolds_C_mul]

lemma quadraticMix_add {n m : Nat} (B : Matrix (Fin n) (Fin m) ℝ)
    (P Q : Matrix (Fin n) (Fin n) Poly3) (i j : Fin m) :
    quadraticMix B (P+Q) i j=quadraticMix B P i j+quadraticMix B Q i j := by
  simp [quadraticMix,mul_add,Finset.sum_add_distrib]

lemma quadraticMix_C_mul {n m : Nat} (B : Matrix (Fin n) (Fin m) ℝ)
    (c : ℝ) (P : Matrix (Fin n) (Fin n) Poly3) (i j : Fin m) :
    quadraticMix B (fun r s => C c*P r s) i j=C c*quadraticMix B P i j := by
  simp only [quadraticMix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  ring

lemma square_reynolds (p q : Poly3) :
    (∑ r : Fin 6, C (1/6:ℝ)*rename (coordinatePerm r) p*rename (coordinatePerm r) q)=
      reynoldsPolynomial (p*q) := by
  simp only [reynoldsPolynomial,map_mul,MvPolynomial.smul_eq_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

lemma plusPolynomial_mix (B : Matrix (Fin 16) (Fin 11) ℝ) (i j : Fin 11) :
    plusPolynomial B i j=quadraticMix B rawPlusPolynomial i j := by
  change (∑ r : Fin 6, C (1/6:ℝ)*rename (coordinatePerm r) (plusFeature B i)*
    rename (coordinatePerm r) (plusFeature B j))=_
  rw [square_reynolds]
  exact reynolds_features B (fun r => invariantMonomial (plusTag r)) _ i j

lemma standardPolynomial_reynolds (B : Matrix (Fin 18) (Fin 11) ℝ) (i j : Fin 11) :
    standardPolynomial B i j=
      reynoldsPolynomial (linearFeature B standardRawA i*linearFeature B standardRawA j)+
      C (1/3:ℝ)*reynoldsPolynomial (linearFeature B standardRawB i*linearFeature B standardRawB j) := by
  unfold standardPolynomial squarePolynomial
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Fin.isValue,Prod.fst,Prod.snd,ite_true,show (1:Fin 2)≠0 from by decide,ite_false]
  have ha : standardFeature B 0=linearFeature B standardRawA := by funext k; simp [standardFeature,linearFeature]
  have hb : standardFeature B 1=linearFeature B standardRawB := by funext k; simp [standardFeature,linearFeature]
  rw [ha,hb,square_reynolds]
  congr 1
  rw [reynoldsPolynomial,MvPolynomial.smul_eq_C_mul]
  simp only [map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← mul_assoc,← map_mul]
  norm_num
  ring

lemma standardPolynomial_mix (B : Matrix (Fin 18) (Fin 11) ℝ) (i j : Fin 11) :
    standardPolynomial B i j=quadraticMix B rawStandardPolynomial i j := by
  rw [standardPolynomial_reynolds,reynolds_features,reynolds_features]
  erw [← quadraticMix_C_mul,← quadraticMix_add]
  apply congrArg (fun P => quadraticMix B P i j)
  funext r s
  change reynoldsPolynomial (standardRawA r*standardRawA s)+
    C (1/3:ℝ)*reynoldsPolynomial (standardRawB r*standardRawB s)=rawStandardPolynomial r s
  rw [rawStandardPolynomial,reynolds_add]
  congr 1
  rw [mul_assoc,reynolds_C_mul]

end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawSynthesis =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure

abbrev SparseEntry := List (Fin 102 × Int)

def sparseCoefficient : SparseEntry → Fin 102 → Int
  | [], _ => 0
  | (i,c)::xs, r => (if r=i then c else 0)+sparseCoefficient xs r

def sparsePolynomial (d : Nat) : SparseEntry → Poly3
  | [] => 0
  | (i,c)::xs => MvPolynomial.C ((c:ℝ)/d)*coordinateMonomial (fullTag i)+sparsePolynomial d xs

lemma synthesize_single (i : Fin 102) (c : ℝ) :
    synthesize (Pi.single i c)=MvPolynomial.C c*coordinateMonomial (fullTag i) := by
  classical
  simp [synthesize,Pi.single_apply,apply_ite,ite_mul]

lemma sparsePolynomial_synthesis (d : Nat) (e : SparseEntry) :
    synthesize (fun r => (sparseCoefficient e r:ℝ)/d)=sparsePolynomial d e := by
  induction e with
  | nil => simp [synthesize,sparseCoefficient,sparsePolynomial]
  | cons t ts ih =>
    rcases t with ⟨i,c⟩
    have hh : (fun r => (sparseCoefficient ((i,c)::ts) r:ℝ)/d)=
        Pi.single i ((c:ℝ)/d)+(fun r => (sparseCoefficient ts r:ℝ)/d) := by
      funext r
      by_cases hr : r=i <;> simp [sparseCoefficient,hr,Pi.single_apply,add_div]
    rw [hh,show synthesize _=synthesizeLinear _ from rfl,map_add]
    change synthesize (Pi.single i ((c:ℝ)/d))+synthesize (fun r => (sparseCoefficient ts r:ℝ)/d)=_
    rw [synthesize_single,ih]
    rfl

def rawCoordinate (b i j : Nat) : Poly3 :=
  synthesize (fun r : Fin 102 => (RawData.coefficient b r.val i j:ℝ)/RawData.denominator b)

lemma rawCoordinate_sparse (b i j : Nat) (e : SparseEntry)
    (h : ∀r : Fin 102,RawData.coefficient b r.val i j=sparseCoefficient e r) :
    rawCoordinate b i j=sparsePolynomial (RawData.denominator b) e := by
  unfold rawCoordinate
  simp_rw [h]
  exact sparsePolynomial_synthesis _ _

end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawInterface =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure

def rawSize : Block → Nat := ![7,6,5,4,3,2,16,18]

def blockBasis (B : CanonicalBasis) : (b : Block) →
    Matrix (Fin (rawSize b)) (Fin (blockSize b)) ℝ :=
  Fin.cases (B.moment 0)
    (Fin.cases (B.moment 1)
      (Fin.cases (B.moment 2)
        (Fin.cases (B.moment 3)
          (Fin.cases (B.moment 4)
            (Fin.cases (B.moment 5)
              (Fin.cases B.plus (Fin.cases B.standard (fun i => Fin.elim0 i))))))))

def rawPhysical : (b : Block) → Matrix (Fin (rawSize b)) (Fin (rawSize b)) Poly3 :=
  Fin.cases (fun i j => kernelRPolynomial 0 i.val j.val)
    (Fin.cases (fun i j => kernelRPolynomial 1 i.val j.val)
      (Fin.cases (fun i j => kernelRPolynomial 2 i.val j.val)
        (Fin.cases (fun i j => kernelRPolynomial 3 i.val j.val)
          (Fin.cases (fun i j => kernelRPolynomial 4 i.val j.val)
            (Fin.cases (fun i j => kernelRPolynomial 5 i.val j.val)
              (Fin.cases rawPlusPolynomial (Fin.cases rawStandardPolynomial (fun i => Fin.elim0 i))))))))

def rawCoefficient (b : Block) (ℓ : Fin 102) (r s : Fin (rawSize b)) : ℝ :=
  (RawData.coefficient b.val ℓ.val r.val s.val:ℝ)/RawData.denominator b.val

theorem blockBasis_source_entry (a : ℝ) (b : Block) (r : Fin (rawSize b)) (i : Fin (blockSize b)) :
    blockBasis (sourceBasis.eval a) b r i=
      (SourceBasis.record (BasisLayout.index b.val r.val i.val)).eval a := by
  fin_cases b <;> rfl

theorem blockBasis_encoded_entry (a : ℝ) (b : Block) (r : Fin (rawSize b)) (i : Fin (blockSize b)) :
    blockBasis (sourceBasis.eval a) b r i=
      (BasisData.record (BasisLayout.index b.val r.val i.val)).eval (a-83/256) := by
  rw [← encodedBasis_eq_source]
  fin_cases b <;> rfl

def rawCoefficientVector (b : Block) (r s : Fin (rawSize b)) : FullSpace :=
  fun ℓ => rawCoefficient b ℓ r s

def mixedCoefficient (B : CanonicalBasis) (b : Block) (i j : Fin (blockSize b)) : FullSpace :=
  ∑ r, ∑ s, (blockBasis B b r i*blockBasis B b s j) • rawCoefficientVector b r s

def coefficientMap (a : ℝ) : GramFamily →ₗ[ℝ] FullSpace where
  toFun W := ∑ b, ∑ i, ∑ j, W b i j • mixedCoefficient (sourceBasis.eval a) b i j
  map_add' W V := by
    simp only [Pi.add_apply,Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c W := by
    simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_smul,Finset.smul_sum]







lemma canonicalPolynomialFamily_mix (B : CanonicalBasis) (b : Block)
    (i j : Fin (blockSize b)) :
    canonicalPolynomialFamily B b i j=quadraticMix (blockBasis B b) (rawPhysical b) i j := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact plusPolynomial_mix B.plus i j
  · exact standardPolynomial_mix B.standard i j

end ThomsonNegative.Certificate.Bridges
end
end
