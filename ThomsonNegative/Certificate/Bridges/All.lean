import ThomsonNegative.Certificate.Bridges.RFNormalization
import ThomsonNegative.Structure.Packed.All
import ThomsonNegative.Certificate.Bridges.RFChecks00
import ThomsonNegative.Certificate.BasisData
import ThomsonNegative.Certificate.Bridges.BasisSource
import ThomsonNegative.Certificate.Bridges.RFChecks01
import ThomsonNegative.Certificate.Bridges.RFChecks02
import ThomsonNegative.Certificate.Bridges.RFChecks03
import ThomsonNegative.Certificate.Bridges.RFChecks04
import ThomsonNegative.Certificate.Bridges.RFChecks05
import ThomsonNegative.Certificate.Bridges.RFChecks06
import ThomsonNegative.Certificate.Bridges.RFChecks07
import ThomsonNegative.Certificate.Bridges.RFChecks14

/-! Amalgamation (`tools/pilot/merge.py`) of 10 modules, in this order:
  ThomsonNegative.Certificate.Bridges.RFPolynomial
  ThomsonNegative.Certificate.Bridges.RFTranslations00
  ThomsonNegative.Certificate.Bridges.RFTranslations01
  ThomsonNegative.Certificate.Bridges.RFTranslations02
  ThomsonNegative.Certificate.Bridges.RFTranslations03
  ThomsonNegative.Certificate.Bridges.RFTranslations04
  ThomsonNegative.Certificate.Bridges.RFTranslations05
  ThomsonNegative.Certificate.Bridges.RFTranslations06
  ThomsonNegative.Certificate.Bridges.RFTranslations07
  ThomsonNegative.Certificate.Bridges.RFTranslations14
-/

-- ===================== ThomsonNegative.Certificate.Bridges.RFPolynomial =====================
section


noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed ThomsonNegative.Structure.PolynomialLift
open ThomsonNegative.Compact.Packed (qval evalQ)

def signedNumerator (a : Bool × ℕ × ℕ) : ℤ :=
  if a.1 then -(a.2.1:ℤ) else (a.2.1:ℤ)

lemma qval_signedNumerator (a : Bool × ℕ × ℕ) :
    qval a=(signedNumerator a:ℝ)/(a.2.2:ℝ) := by
  rcases a with ⟨b,n,d⟩
  cases b <;> simp [qval,signedNumerator] <;> ring

lemma evalZ_cons (c : ℤ) (L : List ℤ) (a : ℝ) :
    evalZ (c::L) a=(c:ℝ)+a*evalZ L a := rfl

lemma evalQ_common_den (L : List (Bool × ℕ × ℕ)) (d : ℕ)
    (hd : ∀ x ∈ L,x.2.2=d) (a : ℝ) :
    evalQ L a=evalZ (L.map signedNumerator) a/(d:ℝ) := by
  induction L with
  | nil => simp [evalQ,evalZ]
  | cons c L ih =>
    rw [evalQ,qval_signedNumerator,hd c (by simp),ih (fun x hx => hd x (by simp [hx]))]
    simp only [List.map_cons,evalZ_cons]
    ring

def integerCoefficients (p : PolyData) : List ℤ := (polyArgs p).map signedNumerator

lemma polyData_eval (p : PolyData) (a : ℝ) :
    p.eval a=evalZ (integerCoefficients p) a/(p.denominator:ℝ) := by
  apply evalQ_common_den
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  rfl

def factorCoefficients : List PolyData → List ℤ
  | [] => [1]
  | p::L => convL (integerCoefficients p) (factorCoefficients L)

def factorDenominator : List PolyData → ℕ
  | [] => 1
  | p::L => p.denominator*factorDenominator L

lemma factorProduct_eval (L : List PolyData) (a : ℝ) :
    (L.map (fun p => p.eval a)).prod=evalZ (factorCoefficients L) a/(factorDenominator L:ℝ) := by
  induction L with
  | nil => simp [factorCoefficients,factorDenominator,evalZ,horner]
  | cons p L ih =>
    simp only [List.map_cons,List.prod_cons,factorCoefficients,factorDenominator,Nat.cast_mul]
    rw [polyData_eval,ih,evalZ_convL]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

/-- Homogeneous affine shift: the output evaluates to d^length times the
input evaluated at a+c/d. Arithmetic leaves certify the resulting lists. -/
def affineShift : List ℤ → ℤ → ℤ → List ℤ
  | [],_,_ => []
  | b::L,c,d =>
    addL [b*d^(L.length+1)]
      (addL (scaleL c (affineShift L c d)) (0::scaleL d (affineShift L c d)))

lemma affineShift_eval (L : List ℤ) (c d : ℤ) (hd : d ≠ 0) (a : ℝ) :
    evalZ (affineShift L c d) a=(d:ℝ)^L.length*evalZ L (a+(c:ℝ)/d) := by
  have hd' : (d:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  induction L with
  | nil => simp [affineShift,evalZ]
  | cons b L ih =>
    simp only [affineShift,evalZ_addL,evalZ_scaleL,evalZ_cons,ih,Int.cast_zero,
      zero_add,List.length_cons,Int.cast_mul,Int.cast_pow,
      show evalZ [] a=0 from rfl,mul_zero,add_zero,pow_succ]

    field_simp [hd']
    ring

#print axioms polyData_eval
#print axioms affineShift_eval
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations00 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf0_translation (a : ℝ) :
    (BasisData.rf0).eval (a-83/256)=(SourceBasis.rf0).eval a := by
  apply translated_rf_of_scaled (BasisData.rf0) (SourceBasis.rf0) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e0n.sound RFChecks.e0n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e0n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e0n.left 0)=integerCoefficients (BasisData.rf0).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e0n.target0=affineShift (SourceBasis.rf0).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf0).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf0).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf0] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf0).numerator.denominator = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf0).numerator) (a-(83/256:ℝ)) /
      (1:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf0).numerator a
    simp only [SourceBasis.rf0]
    nlinarith [hh]
  · have hh := RFChecks.e0d.sound RFChecks.e0d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e0d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e0d.left 0)=factorCoefficients (BasisData.rf0).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e0d.target0=affineShift (SourceBasis.rf0).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf0).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(256:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf0).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf0] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf0).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf0).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf0).denominator a
    simp only [SourceBasis.rf0]
    nlinarith [hh]
  · norm_num [BasisData.rf0,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf1_translation (a : ℝ) :
    (BasisData.rf1).eval (a-83/256)=(SourceBasis.rf1).eval a := by
  apply translated_rf_of_scaled (BasisData.rf1) (SourceBasis.rf1) (1/2:ℝ) (1/2:ℝ) a (83/256)
  · have hh := RFChecks.e1n.sound RFChecks.e1n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e1n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e1n.left 0)=integerCoefficients (BasisData.rf1).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e1n.target0=affineShift (SourceBasis.rf1).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf1).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33554432:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf1).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(131072:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33554432:ℤ)] (a-(83/256:ℝ))=(33554432:ℝ) by simp [evalZ,horner]),(show evalZ [(131072:ℤ)] (a-(83/256:ℝ))=(131072:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf1] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf1).numerator.denominator = 131072 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf1).numerator) (a-(83/256:ℝ)) /
      (131072:ℝ) = (1/2:ℝ)*evalZ (SourceBasis.rf1).numerator a
    simp only [SourceBasis.rf1]
    nlinarith [hh]
  · have hh := RFChecks.e1d.sound RFChecks.e1d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e1d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e1d.left 0)=factorCoefficients (BasisData.rf1).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e1d.target0=affineShift (SourceBasis.rf1).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf1).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(512:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf1).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(512:ℤ)] (a-(83/256:ℝ))=(512:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf1] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf1).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf1).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1/2:ℝ)*evalZ (SourceBasis.rf1).denominator a
    simp only [SourceBasis.rf1]
    nlinarith [hh]
  · norm_num [BasisData.rf1,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf2_translation (a : ℝ) :
    (BasisData.rf2).eval (a-83/256)=(SourceBasis.rf2).eval a := by
  apply translated_rf_of_scaled (BasisData.rf2) (SourceBasis.rf2) (1/8:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e2n.sound RFChecks.e2n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e2n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e2n.left 0)=integerCoefficients (BasisData.rf2).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e2n.target0=affineShift (SourceBasis.rf2).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf2).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf2).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(34359738368:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ))=(8796093022208:ℝ) by simp [evalZ,horner]),(show evalZ [(34359738368:ℤ)] (a-(83/256:ℝ))=(34359738368:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf2] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf2).numerator.denominator = 34359738368 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf2).numerator) (a-(83/256:ℝ)) /
      (34359738368:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf2).numerator a
    simp only [SourceBasis.rf2]
    nlinarith [hh]
  · have hh := RFChecks.e2d.sound RFChecks.e2d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e2d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e2d.left 0)=factorCoefficients (BasisData.rf2).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e2d.target0=affineShift (SourceBasis.rf2).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf2).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2048:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf2).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2048:ℤ)] (a-(83/256:ℝ))=(2048:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf2] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf2).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf2).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf2).denominator a
    simp only [SourceBasis.rf2]
    nlinarith [hh]
  · norm_num [BasisData.rf2,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf3_translation (a : ℝ) :
    (BasisData.rf3).eval (a-83/256)=(SourceBasis.rf3).eval a := by
  apply translated_rf_of_scaled (BasisData.rf3) (SourceBasis.rf3) (1/8:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e3n.sound RFChecks.e3n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e3n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e3n.left 0)=integerCoefficients (BasisData.rf3).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e3n.target0=affineShift (SourceBasis.rf3).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf3).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf3).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ))=(8796093022208:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf3] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf3).numerator.denominator = 8796093022208 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf3).numerator) (a-(83/256:ℝ)) /
      (8796093022208:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf3).numerator a
    simp only [SourceBasis.rf3]
    nlinarith [hh]
  · have hh := RFChecks.e3d.sound RFChecks.e3d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e3d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e3d.left 0)=factorCoefficients (BasisData.rf3).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e3d.target0=affineShift (SourceBasis.rf3).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf3).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2048:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf3).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2048:ℤ)] (a-(83/256:ℝ))=(2048:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf3] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf3).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf3).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf3).denominator a
    simp only [SourceBasis.rf3]
    nlinarith [hh]
  · norm_num [BasisData.rf3,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf4_translation (a : ℝ) :
    (BasisData.rf4).eval (a-83/256)=(SourceBasis.rf4).eval a := by
  apply translated_rf_of_scaled (BasisData.rf4) (SourceBasis.rf4) (1/16:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e4n.sound RFChecks.e4n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e4n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e4n.left 0)=integerCoefficients (BasisData.rf4).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e4n.target0=affineShift (SourceBasis.rf4).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf4).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf4).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ))=(1152921504606846976:ℝ) by simp [evalZ,horner]),(show evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ))=(4503599627370496:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf4] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf4).numerator.denominator = 4503599627370496 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf4).numerator) (a-(83/256:ℝ)) /
      (4503599627370496:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf4).numerator a
    simp only [SourceBasis.rf4]
    nlinarith [hh]
  · have hh := RFChecks.e4d.sound RFChecks.e4d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e4d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e4d.left 0)=factorCoefficients (BasisData.rf4).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e4d.target0=affineShift (SourceBasis.rf4).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf4).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4096:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf4).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4096:ℤ)] (a-(83/256:ℝ))=(4096:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf4] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf4).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf4).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf4).denominator a
    simp only [SourceBasis.rf4]
    nlinarith [hh]
  · norm_num [BasisData.rf4,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf5_translation (a : ℝ) :
    (BasisData.rf5).eval (a-83/256)=(SourceBasis.rf5).eval a := by
  apply translated_rf_of_scaled (BasisData.rf5) (SourceBasis.rf5) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e5n.sound RFChecks.e5n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e5n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e5n.left 0)=integerCoefficients (BasisData.rf5).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e5n.target0=affineShift (SourceBasis.rf5).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf5).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(256:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf5).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf5] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf5).numerator.denominator = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf5).numerator) (a-(83/256:ℝ)) /
      (1:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf5).numerator a
    simp only [SourceBasis.rf5]
    nlinarith [hh]
  · have hh := RFChecks.e5d.sound RFChecks.e5d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e5d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e5d.left 0)=factorCoefficients (BasisData.rf5).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e5d.target0=affineShift (SourceBasis.rf5).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf5).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(256:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf5).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf5] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf5).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf5).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf5).denominator a
    simp only [SourceBasis.rf5]
    nlinarith [hh]
  · norm_num [BasisData.rf5,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf6_translation (a : ℝ) :
    (BasisData.rf6).eval (a-83/256)=(SourceBasis.rf6).eval a := by
  apply translated_rf_of_scaled (BasisData.rf6) (SourceBasis.rf6) (1/35:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e6n.sound RFChecks.e6n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e6n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e6n.left 0)=integerCoefficients (BasisData.rf6).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e6n.target0=affineShift (SourceBasis.rf6).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf6).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2293760:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf6).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2240:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2293760:ℤ)] (a-(83/256:ℝ))=(2293760:ℝ) by simp [evalZ,horner]),(show evalZ [(2240:ℤ)] (a-(83/256:ℝ))=(2240:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf6] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf6).numerator.denominator = 2240 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf6).numerator) (a-(83/256:ℝ)) /
      (2240:ℝ) = (1/35:ℝ)*evalZ (SourceBasis.rf6).numerator a
    simp only [SourceBasis.rf6]
    nlinarith [hh]
  · have hh := RFChecks.e6d.sound RFChecks.e6d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e6d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e6d.left 0)=factorCoefficients (BasisData.rf6).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e6d.target0=affineShift (SourceBasis.rf6).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf6).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4294967296:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf6).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(16777216:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf6] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf6).factors = 16777216 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf6).factors) (a-(83/256:ℝ)) /
      (16777216:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf6).denominator a
    simp only [SourceBasis.rf6]
    nlinarith [hh]
  · norm_num [BasisData.rf6,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf7_translation (a : ℝ) :
    (BasisData.rf7).eval (a-83/256)=(SourceBasis.rf7).eval a := by
  apply translated_rf_of_scaled (BasisData.rf7) (SourceBasis.rf7) (1/35:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e7n.sound RFChecks.e7n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e7n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e7n.left 0)=integerCoefficients (BasisData.rf7).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e7n.target0=affineShift (SourceBasis.rf7).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf7).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(38482906972160:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf7).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(150323855360:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(38482906972160:ℤ)] (a-(83/256:ℝ))=(38482906972160:ℝ) by simp [evalZ,horner]),(show evalZ [(150323855360:ℤ)] (a-(83/256:ℝ))=(150323855360:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf7] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf7).numerator.denominator = 150323855360 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf7).numerator) (a-(83/256:ℝ)) /
      (150323855360:ℝ) = (1/35:ℝ)*evalZ (SourceBasis.rf7).numerator a
    simp only [SourceBasis.rf7]
    nlinarith [hh]
  · have hh := RFChecks.e7d.sound RFChecks.e7d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e7d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e7d.left 0)=factorCoefficients (BasisData.rf7).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e7d.target0=affineShift (SourceBasis.rf7).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf7).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4294967296:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf7).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(16777216:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf7] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf7).factors = 16777216 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf7).factors) (a-(83/256:ℝ)) /
      (16777216:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf7).denominator a
    simp only [SourceBasis.rf7]
    nlinarith [hh]
  · norm_num [BasisData.rf7,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf8_translation (a : ℝ) :
    (BasisData.rf8).eval (a-83/256)=(SourceBasis.rf8).eval a := by
  apply translated_rf_of_scaled (BasisData.rf8) (SourceBasis.rf8) (1/70:ℝ) (1/2:ℝ) a (83/256)
  · have hh := RFChecks.e8n.sound RFChecks.e8n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e8n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e8n.left 0)=integerCoefficients (BasisData.rf8).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e8n.target0=affineShift (SourceBasis.rf8).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf8).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(19703248369745920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf8).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(76965813944320:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(19703248369745920:ℤ)] (a-(83/256:ℝ))=(19703248369745920:ℝ) by simp [evalZ,horner]),(show evalZ [(76965813944320:ℤ)] (a-(83/256:ℝ))=(76965813944320:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf8] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf8).numerator.denominator = 76965813944320 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf8).numerator) (a-(83/256:ℝ)) /
      (76965813944320:ℝ) = (1/70:ℝ)*evalZ (SourceBasis.rf8).numerator a
    simp only [SourceBasis.rf8]
    nlinarith [hh]
  · have hh := RFChecks.e8d.sound RFChecks.e8d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e8d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e8d.left 0)=factorCoefficients (BasisData.rf8).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e8d.target0=affineShift (SourceBasis.rf8).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf8).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8589934592:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf8).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(16777216:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8589934592:ℤ)] (a-(83/256:ℝ))=(8589934592:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf8] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf8).factors = 16777216 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf8).factors) (a-(83/256:ℝ)) /
      (16777216:ℝ) = (1/2:ℝ)*evalZ (SourceBasis.rf8).denominator a
    simp only [SourceBasis.rf8]
    nlinarith [hh]
  · norm_num [BasisData.rf8,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf9_translation (a : ℝ) :
    (BasisData.rf9).eval (a-83/256)=(SourceBasis.rf9).eval a := by
  apply translated_rf_of_scaled (BasisData.rf9) (SourceBasis.rf9) (1/35:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e9n.sound RFChecks.e9n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e9n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e9n.left 0)=integerCoefficients (BasisData.rf9).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e9n.target0=affineShift (SourceBasis.rf9).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf9).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2293760:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf9).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2240:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2293760:ℤ)] (a-(83/256:ℝ))=(2293760:ℝ) by simp [evalZ,horner]),(show evalZ [(2240:ℤ)] (a-(83/256:ℝ))=(2240:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf9] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf9).numerator.denominator = 2240 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf9).numerator) (a-(83/256:ℝ)) /
      (2240:ℝ) = (1/35:ℝ)*evalZ (SourceBasis.rf9).numerator a
    simp only [SourceBasis.rf9]
    nlinarith [hh]
  · have hh := RFChecks.e9d.sound RFChecks.e9d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e9d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e9d.left 0)=factorCoefficients (BasisData.rf9).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e9d.target0=affineShift (SourceBasis.rf9).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf9).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4294967296:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf9).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(16777216:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf9] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf9).factors = 16777216 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf9).factors) (a-(83/256:ℝ)) /
      (16777216:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf9).denominator a
    simp only [SourceBasis.rf9]
    nlinarith [hh]
  · norm_num [BasisData.rf9,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf0_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations01 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf10_translation (a : ℝ) :
    (BasisData.rf10).eval (a-83/256)=(SourceBasis.rf10).eval a := by
  apply translated_rf_of_scaled (BasisData.rf10) (SourceBasis.rf10) (1/35:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e10n.sound RFChecks.e10n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e10n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e10n.left 0)=integerCoefficients (BasisData.rf10).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e10n.target0=affineShift (SourceBasis.rf10).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf10).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(38482906972160:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf10).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(150323855360:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(38482906972160:ℤ)] (a-(83/256:ℝ))=(38482906972160:ℝ) by simp [evalZ,horner]),(show evalZ [(150323855360:ℤ)] (a-(83/256:ℝ))=(150323855360:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf10] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf10).numerator.denominator = 150323855360 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf10).numerator) (a-(83/256:ℝ)) /
      (150323855360:ℝ) = (1/35:ℝ)*evalZ (SourceBasis.rf10).numerator a
    simp only [SourceBasis.rf10]
    nlinarith [hh]
  · have hh := RFChecks.e10d.sound RFChecks.e10d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e10d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e10d.left 0)=factorCoefficients (BasisData.rf10).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e10d.target0=affineShift (SourceBasis.rf10).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf10).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4294967296:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf10).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(16777216:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf10] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf10).factors = 16777216 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf10).factors) (a-(83/256:ℝ)) /
      (16777216:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf10).denominator a
    simp only [SourceBasis.rf10]
    nlinarith [hh]
  · norm_num [BasisData.rf10,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf11_translation (a : ℝ) :
    (BasisData.rf11).eval (a-83/256)=(SourceBasis.rf11).eval a := by
  apply translated_rf_of_scaled (BasisData.rf11) (SourceBasis.rf11) (1/70:ℝ) (1/2:ℝ) a (83/256)
  · have hh := RFChecks.e11n.sound RFChecks.e11n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e11n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e11n.left 0)=integerCoefficients (BasisData.rf11).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e11n.target0=affineShift (SourceBasis.rf11).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf11).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(19703248369745920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf11).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(76965813944320:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(19703248369745920:ℤ)] (a-(83/256:ℝ))=(19703248369745920:ℝ) by simp [evalZ,horner]),(show evalZ [(76965813944320:ℤ)] (a-(83/256:ℝ))=(76965813944320:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf11] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf11).numerator.denominator = 76965813944320 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf11).numerator) (a-(83/256:ℝ)) /
      (76965813944320:ℝ) = (1/70:ℝ)*evalZ (SourceBasis.rf11).numerator a
    simp only [SourceBasis.rf11]
    nlinarith [hh]
  · have hh := RFChecks.e11d.sound RFChecks.e11d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e11d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e11d.left 0)=factorCoefficients (BasisData.rf11).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e11d.target0=affineShift (SourceBasis.rf11).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf11).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8589934592:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf11).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(16777216:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8589934592:ℤ)] (a-(83/256:ℝ))=(8589934592:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf11] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf11).factors = 16777216 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf11).factors) (a-(83/256:ℝ)) /
      (16777216:ℝ) = (1/2:ℝ)*evalZ (SourceBasis.rf11).denominator a
    simp only [SourceBasis.rf11]
    nlinarith [hh]
  · norm_num [BasisData.rf11,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf12_translation (a : ℝ) :
    (BasisData.rf12).eval (a-83/256)=(SourceBasis.rf12).eval a := by
  apply translated_rf_of_scaled (BasisData.rf12) (SourceBasis.rf12) (1/35:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e12n.sound RFChecks.e12n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e12n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e12n.left 0)=integerCoefficients (BasisData.rf12).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e12n.target0=affineShift (SourceBasis.rf12).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf12).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(150323855360:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf12).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(587202560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(150323855360:ℤ)] (a-(83/256:ℝ))=(150323855360:ℝ) by simp [evalZ,horner]),(show evalZ [(587202560:ℤ)] (a-(83/256:ℝ))=(587202560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf12] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf12).numerator.denominator = 587202560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf12).numerator) (a-(83/256:ℝ)) /
      (587202560:ℝ) = (1/35:ℝ)*evalZ (SourceBasis.rf12).numerator a
    simp only [SourceBasis.rf12]
    nlinarith [hh]
  · have hh := RFChecks.e12d.sound RFChecks.e12d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e12d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e12d.left 0)=factorCoefficients (BasisData.rf12).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e12d.target0=affineShift (SourceBasis.rf12).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf12).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16777216:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf12).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(65536:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf12] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf12).factors = 65536 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf12).factors) (a-(83/256:ℝ)) /
      (65536:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf12).denominator a
    simp only [SourceBasis.rf12]
    nlinarith [hh]
  · norm_num [BasisData.rf12,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf13_translation (a : ℝ) :
    (BasisData.rf13).eval (a-83/256)=(SourceBasis.rf13).eval a := by
  apply translated_rf_of_scaled (BasisData.rf13) (SourceBasis.rf13) (1/70:ℝ) (1/2:ℝ) a (83/256)
  · have hh := RFChecks.e13n.sound RFChecks.e13n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e13n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e13n.left 0)=integerCoefficients (BasisData.rf13).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e13n.target0=affineShift (SourceBasis.rf13).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf13).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(76965813944320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf13).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(300647710720:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(76965813944320:ℤ)] (a-(83/256:ℝ))=(76965813944320:ℝ) by simp [evalZ,horner]),(show evalZ [(300647710720:ℤ)] (a-(83/256:ℝ))=(300647710720:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf13] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf13).numerator.denominator = 300647710720 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf13).numerator) (a-(83/256:ℝ)) /
      (300647710720:ℝ) = (1/70:ℝ)*evalZ (SourceBasis.rf13).numerator a
    simp only [SourceBasis.rf13]
    nlinarith [hh]
  · have hh := RFChecks.e13d.sound RFChecks.e13d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e13d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e13d.left 0)=factorCoefficients (BasisData.rf13).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e13d.target0=affineShift (SourceBasis.rf13).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf13).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33554432:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf13).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(65536:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33554432:ℤ)] (a-(83/256:ℝ))=(33554432:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf13] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf13).factors = 65536 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf13).factors) (a-(83/256:ℝ)) /
      (65536:ℝ) = (1/2:ℝ)*evalZ (SourceBasis.rf13).denominator a
    simp only [SourceBasis.rf13]
    nlinarith [hh]
  · norm_num [BasisData.rf13,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf14_translation (a : ℝ) :
    (BasisData.rf14).eval (a-83/256)=(SourceBasis.rf14).eval a := by
  apply translated_rf_of_scaled (BasisData.rf14) (SourceBasis.rf14) (1/35:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e14n.sound RFChecks.e14n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e14n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e14n.left 0)=integerCoefficients (BasisData.rf14).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e14n.target0=affineShift (SourceBasis.rf14).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf14).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(150323855360:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf14).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(587202560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(150323855360:ℤ)] (a-(83/256:ℝ))=(150323855360:ℝ) by simp [evalZ,horner]),(show evalZ [(587202560:ℤ)] (a-(83/256:ℝ))=(587202560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf14] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf14).numerator.denominator = 587202560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf14).numerator) (a-(83/256:ℝ)) /
      (587202560:ℝ) = (1/35:ℝ)*evalZ (SourceBasis.rf14).numerator a
    simp only [SourceBasis.rf14]
    nlinarith [hh]
  · have hh := RFChecks.e14d.sound RFChecks.e14d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e14d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e14d.left 0)=factorCoefficients (BasisData.rf14).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e14d.target0=affineShift (SourceBasis.rf14).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf14).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16777216:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf14).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(65536:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf14] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf14).factors = 65536 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf14).factors) (a-(83/256:ℝ)) /
      (65536:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf14).denominator a
    simp only [SourceBasis.rf14]
    nlinarith [hh]
  · norm_num [BasisData.rf14,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf15_translation (a : ℝ) :
    (BasisData.rf15).eval (a-83/256)=(SourceBasis.rf15).eval a := by
  apply translated_rf_of_scaled (BasisData.rf15) (SourceBasis.rf15) (1/70:ℝ) (1/2:ℝ) a (83/256)
  · have hh := RFChecks.e15n.sound RFChecks.e15n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e15n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e15n.left 0)=integerCoefficients (BasisData.rf15).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e15n.target0=affineShift (SourceBasis.rf15).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf15).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(76965813944320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf15).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(300647710720:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(76965813944320:ℤ)] (a-(83/256:ℝ))=(76965813944320:ℝ) by simp [evalZ,horner]),(show evalZ [(300647710720:ℤ)] (a-(83/256:ℝ))=(300647710720:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf15] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf15).numerator.denominator = 300647710720 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf15).numerator) (a-(83/256:ℝ)) /
      (300647710720:ℝ) = (1/70:ℝ)*evalZ (SourceBasis.rf15).numerator a
    simp only [SourceBasis.rf15]
    nlinarith [hh]
  · have hh := RFChecks.e15d.sound RFChecks.e15d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e15d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e15d.left 0)=factorCoefficients (BasisData.rf15).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e15d.target0=affineShift (SourceBasis.rf15).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf15).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33554432:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf15).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(65536:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33554432:ℤ)] (a-(83/256:ℝ))=(33554432:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf15] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf15).factors = 65536 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf15).factors) (a-(83/256:ℝ)) /
      (65536:ℝ) = (1/2:ℝ)*evalZ (SourceBasis.rf15).denominator a
    simp only [SourceBasis.rf15]
    nlinarith [hh]
  · norm_num [BasisData.rf15,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf16_translation (a : ℝ) :
    (BasisData.rf16).eval (a-83/256)=(SourceBasis.rf16).eval a := by
  apply translated_rf_of_scaled (BasisData.rf16) (SourceBasis.rf16) (1/10:ℝ) (1/10:ℝ) a (83/256)
  · have hh := RFChecks.e16n.sound RFChecks.e16n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e16n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e16n.left 0)=integerCoefficients (BasisData.rf16).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e16n.target0=affineShift (SourceBasis.rf16).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf16).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(42949672960:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf16).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(167772160:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(42949672960:ℤ)] (a-(83/256:ℝ))=(42949672960:ℝ) by simp [evalZ,horner]),(show evalZ [(167772160:ℤ)] (a-(83/256:ℝ))=(167772160:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf16] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf16).numerator.denominator = 167772160 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf16).numerator) (a-(83/256:ℝ)) /
      (167772160:ℝ) = (1/10:ℝ)*evalZ (SourceBasis.rf16).numerator a
    simp only [SourceBasis.rf16]
    nlinarith [hh]
  · have hh := RFChecks.e16d.sound RFChecks.e16d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e16d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e16d.left 0)=factorCoefficients (BasisData.rf16).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e16d.target0=affineShift (SourceBasis.rf16).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf16).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(167772160:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf16).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(65536:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(167772160:ℤ)] (a-(83/256:ℝ))=(167772160:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf16] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf16).factors = 65536 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf16).factors) (a-(83/256:ℝ)) /
      (65536:ℝ) = (1/10:ℝ)*evalZ (SourceBasis.rf16).denominator a
    simp only [SourceBasis.rf16]
    nlinarith [hh]
  · norm_num [BasisData.rf16,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf17_translation (a : ℝ) :
    (BasisData.rf17).eval (a-83/256)=(SourceBasis.rf17).eval a := by
  apply translated_rf_of_scaled (BasisData.rf17) (SourceBasis.rf17) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e17n.sound RFChecks.e17n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e17n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e17n.left 0)=integerCoefficients (BasisData.rf17).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e17n.target0=affineShift (SourceBasis.rf17).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf17).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf17).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(16573246628723425280:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ))=(16971004547812787486720:ℝ) by simp [evalZ,horner]),(show evalZ [(16573246628723425280:ℤ)] (a-(83/256:ℝ))=(16573246628723425280:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf17] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf17).numerator.denominator = 16573246628723425280 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf17).numerator) (a-(83/256:ℝ)) /
      (16573246628723425280:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf17).numerator a
    simp only [SourceBasis.rf17]
    nlinarith [hh]
  · have hh := RFChecks.e17d.sound RFChecks.e17d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e17d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e17d.left 0)=factorCoefficients (BasisData.rf17).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e17d.target0=affineShift (SourceBasis.rf17).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf17).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf17).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf17] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf17).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf17).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf17).denominator a
    simp only [SourceBasis.rf17]
    nlinarith [hh]
  · norm_num [BasisData.rf17,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf18_translation (a : ℝ) :
    (BasisData.rf18).eval (a-83/256)=(SourceBasis.rf18).eval a := by
  apply translated_rf_of_scaled (BasisData.rf18) (SourceBasis.rf18) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e18n.sound RFChecks.e18n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e18n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e18n.left 0)=integerCoefficients (BasisData.rf18).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e18n.target0=affineShift (SourceBasis.rf18).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf18).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf18).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2121375568476598435840:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ))=(4344577164240073596600320:ℝ) by simp [evalZ,horner]),(show evalZ [(2121375568476598435840:ℤ)] (a-(83/256:ℝ))=(2121375568476598435840:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf18] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf18).numerator.denominator = 2121375568476598435840 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf18).numerator) (a-(83/256:ℝ)) /
      (2121375568476598435840:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf18).numerator a
    simp only [SourceBasis.rf18]
    nlinarith [hh]
  · have hh := RFChecks.e18d.sound RFChecks.e18d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e18d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e18d.left 0)=factorCoefficients (BasisData.rf18).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e18d.target0=affineShift (SourceBasis.rf18).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf18).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf18).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf18] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf18).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf18).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf18).denominator a
    simp only [SourceBasis.rf18]
    nlinarith [hh]
  · norm_num [BasisData.rf18,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf19_translation (a : ℝ) :
    (BasisData.rf19).eval (a-83/256)=(SourceBasis.rf19).eval a := by
  apply translated_rf_of_scaled (BasisData.rf19) (SourceBasis.rf19) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e19n.sound RFChecks.e19n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e19n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e19n.left 0)=integerCoefficients (BasisData.rf19).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e19n.target0=affineShift (SourceBasis.rf19).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf19).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf19).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(16573246628723425280:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ))=(16971004547812787486720:ℝ) by simp [evalZ,horner]),(show evalZ [(16573246628723425280:ℤ)] (a-(83/256:ℝ))=(16573246628723425280:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf19] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf19).numerator.denominator = 16573246628723425280 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf19).numerator) (a-(83/256:ℝ)) /
      (16573246628723425280:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf19).numerator a
    simp only [SourceBasis.rf19]
    nlinarith [hh]
  · have hh := RFChecks.e19d.sound RFChecks.e19d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e19d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e19d.left 0)=factorCoefficients (BasisData.rf19).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e19d.target0=affineShift (SourceBasis.rf19).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf19).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf19).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf19] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf19).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf19).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf19).denominator a
    simp only [SourceBasis.rf19]
    nlinarith [hh]
  · norm_num [BasisData.rf19,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf10_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations02 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf20_translation (a : ℝ) :
    (BasisData.rf20).eval (a-83/256)=(SourceBasis.rf20).eval a := by
  apply translated_rf_of_scaled (BasisData.rf20) (SourceBasis.rf20) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e20n.sound RFChecks.e20n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e20n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e20n.left 0)=integerCoefficients (BasisData.rf20).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e20n.target0=affineShift (SourceBasis.rf20).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf20).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2224423508090917681459363840:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf20).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2172288582120036798300160:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2224423508090917681459363840:ℤ)] (a-(83/256:ℝ))=(2224423508090917681459363840:ℝ) by simp [evalZ,horner]),(show evalZ [(2172288582120036798300160:ℤ)] (a-(83/256:ℝ))=(2172288582120036798300160:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf20] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf20).numerator.denominator = 2172288582120036798300160 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf20).numerator) (a-(83/256:ℝ)) /
      (2172288582120036798300160:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf20).numerator a
    simp only [SourceBasis.rf20]
    nlinarith [hh]
  · have hh := RFChecks.e20d.sound RFChecks.e20d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e20d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e20d.left 0)=factorCoefficients (BasisData.rf20).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e20d.target0=affineShift (SourceBasis.rf20).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf20).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf20).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ))=(4503599627370496:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf20] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf20).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf20).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf20).denominator a
    simp only [SourceBasis.rf20]
    nlinarith [hh]
  · norm_num [BasisData.rf20,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf21_translation (a : ℝ) :
    (BasisData.rf21).eval (a-83/256)=(SourceBasis.rf21).eval a := by
  apply translated_rf_of_scaled (BasisData.rf21) (SourceBasis.rf21) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e21n.sound RFChecks.e21n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e21n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e21n.left 0)=integerCoefficients (BasisData.rf21).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e21n.target0=affineShift (SourceBasis.rf21).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf21).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf21).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2121375568476598435840:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ))=(4344577164240073596600320:ℝ) by simp [evalZ,horner]),(show evalZ [(2121375568476598435840:ℤ)] (a-(83/256:ℝ))=(2121375568476598435840:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf21] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf21).numerator.denominator = 2121375568476598435840 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf21).numerator) (a-(83/256:ℝ)) /
      (2121375568476598435840:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf21).numerator a
    simp only [SourceBasis.rf21]
    nlinarith [hh]
  · have hh := RFChecks.e21d.sound RFChecks.e21d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e21d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e21d.left 0)=factorCoefficients (BasisData.rf21).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e21d.target0=affineShift (SourceBasis.rf21).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf21).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf21).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf21] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf21).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf21).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf21).denominator a
    simp only [SourceBasis.rf21]
    nlinarith [hh]
  · norm_num [BasisData.rf21,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf22_translation (a : ℝ) :
    (BasisData.rf22).eval (a-83/256)=(SourceBasis.rf22).eval a := by
  apply translated_rf_of_scaled (BasisData.rf22) (SourceBasis.rf22) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e22n.sound RFChecks.e22n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e22n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e22n.left 0)=integerCoefficients (BasisData.rf22).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e22n.target0=affineShift (SourceBasis.rf22).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf22).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf22).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(265171946059574804480:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ))=(4344577164240073596600320:ℝ) by simp [evalZ,horner]),(show evalZ [(265171946059574804480:ℤ)] (a-(83/256:ℝ))=(265171946059574804480:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf22] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf22).numerator.denominator = 265171946059574804480 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf22).numerator) (a-(83/256:ℝ)) /
      (265171946059574804480:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf22).numerator a
    simp only [SourceBasis.rf22]
    nlinarith [hh]
  · have hh := RFChecks.e22d.sound RFChecks.e22d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e22d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e22d.left 0)=factorCoefficients (BasisData.rf22).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e22d.target0=affineShift (SourceBasis.rf22).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf22).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf22).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf22] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf22).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf22).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf22).denominator a
    simp only [SourceBasis.rf22]
    nlinarith [hh]
  · norm_num [BasisData.rf22,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf23_translation (a : ℝ) :
    (BasisData.rf23).eval (a-83/256)=(SourceBasis.rf23).eval a := by
  apply translated_rf_of_scaled (BasisData.rf23) (SourceBasis.rf23) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e23n.sound RFChecks.e23n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e23n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e23n.left 0)=integerCoefficients (BasisData.rf23).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e23n.target0=affineShift (SourceBasis.rf23).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf23).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(569452418071274926453597143040:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf23).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(278052938511364710182420480:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(569452418071274926453597143040:ℤ)] (a-(83/256:ℝ))=(569452418071274926453597143040:ℝ) by simp [evalZ,horner]),(show evalZ [(278052938511364710182420480:ℤ)] (a-(83/256:ℝ))=(278052938511364710182420480:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf23] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf23).numerator.denominator = 278052938511364710182420480 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf23).numerator) (a-(83/256:ℝ)) /
      (278052938511364710182420480:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf23).numerator a
    simp only [SourceBasis.rf23]
    nlinarith [hh]
  · have hh := RFChecks.e23d.sound RFChecks.e23d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e23d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e23d.left 0)=factorCoefficients (BasisData.rf23).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e23d.target0=affineShift (SourceBasis.rf23).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf23).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf23).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ))=(4503599627370496:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf23] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf23).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf23).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf23).denominator a
    simp only [SourceBasis.rf23]
    nlinarith [hh]
  · norm_num [BasisData.rf23,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf24_translation (a : ℝ) :
    (BasisData.rf24).eval (a-83/256)=(SourceBasis.rf24).eval a := by
  apply translated_rf_of_scaled (BasisData.rf24) (SourceBasis.rf24) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e24n.sound RFChecks.e24n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e24n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e24n.left 0)=integerCoefficients (BasisData.rf24).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e24n.target0=affineShift (SourceBasis.rf24).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf24).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2224423508090917681459363840:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf24).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2172288582120036798300160:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2224423508090917681459363840:ℤ)] (a-(83/256:ℝ))=(2224423508090917681459363840:ℝ) by simp [evalZ,horner]),(show evalZ [(2172288582120036798300160:ℤ)] (a-(83/256:ℝ))=(2172288582120036798300160:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf24] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf24).numerator.denominator = 2172288582120036798300160 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf24).numerator) (a-(83/256:ℝ)) /
      (2172288582120036798300160:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf24).numerator a
    simp only [SourceBasis.rf24]
    nlinarith [hh]
  · have hh := RFChecks.e24d.sound RFChecks.e24d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e24d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e24d.left 0)=factorCoefficients (BasisData.rf24).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e24d.target0=affineShift (SourceBasis.rf24).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf24).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf24).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ))=(4503599627370496:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf24] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf24).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf24).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf24).denominator a
    simp only [SourceBasis.rf24]
    nlinarith [hh]
  · norm_num [BasisData.rf24,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf25_translation (a : ℝ) :
    (BasisData.rf25).eval (a-83/256)=(SourceBasis.rf25).eval a := by
  apply translated_rf_of_scaled (BasisData.rf25) (SourceBasis.rf25) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e25n.sound RFChecks.e25n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e25n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e25n.left 0)=integerCoefficients (BasisData.rf25).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e25n.target0=affineShift (SourceBasis.rf25).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf25).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf25).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(67884018191251149946880:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ))=(1112211754045458840729681920:ℝ) by simp [evalZ,horner]),(show evalZ [(67884018191251149946880:ℤ)] (a-(83/256:ℝ))=(67884018191251149946880:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf25] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf25).numerator.denominator = 67884018191251149946880 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf25).numerator) (a-(83/256:ℝ)) /
      (67884018191251149946880:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf25).numerator a
    simp only [SourceBasis.rf25]
    nlinarith [hh]
  · have hh := RFChecks.e25d.sound RFChecks.e25d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e25d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e25d.left 0)=factorCoefficients (BasisData.rf25).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e25d.target0=affineShift (SourceBasis.rf25).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf25).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf25).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf25] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf25).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf25).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf25).denominator a
    simp only [SourceBasis.rf25]
    nlinarith [hh]
  · norm_num [BasisData.rf25,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf26_translation (a : ℝ) :
    (BasisData.rf26).eval (a-83/256)=(SourceBasis.rf26).eval a := by
  apply translated_rf_of_scaled (BasisData.rf26) (SourceBasis.rf26) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e26n.sound RFChecks.e26n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e26n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e26n.left 0)=integerCoefficients (BasisData.rf26).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e26n.target0=affineShift (SourceBasis.rf26).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf26).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf26).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(271536072765004599787520:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ))=(1112211754045458840729681920:ℝ) by simp [evalZ,horner]),(show evalZ [(271536072765004599787520:ℤ)] (a-(83/256:ℝ))=(271536072765004599787520:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf26] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf26).numerator.denominator = 271536072765004599787520 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf26).numerator) (a-(83/256:ℝ)) /
      (271536072765004599787520:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf26).numerator a
    simp only [SourceBasis.rf26]
    nlinarith [hh]
  · have hh := RFChecks.e26d.sound RFChecks.e26d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e26d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e26d.left 0)=factorCoefficients (BasisData.rf26).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e26d.target0=affineShift (SourceBasis.rf26).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf26).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf26).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf26] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf26).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf26).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf26).denominator a
    simp only [SourceBasis.rf26]
    nlinarith [hh]
  · norm_num [BasisData.rf26,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf27_translation (a : ℝ) :
    (BasisData.rf27).eval (a-83/256)=(SourceBasis.rf27).eval a := by
  apply translated_rf_of_scaled (BasisData.rf27) (SourceBasis.rf27) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e27n.sound RFChecks.e27n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e27n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e27n.left 0)=integerCoefficients (BasisData.rf27).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e27n.target0=affineShift (SourceBasis.rf27).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf27).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf27).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1073741824:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),(show evalZ [(1073741824:ℤ)] (a-(83/256:ℝ))=(1073741824:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf27] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf27).numerator.denominator = 1073741824 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf27).numerator) (a-(83/256:ℝ)) /
      (1073741824:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf27).numerator a
    simp only [SourceBasis.rf27]
    nlinarith [hh]
  · have hh := RFChecks.e27d.sound RFChecks.e27d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e27d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e27d.left 0)=factorCoefficients (BasisData.rf27).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e27d.target0=affineShift (SourceBasis.rf27).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf27).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(256:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf27).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf27] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf27).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf27).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf27).denominator a
    simp only [SourceBasis.rf27]
    nlinarith [hh]
  · norm_num [BasisData.rf27,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf28_translation (a : ℝ) :
    (BasisData.rf28).eval (a-83/256)=(SourceBasis.rf28).eval a := by
  apply translated_rf_of_scaled (BasisData.rf28) (SourceBasis.rf28) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e28n.sound RFChecks.e28n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e28n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e28n.left 0)=integerCoefficients (BasisData.rf28).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e28n.target0=affineShift (SourceBasis.rf28).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf28).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf28).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ))=(16971004547812787486720:ℝ) by simp [evalZ,horner]),(show evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))=(66292986514893701120:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf28] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf28).numerator.denominator = 66292986514893701120 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf28).numerator) (a-(83/256:ℝ)) /
      (66292986514893701120:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf28).numerator a
    simp only [SourceBasis.rf28]
    nlinarith [hh]
  · have hh := RFChecks.e28d.sound RFChecks.e28d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e28d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e28d.left 0)=factorCoefficients (BasisData.rf28).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e28d.target0=affineShift (SourceBasis.rf28).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf28).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf28).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf28] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf28).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf28).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf28).denominator a
    simp only [SourceBasis.rf28]
    nlinarith [hh]
  · norm_num [BasisData.rf28,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf29_translation (a : ℝ) :
    (BasisData.rf29).eval (a-83/256)=(SourceBasis.rf29).eval a := by
  apply translated_rf_of_scaled (BasisData.rf29) (SourceBasis.rf29) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e29n.sound RFChecks.e29n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e29n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e29n.left 0)=integerCoefficients (BasisData.rf29).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e29n.target0=affineShift (SourceBasis.rf29).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf29).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf29).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(8485502273906393743360:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ))=(4344577164240073596600320:ℝ) by simp [evalZ,horner]),(show evalZ [(8485502273906393743360:ℤ)] (a-(83/256:ℝ))=(8485502273906393743360:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf29] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf29).numerator.denominator = 8485502273906393743360 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf29).numerator) (a-(83/256:ℝ)) /
      (8485502273906393743360:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf29).numerator a
    simp only [SourceBasis.rf29]
    nlinarith [hh]
  · have hh := RFChecks.e29d.sound RFChecks.e29d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e29d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e29d.left 0)=factorCoefficients (BasisData.rf29).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e29d.target0=affineShift (SourceBasis.rf29).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf29).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf29).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf29] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf29).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf29).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf29).denominator a
    simp only [SourceBasis.rf29]
    nlinarith [hh]
  · norm_num [BasisData.rf29,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf20_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations03 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf30_translation (a : ℝ) :
    (BasisData.rf30).eval (a-83/256)=(SourceBasis.rf30).eval a := by
  apply translated_rf_of_scaled (BasisData.rf30) (SourceBasis.rf30) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e30n.sound RFChecks.e30n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e30n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e30n.left 0)=integerCoefficients (BasisData.rf30).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e30n.target0=affineShift (SourceBasis.rf30).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf30).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf30).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2121375568476598435840:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ))=(4344577164240073596600320:ℝ) by simp [evalZ,horner]),(show evalZ [(2121375568476598435840:ℤ)] (a-(83/256:ℝ))=(2121375568476598435840:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf30] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf30).numerator.denominator = 2121375568476598435840 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf30).numerator) (a-(83/256:ℝ)) /
      (2121375568476598435840:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf30).numerator a
    simp only [SourceBasis.rf30]
    nlinarith [hh]
  · have hh := RFChecks.e30d.sound RFChecks.e30d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e30d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e30d.left 0)=factorCoefficients (BasisData.rf30).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e30d.target0=affineShift (SourceBasis.rf30).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf30).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf30).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf30] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf30).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf30).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf30).denominator a
    simp only [SourceBasis.rf30]
    nlinarith [hh]
  · norm_num [BasisData.rf30,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf31_translation (a : ℝ) :
    (BasisData.rf31).eval (a-83/256)=(SourceBasis.rf31).eval a := by
  apply translated_rf_of_scaled (BasisData.rf31) (SourceBasis.rf31) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e31n.sound RFChecks.e31n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e31n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e31n.left 0)=integerCoefficients (BasisData.rf31).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e31n.target0=affineShift (SourceBasis.rf31).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf31).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2224423508090917681459363840:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf31).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(8689154328480147193200640:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2224423508090917681459363840:ℤ)] (a-(83/256:ℝ))=(2224423508090917681459363840:ℝ) by simp [evalZ,horner]),(show evalZ [(8689154328480147193200640:ℤ)] (a-(83/256:ℝ))=(8689154328480147193200640:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf31] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf31).numerator.denominator = 8689154328480147193200640 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf31).numerator) (a-(83/256:ℝ)) /
      (8689154328480147193200640:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf31).numerator a
    simp only [SourceBasis.rf31]
    nlinarith [hh]
  · have hh := RFChecks.e31d.sound RFChecks.e31d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e31d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e31d.left 0)=factorCoefficients (BasisData.rf31).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e31d.target0=affineShift (SourceBasis.rf31).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf31).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf31).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ))=(1152921504606846976:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf31] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf31).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf31).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf31).denominator a
    simp only [SourceBasis.rf31]
    nlinarith [hh]
  · norm_num [BasisData.rf31,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf32_translation (a : ℝ) :
    (BasisData.rf32).eval (a-83/256)=(SourceBasis.rf32).eval a := by
  apply translated_rf_of_scaled (BasisData.rf32) (SourceBasis.rf32) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e32n.sound RFChecks.e32n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e32n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e32n.left 0)=integerCoefficients (BasisData.rf32).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e32n.target0=affineShift (SourceBasis.rf32).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf32).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf32).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(271536072765004599787520:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ))=(1112211754045458840729681920:ℝ) by simp [evalZ,horner]),(show evalZ [(271536072765004599787520:ℤ)] (a-(83/256:ℝ))=(271536072765004599787520:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf32] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf32).numerator.denominator = 271536072765004599787520 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf32).numerator) (a-(83/256:ℝ)) /
      (271536072765004599787520:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf32).numerator a
    simp only [SourceBasis.rf32]
    nlinarith [hh]
  · have hh := RFChecks.e32d.sound RFChecks.e32d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e32d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e32d.left 0)=factorCoefficients (BasisData.rf32).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e32d.target0=affineShift (SourceBasis.rf32).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf32).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf32).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf32] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf32).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf32).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf32).denominator a
    simp only [SourceBasis.rf32]
    nlinarith [hh]
  · norm_num [BasisData.rf32,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf33_translation (a : ℝ) :
    (BasisData.rf33).eval (a-83/256)=(SourceBasis.rf33).eval a := by
  apply translated_rf_of_scaled (BasisData.rf33) (SourceBasis.rf33) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e33n.sound RFChecks.e33n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e33n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e33n.left 0)=integerCoefficients (BasisData.rf33).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e33n.target0=affineShift (SourceBasis.rf33).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf33).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf33).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(67884018191251149946880:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ))=(1112211754045458840729681920:ℝ) by simp [evalZ,horner]),(show evalZ [(67884018191251149946880:ℤ)] (a-(83/256:ℝ))=(67884018191251149946880:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf33] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf33).numerator.denominator = 67884018191251149946880 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf33).numerator) (a-(83/256:ℝ)) /
      (67884018191251149946880:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf33).numerator a
    simp only [SourceBasis.rf33]
    nlinarith [hh]
  · have hh := RFChecks.e33d.sound RFChecks.e33d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e33d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e33d.left 0)=factorCoefficients (BasisData.rf33).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e33d.target0=affineShift (SourceBasis.rf33).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf33).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf33).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf33] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf33).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf33).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf33).denominator a
    simp only [SourceBasis.rf33]
    nlinarith [hh]
  · norm_num [BasisData.rf33,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf34_translation (a : ℝ) :
    (BasisData.rf34).eval (a-83/256)=(SourceBasis.rf34).eval a := by
  apply translated_rf_of_scaled (BasisData.rf34) (SourceBasis.rf34) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e34n.sound RFChecks.e34n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e34n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e34n.left 0)=integerCoefficients (BasisData.rf34).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e34n.target0=affineShift (SourceBasis.rf34).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf34).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(569452418071274926453597143040:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf34).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(569452418071274926453597143040:ℤ)] (a-(83/256:ℝ))=(569452418071274926453597143040:ℝ) by simp [evalZ,horner]),(show evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ))=(1112211754045458840729681920:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf34] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf34).numerator.denominator = 1112211754045458840729681920 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf34).numerator) (a-(83/256:ℝ)) /
      (1112211754045458840729681920:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf34).numerator a
    simp only [SourceBasis.rf34]
    nlinarith [hh]
  · have hh := RFChecks.e34d.sound RFChecks.e34d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e34d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e34d.left 0)=factorCoefficients (BasisData.rf34).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e34d.target0=affineShift (SourceBasis.rf34).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf34).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf34).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ))=(1152921504606846976:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf34] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf34).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf34).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf34).denominator a
    simp only [SourceBasis.rf34]
    nlinarith [hh]
  · norm_num [BasisData.rf34,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf35_translation (a : ℝ) :
    (BasisData.rf35).eval (a-83/256)=(SourceBasis.rf35).eval a := by
  apply translated_rf_of_scaled (BasisData.rf35) (SourceBasis.rf35) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e35n.sound RFChecks.e35n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e35n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e35n.left 0)=integerCoefficients (BasisData.rf35).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e35n.target0=affineShift (SourceBasis.rf35).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf35).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(569452418071274926453597143040:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf35).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(8689154328480147193200640:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(569452418071274926453597143040:ℤ)] (a-(83/256:ℝ))=(569452418071274926453597143040:ℝ) by simp [evalZ,horner]),(show evalZ [(8689154328480147193200640:ℤ)] (a-(83/256:ℝ))=(8689154328480147193200640:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf35] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf35).numerator.denominator = 8689154328480147193200640 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf35).numerator) (a-(83/256:ℝ)) /
      (8689154328480147193200640:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf35).numerator a
    simp only [SourceBasis.rf35]
    nlinarith [hh]
  · have hh := RFChecks.e35d.sound RFChecks.e35d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e35d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e35d.left 0)=factorCoefficients (BasisData.rf35).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e35d.target0=affineShift (SourceBasis.rf35).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf35).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf35).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ))=(1152921504606846976:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf35] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf35).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf35).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf35).denominator a
    simp only [SourceBasis.rf35]
    nlinarith [hh]
  · norm_num [BasisData.rf35,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf36_translation (a : ℝ) :
    (BasisData.rf36).eval (a-83/256)=(SourceBasis.rf36).eval a := by
  apply translated_rf_of_scaled (BasisData.rf36) (SourceBasis.rf36) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e36n.sound RFChecks.e36n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e36n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e36n.left 0)=integerCoefficients (BasisData.rf36).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e36n.target0=affineShift (SourceBasis.rf36).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf36).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(284726209035637463226798571520:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf36).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(17378308656960294386401280:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(284726209035637463226798571520:ℤ)] (a-(83/256:ℝ))=(284726209035637463226798571520:ℝ) by simp [evalZ,horner]),(show evalZ [(17378308656960294386401280:ℤ)] (a-(83/256:ℝ))=(17378308656960294386401280:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf36] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf36).numerator.denominator = 17378308656960294386401280 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf36).numerator) (a-(83/256:ℝ)) /
      (17378308656960294386401280:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf36).numerator a
    simp only [SourceBasis.rf36]
    nlinarith [hh]
  · have hh := RFChecks.e36d.sound RFChecks.e36d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e36d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e36d.left 0)=factorCoefficients (BasisData.rf36).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e36d.target0=affineShift (SourceBasis.rf36).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf36).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf36).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf36] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf36).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf36).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf36).denominator a
    simp only [SourceBasis.rf36]
    nlinarith [hh]
  · norm_num [BasisData.rf36,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf37_translation (a : ℝ) :
    (BasisData.rf37).eval (a-83/256)=(SourceBasis.rf37).eval a := by
  apply translated_rf_of_scaled (BasisData.rf37) (SourceBasis.rf37) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e37n.sound RFChecks.e37n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e37n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e37n.left 0)=integerCoefficients (BasisData.rf37).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e37n.target0=affineShift (SourceBasis.rf37).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf37).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(284726209035637463226798571520:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf37).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(69513234627841177545605120:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(284726209035637463226798571520:ℤ)] (a-(83/256:ℝ))=(284726209035637463226798571520:ℝ) by simp [evalZ,horner]),(show evalZ [(69513234627841177545605120:ℤ)] (a-(83/256:ℝ))=(69513234627841177545605120:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf37] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf37).numerator.denominator = 69513234627841177545605120 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf37).numerator) (a-(83/256:ℝ)) /
      (69513234627841177545605120:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf37).numerator a
    simp only [SourceBasis.rf37]
    nlinarith [hh]
  · have hh := RFChecks.e37d.sound RFChecks.e37d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e37d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e37d.left 0)=factorCoefficients (BasisData.rf37).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e37d.target0=affineShift (SourceBasis.rf37).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf37).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf37).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf37] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf37).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf37).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf37).denominator a
    simp only [SourceBasis.rf37]
    nlinarith [hh]
  · norm_num [BasisData.rf37,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf38_translation (a : ℝ) :
    (BasisData.rf38).eval (a-83/256)=(SourceBasis.rf38).eval a := by
  apply translated_rf_of_scaled (BasisData.rf38) (SourceBasis.rf38) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e38n.sound RFChecks.e38n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e38n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e38n.left 0)=integerCoefficients (BasisData.rf38).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e38n.target0=affineShift (SourceBasis.rf38).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf38).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf38).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1073741824:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),(show evalZ [(1073741824:ℤ)] (a-(83/256:ℝ))=(1073741824:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf38] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf38).numerator.denominator = 1073741824 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf38).numerator) (a-(83/256:ℝ)) /
      (1073741824:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf38).numerator a
    simp only [SourceBasis.rf38]
    nlinarith [hh]
  · have hh := RFChecks.e38d.sound RFChecks.e38d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e38d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e38d.left 0)=factorCoefficients (BasisData.rf38).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e38d.target0=affineShift (SourceBasis.rf38).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf38).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(256:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf38).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf38] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf38).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf38).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf38).denominator a
    simp only [SourceBasis.rf38]
    nlinarith [hh]
  · norm_num [BasisData.rf38,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf39_translation (a : ℝ) :
    (BasisData.rf39).eval (a-83/256)=(SourceBasis.rf39).eval a := by
  apply translated_rf_of_scaled (BasisData.rf39) (SourceBasis.rf39) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e39n.sound RFChecks.e39n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e39n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e39n.left 0)=integerCoefficients (BasisData.rf39).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e39n.target0=affineShift (SourceBasis.rf39).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf39).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf39).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(258956978573803520:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))=(66292986514893701120:ℝ) by simp [evalZ,horner]),(show evalZ [(258956978573803520:ℤ)] (a-(83/256:ℝ))=(258956978573803520:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf39] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf39).numerator.denominator = 258956978573803520 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf39).numerator) (a-(83/256:ℝ)) /
      (258956978573803520:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf39).numerator a
    simp only [SourceBasis.rf39]
    nlinarith [hh]
  · have hh := RFChecks.e39d.sound RFChecks.e39d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e39d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e39d.left 0)=factorCoefficients (BasisData.rf39).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e39d.target0=affineShift (SourceBasis.rf39).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf39).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf39).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf39] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf39).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf39).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf39).denominator a
    simp only [SourceBasis.rf39]
    nlinarith [hh]
  · norm_num [BasisData.rf39,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf30_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations04 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf40_translation (a : ℝ) :
    (BasisData.rf40).eval (a-83/256)=(SourceBasis.rf40).eval a := by
  apply translated_rf_of_scaled (BasisData.rf40) (SourceBasis.rf40) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e40n.sound RFChecks.e40n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e40n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e40n.left 0)=integerCoefficients (BasisData.rf40).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e40n.target0=affineShift (SourceBasis.rf40).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf40).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf40).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(33146493257446850560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ))=(16971004547812787486720:ℝ) by simp [evalZ,horner]),(show evalZ [(33146493257446850560:ℤ)] (a-(83/256:ℝ))=(33146493257446850560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf40] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf40).numerator.denominator = 33146493257446850560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf40).numerator) (a-(83/256:ℝ)) /
      (33146493257446850560:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf40).numerator a
    simp only [SourceBasis.rf40]
    nlinarith [hh]
  · have hh := RFChecks.e40d.sound RFChecks.e40d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e40d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e40d.left 0)=factorCoefficients (BasisData.rf40).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e40d.target0=affineShift (SourceBasis.rf40).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf40).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf40).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf40] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf40).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf40).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf40).denominator a
    simp only [SourceBasis.rf40]
    nlinarith [hh]
  · norm_num [BasisData.rf40,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf41_translation (a : ℝ) :
    (BasisData.rf41).eval (a-83/256)=(SourceBasis.rf41).eval a := by
  apply translated_rf_of_scaled (BasisData.rf41) (SourceBasis.rf41) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e41n.sound RFChecks.e41n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e41n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e41n.left 0)=integerCoefficients (BasisData.rf41).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e41n.target0=affineShift (SourceBasis.rf41).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf41).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf41).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(8286623314361712640:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ))=(16971004547812787486720:ℝ) by simp [evalZ,horner]),(show evalZ [(8286623314361712640:ℤ)] (a-(83/256:ℝ))=(8286623314361712640:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf41] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf41).numerator.denominator = 8286623314361712640 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf41).numerator) (a-(83/256:ℝ)) /
      (8286623314361712640:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf41).numerator a
    simp only [SourceBasis.rf41]
    nlinarith [hh]
  · have hh := RFChecks.e41d.sound RFChecks.e41d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e41d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e41d.left 0)=factorCoefficients (BasisData.rf41).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e41d.target0=affineShift (SourceBasis.rf41).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf41).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf41).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf41] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf41).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf41).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf41).denominator a
    simp only [SourceBasis.rf41]
    nlinarith [hh]
  · norm_num [BasisData.rf41,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf42_translation (a : ℝ) :
    (BasisData.rf42).eval (a-83/256)=(SourceBasis.rf42).eval a := by
  apply translated_rf_of_scaled (BasisData.rf42) (SourceBasis.rf42) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e42n.sound RFChecks.e42n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e42n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e42n.left 0)=integerCoefficients (BasisData.rf42).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e42n.target0=affineShift (SourceBasis.rf42).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf42).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8689154328480147193200640:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf42).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(33942009095625574973440:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8689154328480147193200640:ℤ)] (a-(83/256:ℝ))=(8689154328480147193200640:ℝ) by simp [evalZ,horner]),(show evalZ [(33942009095625574973440:ℤ)] (a-(83/256:ℝ))=(33942009095625574973440:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf42] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf42).numerator.denominator = 33942009095625574973440 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf42).numerator) (a-(83/256:ℝ)) /
      (33942009095625574973440:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf42).numerator a
    simp only [SourceBasis.rf42]
    nlinarith [hh]
  · have hh := RFChecks.e42d.sound RFChecks.e42d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e42d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e42d.left 0)=factorCoefficients (BasisData.rf42).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e42d.target0=affineShift (SourceBasis.rf42).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf42).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf42).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ))=(1152921504606846976:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf42] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf42).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf42).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf42).denominator a
    simp only [SourceBasis.rf42]
    nlinarith [hh]
  · norm_num [BasisData.rf42,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf43_translation (a : ℝ) :
    (BasisData.rf43).eval (a-83/256)=(SourceBasis.rf43).eval a := by
  apply translated_rf_of_scaled (BasisData.rf43) (SourceBasis.rf43) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e43n.sound RFChecks.e43n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e43n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e43n.left 0)=integerCoefficients (BasisData.rf43).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e43n.target0=affineShift (SourceBasis.rf43).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf43).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf43).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1060687784238299217920:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ))=(4344577164240073596600320:ℝ) by simp [evalZ,horner]),(show evalZ [(1060687784238299217920:ℤ)] (a-(83/256:ℝ))=(1060687784238299217920:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf43] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf43).numerator.denominator = 1060687784238299217920 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf43).numerator) (a-(83/256:ℝ)) /
      (1060687784238299217920:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf43).numerator a
    simp only [SourceBasis.rf43]
    nlinarith [hh]
  · have hh := RFChecks.e43d.sound RFChecks.e43d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e43d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e43d.left 0)=factorCoefficients (BasisData.rf43).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e43d.target0=affineShift (SourceBasis.rf43).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf43).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf43).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf43] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf43).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf43).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf43).denominator a
    simp only [SourceBasis.rf43]
    nlinarith [hh]
  · norm_num [BasisData.rf43,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf44_translation (a : ℝ) :
    (BasisData.rf44).eval (a-83/256)=(SourceBasis.rf44).eval a := by
  apply translated_rf_of_scaled (BasisData.rf44) (SourceBasis.rf44) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e44n.sound RFChecks.e44n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e44n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e44n.left 0)=integerCoefficients (BasisData.rf44).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e44n.target0=affineShift (SourceBasis.rf44).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf44).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf44).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2121375568476598435840:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ))=(4344577164240073596600320:ℝ) by simp [evalZ,horner]),(show evalZ [(2121375568476598435840:ℤ)] (a-(83/256:ℝ))=(2121375568476598435840:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf44] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf44).numerator.denominator = 2121375568476598435840 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf44).numerator) (a-(83/256:ℝ)) /
      (2121375568476598435840:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf44).numerator a
    simp only [SourceBasis.rf44]
    nlinarith [hh]
  · have hh := RFChecks.e44d.sound RFChecks.e44d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e44d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e44d.left 0)=factorCoefficients (BasisData.rf44).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e44d.target0=affineShift (SourceBasis.rf44).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf44).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf44).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf44] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf44).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf44).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf44).denominator a
    simp only [SourceBasis.rf44]
    nlinarith [hh]
  · norm_num [BasisData.rf44,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf45_translation (a : ℝ) :
    (BasisData.rf45).eval (a-83/256)=(SourceBasis.rf45).eval a := by
  apply translated_rf_of_scaled (BasisData.rf45) (SourceBasis.rf45) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e45n.sound RFChecks.e45n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e45n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e45n.left 0)=integerCoefficients (BasisData.rf45).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e45n.target0=affineShift (SourceBasis.rf45).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf45).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2224423508090917681459363840:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf45).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2224423508090917681459363840:ℤ)] (a-(83/256:ℝ))=(2224423508090917681459363840:ℝ) by simp [evalZ,horner]),(show evalZ [(4344577164240073596600320:ℤ)] (a-(83/256:ℝ))=(4344577164240073596600320:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf45] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf45).numerator.denominator = 4344577164240073596600320 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf45).numerator) (a-(83/256:ℝ)) /
      (4344577164240073596600320:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf45).numerator a
    simp only [SourceBasis.rf45]
    nlinarith [hh]
  · have hh := RFChecks.e45d.sound RFChecks.e45d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e45d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e45d.left 0)=factorCoefficients (BasisData.rf45).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e45d.target0=affineShift (SourceBasis.rf45).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf45).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf45).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ))=(1152921504606846976:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf45] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf45).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf45).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf45).denominator a
    simp only [SourceBasis.rf45]
    nlinarith [hh]
  · norm_num [BasisData.rf45,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf46_translation (a : ℝ) :
    (BasisData.rf46).eval (a-83/256)=(SourceBasis.rf46).eval a := by
  apply translated_rf_of_scaled (BasisData.rf46) (SourceBasis.rf46) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e46n.sound RFChecks.e46n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e46n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e46n.left 0)=integerCoefficients (BasisData.rf46).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e46n.target0=affineShift (SourceBasis.rf46).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf46).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2224423508090917681459363840:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf46).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2172288582120036798300160:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2224423508090917681459363840:ℤ)] (a-(83/256:ℝ))=(2224423508090917681459363840:ℝ) by simp [evalZ,horner]),(show evalZ [(2172288582120036798300160:ℤ)] (a-(83/256:ℝ))=(2172288582120036798300160:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf46] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf46).numerator.denominator = 2172288582120036798300160 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf46).numerator) (a-(83/256:ℝ)) /
      (2172288582120036798300160:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf46).numerator a
    simp only [SourceBasis.rf46]
    nlinarith [hh]
  · have hh := RFChecks.e46d.sound RFChecks.e46d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e46d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e46d.left 0)=factorCoefficients (BasisData.rf46).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e46d.target0=affineShift (SourceBasis.rf46).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf46).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf46).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ))=(1152921504606846976:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf46] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf46).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf46).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf46).denominator a
    simp only [SourceBasis.rf46]
    nlinarith [hh]
  · norm_num [BasisData.rf46,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf47_translation (a : ℝ) :
    (BasisData.rf47).eval (a-83/256)=(SourceBasis.rf47).eval a := by
  apply translated_rf_of_scaled (BasisData.rf47) (SourceBasis.rf47) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e47n.sound RFChecks.e47n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e47n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e47n.left 0)=integerCoefficients (BasisData.rf47).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e47n.target0=affineShift (SourceBasis.rf47).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf47).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf47).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(67884018191251149946880:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ))=(1112211754045458840729681920:ℝ) by simp [evalZ,horner]),(show evalZ [(67884018191251149946880:ℤ)] (a-(83/256:ℝ))=(67884018191251149946880:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf47] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf47).numerator.denominator = 67884018191251149946880 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf47).numerator) (a-(83/256:ℝ)) /
      (67884018191251149946880:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf47).numerator a
    simp only [SourceBasis.rf47]
    nlinarith [hh]
  · have hh := RFChecks.e47d.sound RFChecks.e47d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e47d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e47d.left 0)=factorCoefficients (BasisData.rf47).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e47d.target0=affineShift (SourceBasis.rf47).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf47).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf47).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf47] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf47).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf47).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf47).denominator a
    simp only [SourceBasis.rf47]
    nlinarith [hh]
  · norm_num [BasisData.rf47,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf48_translation (a : ℝ) :
    (BasisData.rf48).eval (a-83/256)=(SourceBasis.rf48).eval a := by
  apply translated_rf_of_scaled (BasisData.rf48) (SourceBasis.rf48) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e48n.sound RFChecks.e48n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e48n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e48n.left 0)=integerCoefficients (BasisData.rf48).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e48n.target0=affineShift (SourceBasis.rf48).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf48).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf48).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1086144291060018399150080:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1112211754045458840729681920:ℤ)] (a-(83/256:ℝ))=(1112211754045458840729681920:ℝ) by simp [evalZ,horner]),(show evalZ [(1086144291060018399150080:ℤ)] (a-(83/256:ℝ))=(1086144291060018399150080:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf48] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf48).numerator.denominator = 1086144291060018399150080 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf48).numerator) (a-(83/256:ℝ)) /
      (1086144291060018399150080:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf48).numerator a
    simp only [SourceBasis.rf48]
    nlinarith [hh]
  · have hh := RFChecks.e48d.sound RFChecks.e48d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e48d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e48d.left 0)=factorCoefficients (BasisData.rf48).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e48d.target0=affineShift (SourceBasis.rf48).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf48).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf48).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf48] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf48).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf48).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf48).denominator a
    simp only [SourceBasis.rf48]
    nlinarith [hh]
  · norm_num [BasisData.rf48,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf49_translation (a : ℝ) :
    (BasisData.rf49).eval (a-83/256)=(SourceBasis.rf49).eval a := by
  apply translated_rf_of_scaled (BasisData.rf49) (SourceBasis.rf49) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e49n.sound RFChecks.e49n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e49n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e49n.left 0)=integerCoefficients (BasisData.rf49).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e49n.target0=affineShift (SourceBasis.rf49).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf49).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4294967296:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf49).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(16777216:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf49] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf49).numerator.denominator = 16777216 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf49).numerator) (a-(83/256:ℝ)) /
      (16777216:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf49).numerator a
    simp only [SourceBasis.rf49]
    nlinarith [hh]
  · have hh := RFChecks.e49d.sound RFChecks.e49d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e49d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e49d.left 0)=factorCoefficients (BasisData.rf49).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e49d.target0=affineShift (SourceBasis.rf49).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf49).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(256:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf49).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf49] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf49).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf49).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf49).denominator a
    simp only [SourceBasis.rf49]
    nlinarith [hh]
  · norm_num [BasisData.rf49,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf40_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations05 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf50_translation (a : ℝ) :
    (BasisData.rf50).eval (a-83/256)=(SourceBasis.rf50).eval a := by
  apply translated_rf_of_scaled (BasisData.rf50) (SourceBasis.rf50) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e50n.sound RFChecks.e50n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e50n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e50n.left 0)=integerCoefficients (BasisData.rf50).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e50n.target0=affineShift (SourceBasis.rf50).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf50).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1011550697553920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf50).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(3951369912320:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1011550697553920:ℤ)] (a-(83/256:ℝ))=(1011550697553920:ℝ) by simp [evalZ,horner]),(show evalZ [(3951369912320:ℤ)] (a-(83/256:ℝ))=(3951369912320:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf50] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf50).numerator.denominator = 3951369912320 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf50).numerator) (a-(83/256:ℝ)) /
      (3951369912320:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf50).numerator a
    simp only [SourceBasis.rf50]
    nlinarith [hh]
  · have hh := RFChecks.e50d.sound RFChecks.e50d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e50d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e50d.left 0)=factorCoefficients (BasisData.rf50).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e50d.target0=affineShift (SourceBasis.rf50).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf50).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf50).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf50] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf50).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf50).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf50).denominator a
    simp only [SourceBasis.rf50]
    nlinarith [hh]
  · norm_num [BasisData.rf50,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf51_translation (a : ℝ) :
    (BasisData.rf51).eval (a-83/256)=(SourceBasis.rf51).eval a := by
  apply translated_rf_of_scaled (BasisData.rf51) (SourceBasis.rf51) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e51n.sound RFChecks.e51n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e51n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e51n.left 0)=integerCoefficients (BasisData.rf51).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e51n.target0=affineShift (SourceBasis.rf51).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf51).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(258956978573803520:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf51).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(505775348776960:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(258956978573803520:ℤ)] (a-(83/256:ℝ))=(258956978573803520:ℝ) by simp [evalZ,horner]),(show evalZ [(505775348776960:ℤ)] (a-(83/256:ℝ))=(505775348776960:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf51] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf51).numerator.denominator = 505775348776960 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf51).numerator) (a-(83/256:ℝ)) /
      (505775348776960:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf51).numerator a
    simp only [SourceBasis.rf51]
    nlinarith [hh]
  · have hh := RFChecks.e51d.sound RFChecks.e51d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e51d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e51d.left 0)=factorCoefficients (BasisData.rf51).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e51d.target0=affineShift (SourceBasis.rf51).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf51).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf51).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf51] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf51).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf51).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf51).denominator a
    simp only [SourceBasis.rf51]
    nlinarith [hh]
  · norm_num [BasisData.rf51,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf52_translation (a : ℝ) :
    (BasisData.rf52).eval (a-83/256)=(SourceBasis.rf52).eval a := by
  apply translated_rf_of_scaled (BasisData.rf52) (SourceBasis.rf52) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e52n.sound RFChecks.e52n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e52n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e52n.left 0)=integerCoefficients (BasisData.rf52).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e52n.target0=affineShift (SourceBasis.rf52).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf52).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(258956978573803520:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf52).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(252887674388480:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(258956978573803520:ℤ)] (a-(83/256:ℝ))=(258956978573803520:ℝ) by simp [evalZ,horner]),(show evalZ [(252887674388480:ℤ)] (a-(83/256:ℝ))=(252887674388480:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf52] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf52).numerator.denominator = 252887674388480 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf52).numerator) (a-(83/256:ℝ)) /
      (252887674388480:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf52).numerator a
    simp only [SourceBasis.rf52]
    nlinarith [hh]
  · have hh := RFChecks.e52d.sound RFChecks.e52d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e52d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e52d.left 0)=factorCoefficients (BasisData.rf52).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e52d.target0=affineShift (SourceBasis.rf52).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf52).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf52).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf52] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf52).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf52).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf52).denominator a
    simp only [SourceBasis.rf52]
    nlinarith [hh]
  · norm_num [BasisData.rf52,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf53_translation (a : ℝ) :
    (BasisData.rf53).eval (a-83/256)=(SourceBasis.rf53).eval a := by
  apply translated_rf_of_scaled (BasisData.rf53) (SourceBasis.rf53) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e53n.sound RFChecks.e53n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e53n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e53n.left 0)=integerCoefficients (BasisData.rf53).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e53n.target0=affineShift (SourceBasis.rf53).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf53).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(132585973029787402240:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf53).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(517913957147607040:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(132585973029787402240:ℤ)] (a-(83/256:ℝ))=(132585973029787402240:ℝ) by simp [evalZ,horner]),(show evalZ [(517913957147607040:ℤ)] (a-(83/256:ℝ))=(517913957147607040:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf53] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf53).numerator.denominator = 517913957147607040 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf53).numerator) (a-(83/256:ℝ)) /
      (517913957147607040:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf53).numerator a
    simp only [SourceBasis.rf53]
    nlinarith [hh]
  · have hh := RFChecks.e53d.sound RFChecks.e53d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e53d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e53d.left 0)=factorCoefficients (BasisData.rf53).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e53d.target0=affineShift (SourceBasis.rf53).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf53).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf53).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ))=(4503599627370496:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf53] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf53).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf53).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf53).denominator a
    simp only [SourceBasis.rf53]
    nlinarith [hh]
  · norm_num [BasisData.rf53,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf54_translation (a : ℝ) :
    (BasisData.rf54).eval (a-83/256)=(SourceBasis.rf54).eval a := by
  apply translated_rf_of_scaled (BasisData.rf54) (SourceBasis.rf54) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e54n.sound RFChecks.e54n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e54n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e54n.left 0)=integerCoefficients (BasisData.rf54).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e54n.target0=affineShift (SourceBasis.rf54).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf54).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf54).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(64739244643450880:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))=(66292986514893701120:ℝ) by simp [evalZ,horner]),(show evalZ [(64739244643450880:ℤ)] (a-(83/256:ℝ))=(64739244643450880:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf54] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf54).numerator.denominator = 64739244643450880 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf54).numerator) (a-(83/256:ℝ)) /
      (64739244643450880:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf54).numerator a
    simp only [SourceBasis.rf54]
    nlinarith [hh]
  · have hh := RFChecks.e54d.sound RFChecks.e54d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e54d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e54d.left 0)=factorCoefficients (BasisData.rf54).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e54d.target0=affineShift (SourceBasis.rf54).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf54).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf54).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf54] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf54).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf54).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf54).denominator a
    simp only [SourceBasis.rf54]
    nlinarith [hh]
  · norm_num [BasisData.rf54,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf55_translation (a : ℝ) :
    (BasisData.rf55).eval (a-83/256)=(SourceBasis.rf55).eval a := by
  apply translated_rf_of_scaled (BasisData.rf55) (SourceBasis.rf55) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e55n.sound RFChecks.e55n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e55n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e55n.left 0)=integerCoefficients (BasisData.rf55).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e55n.target0=affineShift (SourceBasis.rf55).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf55).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf55).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(32369622321725440:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))=(66292986514893701120:ℝ) by simp [evalZ,horner]),(show evalZ [(32369622321725440:ℤ)] (a-(83/256:ℝ))=(32369622321725440:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf55] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf55).numerator.denominator = 32369622321725440 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf55).numerator) (a-(83/256:ℝ)) /
      (32369622321725440:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf55).numerator a
    simp only [SourceBasis.rf55]
    nlinarith [hh]
  · have hh := RFChecks.e55d.sound RFChecks.e55d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e55d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e55d.left 0)=factorCoefficients (BasisData.rf55).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e55d.target0=affineShift (SourceBasis.rf55).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf55).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf55).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf55] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf55).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf55).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf55).denominator a
    simp only [SourceBasis.rf55]
    nlinarith [hh]
  · norm_num [BasisData.rf55,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf56_translation (a : ℝ) :
    (BasisData.rf56).eval (a-83/256)=(SourceBasis.rf56).eval a := by
  apply translated_rf_of_scaled (BasisData.rf56) (SourceBasis.rf56) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e56n.sound RFChecks.e56n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e56n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e56n.left 0)=integerCoefficients (BasisData.rf56).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e56n.target0=affineShift (SourceBasis.rf56).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf56).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33942009095625574973440:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf56).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33942009095625574973440:ℤ)] (a-(83/256:ℝ))=(33942009095625574973440:ℝ) by simp [evalZ,horner]),(show evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))=(66292986514893701120:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf56] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf56).numerator.denominator = 66292986514893701120 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf56).numerator) (a-(83/256:ℝ)) /
      (66292986514893701120:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf56).numerator a
    simp only [SourceBasis.rf56]
    nlinarith [hh]
  · have hh := RFChecks.e56d.sound RFChecks.e56d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e56d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e56d.left 0)=factorCoefficients (BasisData.rf56).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e56d.target0=affineShift (SourceBasis.rf56).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf56).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf56).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ))=(4503599627370496:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf56] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf56).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf56).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf56).denominator a
    simp only [SourceBasis.rf56]
    nlinarith [hh]
  · norm_num [BasisData.rf56,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf57_translation (a : ℝ) :
    (BasisData.rf57).eval (a-83/256)=(SourceBasis.rf57).eval a := by
  apply translated_rf_of_scaled (BasisData.rf57) (SourceBasis.rf57) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e57n.sound RFChecks.e57n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e57n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e57n.left 0)=integerCoefficients (BasisData.rf57).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e57n.target0=affineShift (SourceBasis.rf57).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf57).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33942009095625574973440:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf57).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(33146493257446850560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33942009095625574973440:ℤ)] (a-(83/256:ℝ))=(33942009095625574973440:ℝ) by simp [evalZ,horner]),(show evalZ [(33146493257446850560:ℤ)] (a-(83/256:ℝ))=(33146493257446850560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf57] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf57).numerator.denominator = 33146493257446850560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf57).numerator) (a-(83/256:ℝ)) /
      (33146493257446850560:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf57).numerator a
    simp only [SourceBasis.rf57]
    nlinarith [hh]
  · have hh := RFChecks.e57d.sound RFChecks.e57d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e57d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e57d.left 0)=factorCoefficients (BasisData.rf57).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e57d.target0=affineShift (SourceBasis.rf57).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf57).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf57).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4503599627370496:ℤ)] (a-(83/256:ℝ))=(4503599627370496:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf57] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf57).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf57).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf57).denominator a
    simp only [SourceBasis.rf57]
    nlinarith [hh]
  · norm_num [BasisData.rf57,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf58_translation (a : ℝ) :
    (BasisData.rf58).eval (a-83/256)=(SourceBasis.rf58).eval a := by
  apply translated_rf_of_scaled (BasisData.rf58) (SourceBasis.rf58) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e58n.sound RFChecks.e58n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e58n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e58n.left 0)=integerCoefficients (BasisData.rf58).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e58n.target0=affineShift (SourceBasis.rf58).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf58).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf58).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1035827914295214080:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ))=(16971004547812787486720:ℝ) by simp [evalZ,horner]),(show evalZ [(1035827914295214080:ℤ)] (a-(83/256:ℝ))=(1035827914295214080:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf58] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf58).numerator.denominator = 1035827914295214080 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf58).numerator) (a-(83/256:ℝ)) /
      (1035827914295214080:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf58).numerator a
    simp only [SourceBasis.rf58]
    nlinarith [hh]
  · have hh := RFChecks.e58d.sound RFChecks.e58d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e58d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e58d.left 0)=factorCoefficients (BasisData.rf58).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e58d.target0=affineShift (SourceBasis.rf58).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf58).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf58).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf58] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf58).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf58).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf58).denominator a
    simp only [SourceBasis.rf58]
    nlinarith [hh]
  · norm_num [BasisData.rf58,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf59_translation (a : ℝ) :
    (BasisData.rf59).eval (a-83/256)=(SourceBasis.rf59).eval a := by
  apply translated_rf_of_scaled (BasisData.rf59) (SourceBasis.rf59) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e59n.sound RFChecks.e59n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e59n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e59n.left 0)=integerCoefficients (BasisData.rf59).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e59n.target0=affineShift (SourceBasis.rf59).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf59).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf59).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(16573246628723425280:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ))=(16971004547812787486720:ℝ) by simp [evalZ,horner]),(show evalZ [(16573246628723425280:ℤ)] (a-(83/256:ℝ))=(16573246628723425280:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf59] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf59).numerator.denominator = 16573246628723425280 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf59).numerator) (a-(83/256:ℝ)) /
      (16573246628723425280:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf59).numerator a
    simp only [SourceBasis.rf59]
    nlinarith [hh]
  · have hh := RFChecks.e59d.sound RFChecks.e59d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e59d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e59d.left 0)=factorCoefficients (BasisData.rf59).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e59d.target0=affineShift (SourceBasis.rf59).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf59).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf59).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf59] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf59).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf59).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf59).denominator a
    simp only [SourceBasis.rf59]
    nlinarith [hh]
  · norm_num [BasisData.rf59,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf50_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations06 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf60_translation (a : ℝ) :
    (BasisData.rf60).eval (a-83/256)=(SourceBasis.rf60).eval a := by
  apply translated_rf_of_scaled (BasisData.rf60) (SourceBasis.rf60) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e60n.sound RFChecks.e60n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e60n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e60n.left 0)=integerCoefficients (BasisData.rf60).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e60n.target0=affineShift (SourceBasis.rf60).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf60).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16777216:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf60).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(65536:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf60] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf60).numerator.denominator = 65536 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf60).numerator) (a-(83/256:ℝ)) /
      (65536:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf60).numerator a
    simp only [SourceBasis.rf60]
    nlinarith [hh]
  · have hh := RFChecks.e60d.sound RFChecks.e60d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e60d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e60d.left 0)=factorCoefficients (BasisData.rf60).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e60d.target0=affineShift (SourceBasis.rf60).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf60).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(256:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf60).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf60] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf60).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf60).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf60).denominator a
    simp only [SourceBasis.rf60]
    nlinarith [hh]
  · norm_num [BasisData.rf60,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf61_translation (a : ℝ) :
    (BasisData.rf61).eval (a-83/256)=(SourceBasis.rf61).eval a := by
  apply translated_rf_of_scaled (BasisData.rf61) (SourceBasis.rf61) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e61n.sound RFChecks.e61n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e61n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e61n.left 0)=integerCoefficients (BasisData.rf61).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e61n.target0=affineShift (SourceBasis.rf61).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf61).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1011550697553920:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf61).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(3951369912320:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1011550697553920:ℤ)] (a-(83/256:ℝ))=(1011550697553920:ℝ) by simp [evalZ,horner]),(show evalZ [(3951369912320:ℤ)] (a-(83/256:ℝ))=(3951369912320:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf61] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf61).numerator.denominator = 3951369912320 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf61).numerator) (a-(83/256:ℝ)) /
      (3951369912320:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf61).numerator a
    simp only [SourceBasis.rf61]
    nlinarith [hh]
  · have hh := RFChecks.e61d.sound RFChecks.e61d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e61d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e61d.left 0)=factorCoefficients (BasisData.rf61).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e61d.target0=affineShift (SourceBasis.rf61).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf61).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf61).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf61] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf61).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf61).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf61).denominator a
    simp only [SourceBasis.rf61]
    nlinarith [hh]
  · norm_num [BasisData.rf61,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf62_translation (a : ℝ) :
    (BasisData.rf62).eval (a-83/256)=(SourceBasis.rf62).eval a := by
  apply translated_rf_of_scaled (BasisData.rf62) (SourceBasis.rf62) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e62n.sound RFChecks.e62n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e62n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e62n.left 0)=integerCoefficients (BasisData.rf62).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e62n.target0=affineShift (SourceBasis.rf62).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf62).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(258956978573803520:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf62).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(505775348776960:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(258956978573803520:ℤ)] (a-(83/256:ℝ))=(258956978573803520:ℝ) by simp [evalZ,horner]),(show evalZ [(505775348776960:ℤ)] (a-(83/256:ℝ))=(505775348776960:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf62] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf62).numerator.denominator = 505775348776960 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf62).numerator) (a-(83/256:ℝ)) /
      (505775348776960:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf62).numerator a
    simp only [SourceBasis.rf62]
    nlinarith [hh]
  · have hh := RFChecks.e62d.sound RFChecks.e62d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e62d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e62d.left 0)=factorCoefficients (BasisData.rf62).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e62d.target0=affineShift (SourceBasis.rf62).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf62).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf62).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf62] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf62).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf62).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf62).denominator a
    simp only [SourceBasis.rf62]
    nlinarith [hh]
  · norm_num [BasisData.rf62,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf63_translation (a : ℝ) :
    (BasisData.rf63).eval (a-83/256)=(SourceBasis.rf63).eval a := by
  apply translated_rf_of_scaled (BasisData.rf63) (SourceBasis.rf63) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e63n.sound RFChecks.e63n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e63n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e63n.left 0)=integerCoefficients (BasisData.rf63).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e63n.target0=affineShift (SourceBasis.rf63).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf63).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(258956978573803520:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf63).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(63221918597120:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(258956978573803520:ℤ)] (a-(83/256:ℝ))=(258956978573803520:ℝ) by simp [evalZ,horner]),(show evalZ [(63221918597120:ℤ)] (a-(83/256:ℝ))=(63221918597120:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf63] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf63).numerator.denominator = 63221918597120 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf63).numerator) (a-(83/256:ℝ)) /
      (63221918597120:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf63).numerator a
    simp only [SourceBasis.rf63]
    nlinarith [hh]
  · have hh := RFChecks.e63d.sound RFChecks.e63d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e63d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e63d.left 0)=factorCoefficients (BasisData.rf63).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e63d.target0=affineShift (SourceBasis.rf63).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf63).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf63).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf63] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf63).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf63).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf63).denominator a
    simp only [SourceBasis.rf63]
    nlinarith [hh]
  · norm_num [BasisData.rf63,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf64_translation (a : ℝ) :
    (BasisData.rf64).eval (a-83/256)=(SourceBasis.rf64).eval a := by
  apply translated_rf_of_scaled (BasisData.rf64) (SourceBasis.rf64) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e64n.sound RFChecks.e64n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e64n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e64n.left 0)=integerCoefficients (BasisData.rf64).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e64n.target0=affineShift (SourceBasis.rf64).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf64).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(132585973029787402240:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf64).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(517913957147607040:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(132585973029787402240:ℤ)] (a-(83/256:ℝ))=(132585973029787402240:ℝ) by simp [evalZ,horner]),(show evalZ [(517913957147607040:ℤ)] (a-(83/256:ℝ))=(517913957147607040:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf64] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf64).numerator.denominator = 517913957147607040 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf64).numerator) (a-(83/256:ℝ)) /
      (517913957147607040:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf64).numerator a
    simp only [SourceBasis.rf64]
    nlinarith [hh]
  · have hh := RFChecks.e64d.sound RFChecks.e64d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e64d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e64d.left 0)=factorCoefficients (BasisData.rf64).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e64d.target0=affineShift (SourceBasis.rf64).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf64).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf64).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ))=(1152921504606846976:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf64] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf64).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf64).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf64).denominator a
    simp only [SourceBasis.rf64]
    nlinarith [hh]
  · norm_num [BasisData.rf64,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf65_translation (a : ℝ) :
    (BasisData.rf65).eval (a-83/256)=(SourceBasis.rf65).eval a := by
  apply translated_rf_of_scaled (BasisData.rf65) (SourceBasis.rf65) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e65n.sound RFChecks.e65n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e65n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e65n.left 0)=integerCoefficients (BasisData.rf65).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e65n.target0=affineShift (SourceBasis.rf65).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf65).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf65).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(16184811160862720:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))=(66292986514893701120:ℝ) by simp [evalZ,horner]),(show evalZ [(16184811160862720:ℤ)] (a-(83/256:ℝ))=(16184811160862720:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf65] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf65).numerator.denominator = 16184811160862720 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf65).numerator) (a-(83/256:ℝ)) /
      (16184811160862720:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf65).numerator a
    simp only [SourceBasis.rf65]
    nlinarith [hh]
  · have hh := RFChecks.e65d.sound RFChecks.e65d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e65d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e65d.left 0)=factorCoefficients (BasisData.rf65).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e65d.target0=affineShift (SourceBasis.rf65).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf65).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf65).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf65] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf65).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf65).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf65).denominator a
    simp only [SourceBasis.rf65]
    nlinarith [hh]
  · norm_num [BasisData.rf65,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf66_translation (a : ℝ) :
    (BasisData.rf66).eval (a-83/256)=(SourceBasis.rf66).eval a := by
  apply translated_rf_of_scaled (BasisData.rf66) (SourceBasis.rf66) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e66n.sound RFChecks.e66n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e66n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e66n.left 0)=integerCoefficients (BasisData.rf66).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e66n.target0=affineShift (SourceBasis.rf66).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf66).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf66).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(64739244643450880:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))=(66292986514893701120:ℝ) by simp [evalZ,horner]),(show evalZ [(64739244643450880:ℤ)] (a-(83/256:ℝ))=(64739244643450880:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf66] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf66).numerator.denominator = 64739244643450880 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf66).numerator) (a-(83/256:ℝ)) /
      (64739244643450880:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf66).numerator a
    simp only [SourceBasis.rf66]
    nlinarith [hh]
  · have hh := RFChecks.e66d.sound RFChecks.e66d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e66d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e66d.left 0)=factorCoefficients (BasisData.rf66).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e66d.target0=affineShift (SourceBasis.rf66).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf66).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf66).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf66] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf66).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf66).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf66).denominator a
    simp only [SourceBasis.rf66]
    nlinarith [hh]
  · norm_num [BasisData.rf66,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf67_translation (a : ℝ) :
    (BasisData.rf67).eval (a-83/256)=(SourceBasis.rf67).eval a := by
  apply translated_rf_of_scaled (BasisData.rf67) (SourceBasis.rf67) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e67n.sound RFChecks.e67n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e67n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e67n.left 0)=integerCoefficients (BasisData.rf67).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e67n.target0=affineShift (SourceBasis.rf67).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf67).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33942009095625574973440:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf67).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33942009095625574973440:ℤ)] (a-(83/256:ℝ))=(33942009095625574973440:ℝ) by simp [evalZ,horner]),(show evalZ [(66292986514893701120:ℤ)] (a-(83/256:ℝ))=(66292986514893701120:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf67] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf67).numerator.denominator = 66292986514893701120 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf67).numerator) (a-(83/256:ℝ)) /
      (66292986514893701120:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf67).numerator a
    simp only [SourceBasis.rf67]
    nlinarith [hh]
  · have hh := RFChecks.e67d.sound RFChecks.e67d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e67d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e67d.left 0)=factorCoefficients (BasisData.rf67).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e67d.target0=affineShift (SourceBasis.rf67).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf67).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf67).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ))=(1152921504606846976:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf67] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf67).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf67).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf67).denominator a
    simp only [SourceBasis.rf67]
    nlinarith [hh]
  · norm_num [BasisData.rf67,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf68_translation (a : ℝ) :
    (BasisData.rf68).eval (a-83/256)=(SourceBasis.rf68).eval a := by
  apply translated_rf_of_scaled (BasisData.rf68) (SourceBasis.rf68) (1/1840:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e68n.sound RFChecks.e68n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e68n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e68n.left 0)=integerCoefficients (BasisData.rf68).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e68n.target0=affineShift (SourceBasis.rf68).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf68).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(33942009095625574973440:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf68).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(33146493257446850560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(33942009095625574973440:ℤ)] (a-(83/256:ℝ))=(33942009095625574973440:ℝ) by simp [evalZ,horner]),(show evalZ [(33146493257446850560:ℤ)] (a-(83/256:ℝ))=(33146493257446850560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf68] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf68).numerator.denominator = 33146493257446850560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf68).numerator) (a-(83/256:ℝ)) /
      (33146493257446850560:ℝ) = (1/1840:ℝ)*evalZ (SourceBasis.rf68).numerator a
    simp only [SourceBasis.rf68]
    nlinarith [hh]
  · have hh := RFChecks.e68d.sound RFChecks.e68d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e68d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e68d.left 0)=factorCoefficients (BasisData.rf68).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e68d.target0=affineShift (SourceBasis.rf68).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf68).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf68).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1152921504606846976:ℤ)] (a-(83/256:ℝ))=(1152921504606846976:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf68] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf68).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf68).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf68).denominator a
    simp only [SourceBasis.rf68]
    nlinarith [hh]
  · norm_num [BasisData.rf68,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf69_translation (a : ℝ) :
    (BasisData.rf69).eval (a-83/256)=(SourceBasis.rf69).eval a := by
  apply translated_rf_of_scaled (BasisData.rf69) (SourceBasis.rf69) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e69n.sound RFChecks.e69n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e69n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e69n.left 0)=integerCoefficients (BasisData.rf69).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e69n.target0=affineShift (SourceBasis.rf69).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf69).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf69).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(16573246628723425280:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ))=(16971004547812787486720:ℝ) by simp [evalZ,horner]),(show evalZ [(16573246628723425280:ℤ)] (a-(83/256:ℝ))=(16573246628723425280:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf69] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf69).numerator.denominator = 16573246628723425280 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf69).numerator) (a-(83/256:ℝ)) /
      (16573246628723425280:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf69).numerator a
    simp only [SourceBasis.rf69]
    nlinarith [hh]
  · have hh := RFChecks.e69d.sound RFChecks.e69d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e69d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e69d.left 0)=factorCoefficients (BasisData.rf69).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e69d.target0=affineShift (SourceBasis.rf69).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf69).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf69).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf69] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf69).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf69).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf69).denominator a
    simp only [SourceBasis.rf69]
    nlinarith [hh]
  · norm_num [BasisData.rf69,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf60_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations07 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf70_translation (a : ℝ) :
    (BasisData.rf70).eval (a-83/256)=(SourceBasis.rf70).eval a := by
  apply translated_rf_of_scaled (BasisData.rf70) (SourceBasis.rf70) (1/920:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e70n.sound RFChecks.e70n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e70n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e70n.left 0)=integerCoefficients (BasisData.rf70).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e70n.target0=affineShift (SourceBasis.rf70).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf70).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf70).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(16573246628723425280:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16971004547812787486720:ℤ)] (a-(83/256:ℝ))=(16971004547812787486720:ℝ) by simp [evalZ,horner]),(show evalZ [(16573246628723425280:ℤ)] (a-(83/256:ℝ))=(16573246628723425280:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf70] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf70).numerator.denominator = 16573246628723425280 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf70).numerator) (a-(83/256:ℝ)) /
      (16573246628723425280:ℝ) = (1/920:ℝ)*evalZ (SourceBasis.rf70).numerator a
    simp only [SourceBasis.rf70]
    nlinarith [hh]
  · have hh := RFChecks.e70d.sound RFChecks.e70d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e70d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e70d.left 0)=factorCoefficients (BasisData.rf70).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e70d.target0=affineShift (SourceBasis.rf70).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf70).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf70).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(576460752303423488:ℤ)] (a-(83/256:ℝ))=(576460752303423488:ℝ) by simp [evalZ,horner]),(show evalZ [(281474976710656:ℤ)] (a-(83/256:ℝ))=(281474976710656:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf70] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf70).factors = 281474976710656 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf70).factors) (a-(83/256:ℝ)) /
      (281474976710656:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf70).denominator a
    simp only [SourceBasis.rf70]
    nlinarith [hh]
  · norm_num [BasisData.rf70,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf71_translation (a : ℝ) :
    (BasisData.rf71).eval (a-83/256)=(SourceBasis.rf71).eval a := by
  apply translated_rf_of_scaled (BasisData.rf71) (SourceBasis.rf71) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e71n.sound RFChecks.e71n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e71n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e71n.left 0)=integerCoefficients (BasisData.rf71).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e71n.target0=affineShift (SourceBasis.rf71).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf71).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(65536:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf71).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf71] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf71).numerator.denominator = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf71).numerator) (a-(83/256:ℝ)) /
      (256:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf71).numerator a
    simp only [SourceBasis.rf71]
    nlinarith [hh]
  · have hh := RFChecks.e71d.sound RFChecks.e71d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e71d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e71d.left 0)=factorCoefficients (BasisData.rf71).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e71d.target0=affineShift (SourceBasis.rf71).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf71).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(256:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf71).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf71] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf71).factors = 1 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf71).factors) (a-(83/256:ℝ)) /
      (1:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf71).denominator a
    simp only [SourceBasis.rf71]
    nlinarith [hh]
  · norm_num [BasisData.rf71,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf72_translation (a : ℝ) :
    (BasisData.rf72).eval (a-83/256)=(SourceBasis.rf72).eval a := by
  apply translated_rf_of_scaled (BasisData.rf72) (SourceBasis.rf72) (1/40:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e72n.sound RFChecks.e72n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e72n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e72n.left 0)=integerCoefficients (BasisData.rf72).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e72n.target0=affineShift (SourceBasis.rf72).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf72).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2882303761517117440:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf72).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2814749767106560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2882303761517117440:ℤ)] (a-(83/256:ℝ))=(2882303761517117440:ℝ) by simp [evalZ,horner]),(show evalZ [(2814749767106560:ℤ)] (a-(83/256:ℝ))=(2814749767106560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf72] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf72).numerator.denominator = 2814749767106560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf72).numerator) (a-(83/256:ℝ)) /
      (2814749767106560:ℝ) = (1/40:ℝ)*evalZ (SourceBasis.rf72).numerator a
    simp only [SourceBasis.rf72]
    nlinarith [hh]
  · have hh := RFChecks.e72d.sound RFChecks.e72d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e72d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e72d.left 0)=factorCoefficients (BasisData.rf72).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e72d.target0=affineShift (SourceBasis.rf72).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf72).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf72).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ))=(8796093022208:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf72] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf72).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf72).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf72).denominator a
    simp only [SourceBasis.rf72]
    nlinarith [hh]
  · norm_num [BasisData.rf72,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf73_translation (a : ℝ) :
    (BasisData.rf73).eval (a-83/256)=(SourceBasis.rf73).eval a := by
  apply translated_rf_of_scaled (BasisData.rf73) (SourceBasis.rf73) (1/40:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e73n.sound RFChecks.e73n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e73n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e73n.left 0)=integerCoefficients (BasisData.rf73).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e73n.target0=affineShift (SourceBasis.rf73).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf73).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(737869762948382064640:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf73).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(360287970189639680:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(737869762948382064640:ℤ)] (a-(83/256:ℝ))=(737869762948382064640:ℝ) by simp [evalZ,horner]),(show evalZ [(360287970189639680:ℤ)] (a-(83/256:ℝ))=(360287970189639680:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf73] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf73).numerator.denominator = 360287970189639680 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf73).numerator) (a-(83/256:ℝ)) /
      (360287970189639680:ℝ) = (1/40:ℝ)*evalZ (SourceBasis.rf73).numerator a
    simp only [SourceBasis.rf73]
    nlinarith [hh]
  · have hh := RFChecks.e73d.sound RFChecks.e73d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e73d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e73d.left 0)=factorCoefficients (BasisData.rf73).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e73d.target0=affineShift (SourceBasis.rf73).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf73).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf73).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ))=(8796093022208:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf73] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf73).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf73).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf73).denominator a
    simp only [SourceBasis.rf73]
    nlinarith [hh]
  · norm_num [BasisData.rf73,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf74_translation (a : ℝ) :
    (BasisData.rf74).eval (a-83/256)=(SourceBasis.rf74).eval a := by
  apply translated_rf_of_scaled (BasisData.rf74) (SourceBasis.rf74) (1/40:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e74n.sound RFChecks.e74n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e74n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e74n.left 0)=integerCoefficients (BasisData.rf74).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e74n.target0=affineShift (SourceBasis.rf74).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf74).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2882303761517117440:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf74).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2814749767106560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2882303761517117440:ℤ)] (a-(83/256:ℝ))=(2882303761517117440:ℝ) by simp [evalZ,horner]),(show evalZ [(2814749767106560:ℤ)] (a-(83/256:ℝ))=(2814749767106560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf74] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf74).numerator.denominator = 2814749767106560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf74).numerator) (a-(83/256:ℝ)) /
      (2814749767106560:ℝ) = (1/40:ℝ)*evalZ (SourceBasis.rf74).numerator a
    simp only [SourceBasis.rf74]
    nlinarith [hh]
  · have hh := RFChecks.e74d.sound RFChecks.e74d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e74d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e74d.left 0)=factorCoefficients (BasisData.rf74).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e74d.target0=affineShift (SourceBasis.rf74).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf74).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf74).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ))=(8796093022208:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf74] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf74).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf74).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf74).denominator a
    simp only [SourceBasis.rf74]
    nlinarith [hh]
  · norm_num [BasisData.rf74,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf75_translation (a : ℝ) :
    (BasisData.rf75).eval (a-83/256)=(SourceBasis.rf75).eval a := by
  apply translated_rf_of_scaled (BasisData.rf75) (SourceBasis.rf75) (1/80:ℝ) (1/16:ℝ) a (83/256)
  · have hh := RFChecks.e75n.sound RFChecks.e75n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e75n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e75n.left 0)=integerCoefficients (BasisData.rf75).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e75n.target0=affineShift (SourceBasis.rf75).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf75).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(377789318629571617095680:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf75).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(368934881474191032320:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(377789318629571617095680:ℤ)] (a-(83/256:ℝ))=(377789318629571617095680:ℝ) by simp [evalZ,horner]),(show evalZ [(368934881474191032320:ℤ)] (a-(83/256:ℝ))=(368934881474191032320:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf75] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf75).numerator.denominator = 368934881474191032320 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf75).numerator) (a-(83/256:ℝ)) /
      (368934881474191032320:ℝ) = (1/80:ℝ)*evalZ (SourceBasis.rf75).numerator a
    simp only [SourceBasis.rf75]
    nlinarith [hh]
  · have hh := RFChecks.e75d.sound RFChecks.e75d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e75d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e75d.left 0)=factorCoefficients (BasisData.rf75).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e75d.target0=affineShift (SourceBasis.rf75).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf75).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(17592186044416:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf75).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(17592186044416:ℤ)] (a-(83/256:ℝ))=(17592186044416:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf75] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf75).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf75).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/16:ℝ)*evalZ (SourceBasis.rf75).denominator a
    simp only [SourceBasis.rf75]
    nlinarith [hh]
  · norm_num [BasisData.rf75,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf76_translation (a : ℝ) :
    (BasisData.rf76).eval (a-83/256)=(SourceBasis.rf76).eval a := by
  apply translated_rf_of_scaled (BasisData.rf76) (SourceBasis.rf76) (1/40:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e76n.sound RFChecks.e76n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e76n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e76n.left 0)=integerCoefficients (BasisData.rf76).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e76n.target0=affineShift (SourceBasis.rf76).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf76).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(737869762948382064640:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf76).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(360287970189639680:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(737869762948382064640:ℤ)] (a-(83/256:ℝ))=(737869762948382064640:ℝ) by simp [evalZ,horner]),(show evalZ [(360287970189639680:ℤ)] (a-(83/256:ℝ))=(360287970189639680:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf76] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf76).numerator.denominator = 360287970189639680 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf76).numerator) (a-(83/256:ℝ)) /
      (360287970189639680:ℝ) = (1/40:ℝ)*evalZ (SourceBasis.rf76).numerator a
    simp only [SourceBasis.rf76]
    nlinarith [hh]
  · have hh := RFChecks.e76d.sound RFChecks.e76d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e76d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e76d.left 0)=factorCoefficients (BasisData.rf76).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e76d.target0=affineShift (SourceBasis.rf76).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf76).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf76).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ))=(8796093022208:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf76] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf76).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf76).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf76).denominator a
    simp only [SourceBasis.rf76]
    nlinarith [hh]
  · norm_num [BasisData.rf76,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf77_translation (a : ℝ) :
    (BasisData.rf77).eval (a-83/256)=(SourceBasis.rf77).eval a := by
  apply translated_rf_of_scaled (BasisData.rf77) (SourceBasis.rf77) (1/40:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e77n.sound RFChecks.e77n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e77n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e77n.left 0)=integerCoefficients (BasisData.rf77).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e77n.target0=affineShift (SourceBasis.rf77).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf77).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(737869762948382064640:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf77).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(360287970189639680:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(737869762948382064640:ℤ)] (a-(83/256:ℝ))=(737869762948382064640:ℝ) by simp [evalZ,horner]),(show evalZ [(360287970189639680:ℤ)] (a-(83/256:ℝ))=(360287970189639680:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf77] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf77).numerator.denominator = 360287970189639680 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf77).numerator) (a-(83/256:ℝ)) /
      (360287970189639680:ℝ) = (1/40:ℝ)*evalZ (SourceBasis.rf77).numerator a
    simp only [SourceBasis.rf77]
    nlinarith [hh]
  · have hh := RFChecks.e77d.sound RFChecks.e77d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e77d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e77d.left 0)=factorCoefficients (BasisData.rf77).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e77d.target0=affineShift (SourceBasis.rf77).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf77).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf77).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8796093022208:ℤ)] (a-(83/256:ℝ))=(8796093022208:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf77] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf77).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf77).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf77).denominator a
    simp only [SourceBasis.rf77]
    nlinarith [hh]
  · norm_num [BasisData.rf77,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf78_translation (a : ℝ) :
    (BasisData.rf78).eval (a-83/256)=(SourceBasis.rf78).eval a := by
  apply translated_rf_of_scaled (BasisData.rf78) (SourceBasis.rf78) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e78n.sound RFChecks.e78n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e78n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e78n.left 0)=integerCoefficients (BasisData.rf78).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e78n.target0=affineShift (SourceBasis.rf78).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf78).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf78).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(2147483648:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),(show evalZ [(2147483648:ℤ)] (a-(83/256:ℝ))=(2147483648:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf78] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf78).numerator.denominator = 2147483648 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf78).numerator) (a-(83/256:ℝ)) /
      (2147483648:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf78).numerator a
    simp only [SourceBasis.rf78]
    nlinarith [hh]
  · have hh := RFChecks.e78d.sound RFChecks.e78d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e78d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e78d.left 0)=factorCoefficients (BasisData.rf78).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e78d.target0=affineShift (SourceBasis.rf78).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf78).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(65536:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf78).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf78] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf78).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf78).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf78).denominator a
    simp only [SourceBasis.rf78]
    nlinarith [hh]
  · norm_num [BasisData.rf78,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf79_translation (a : ℝ) :
    (BasisData.rf79).eval (a-83/256)=(SourceBasis.rf79).eval a := by
  apply translated_rf_of_scaled (BasisData.rf79) (SourceBasis.rf79) (1/120:ℝ) (1/24:ℝ) a (83/256)
  · have hh := RFChecks.e79n.sound RFChecks.e79n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e79n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e79n.left 0)=integerCoefficients (BasisData.rf79).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e79n.target0=affineShift (SourceBasis.rf79).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf79).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf79).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(33776997205278720:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(8646911284551352320:ℤ)] (a-(83/256:ℝ))=(8646911284551352320:ℝ) by simp [evalZ,horner]),(show evalZ [(33776997205278720:ℤ)] (a-(83/256:ℝ))=(33776997205278720:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf79] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf79).numerator.denominator = 33776997205278720 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf79).numerator) (a-(83/256:ℝ)) /
      (33776997205278720:ℝ) = (1/120:ℝ)*evalZ (SourceBasis.rf79).numerator a
    simp only [SourceBasis.rf79]
    nlinarith [hh]
  · have hh := RFChecks.e79d.sound RFChecks.e79d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e79d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e79d.left 0)=factorCoefficients (BasisData.rf79).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e79d.target0=affineShift (SourceBasis.rf79).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf79).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf79).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(26388279066624:ℤ)] (a-(83/256:ℝ))=(26388279066624:ℝ) by simp [evalZ,horner]),(show evalZ [(4294967296:ℤ)] (a-(83/256:ℝ))=(4294967296:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf79] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf79).factors = 4294967296 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf79).factors) (a-(83/256:ℝ)) /
      (4294967296:ℝ) = (1/24:ℝ)*evalZ (SourceBasis.rf79).denominator a
    simp only [SourceBasis.rf79]
    nlinarith [hh]
  · norm_num [BasisData.rf79,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf70_translation
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RFTranslations14 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure.Packed
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
theorem rf140_translation (a : ℝ) :
    (BasisData.rf140).eval (a-83/256)=(SourceBasis.rf140).eval a := by
  apply translated_rf_of_scaled (BasisData.rf140) (SourceBasis.rf140) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e140n.sound RFChecks.e140n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e140n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e140n.left 0)=integerCoefficients (BasisData.rf140).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e140n.target0=affineShift (SourceBasis.rf140).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf140).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(5629499534213120:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf140).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1374389534720:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(5629499534213120:ℤ)] (a-(83/256:ℝ))=(5629499534213120:ℝ) by simp [evalZ,horner]),(show evalZ [(1374389534720:ℤ)] (a-(83/256:ℝ))=(1374389534720:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf140] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf140).numerator.denominator = 1374389534720 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf140).numerator) (a-(83/256:ℝ)) /
      (1374389534720:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf140).numerator a
    simp only [SourceBasis.rf140]
    nlinarith [hh]
  · have hh := RFChecks.e140d.sound RFChecks.e140d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e140d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e140d.left 0)=factorCoefficients (BasisData.rf140).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e140d.target0=affineShift (SourceBasis.rf140).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf140).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf140).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ))=(1125899906842624:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf140] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf140).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf140).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf140).denominator a
    simp only [SourceBasis.rf140]
    nlinarith [hh]
  · norm_num [BasisData.rf140,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf141_translation (a : ℝ) :
    (BasisData.rf141).eval (a-83/256)=(SourceBasis.rf141).eval a := by
  apply translated_rf_of_scaled (BasisData.rf141) (SourceBasis.rf141) (1/40:ℝ) (1/8:ℝ) a (83/256)
  · have hh := RFChecks.e141n.sound RFChecks.e141n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e141n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e141n.left 0)=integerCoefficients (BasisData.rf141).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e141n.target0=affineShift (SourceBasis.rf141).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf141).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2882303761517117440:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf141).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(11258999068426240:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2882303761517117440:ℤ)] (a-(83/256:ℝ))=(2882303761517117440:ℝ) by simp [evalZ,horner]),(show evalZ [(11258999068426240:ℤ)] (a-(83/256:ℝ))=(11258999068426240:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf141] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf141).numerator.denominator = 11258999068426240 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf141).numerator) (a-(83/256:ℝ)) /
      (11258999068426240:ℝ) = (1/40:ℝ)*evalZ (SourceBasis.rf141).numerator a
    simp only [SourceBasis.rf141]
    nlinarith [hh]
  · have hh := RFChecks.e141d.sound RFChecks.e141d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e141d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e141d.left 0)=factorCoefficients (BasisData.rf141).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e141d.target0=affineShift (SourceBasis.rf141).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf141).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf141).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(2251799813685248:ℤ)] (a-(83/256:ℝ))=(2251799813685248:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf141] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf141).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf141).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/8:ℝ)*evalZ (SourceBasis.rf141).denominator a
    simp only [SourceBasis.rf141]
    nlinarith [hh]
  · norm_num [BasisData.rf141,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf142_translation (a : ℝ) :
    (BasisData.rf142).eval (a-83/256)=(SourceBasis.rf142).eval a := by
  apply translated_rf_of_scaled (BasisData.rf142) (SourceBasis.rf142) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e142n.sound RFChecks.e142n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e142n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e142n.left 0)=integerCoefficients (BasisData.rf142).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e142n.target0=affineShift (SourceBasis.rf142).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf142).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf142).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(351843720888320:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ))=(1441151880758558720:ℝ) by simp [evalZ,horner]),(show evalZ [(351843720888320:ℤ)] (a-(83/256:ℝ))=(351843720888320:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf142] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf142).numerator.denominator = 351843720888320 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf142).numerator) (a-(83/256:ℝ)) /
      (351843720888320:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf142).numerator a
    simp only [SourceBasis.rf142]
    nlinarith [hh]
  · have hh := RFChecks.e142d.sound RFChecks.e142d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e142d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e142d.left 0)=factorCoefficients (BasisData.rf142).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e142d.target0=affineShift (SourceBasis.rf142).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf142).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf142).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ))=(1125899906842624:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf142] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf142).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf142).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf142).denominator a
    simp only [SourceBasis.rf142]
    nlinarith [hh]
  · norm_num [BasisData.rf142,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf143_translation (a : ℝ) :
    (BasisData.rf143).eval (a-83/256)=(SourceBasis.rf143).eval a := by
  apply translated_rf_of_scaled (BasisData.rf143) (SourceBasis.rf143) (1/20:ℝ) (1/4:ℝ) a (83/256)
  · have hh := RFChecks.e143n.sound RFChecks.e143n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e143n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e143n.left 0)=integerCoefficients (BasisData.rf143).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e143n.target0=affineShift (SourceBasis.rf143).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf143).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf143).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(1407374883553280:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1441151880758558720:ℤ)] (a-(83/256:ℝ))=(1441151880758558720:ℝ) by simp [evalZ,horner]),(show evalZ [(1407374883553280:ℤ)] (a-(83/256:ℝ))=(1407374883553280:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf143] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf143).numerator.denominator = 1407374883553280 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf143).numerator) (a-(83/256:ℝ)) /
      (1407374883553280:ℝ) = (1/20:ℝ)*evalZ (SourceBasis.rf143).numerator a
    simp only [SourceBasis.rf143]
    nlinarith [hh]
  · have hh := RFChecks.e143d.sound RFChecks.e143d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e143d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e143d.left 0)=factorCoefficients (BasisData.rf143).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e143d.target0=affineShift (SourceBasis.rf143).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf143).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf143).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(1125899906842624:ℤ)] (a-(83/256:ℝ))=(1125899906842624:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf143] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf143).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf143).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/4:ℝ)*evalZ (SourceBasis.rf143).denominator a
    simp only [SourceBasis.rf143]
    nlinarith [hh]
  · norm_num [BasisData.rf143,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf144_translation (a : ℝ) :
    (BasisData.rf144).eval (a-83/256)=(SourceBasis.rf144).eval a := by
  apply translated_rf_of_scaled (BasisData.rf144) (SourceBasis.rf144) (1:ℝ) (1:ℝ) a (83/256)
  · have hh := RFChecks.e144n.sound RFChecks.e144n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e144n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e144n.left 0)=integerCoefficients (BasisData.rf144).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e144n.target0=affineShift (SourceBasis.rf144).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf144).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16777216:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf144).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(32768:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16777216:ℤ)] (a-(83/256:ℝ))=(16777216:ℝ) by simp [evalZ,horner]),(show evalZ [(32768:ℤ)] (a-(83/256:ℝ))=(32768:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf144] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf144).numerator.denominator = 32768 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf144).numerator) (a-(83/256:ℝ)) /
      (32768:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf144).numerator a
    simp only [SourceBasis.rf144]
    nlinarith [hh]
  · have hh := RFChecks.e144d.sound RFChecks.e144d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e144d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e144d.left 0)=factorCoefficients (BasisData.rf144).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e144d.target0=affineShift (SourceBasis.rf144).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf144).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(65536:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf144).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(65536:ℤ)] (a-(83/256:ℝ))=(65536:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf144] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf144).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf144).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1:ℝ)*evalZ (SourceBasis.rf144).denominator a
    simp only [SourceBasis.rf144]
    nlinarith [hh]
  · norm_num [BasisData.rf144,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf145_translation (a : ℝ) :
    (BasisData.rf145).eval (a-83/256)=(SourceBasis.rf145).eval a := by
  apply translated_rf_of_scaled (BasisData.rf145) (SourceBasis.rf145) (1/60:ℝ) (1/12:ℝ) a (83/256)
  · have hh := RFChecks.e145n.sound RFChecks.e145n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e145n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e145n.left 0)=integerCoefficients (BasisData.rf145).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e145n.target0=affineShift (SourceBasis.rf145).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf145).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(16888498602639360:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf145).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(65970697666560:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(16888498602639360:ℤ)] (a-(83/256:ℝ))=(16888498602639360:ℝ) by simp [evalZ,horner]),(show evalZ [(65970697666560:ℤ)] (a-(83/256:ℝ))=(65970697666560:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf145] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf145).numerator.denominator = 65970697666560 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf145).numerator) (a-(83/256:ℝ)) /
      (65970697666560:ℝ) = (1/60:ℝ)*evalZ (SourceBasis.rf145).numerator a
    simp only [SourceBasis.rf145]
    nlinarith [hh]
  · have hh := RFChecks.e145d.sound RFChecks.e145d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e145d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e145d.left 0)=factorCoefficients (BasisData.rf145).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e145d.target0=affineShift (SourceBasis.rf145).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf145).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf145).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ))=(3377699720527872:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf145] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf145).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf145).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/12:ℝ)*evalZ (SourceBasis.rf145).denominator a
    simp only [SourceBasis.rf145]
    nlinarith [hh]
  · norm_num [BasisData.rf145,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf146_translation (a : ℝ) :
    (BasisData.rf146).eval (a-83/256)=(SourceBasis.rf146).eval a := by
  apply translated_rf_of_scaled (BasisData.rf146) (SourceBasis.rf146) (1/60:ℝ) (1/12:ℝ) a (83/256)
  · have hh := RFChecks.e146n.sound RFChecks.e146n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e146n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e146n.left 0)=integerCoefficients (BasisData.rf146).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e146n.target0=affineShift (SourceBasis.rf146).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf146).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf146).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(4222124650659840:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ))=(4323455642275676160:ℝ) by simp [evalZ,horner]),(show evalZ [(4222124650659840:ℤ)] (a-(83/256:ℝ))=(4222124650659840:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf146] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf146).numerator.denominator = 4222124650659840 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf146).numerator) (a-(83/256:ℝ)) /
      (4222124650659840:ℝ) = (1/60:ℝ)*evalZ (SourceBasis.rf146).numerator a
    simp only [SourceBasis.rf146]
    nlinarith [hh]
  · have hh := RFChecks.e146d.sound RFChecks.e146d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e146d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e146d.left 0)=factorCoefficients (BasisData.rf146).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e146d.target0=affineShift (SourceBasis.rf146).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf146).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf146).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ))=(3377699720527872:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf146] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf146).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf146).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/12:ℝ)*evalZ (SourceBasis.rf146).denominator a
    simp only [SourceBasis.rf146]
    nlinarith [hh]
  · norm_num [BasisData.rf146,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf147_translation (a : ℝ) :
    (BasisData.rf147).eval (a-83/256)=(SourceBasis.rf147).eval a := by
  apply translated_rf_of_scaled (BasisData.rf147) (SourceBasis.rf147) (1/60:ℝ) (1/12:ℝ) a (83/256)
  · have hh := RFChecks.e147n.sound RFChecks.e147n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e147n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e147n.left 0)=integerCoefficients (BasisData.rf147).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e147n.target0=affineShift (SourceBasis.rf147).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf147).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf147).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(131941395333120:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(4323455642275676160:ℤ)] (a-(83/256:ℝ))=(4323455642275676160:ℝ) by simp [evalZ,horner]),(show evalZ [(131941395333120:ℤ)] (a-(83/256:ℝ))=(131941395333120:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf147] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf147).numerator.denominator = 131941395333120 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf147).numerator) (a-(83/256:ℝ)) /
      (131941395333120:ℝ) = (1/60:ℝ)*evalZ (SourceBasis.rf147).numerator a
    simp only [SourceBasis.rf147]
    nlinarith [hh]
  · have hh := RFChecks.e147d.sound RFChecks.e147d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e147d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e147d.left 0)=factorCoefficients (BasisData.rf147).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e147d.target0=affineShift (SourceBasis.rf147).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf147).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf147).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(3377699720527872:ℤ)] (a-(83/256:ℝ))=(3377699720527872:ℝ) by simp [evalZ,horner]),(show evalZ [(1099511627776:ℤ)] (a-(83/256:ℝ))=(1099511627776:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf147] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf147).factors = 1099511627776 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf147).factors) (a-(83/256:ℝ)) /
      (1099511627776:ℝ) = (1/12:ℝ)*evalZ (SourceBasis.rf147).denominator a
    simp only [SourceBasis.rf147]
    nlinarith [hh]
  · norm_num [BasisData.rf147,ThomsonNegative.Compact.Packed.qval]
  · norm_num

theorem rf148_translation (a : ℝ) :
    (BasisData.rf148).eval (a-83/256)=(SourceBasis.rf148).eval a := by
  apply translated_rf_of_scaled (BasisData.rf148) (SourceBasis.rf148) (1/3:ℝ) (1/3:ℝ) a (83/256)
  · have hh := RFChecks.e148n.sound RFChecks.e148n_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e148n.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e148n.left 0)=integerCoefficients (BasisData.rf148).numerator := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e148n.target0=affineShift (SourceBasis.rf148).numerator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (integerCoefficients (BasisData.rf148).numerator) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(50331648:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf148).numerator 83 256) (a-(83/256:ℝ))*
      evalZ [(98304:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(50331648:ℤ)] (a-(83/256:ℝ))=(50331648:ℝ) by simp [evalZ,horner]),(show evalZ [(98304:ℤ)] (a-(83/256:ℝ))=(98304:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf148] at hh
    rw [polyData_eval]
    have hden : (BasisData.rf148).numerator.denominator = 98304 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (integerCoefficients (BasisData.rf148).numerator) (a-(83/256:ℝ)) /
      (98304:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf148).numerator a
    simp only [SourceBasis.rf148]
    nlinarith [hh]
  · have hh := RFChecks.e148d.sound RFChecks.e148d_ok (a-(83/256:ℝ))
    simp only [show RFChecks.e148d.terms=1 from rfl,Finset.sum_range_one] at hh
    have hleft : ThomsonNegative.Structure.Exact.recCoeffs (RFChecks.e148d.left 0)=factorCoefficients (BasisData.rf148).factors := by decide +kernel
    have hshift : ThomsonNegative.Structure.Exact.recCoeffs RFChecks.e148d.target0=affineShift (SourceBasis.rf148).denominator 83 256 := by decide +kernel
    rw [hleft,hshift] at hh
    change (evalZ (factorCoefficients (BasisData.rf148).factors) (a-(83/256:ℝ))*
      evalZ [1] (a-(83/256:ℝ)))*evalZ [(196608:ℤ)] (a-(83/256:ℝ)) =
      evalZ (affineShift (SourceBasis.rf148).denominator 83 256) (a-(83/256:ℝ))*
      evalZ [(256:ℤ)] (a-(83/256:ℝ))*evalZ [1] (a-(83/256:ℝ)) at hh
    simp only [(show evalZ [(1:ℤ)] (a-(83/256:ℝ))=(1:ℝ) by simp [evalZ,horner]),(show evalZ [(196608:ℤ)] (a-(83/256:ℝ))=(196608:ℝ) by simp [evalZ,horner]),(show evalZ [(256:ℤ)] (a-(83/256:ℝ))=(256:ℝ) by simp [evalZ,horner]),mul_one] at hh
    rw [affineShift_eval _ 83 256 (by norm_num)] at hh
    norm_num only [Int.cast_ofNat] at hh
    rw [show a-(83/256:ℝ)+(83:ℝ)/256=a by ring] at hh
    norm_num [SourceBasis.rf148] at hh
    rw [factorProduct_eval]
    have hden : factorDenominator (BasisData.rf148).factors = 256 := by decide +kernel
    rw [hden]
    norm_num only [Nat.cast_ofNat]
    change evalZ (factorCoefficients (BasisData.rf148).factors) (a-(83/256:ℝ)) /
      (256:ℝ) = (1/3:ℝ)*evalZ (SourceBasis.rf148).denominator a
    simp only [SourceBasis.rf148]
    nlinarith [hh]
  · norm_num [BasisData.rf148,ThomsonNegative.Compact.Packed.qval]
  · norm_num

#print axioms rf140_translation
end ThomsonNegative.Certificate.Bridges
end
end
