import ThomsonNegative.Structure.All
import ThomsonNegative.Structure.Concrete.All
import ThomsonNegative.Certificate.Bridges.All6
import ThomsonNegative.Certificate.Bridges.ImageCompatibility
import ThomsonNegative.Structure.Factored.All
import ThomsonNegative.Certificate.Correction.All
import ThomsonNegative.Certificate.Bridges.InverseUniqueness
import ThomsonNegative.Certificate.Correction.Inverse.Kernel
import ThomsonNegative.Certificate.Correction.Inverse.All1

/-! Amalgamation (`tools/pilot/merge.py`) of 4 modules, in this order:
  ThomsonNegative.Structure.Concrete.System
  ThomsonNegative.Structure.Concrete.MapBridge
  ThomsonNegative.Structure.Concrete.SourceOperator
  ThomsonNegative.Structure.Concrete.SourceInverseSound
-/

-- ===================== ThomsonNegative.Structure.Concrete.System =====================
section


noncomputable section
namespace ThomsonNegative.Structure.Concrete
open ThomsonNegative.Certificate.Bridges

def system (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3) : HybridCoefficientSystem where
  family := sourcePolynomialFamily a
  coefficientMap := ThomsonNegative.Certificate.Bridges.coefficientMap a
  coefficient_spec := coefficientMap_physical a
  compatibility := coefficientCompatibility a hb
  compatibility_one := rfl
  compatibility_square := rfl
  high_image := coefficientMap_high_image a
  ell0_image := coefficientMap_ell0_image a ha hb
  ell1_image := coefficientMap_ell1_image a ha hb

@[simp] theorem system_family (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3) :
    (system a ha hb).family=sourcePolynomialFamily a := rfl
@[simp] theorem system_coefficientMap (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3) :
    (system a ha hb).coefficientMap=ThomsonNegative.Certificate.Bridges.coefficientMap a := rfl
@[simp] theorem system_ell0 (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3) :
    (system a ha hb).compatibility.ell0=coefficientEll0 a := rfl
@[simp] theorem system_ell1 (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3) :
    (system a ha hb).compatibility.ell1=coefficientEll1 a := rfl

#print axioms system
end ThomsonNegative.Structure.Concrete
end
end

-- ===================== ThomsonNegative.Structure.Concrete.MapBridge =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Structure.Concrete
open ThomsonNegative.Structure.Exact ThomsonNegative.Structure.Packed
open ThomsonNegative.Certificate.Bridges

theorem repairUnit_common_denominator (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3)
    (r c : Fin 68) :
    coefficientMap a (repairUnit c) (chartIndex r)=
      (∑ i : Fin (rawSize (repairBlock c)),∑ j : Fin (rawSize (repairBlock c)),
        repairMultiplicity c*(RawData.coefficient (repairBlock c).val (chartIndex r).val i.val j.val:ℝ)*
          (clearedBasis a (repairBlock c) i (repairRowFin c)*
            clearedBasis a (repairBlock c) j (repairColFin c)))/
        (basisDenominator a (repairBlock c)*basisDenominator a (repairBlock c)*
          (RawData.denominator (repairBlock c).val:ℝ)) := by
  rw [coefficientMap_repairUnit]
  simp only [Pi.smul_apply,smul_eq_mul,mixedCoefficient,Finset.sum_apply,
    rawCoefficientVector,rawCoefficient]
  simp_rw [clearedBasis_source a ha hb]
  simp only [Finset.mul_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hB := basisDenominator_ne_zero a ha hb (repairBlock c)
  have hR : (RawData.denominator (repairBlock c).val:ℝ)≠0 := by
    exact_mod_cast ne_of_gt (raw_denominator_pos (repairBlock c))
  field_simp
  <;> ring

theorem source_map_entry (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3) (r c : Fin 68) :
    Factored.HighData.A.eval a r c=coefficientMap a (repairUnit c) (chartIndex r) := by
  rw [repairUnit_common_denominator a ha hb]
  change evalZ (recCoeffs (Factored.HighData.A.numerator r.val c.val)) a/
    evalZ (recCoeffs Factored.HighData.A.denominator) a=_
  have hB := basisDenominator_ne_zero a ha hb (repairBlock c)
  have hR : (RawData.denominator (repairBlock c).val:ℝ)≠0 := by
    exact_mod_cast ne_of_gt (raw_denominator_pos (repairBlock c))
  apply (div_eq_div_iff (Factored.A_regular a ha hb) (mul_ne_zero (mul_ne_zero hB hB) hR)).mpr
  exact (source_map_polynomial_identity a r c).symm

theorem insertRepair_coefficient (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3) (x : ChartSpace) :
    retain (coefficientMap a (insertRepair x))=(Factored.HighData.A.eval a).mulVec x := by
  funext r
  change (coefficientMap a (∑ k, x k • repairUnit k)) (chartIndex r)=_
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ k, x k * coefficientMap a (repairUnit k) (chartIndex r))=
    ∑ k, (Factored.HighData.A.eval a) r k*x k
  apply Finset.sum_congr rfl
  intro k hk
  rw [source_map_entry a ha hb]
  ring

/-- The concrete exact inverse, proved through 3+14+15+36 small stages. -/
def stagedRightInverse (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3) :
    HybridRightInverse (system a ha hb) where
  correction := insertRepair.comp (Factored.operatorRepair a)
  right_inverse := by
    apply LinearMap.ext
    intro x
    funext r
    change retain (coefficientMap a (insertRepair (Factored.operatorRepair a x))) r=x r
    rw [insertRepair_coefficient a ha hb,Factored.operatorRepair_right_inverse a ha hb]

#print axioms source_map_entry
#print axioms stagedRightInverse
end ThomsonNegative.Structure.Concrete
end
end

-- ===================== ThomsonNegative.Structure.Concrete.SourceOperator =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Structure.Concrete
open ThomsonNegative.Structure.Exact ThomsonNegative.Structure.Packed

def sourceMatrix (u : ℝ) : Matrix (Fin 68) (Fin 68) ℝ := fun r c =>
  evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowNumerator r.val c.val)) u /
    evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowDenominator r.val)) u

def sourceRepair (u : ℝ) : ChartSpace →ₗ[ℝ] ChartSpace where
  toFun x r := ThomsonNegative.Certificate.Correction.Source.rowLinear u r.val x
  map_add' x y := by funext r;exact map_add _ x y
  map_smul' c x := by funext r;exact map_smul _ c x

theorem sourceRepair_matrix (u : ℝ) (x : ChartSpace) :
    sourceRepair u x=(sourceMatrix u).mulVec x := by
  funext r
  exact ThomsonNegative.Certificate.Correction.Source.rowLinear_apply u r x

/-- The unique shared source-table correction used by the finite arithmetic. -/
def sourceCorrection (u : ℝ) : ChartSpace →ₗ[ℝ] GramFamily where
  toFun x b i j := ThomsonNegative.Certificate.Correction.Source.rowLinear u
    (ThomsonNegative.Certificate.Correction.Source.blockIndex b.val i.val j.val) x
  map_add' x y := by funext b i j;exact map_add _ x y
  map_smul' c x := by funext b i j;exact map_smul _ c x

@[simp] theorem sourceCorrection_entry (u : ℝ) (x : ChartSpace)
    (b : Block) (i j : Fin (blockSize b)) :
    sourceCorrection u x b i j=ThomsonNegative.Certificate.Correction.Source.rowLinear u
      (ThomsonNegative.Certificate.Correction.Source.blockIndex b.val i.val j.val) x := rfl

theorem insert_sourceRepair (u : ℝ) (x : ChartSpace) :
    insertRepair (sourceRepair u x)=sourceCorrection u x := by
  funext b i j
  rw [insertRepair_entry]
  by_cases h : ThomsonNegative.Certificate.Correction.Source.blockIndex b.val i.val j.val<68
  · simp only [h,dif_pos,sourceRepair,sourceCorrection_entry,LinearMap.coe_mk,AddHom.coe_mk]
  · simp [h,sourceCorrection_entry,ThomsonNegative.Certificate.Correction.Source.rowLinear]

theorem sourceCorrection_eq_staged_of_identity (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3)
    (hD : Factored.HighData.A.eval a*sourceMatrix (a-83/256)=1) :
    sourceCorrection (a-83/256)=(stagedRightInverse a ha hb).correction := by
  have hR : (Matrix.toLin' (Factored.HighData.A.eval a)).comp (Factored.operatorRepair a)=LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Factored.operatorRepair_right_inverse a ha hb x
  have hS : (Matrix.toLin' (Factored.HighData.A.eval a)).comp (sourceRepair (a-83/256))=LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (Factored.HighData.A.eval a).mulVec (sourceRepair (a-83/256) x)=x
    rw [sourceRepair_matrix,Matrix.mulVec_mulVec,hD,Matrix.one_mulVec]
  have he := ThomsonNegative.Certificate.Bridges.finite_rightInverse_unique
    (Matrix.toLin' (Factored.HighData.A.eval a)) (Factored.operatorRepair a)
    (sourceRepair (a-83/256)) hR hS
  apply LinearMap.ext
  intro x
  rw [← insert_sourceRepair,← he]
  rfl

def rightInverseOfSourceIdentity (a : ℝ) (ha : (5:ℝ)/16≤a) (hb : a<1/3)
    (hD : Factored.HighData.A.eval a*sourceMatrix (a-83/256)=1) :
    HybridRightInverse (system a ha hb) where
  correction := sourceCorrection (a-83/256)
  right_inverse := by
    rw [sourceCorrection_eq_staged_of_identity a ha hb hD]
    exact (stagedRightInverse a ha hb).right_inverse

#print axioms sourceCorrection_eq_staged_of_identity
end ThomsonNegative.Structure.Concrete
end
end

-- ===================== ThomsonNegative.Structure.Concrete.SourceInverseSound =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Structure.Concrete
open ThomsonNegative.Structure.Exact ThomsonNegative.Structure.Packed
open ThomsonNegative.Certificate.Correction.Inverse

structure SourceIdentityChecks : Prop where
  denominators : ∀j : Fin 68,(denominatorEquation j.val).check=true
  lifts : ∀i j : Fin 68,(liftEquation i.val j.val).check=true
  inverse : ∀i j : Fin 68,(inverseEquation i.val j.val).check=true
  shiftNumerators : ∀i j : Fin 68,
    shiftCheck shiftDegree (Factored.HighData.A.numerator i.val j.val)
      (shiftANumerator i.val j.val)=true
  shiftDenom : shiftCheck shiftDegree Factored.HighData.A.denominator shiftDenominator=true

namespace SourceIdentityChecks

theorem denominator_identity (C : SourceIdentityChecks) (u : ℝ) (j : Fin 68) :
    evalZ (recCoeffs (gamma j.val)) u*
      evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowDenominator j.val)) u=
    evalZ (recCoeffs commonDenominator) u := by
  have h := (denominatorEquation j.val).sound (C.denominators j) u
  simpa [denominatorEquation,oneRecord_decode,evalZ,horner] using h

theorem lift_identity (C : SourceIdentityChecks) (u : ℝ) (i j : Fin 68) :
    evalZ (recCoeffs (shiftANumerator i.val j.val)) u*
      evalZ (recCoeffs (gamma j.val)) u=
    evalZ (recCoeffs (liftANumerator i.val j.val)) u := by
  have h := (liftEquation i.val j.val).sound (C.lifts i j) u
  simpa [liftEquation,oneRecord_decode,evalZ,horner] using h

theorem gamma23_decode : recCoeffs (gamma 23)=[1073741824] := by decide +kernel

theorem common_nonzero (C : SourceIdentityChecks) (u : ℝ)
    (h23 : evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowDenominator 23)) u≠0) :
    evalZ (recCoeffs commonDenominator) u≠0 := by
  have h := C.denominator_identity u (23:Fin 68)
  change evalZ (recCoeffs (gamma 23)) u*
    evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowDenominator 23)) u=
    evalZ (recCoeffs commonDenominator) u at h
  rw [← h]
  apply mul_ne_zero _ h23
  rw [gamma23_decode]
  norm_num [evalZ,horner]

theorem source_denominator_nonzero (C : SourceIdentityChecks) (u : ℝ)
    (h23 : evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowDenominator 23)) u≠0)
    (j : Fin 68) :
    evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowDenominator j.val)) u≠0 := by
  have h := C.denominator_identity u j
  have hg := C.common_nonzero u h23
  intro hj
  rw [hj,mul_zero] at h
  exact hg h.symm

theorem source_common_entry (C : SourceIdentityChecks) (u : ℝ)
    (h23 : evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowDenominator 23)) u≠0)
    (i j : Fin 68) :
    sourceMatrix u i j=
      evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowNumerator i.val j.val)) u*
        evalZ (recCoeffs (gamma i.val)) u/evalZ (recCoeffs commonDenominator) u := by
  apply (div_eq_div_iff (C.source_denominator_nonzero u h23 i) (C.common_nonzero u h23)).mpr
  rw [← C.denominator_identity u i]
  ring

theorem inverse_identity (C : SourceIdentityChecks) (u : ℝ) (i j : Fin 68) :
    (∑ k : Fin 68,evalZ (recCoeffs (liftANumerator i.val k.val)) u*
      evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowNumerator k.val j.val)) u)=
      if i=j then evalZ (recCoeffs shiftDenominator) u*evalZ (recCoeffs commonDenominator) u else 0 := by
  have h := (inverseEquation i.val j.val).sound (C.inverse i j) u
  change (∑ k∈Finset.range 68,evalZ (recCoeffs (liftANumerator i.val k)) u*
    evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowNumerator k j.val)) u)*
      evalZ (recCoeffs oneRecord) u=
    evalZ (recCoeffs (cond (Nat.beq i.val j.val) shiftDenominator zeroRecord)) u*
      evalZ (recCoeffs commonDenominator) u*evalZ (recCoeffs oneRecord) u at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  by_cases hij : i=j
  · subst j
    simpa [oneRecord_decode,evalZ,horner] using h
  · have hv : i.val≠j.val := fun he => hij (Fin.ext he)
    have hbeq : Nat.beq i.val j.val=false := by
      cases he : Nat.beq i.val j.val
      · rfl
      · exact False.elim (hv (Nat.eq_of_beq_eq_true he))
    simpa [hij,hbeq,oneRecord_decode,zeroRecord_decode,evalZ,horner] using h

theorem shifted_matrix_inverse (C : SourceIdentityChecks) (u : ℝ)
    (hA : evalZ (recCoeffs shiftDenominator) u≠0)
    (h23 : evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowDenominator 23)) u≠0) :
    shiftedA.eval u*sourceMatrix u=1 := by
  have hG := C.common_nonzero u h23
  ext i j
  change (∑ k : Fin 68,(evalZ (recCoeffs (shiftANumerator i.val k.val)) u/
      evalZ (recCoeffs shiftDenominator) u)*sourceMatrix u k j)=(1 : Matrix (Fin 68) (Fin 68) ℝ) i j
  simp_rw [C.source_common_entry u h23]
  have he : (∑ k : Fin 68,(evalZ (recCoeffs (shiftANumerator i.val k.val)) u/
        evalZ (recCoeffs shiftDenominator) u)*
        (evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowNumerator k.val j.val)) u*
          evalZ (recCoeffs (gamma k.val)) u/evalZ (recCoeffs commonDenominator) u))=
      (∑ k : Fin 68,evalZ (recCoeffs (liftANumerator i.val k.val)) u*
        evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowNumerator k.val j.val)) u)/
        (evalZ (recCoeffs shiftDenominator) u*evalZ (recCoeffs commonDenominator) u) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← C.lift_identity u i k]
    field_simp
    <;> ring
  rw [he,C.inverse_identity]
  by_cases hij : i=j <;> simp [hij,Matrix.one_apply,hA,hG]

theorem shifted_matrix (C : SourceIdentityChecks) (u : ℝ) :
    shiftedA.eval u=Factored.HighData.A.eval (u+83/256) := by
  ext i j
  change evalZ (recCoeffs (shiftANumerator i.val j.val)) u/
      evalZ (recCoeffs shiftDenominator) u=_
  rw [shiftCheck_sound _ _ _ (C.shiftNumerators i j) u,
    shiftCheck_sound _ _ _ C.shiftDenom u]
  have hn : (256:ℝ)^shiftDegree≠0 := by positivity
  rw [mul_div_mul_left _ _ hn]
  rfl

theorem shifted_denominator_nonzero (C : SourceIdentityChecks) (a : ℝ)
    (ha : (5:ℝ)/16≤a) (hb : a<1/3) :
    evalZ (recCoeffs shiftDenominator) (a-83/256)≠0 := by
  rw [shiftCheck_sound _ _ _ C.shiftDenom]
  simp only [sub_add_cancel]
  exact mul_ne_zero (by positivity) (Factored.A_regular a ha hb)

theorem matrix_inverse (C : SourceIdentityChecks) (a : ℝ)
    (ha : (5:ℝ)/16≤a) (hb : a<1/3)
    (h23 : evalZ (recCoeffs (ThomsonNegative.Certificate.Correction.Source.rowDenominator 23)) (a-83/256)≠0) :
    Factored.HighData.A.eval a*sourceMatrix (a-83/256)=1 := by
  have h := C.shifted_matrix_inverse (a-83/256) (C.shifted_denominator_nonzero a ha hb) h23
  rw [C.shifted_matrix] at h
  simpa only [sub_add_cancel] using h

end SourceIdentityChecks

#print axioms SourceIdentityChecks.matrix_inverse
end ThomsonNegative.Structure.Concrete
end
end
