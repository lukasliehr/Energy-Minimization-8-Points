import AllS.Units.N_GI.N_boundary_basis.N_raw_gram
import AllS.Units.N_GI.N_contact_taylor.All

/-! Amalgamation (`tools/pilot/merge.py`) of 10 modules, in this order:
  AllS.Units.N_GI.N_boundary_basis.N_normalized
  AllS.Units.N_GI.N_boundary_basis.N_fourier_basis
  AllS.Units.N_GI.N_boundary_basis.N_basis_of_slice
  AllS.Units.N_GI.N_slice_point_bound.N_projection_algebra
  AllS.Units.N_GI.N_boundary_basis.N_scaling
  AllS.Units.N_GI.N_boundary_basis.N_physical_columns
  AllS.Units.N_GI.N_boundary_basis.N_synthesis
  AllS.Units.N_GI.N_slice_point_bound.N_projection_block
  AllS.Units.N_GI.N_slice_point_bound.N_evaluation_norm
  AllS.Units.N_GI.N_slice_point_bound.N_assemble
-/

-- ===================== AllS.Units.N_GI.N_boundary_basis.N_normalized =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem boundaryNormalized_orthonormal : Orthonormal ℝ boundaryNormalized := by
  rw [orthonormal_iff_ite]
  intro j k
  simp only [boundaryNormalized,inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial,
    boundaryRaw_gram]
  split_ifs with h
  · subst k
    have hs := Real.sq_sqrt (boundaryWeight_pos j).le
    have hn : √(boundaryWeight j)≠0 := ne_of_gt (Real.sqrt_pos.mpr (boundaryWeight_pos j))
    field_simp
    nlinarith
  · ring

def boundaryCompleteBasis : OrthonormalBasis (Fin 16) ℝ TangentCoordinates :=
  let b := basisOfOrthonormalOfCardEqFinrank boundaryNormalized_orthonormal (by simp [TangentCoordinates])
  b.toOrthonormalBasis (by simpa [b] using boundaryNormalized_orthonormal)

@[simp] theorem boundaryCompleteBasis_apply (j : Fin 16) : boundaryCompleteBasis j=boundaryNormalized j := by
  simp [boundaryCompleteBasis]

theorem boundaryCompleteBasis_expand (q : TangentCoordinates) :
    (∑j,inner ℝ (boundaryNormalized j) q • boundaryNormalized j)=q := by
  simpa using boundaryCompleteBasis.sum_repr' q

#print axioms boundaryNormalized_orthonormal
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_basis.N_fourier_basis =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem boundaryBasisIndex_injective : Function.Injective boundaryBasisIndex := by
  intro j k h
  apply Fin.ext
  exact congrArg (fun x : Fin 16=>x.val) h

theorem boundaryBasis_ne_rotation (j : Fin 13) (k : Fin 3) :
    boundaryBasisIndex j≠boundaryRotationIndex k := by
  intro h
  have := congrArg Fin.val h
  dsimp [boundaryBasisIndex,boundaryRotationIndex] at this
  omega

theorem boundaryFourier_orthonormal : Orthonormal ℝ boundaryFourier :=
  boundaryNormalized_orthonormal.comp boundaryBasisIndex boundaryBasisIndex_injective

theorem boundaryFourier_rotation_inner (j : Fin 13) (k : Fin 3) :
    inner ℝ (boundaryRotation k) (boundaryFourier j)=0 := by
  simp [boundaryRotation,boundaryFourier,boundaryNormalized,inner_smul_right,
    boundaryRaw_gram,Ne.symm (boundaryBasis_ne_rotation j k)]

theorem boundaryFourier_mem_slice (j : Fin 13) : boundaryFourier j∈rotationSlice := by
  rw [mem_rotationSlice_iff]
  exact fun k=>boundaryFourier_rotation_inner j k






end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_basis.N_basis_of_slice =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem boundarySlice_expand (q : TangentCoordinates) (hq : q∈rotationSlice) :
    (∑j,inner ℝ (boundaryFourier j) q • boundaryFourier j)=q := by
  have he := boundaryCompleteBasis_expand q
  have hz (j : Fin 3) : inner ℝ (boundaryNormalized (boundaryRotationIndex j)) q=0 := by
    have h := (mem_rotationSlice_iff q).mp hq j
    simp only [boundaryNormalized,inner_smul_left,starRingEnd_apply,star_trivial]
    change (√(boundaryWeight (boundaryRotationIndex j)))⁻¹*inner ℝ (boundaryRotation j) q=0
    rw [h,mul_zero]
  rw [Fin.sum_univ_add (a:=13) (b:=3)] at he
  have hid (j : Fin 13) : Fin.castAdd 3 j=boundaryBasisIndex j := rfl
  have hjd (j : Fin 3) : Fin.natAdd 13 j=boundaryRotationIndex j := rfl
  simpa only [hid,hjd,hz,zero_smul,Finset.sum_const_zero,add_zero,boundaryFourier] using he

def boundarySliceVector (j : Fin 13) : rotationSlice := ⟨boundaryFourier j,boundaryFourier_mem_slice j⟩

theorem boundarySliceVector_orthonormal : Orthonormal ℝ boundarySliceVector := by
  rw [orthonormal_iff_ite]
  intro j k
  exact orthonormal_iff_ite.mp boundaryFourier_orthonormal j k

theorem boundarySliceVector_spans : ⊤ ≤ Submodule.span ℝ (Set.range boundarySliceVector) := by
  intro q _
  have hq : q=(∑j,inner ℝ (boundaryFourier j) (q : TangentCoordinates) • boundarySliceVector j) := by
    apply Subtype.ext
    simpa [boundarySliceVector] using (boundarySlice_expand (q : TangentCoordinates) q.property).symm
  rw [hq]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

def boundarySliceBasis : OrthonormalBasis (Fin 13) ℝ rotationSlice :=
  OrthonormalBasis.mk boundarySliceVector_orthonormal boundarySliceVector_spans

def boundarySliceEquiv : EuclideanSpace ℝ (Fin 13) ≃ₗᵢ[ℝ] rotationSlice :=
  boundarySliceBasis.repr.symm












end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_slice_point_bound.N_projection_algebra =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def normalizedRotation (j : Fin 3) : TangentCoordinates := boundaryNormalized (boundaryRotationIndex j)

theorem normalizedRotation_orthonormal : Orthonormal ℝ normalizedRotation := by
  apply boundaryNormalized_orthonormal.comp
  intro i j h
  have he := congrArg Fin.val h
  simp only [boundaryRotationIndex] at he
  exact Fin.ext (by omega)

def rotationProjection (v : TangentCoordinates) : TangentCoordinates :=
  ∑ j : Fin 3, inner ℝ (normalizedRotation j) v • normalizedRotation j

def sliceProjection (v : TangentCoordinates) : TangentCoordinates := v-rotationProjection v

theorem rotationProjection_inner (v : TangentCoordinates) (j : Fin 3) :
    inner ℝ (normalizedRotation j) (rotationProjection v)=inner ℝ (normalizedRotation j) v :=
  normalizedRotation_orthonormal.inner_right_fintype _ j

theorem rotationProjection_norm_sq (v : TangentCoordinates) :
    ‖rotationProjection v‖^2=∑ j : Fin 3, (inner ℝ (normalizedRotation j) v)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simpa only [rotationProjection,starRingEnd_apply,star_trivial,← pow_two] using
    normalizedRotation_orthonormal.inner_sum (fun j=>inner ℝ (normalizedRotation j) v)
      (fun j=>inner ℝ (normalizedRotation j) v) Finset.univ

theorem rotationProjection_inner_self (v : TangentCoordinates) :
    inner ℝ (rotationProjection v) v=∑ j : Fin 3, (inner ℝ (normalizedRotation j) v)^2 := by
  simp [rotationProjection,sum_inner,real_inner_smul_left,pow_two]

theorem sliceProjection_norm_sq (v : TangentCoordinates) :
    ‖sliceProjection v‖^2=‖v‖^2-∑ j : Fin 3, (inner ℝ (normalizedRotation j) v)^2 := by
  rw [sliceProjection,norm_sub_sq_real,rotationProjection_norm_sq,real_inner_comm (rotationProjection v) v,
    rotationProjection_inner_self]
  ring

theorem mem_rotationSlice_iff_normalized (q : TangentCoordinates) :
    q∈rotationSlice ↔ ∀ j, inner ℝ (normalizedRotation j) q=0 := by
  rw [mem_rotationSlice_iff]
  have he (j : Fin 3) : inner ℝ (normalizedRotation j) q=
      (√(boundaryWeight (boundaryRotationIndex j)))⁻¹*inner ℝ (boundaryRotation j) q := by
    simp [normalizedRotation,boundaryNormalized,boundaryRotation,real_inner_smul_left]
  simp_rw [he]
  have hn (j : Fin 3) : (√(boundaryWeight (boundaryRotationIndex j)))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (boundaryWeight_pos _)))
  simp only [mul_eq_zero,hn,false_or]

theorem sliceProjection_mem (v : TangentCoordinates) : sliceProjection v∈rotationSlice := by
  rw [mem_rotationSlice_iff_normalized]
  intro j
  simp [sliceProjection,inner_sub_right,rotationProjection_inner]

theorem sliceProjection_eq_self (q : TangentCoordinates) (hq : q∈rotationSlice) :
    sliceProjection q=q := by
  have h := (mem_rotationSlice_iff_normalized q).mp hq
  simp [sliceProjection,rotationProjection,h]

theorem sliceProjection_inner (q v : TangentCoordinates) (hq : q∈rotationSlice) :
    inner ℝ q (sliceProjection v)=inner ℝ q v := by
  have hz (j : Fin 3) : inner ℝ q (normalizedRotation j)=0 := by
    rw [real_inner_comm]
    exact (mem_rotationSlice_iff_normalized q).mp hq j
  simp [sliceProjection,rotationProjection,inner_sub_right,inner_sum,real_inner_smul_right,hz]

def localEvaluation (i : Fin 8) (u v : ℝ) : TangentCoordinates :=
  WithLp.toLp 2 (fun jk => if jk.1=i then if jk.2=0 then u else v else 0)

theorem localEvaluation_inner (q : TangentCoordinates) (i : Fin 8) (u v : ℝ) :
    inner ℝ q (localEvaluation i u v)=q (i,0)*u+q (i,1)*v := by
  simp [localEvaluation,PiLp.inner_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Real.inner_apply,eq_comm,mul_comm]

theorem localEvaluation_norm_sq (i : Fin 8) (u v : ℝ) :
    ‖localEvaluation i u v‖^2=u^2+v^2 := by
  rw [← real_inner_self_eq_norm_sq,localEvaluation_inner]
  simp [localEvaluation,pow_two]

theorem normalizedRotation_inner_sq (j : Fin 3) (i : Fin 8) (u v : ℝ) :
    (inner ℝ (normalizedRotation j) (localEvaluation i u v))^2=
      (boundaryRawPair (boundaryRotationIndex j) i 0*u+
        boundaryRawPair (boundaryRotationIndex j) i 1*v)^2 / boundaryWeight (boundaryRotationIndex j) := by
  rw [normalizedRotation,boundaryNormalized,real_inner_smul_left,localEvaluation_inner,mul_pow,inv_pow,
    Real.sq_sqrt (boundaryWeight_pos _).le]
  simp [boundaryRaw,div_eq_mul_inv,mul_comm]

#print axioms sliceProjection_inner
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_basis.N_scaling =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def boundaryDiagonal : Fin 13 → ℝ :=
  ![boundaryM,boundaryZ,boundaryZ,boundaryM,boundaryM,boundaryZ,boundaryZ,boundaryM,boundaryM,
    boundaryT,boundaryT,boundaryZ,boundaryM]

def boundaryScaled (j : Fin 13) : TangentCoordinates :=
  √(boundaryDiagonal j) • boundaryFourier j

def boundaryCoefficient : Fin 13 → ℝ :=
  ![(√2/4)/(packingZHeight*packingRadius),1/(2*packingRadius),1/(2*packingRadius),
    1/(2*packingZHeight*packingRadius),1/(2*packingZHeight*packingRadius),
    1/(2*packingRadius),1/(2*packingRadius),1/(2*packingZHeight*packingRadius),
    1/(2*packingZHeight*packingRadius),1/(2*packingRadius),1/(2*packingRadius),
    (√2/4)/packingRadius,(√2/4)/(packingZHeight*packingRadius)]

theorem boundaryDiagonal_pos (j : Fin 13) : 0<boundaryDiagonal j := by
  fin_cases j <;> dsimp [boundaryDiagonal,boundaryM,boundaryZ,boundaryT] <;> positivity

theorem sqrt_ratio_of_sq (d w c : ℝ) (hd : 0≤d) (hw : 0<w) (hc : 0≤c)
    (he : c^2*w=d) : √d/√w=c := by
  apply (div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hw))).mpr
  have hds := Real.sq_sqrt hd
  have hws := Real.sq_sqrt hw.le
  have hp := mul_nonneg hc (Real.sqrt_nonneg w)
  have hcs : (c*√w)^2=d := by rw [mul_pow,hws,he]
  nlinarith [Real.sqrt_nonneg d]

theorem boundaryCoefficient_sq (j : Fin 13) :
    boundaryCoefficient j^2*boundaryWeight (boundaryBasisIndex j)=boundaryDiagonal j := by
  obtain ⟨hH,hR,_,_⟩ := packing_parameters
  obtain ⟨hz,hm,ht,hh⟩ := boundary_field_identities
  have hnH : packingZHeight≠0 := ne_of_gt hH
  have hnR : packingRadius≠0 := ne_of_gt hR
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  fin_cases j <;> norm_num [boundaryCoefficient,boundaryWeight,boundaryBasisIndex,boundaryDiagonal] <;>
    field_simp <;> norm_num [hs] <;> nlinarith [hz,hm,ht]

theorem boundaryScaled_raw (j : Fin 13) :
    boundaryScaled j=boundaryCoefficient j • boundaryRaw (boundaryBasisIndex j) := by
  have hc : 0≤boundaryCoefficient j := by
    obtain ⟨hH,hR,_,_⟩ := packing_parameters
    fin_cases j <;> dsimp [boundaryCoefficient] <;> positivity
  have h := sqrt_ratio_of_sq (boundaryDiagonal j) (boundaryWeight (boundaryBasisIndex j))
    (boundaryCoefficient j) (boundaryDiagonal_pos j).le (boundaryWeight_pos _) hc (boundaryCoefficient_sq j)
  simp only [boundaryScaled,boundaryFourier,boundaryNormalized,smul_smul,←div_eq_mul_inv,h]

theorem boundaryScaled_gram (j k : Fin 13) :
    inner ℝ (boundaryScaled j) (boundaryScaled k)=if j=k then boundaryDiagonal j else 0 := by
  have h := orthonormal_iff_ite.mp boundaryFourier_orthonormal j k
  simp only [boundaryScaled,inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial,h]
  split_ifs with he
  · subst k
    nlinarith [Real.sq_sqrt (boundaryDiagonal_pos j).le]
  · ring

#print axioms boundaryScaled_raw
#print axioms boundaryScaled_gram
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_basis.N_physical_columns =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def boundaryATriple (i : Fin 8) (w : ℝ) : Point :=
  !₂[-angularSin i*w,angularCos i*w,0]
def boundaryBTriple (i : Fin 8) (w : ℝ) : Point :=
  !₂[-angularCos i*w,-angularSin i*w,layerSign i*w]

def boundaryTriple (j : Fin 13) (i : Fin 8) : Point :=
  (![boundaryBTriple i (√2/4),boundaryATriple i (angularCos i/2),boundaryATriple i (angularSin i/2),
    boundaryBTriple i (angularCos i/2),boundaryBTriple i (angularSin i/2),
    boundaryATriple i (boundaryCos2 i/2),boundaryATriple i (boundarySin2 i/2),
    boundaryBTriple i (boundaryCos2 i/2),boundaryBTriple i (boundarySin2 i/2),
    !₂[(-angularSin i*boundarySin3 i-packingHeight*angularCos i*boundaryCos3 i)/2,
        (angularCos i*boundarySin3 i-packingHeight*angularSin i*boundaryCos3 i)/2,
        layerSign i*packingHeight*boundaryCos3 i/2],
    !₂[(-angularSin i*boundaryCos3 i+packingHeight*angularCos i*boundarySin3 i)/2,
        (angularCos i*boundaryCos3 i+packingHeight*angularSin i*boundarySin3 i)/2,
        -layerSign i*packingHeight*boundarySin3 i/2],
    boundaryATriple i (layerSign i*√2/4),boundaryBTriple i (layerSign i*√2/4)] : Fin 13 → Point) j

def boundaryPhysical (j : Fin 13) (i : Fin 8) : Point := tangentVector (boundaryScaled j) i

set_option maxHeartbeats 4000000 in
theorem boundaryPhysical_triple (j : Fin 13) (i : Fin 8) :
    boundaryPhysical j i= !₂[boundaryTriple j i 0/packingRadius,
      boundaryTriple j i 1/packingRadius,boundaryTriple j i 2/packingZHeight] := by
  obtain ⟨hHp,hRp,hH,hR⟩ := packing_parameters
  have hnH : packingZHeight≠0 := ne_of_gt hHp
  have hnR : packingRadius≠0 := ne_of_gt hRp
  rw [boundaryPhysical,boundaryScaled_raw,tangentVector_smul]
  fin_cases j <;> ext k <;> fin_cases k <;>
    simp [tangentVector,boundaryRaw,boundaryRawPair,boundaryBasisIndex,boundaryCoefficient,
      boundaryTriple,boundaryATriple,boundaryBTriple,azimuthFrame,meridianFrame] <;>
    field_simp <;> ring_nf <;> simp [hH] <;> ring

theorem boundary_reference_dot (i k : Fin 8) (j : Fin 13) :
    inner ℝ (packingReference i) (boundaryPhysical j k)=
      angularCos i*boundaryTriple j k 0+angularSin i*boundaryTriple j k 1+layerSign i*boundaryTriple j k 2 := by
  obtain ⟨hHp,hRp,_,_⟩ := packing_parameters
  have hnH : packingZHeight≠0 := ne_of_gt hHp
  have hnR : packingRadius≠0 := ne_of_gt hRp
  rw [packingReference_formula,boundaryPhysical_triple,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  field_simp
  ring

theorem boundary_physical_dot (i k : Fin 8) (j l : Fin 13) :
    inner ℝ (boundaryPhysical j i) (boundaryPhysical l k)=
      boundaryZ*(boundaryTriple j i 0*boundaryTriple l k 0+boundaryTriple j i 1*boundaryTriple l k 1)+
      (1+2*√2)*boundaryTriple j i 2*boundaryTriple l k 2 := by
  obtain ⟨hHp,hRp,_,_⟩ := packing_parameters
  have hnH : packingZHeight≠0 := ne_of_gt hHp
  have hnR : packingRadius≠0 := ne_of_gt hRp
  obtain ⟨hz,_,_,hh⟩ := boundary_field_identities
  have hiR : (packingRadius^2)⁻¹=boundaryZ := by field_simp; nlinarith [hz]
  have hiH : (packingZHeight^2)⁻¹=1+2*√2 := by field_simp; nlinarith [hh]
  rw [boundaryPhysical_triple,boundaryPhysical_triple,PiLp.inner_apply]
  simp only [Fin.sum_univ_succ,Fin.isValue,WithLp.ofLp_toLp,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Matrix.head_cons,Matrix.head_fin_const,Real.inner_apply,Finset.sum_empty,add_zero]
  calc
    _ = (boundaryTriple j i 0*boundaryTriple l k 0+boundaryTriple j i 1*boundaryTriple l k 1)*
        (packingRadius^2)⁻¹+(boundaryTriple j i 2*boundaryTriple l k 2)*(packingZHeight^2)⁻¹ := by ring
    _ = _ := by rw [hiR,hiH]; ring

#print axioms boundaryPhysical_triple
#print axioms boundary_physical_dot
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_basis.N_synthesis =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def boundarySynthesis (y : Fin 13 → ℝ) : TangentCoordinates := ∑j,y j • boundaryScaled j







theorem boundarySynthesis_surjective (q : TangentCoordinates) (hq : q∈rotationSlice) :
    ∃y : Fin 13 → ℝ,boundarySynthesis y=q := by
  refine ⟨fun j=>inner ℝ (boundaryFourier j) q/√(boundaryDiagonal j),?_⟩
  rw [boundarySynthesis]
  calc
    _ = ∑j,inner ℝ (boundaryFourier j) q • boundaryFourier j := by
      apply Finset.sum_congr rfl
      intro j _
      have hn : √(boundaryDiagonal j)≠0 := ne_of_gt (Real.sqrt_pos.mpr (boundaryDiagonal_pos j))
      simp [boundaryScaled,smul_smul,hn]
    _ = q := boundarySlice_expand q hq

theorem boundarySynthesis_norm_sq (y : Fin 13 → ℝ) :
    ‖boundarySynthesis y‖^2=∑j,boundaryDiagonal j*(y j)^2 := by
  rw [←real_inner_self_eq_norm_sq,boundarySynthesis]
  simp only [inner_sum,sum_inner,inner_smul_left,inner_smul_right,
    starRingEnd_apply,star_trivial,boundaryScaled_gram]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tangentVector_sum {ι : Type*} (s : Finset ι) (q : ι → TangentCoordinates) (i : Fin 8) :
    tangentVector (∑j∈s,q j) i=∑j∈s,tangentVector (q j) i := by
  classical
  simp only [tangentVector,WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_smul,Finset.sum_add_distrib]

theorem boundarySynthesis_tangent (y : Fin 13 → ℝ) (i : Fin 8) :
    tangentVector (boundarySynthesis y) i=∑j,y j • boundaryPhysical j i := by
  simp only [boundarySynthesis,tangentVector_sum,tangentVector_smul,boundaryPhysical]

#print axioms boundarySynthesis_surjective
#print axioms boundarySynthesis_norm_sq
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_slice_point_bound.N_projection_block =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem boundaryCos3Sin3_unit (i : Fin 8) : (boundaryCos3 i)^2+(boundarySin3 i)^2=1 := by
  obtain ⟨hc,hl⟩ := angular_unit i
  simp only [boundaryCos3,boundarySin3,mul_pow,neg_sq]
  nlinarith

theorem rotation_block_coefficients :
    packingZHeight^2/(4*(1+packingZHeight^2))+1/8=√2/8 ∧
    1/(4*(1+packingZHeight^2))=(3-√2)/8 := by
  obtain ⟨_,_,hH,_⟩ := packing_parameters
  rw [hH]
  have ha : 0<1+packingHeight := by unfold packingHeight; nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  constructor <;> field_simp <;> dsimp [packingHeight] <;> nlinarith

theorem local_rotation_projection_sq (i : Fin 8) (u v : ℝ) :
    (∑ j : Fin 3, (inner ℝ (normalizedRotation j) (localEvaluation i u v))^2)=
      √2/8*u^2+(3-√2)/8*v^2 := by
  simp_rw [normalizedRotation_inner_sq]
  have hunit := boundaryCos3Sin3_unit i
  have hR : packingRadius ≠ 0 := ne_of_gt packing_parameters.2.1
  have hden : 4*(1+packingZHeight^2) ≠ 0 := by positivity
  have hexp :
      (-packingZHeight*boundaryCos3 i*u-boundarySin3 i*v)^2+
      (packingZHeight*boundarySin3 i*u-boundaryCos3 i*v)^2=
      packingZHeight^2*u^2+v^2 := by
    linear_combination (packingZHeight^2*u^2+v^2)*hunit
  have hrot :
      (∑ j : Fin 3,
        (boundaryRawPair (boundaryRotationIndex j) i 0*u+
          boundaryRawPair (boundaryRotationIndex j) i 1*v)^2 / boundaryWeight (boundaryRotationIndex j))=
        (packingZHeight^2/(4*(1+packingZHeight^2))+1/8)*u^2+
          1/(4*(1+packingZHeight^2))*v^2 := by
    norm_num [Fin.sum_univ_succ,boundaryRotationIndex,boundaryRawPair,boundaryWeight]
    field_simp
    nlinarith [hexp]
  rw [hrot,rotation_block_coefficients.1,rotation_block_coefficients.2]












end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_slice_point_bound.N_evaluation_norm =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem localSliceProjection_norm_bound (i : Fin 8) (u v : ℝ) :
    ‖sliceProjection (localEvaluation i u v)‖^2 ≤ (1-√2/8)*(u^2+v^2) := by
  rw [sliceProjection_norm_sq,localEvaluation_norm_sq,local_rotation_projection_sq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (2:ℝ)
  have hlt : √(2:ℝ)<3/2 := by nlinarith
  nlinarith [sq_nonneg v]

theorem slice_point_bound_evaluation_norm (q : TangentCoordinates) (hq : q∈rotationSlice) (i : Fin 8) :
    ‖tangentVector q i‖^2 ≤ (1-√2/8)*‖q‖^2 := by
  let v := localEvaluation i (q (i,0)) (q (i,1))
  have hi : inner ℝ q v=(q (i,0))^2+(q (i,1))^2 := by
    rw [localEvaluation_inner]
    ring
  have hs : inner ℝ q (sliceProjection v)=inner ℝ q v := sliceProjection_inner q v hq
  have hnorm := localSliceProjection_norm_bound i (q (i,0)) (q (i,1))
  change ‖sliceProjection v‖^2 ≤ _ at hnorm
  have hc : (inner ℝ q (sliceProjection v))^2 ≤ ‖q‖^2*‖sliceProjection v‖^2 := by
    have h := abs_real_inner_le_norm q (sliceProjection v)
    nlinarith [sq_abs (inner ℝ q (sliceProjection v)),abs_nonneg (inner ℝ q (sliceProjection v)),
      norm_nonneg q,norm_nonneg (sliceProjection v)]
  rw [hs,hi] at hc
  have hm := mul_le_mul_of_nonneg_left hnorm (sq_nonneg ‖q‖)
  rw [tangentVector_norm_sq]
  have hcoef : 0 ≤ 1-√(2:ℝ)/8 := by
    have hh := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hB : 0 ≤ (1-√(2:ℝ)/8)*‖q‖^2 := mul_nonneg hcoef (sq_nonneg _)
  have hscalar : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → A^2 ≤ B*A → A ≤ B := by
    intro A B hA hB hh
    nlinarith
  apply hscalar _ _ (by positivity) hB
  calc
    _ ≤ ‖q‖^2*‖sliceProjection v‖^2 := hc
    _ ≤ ‖q‖^2*((1-√2/8)*((q (i,0))^2+(q (i,1))^2)) := hm
    _ = _ := by ring

#print axioms slice_point_bound_evaluation_norm
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_slice_point_bound.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem slice_point_bound_assemble (q : TangentCoordinates) (hq : q∈rotationSlice) (i : Fin 8) :
    ‖tangentVector q i‖^2 ≤ (1-Real.sqrt 2/8)*(∑ j : Fin 8, ‖tangentVector q j‖^2) := by
  rw [tangentVector_sum_norm_sq]
  exact slice_point_bound_evaluation_norm q hq i

#print axioms slice_point_bound_assemble
end Blueprint.Thomson.Tail.Implementation
end
end
