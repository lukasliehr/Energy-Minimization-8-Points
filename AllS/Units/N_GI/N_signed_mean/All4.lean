import AllS.Units.N_GI.N_signed_mean.N_block_basis
import AllS.Units.N_GI.N_signed_mean.All
import AllS.Units.N_GI.N_signed_mean.All1
import AllS.Units.N_GI.N_signed_mean.All3

/-! Amalgamation (`tools/pilot/merge.py`) of 22 modules, in this order:
  AllS.Units.N_GI.N_signed_mean.N_scalar_coefficients
  AllS.Units.N_GI.N_signed_mean.N_flat_basis
  AllS.Units.N_GI.N_signed_mean.N_basis_row_00
  AllS.Units.N_GI.N_signed_mean.N_basis_row_01
  AllS.Units.N_GI.N_signed_mean.N_basis_row_02
  AllS.Units.N_GI.N_signed_mean.N_basis_row_03
  AllS.Units.N_GI.N_signed_mean.N_basis_row_04
  AllS.Units.N_GI.N_signed_mean.N_basis_row_05
  AllS.Units.N_GI.N_signed_mean.N_basis_row_06
  AllS.Units.N_GI.N_signed_mean.N_basis_row_07
  AllS.Units.N_GI.N_signed_mean.N_basis_row_08
  AllS.Units.N_GI.N_signed_mean.N_basis_row_09
  AllS.Units.N_GI.N_signed_mean.N_basis_row_10
  AllS.Units.N_GI.N_signed_mean.N_basis_row_11
  AllS.Units.N_GI.N_signed_mean.N_basis_row_12
  AllS.Units.N_GI.N_signed_mean.N_basis_row_13
  AllS.Units.N_GI.N_signed_mean.N_basis_row_14
  AllS.Units.N_GI.N_signed_mean.N_basis_row_15
  AllS.Units.N_GI.N_signed_mean.N_basis_coefficients
  AllS.Units.N_GI.N_signed_mean.N_tensor_physical_bridge
  AllS.Units.N_GI.N_signed_mean.N_column_gram_geometry
  AllS.Units.N_GI.N_signed_mean.N_column_gram_bound
-/

-- ===================== AllS.Units.N_GI.N_signed_mean.N_scalar_coefficients =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def meanScalarCoefficient (b : Fin 8 → ℝ) (j : Fin 8) : ℝ :=
  (∑i,meanScalarRaw j i*b i)/meanScalarWeight j

theorem meanScalarCoefficient_synthesis (y : Fin 8 → ℝ) (j : Fin 8) :
    meanScalarCoefficient (meanScalarSynthesis y) j=y j := by
  have h (k : Fin 8) : (∑i,meanScalarRaw j i*(y k*meanScalarRaw k i))=
      y k*(if j=k then meanScalarWeight j else 0) := by
    rw [← meanScalarRaw_gram,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold meanScalarCoefficient meanScalarSynthesis
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h]
  simp [meanScalarWeight_pos j |>.ne',mul_ite]

theorem meanScalarExpansion (b : Fin 8 → ℝ) : meanScalarSynthesis (meanScalarCoefficient b)=b := by
  obtain ⟨y,rfl⟩ := meanScalarSynthesis_surjective b
  have he : meanScalarCoefficient (meanScalarSynthesis y)=y := funext (meanScalarCoefficient_synthesis y)
  rw [he]

theorem stressB_normalized_coefficients (j : Fin 8 × Fin 2) (b : Fin 8 → ℝ) :
    stressB (meanTangentNormalized j) b=
      meanNormalization j.1*(∑k,meanScalarCoefficient b k*meanBEntry j k) := by
  unfold meanTangentNormalized
  rw [stressB_smul_left,meanNormalization_eq]
  congr 1
  conv_lhs => rw [← meanScalarExpansion b]
  unfold meanScalarSynthesis
  rw [stressB_sum_right]
  simp_rw [stressB_smul_right,meanB_raw]

theorem meanPartner_weight (j : Fin 8) : meanScalarWeight (meanPartner j)=meanScalarWeight j := by
  fin_cases j <;> norm_num [meanPartner,meanScalarWeight,Fin.ext_iff]

def meanBVertexKernel (j : Fin 8 × Fin 2) (p : Fin 8) : ℝ :=
  meanNormalization j.1*(if j.2=0 then
    -meanBetaFactor j.1*meanSinSign j.1*meanScalarRaw (meanPartner j.1) p
  else packingZHeight*meanRadialFactor j.1*meanScalarRaw j.1 p)

theorem stressB_vertex_kernel (j : Fin 8 × Fin 2) (b : Fin 8 → ℝ) :
    stressB (meanTangentNormalized j) b=packingRadius*(∑p,meanBVertexKernel j p*b p) := by
  rw [stressB_normalized_coefficients]
  have hw := (meanScalarWeight_pos j.1).ne'
  by_cases hj : j.2=0
  · simp [meanBEntry,hj,meanScalarCoefficient,meanBVertexKernel,meanPartner_weight]
    field_simp
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  · simp [meanBEntry,hj,meanScalarCoefficient,meanBVertexKernel]
    field_simp
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring

#print axioms stressB_vertex_kernel
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_flat_basis =====================
section


set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanFlatBasis : OrthonormalBasis (Fin 16) ℝ TangentCoordinates :=
  meanBlockBasis.reindex (finProdFinEquiv (m:=8) (n:=2))

def meanFlatIndex (i : Fin 16) : Fin 8 × Fin 2 :=
  meanBlockIndex ((finProdFinEquiv (m:=8) (n:=2)).symm i)

theorem meanFlatBasis_apply (i : Fin 16) : meanFlatBasis i=meanTangentNormalized (meanFlatIndex i) := by
  rw [meanFlatBasis,OrthonormalBasis.reindex_apply,meanBlockBasis_apply]
  rfl

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_00 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_0 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,(1/4),0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]]]
def meanBColumnData_0 : Fin 8 → MeanRadical :=
![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]

theorem meanBasisColumnData_correct_0 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 0=meanBasisColumnData_0 p b := by decide +kernel

theorem meanBColumnData_correct_0 : ∀p,meanBKernelData 0 p=meanBColumnData_0 p := by decide +kernel

theorem meanFlatIndex_eq_0 : meanFlatIndex 0=(⟨0,by decide⟩,⟨0,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_0 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 0 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 0) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_0,meanBasisColumnData_correct_0]
  change (√(meanScalarWeight (⟨0,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨0,by decide⟩:Fin 2) then meanScalarRaw ⟨0,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_0,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_0 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 0) p=meanRadicalEval (meanBKernelData 0 p) := by
  rw [meanFlatIndex_eq_0,meanBColumnData_correct_0]
  have hpart : meanPartner (⟨0,by decide⟩:Fin 8)=(⟨0,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_0,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_0
#print axioms meanBVertexKernel_data_0
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_01 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_1 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(1/4),0,0]]]
def meanBColumnData_1 : Fin 8 → MeanRadical :=
![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]

theorem meanBasisColumnData_correct_1 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 1=meanBasisColumnData_1 p b := by decide +kernel

theorem meanBColumnData_correct_1 : ∀p,meanBKernelData 1 p=meanBColumnData_1 p := by decide +kernel

theorem meanFlatIndex_eq_1 : meanFlatIndex 1=(⟨0,by decide⟩,⟨1,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_1 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 1 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 1) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_1,meanBasisColumnData_correct_1]
  change (√(meanScalarWeight (⟨0,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨1,by decide⟩:Fin 2) then meanScalarRaw ⟨0,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_1,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_1 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 1) p=meanRadicalEval (meanBKernelData 1 p) := by
  rw [meanFlatIndex_eq_1,meanBColumnData_correct_1]
  have hpart : meanPartner (⟨0,by decide⟩:Fin 8)=(⟨0,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_1,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_1
#print axioms meanBVertexKernel_data_1
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_02 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_2 : Fin 8 → Fin 2 → MeanRadical :=
![![![(1/2),0,0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]],![![(-1/2),0,0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]]]
def meanBColumnData_2 : Fin 8 → MeanRadical :=
![![0,0,0,0],![(-1/2),(-3/4),0,0],![(-3/2),(-1/2),0,0],![(-1/2),(-3/4),0,0],![0,0,0,0],![(1/2),(3/4),0,0],![(3/2),(1/2),0,0],![(1/2),(3/4),0,0]]

theorem meanBasisColumnData_correct_2 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 2=meanBasisColumnData_2 p b := by decide +kernel

theorem meanBColumnData_correct_2 : ∀p,meanBKernelData 2 p=meanBColumnData_2 p := by decide +kernel

theorem meanFlatIndex_eq_2 : meanFlatIndex 2=(⟨1,by decide⟩,⟨0,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_2 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 2 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 2) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_2,meanBasisColumnData_correct_2]
  change (√(meanScalarWeight (⟨1,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨0,by decide⟩:Fin 2) then meanScalarRaw ⟨1,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_2,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_2 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 2) p=meanRadicalEval (meanBKernelData 2 p) := by
  rw [meanFlatIndex_eq_2,meanBColumnData_correct_2]
  have hpartn : meanPartner (1:Fin 8)=(⟨2,by decide⟩:Fin 8) := by decide +kernel
  have hpart : meanPartner (⟨1,by decide⟩:Fin 8)=(⟨2,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_2,meanRadicalEval,
      hpart,hpartn,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_2
#print axioms meanBVertexKernel_data_2
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_03 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_3 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![(1/2),0,0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,(-1/4),0,0]],![![0,0,0,0],![(-1/2),0,0,0]],![![0,0,0,0],![0,(-1/4),0,0]]]
def meanBColumnData_3 : Fin 8 → MeanRadical :=
![![0,0,0,0],![0,0,(1/2),(1/4)],![0,0,(1/2),(1/2)],![0,0,(1/2),(1/4)],![0,0,0,0],![0,0,(-1/2),(-1/4)],![0,0,(-1/2),(-1/2)],![0,0,(-1/2),(-1/4)]]

theorem meanBasisColumnData_correct_3 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 3=meanBasisColumnData_3 p b := by decide +kernel

theorem meanBColumnData_correct_3 : ∀p,meanBKernelData 3 p=meanBColumnData_3 p := by decide +kernel

theorem meanFlatIndex_eq_3 : meanFlatIndex 3=(⟨2,by decide⟩,⟨1,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_3 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 3 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 3) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_3,meanBasisColumnData_correct_3]
  change (√(meanScalarWeight (⟨2,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨1,by decide⟩:Fin 2) then meanScalarRaw ⟨2,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_3,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_3 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 3) p=meanRadicalEval (meanBKernelData 3 p) := by
  rw [meanFlatIndex_eq_3,meanBColumnData_correct_3]
  have hpart : meanPartner (⟨2,by decide⟩:Fin 8)=(⟨1,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_3,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_3
#print axioms meanBVertexKernel_data_3
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_04 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_4 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![(1/2),0,0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]],![![(-1/2),0,0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]]]
def meanBColumnData_4 : Fin 8 → MeanRadical :=
![![(3/2),(1/2),0,0],![(1/2),(3/4),0,0],![0,0,0,0],![(-1/2),(-3/4),0,0],![(-3/2),(-1/2),0,0],![(-1/2),(-3/4),0,0],![0,0,0,0],![(1/2),(3/4),0,0]]

theorem meanBasisColumnData_correct_4 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 4=meanBasisColumnData_4 p b := by decide +kernel

theorem meanBColumnData_correct_4 : ∀p,meanBKernelData 4 p=meanBColumnData_4 p := by decide +kernel

theorem meanFlatIndex_eq_4 : meanFlatIndex 4=(⟨2,by decide⟩,⟨0,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_4 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 4 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 4) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_4,meanBasisColumnData_correct_4]
  change (√(meanScalarWeight (⟨2,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨0,by decide⟩:Fin 2) then meanScalarRaw ⟨2,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_4,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_4 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 4) p=meanRadicalEval (meanBKernelData 4 p) := by
  rw [meanFlatIndex_eq_4,meanBColumnData_correct_4]
  have hpart : meanPartner (⟨2,by decide⟩:Fin 8)=(⟨1,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_4,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_4
#print axioms meanBVertexKernel_data_4
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_05 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_5 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![(1/2),0,0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,(-1/4),0,0]],![![0,0,0,0],![(-1/2),0,0,0]],![![0,0,0,0],![0,(-1/4),0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,(1/4),0,0]]]
def meanBColumnData_5 : Fin 8 → MeanRadical :=
![![0,0,(1/2),(1/2)],![0,0,(1/2),(1/4)],![0,0,0,0],![0,0,(-1/2),(-1/4)],![0,0,(-1/2),(-1/2)],![0,0,(-1/2),(-1/4)],![0,0,0,0],![0,0,(1/2),(1/4)]]

theorem meanBasisColumnData_correct_5 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 5=meanBasisColumnData_5 p b := by decide +kernel

theorem meanBColumnData_correct_5 : ∀p,meanBKernelData 5 p=meanBColumnData_5 p := by decide +kernel

theorem meanFlatIndex_eq_5 : meanFlatIndex 5=(⟨1,by decide⟩,⟨1,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_5 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 5 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 5) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_5,meanBasisColumnData_correct_5]
  change (√(meanScalarWeight (⟨1,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨1,by decide⟩:Fin 2) then meanScalarRaw ⟨1,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_5,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_5 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 5) p=meanRadicalEval (meanBKernelData 5 p) := by
  rw [meanFlatIndex_eq_5,meanBColumnData_correct_5]
  have hpart : meanPartner (⟨1,by decide⟩:Fin 8)=(⟨2,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_5,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_5
#print axioms meanBVertexKernel_data_5
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_06 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_6 : Fin 8 → Fin 2 → MeanRadical :=
![![![(1/2),0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![(-1/2),0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![(1/2),0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![(-1/2),0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]]]
def meanBColumnData_6 : Fin 8 → MeanRadical :=
![![0,0,0,0],![0,(-1/2),0,0],![0,0,0,0],![0,(1/2),0,0],![0,0,0,0],![0,(-1/2),0,0],![0,0,0,0],![0,(1/2),0,0]]

theorem meanBasisColumnData_correct_6 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 6=meanBasisColumnData_6 p b := by decide +kernel

theorem meanBColumnData_correct_6 : ∀p,meanBKernelData 6 p=meanBColumnData_6 p := by decide +kernel

theorem meanFlatIndex_eq_6 : meanFlatIndex 6=(⟨3,by decide⟩,⟨0,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_6 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 6 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 6) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_6,meanBasisColumnData_correct_6]
  change (√(meanScalarWeight (⟨3,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨0,by decide⟩:Fin 2) then meanScalarRaw ⟨3,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_6,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_6 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 6) p=meanRadicalEval (meanBKernelData 6 p) := by
  rw [meanFlatIndex_eq_6,meanBColumnData_correct_6]
  have hpartn : meanPartner (3:Fin 8)=(⟨4,by decide⟩:Fin 8) := by decide +kernel
  have hpart : meanPartner (⟨3,by decide⟩:Fin 8)=(⟨4,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_6,meanRadicalEval,
      hpart,hpartn,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_6
#print axioms meanBVertexKernel_data_6
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_07 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_7 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![(1/2),0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![(-1/2),0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![(1/2),0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![(-1/2),0,0,0]]]
def meanBColumnData_7 : Fin 8 → MeanRadical :=
![![0,0,0,0],![0,0,1,(1/2)],![0,0,0,0],![0,0,-1,(-1/2)],![0,0,0,0],![0,0,1,(1/2)],![0,0,0,0],![0,0,-1,(-1/2)]]

theorem meanBasisColumnData_correct_7 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 7=meanBasisColumnData_7 p b := by decide +kernel

theorem meanBColumnData_correct_7 : ∀p,meanBKernelData 7 p=meanBColumnData_7 p := by decide +kernel

theorem meanFlatIndex_eq_7 : meanFlatIndex 7=(⟨4,by decide⟩,⟨1,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_7 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 7 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 7) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_7,meanBasisColumnData_correct_7]
  change (√(meanScalarWeight (⟨4,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨1,by decide⟩:Fin 2) then meanScalarRaw ⟨4,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_7,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_7 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 7) p=meanRadicalEval (meanBKernelData 7 p) := by
  rw [meanFlatIndex_eq_7,meanBColumnData_correct_7]
  have hpart : meanPartner (⟨4,by decide⟩:Fin 8)=(⟨3,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_7,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_7
#print axioms meanBVertexKernel_data_7
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_08 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_8 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![0,0,0,0]],![![(1/2),0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![(-1/2),0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![(1/2),0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![(-1/2),0,0,0],![0,0,0,0]]]
def meanBColumnData_8 : Fin 8 → MeanRadical :=
![![0,(1/2),0,0],![0,0,0,0],![0,(-1/2),0,0],![0,0,0,0],![0,(1/2),0,0],![0,0,0,0],![0,(-1/2),0,0],![0,0,0,0]]

theorem meanBasisColumnData_correct_8 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 8=meanBasisColumnData_8 p b := by decide +kernel

theorem meanBColumnData_correct_8 : ∀p,meanBKernelData 8 p=meanBColumnData_8 p := by decide +kernel

theorem meanFlatIndex_eq_8 : meanFlatIndex 8=(⟨4,by decide⟩,⟨0,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_8 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 8 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 8) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_8,meanBasisColumnData_correct_8]
  change (√(meanScalarWeight (⟨4,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨0,by decide⟩:Fin 2) then meanScalarRaw ⟨4,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_8,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_8 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 8) p=meanRadicalEval (meanBKernelData 8 p) := by
  rw [meanFlatIndex_eq_8,meanBColumnData_correct_8]
  have hpartn : meanPartner (4:Fin 8)=(⟨3,by decide⟩:Fin 8) := by decide +kernel
  have hpart : meanPartner (⟨4,by decide⟩:Fin 8)=(⟨3,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_8,meanRadicalEval,
      hpart,hpartn,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_8
#print axioms meanBVertexKernel_data_8
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_09 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_9 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![(1/2),0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![(-1/2),0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![(1/2),0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![(-1/2),0,0,0]],![![0,0,0,0],![0,0,0,0]]]
def meanBColumnData_9 : Fin 8 → MeanRadical :=
![![0,0,1,(1/2)],![0,0,0,0],![0,0,-1,(-1/2)],![0,0,0,0],![0,0,1,(1/2)],![0,0,0,0],![0,0,-1,(-1/2)],![0,0,0,0]]

theorem meanBasisColumnData_correct_9 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 9=meanBasisColumnData_9 p b := by decide +kernel

theorem meanBColumnData_correct_9 : ∀p,meanBKernelData 9 p=meanBColumnData_9 p := by decide +kernel

theorem meanFlatIndex_eq_9 : meanFlatIndex 9=(⟨3,by decide⟩,⟨1,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_9 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 9 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 9) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_9,meanBasisColumnData_correct_9]
  change (√(meanScalarWeight (⟨3,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨1,by decide⟩:Fin 2) then meanScalarRaw ⟨3,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_9,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_9 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 9) p=meanRadicalEval (meanBKernelData 9 p) := by
  rw [meanFlatIndex_eq_9,meanBColumnData_correct_9]
  have hpart : meanPartner (⟨3,by decide⟩:Fin 8)=(⟨4,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_9,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_9
#print axioms meanBVertexKernel_data_9
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_10 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_10 : Fin 8 → Fin 2 → MeanRadical :=
![![![(1/2),0,0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![(-1/2),0,0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]]]
def meanBColumnData_10 : Fin 8 → MeanRadical :=
![![0,0,0,0],![(1/2),(1/4),0,0],![(-1/2),(-1/2),0,0],![(1/2),(1/4),0,0],![0,0,0,0],![(-1/2),(-1/4),0,0],![(1/2),(1/2),0,0],![(-1/2),(-1/4),0,0]]

theorem meanBasisColumnData_correct_10 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 10=meanBasisColumnData_10 p b := by decide +kernel

theorem meanBColumnData_correct_10 : ∀p,meanBKernelData 10 p=meanBColumnData_10 p := by decide +kernel

theorem meanFlatIndex_eq_10 : meanFlatIndex 10=(⟨5,by decide⟩,⟨0,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_10 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 10 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 10) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_10,meanBasisColumnData_correct_10]
  change (√(meanScalarWeight (⟨5,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨0,by decide⟩:Fin 2) then meanScalarRaw ⟨5,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_10,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_10 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 10) p=meanRadicalEval (meanBKernelData 10 p) := by
  rw [meanFlatIndex_eq_10,meanBColumnData_correct_10]
  have hpartn : meanPartner (5:Fin 8)=(⟨6,by decide⟩:Fin 8) := by decide +kernel
  have hpart : meanPartner (⟨5,by decide⟩:Fin 8)=(⟨6,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_10,meanRadicalEval,
      hpart,hpartn,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_10
#print axioms meanBVertexKernel_data_10
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_11 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_11 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![(-1/2),0,0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,(-1/4),0,0]],![![0,0,0,0],![(1/2),0,0,0]],![![0,0,0,0],![0,(-1/4),0,0]]]
def meanBColumnData_11 : Fin 8 → MeanRadical :=
![![0,0,0,0],![0,0,(-1/2),(-1/4)],![0,0,(1/2),(1/2)],![0,0,(-1/2),(-1/4)],![0,0,0,0],![0,0,(1/2),(1/4)],![0,0,(-1/2),(-1/2)],![0,0,(1/2),(1/4)]]

theorem meanBasisColumnData_correct_11 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 11=meanBasisColumnData_11 p b := by decide +kernel

theorem meanBColumnData_correct_11 : ∀p,meanBKernelData 11 p=meanBColumnData_11 p := by decide +kernel

theorem meanFlatIndex_eq_11 : meanFlatIndex 11=(⟨6,by decide⟩,⟨1,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_11 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 11 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 11) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_11,meanBasisColumnData_correct_11]
  change (√(meanScalarWeight (⟨6,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨1,by decide⟩:Fin 2) then meanScalarRaw ⟨6,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_11,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_11 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 11) p=meanRadicalEval (meanBKernelData 11 p) := by
  rw [meanFlatIndex_eq_11,meanBColumnData_correct_11]
  have hpart : meanPartner (⟨6,by decide⟩:Fin 8)=(⟨5,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_11,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_11
#print axioms meanBVertexKernel_data_11
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_12 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_12 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![(-1/2),0,0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]],![![(1/2),0,0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]]]
def meanBColumnData_12 : Fin 8 → MeanRadical :=
![![(-1/2),(-1/2),0,0],![(1/2),(1/4),0,0],![0,0,0,0],![(-1/2),(-1/4),0,0],![(1/2),(1/2),0,0],![(-1/2),(-1/4),0,0],![0,0,0,0],![(1/2),(1/4),0,0]]

theorem meanBasisColumnData_correct_12 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 12=meanBasisColumnData_12 p b := by decide +kernel

theorem meanBColumnData_correct_12 : ∀p,meanBKernelData 12 p=meanBColumnData_12 p := by decide +kernel

theorem meanFlatIndex_eq_12 : meanFlatIndex 12=(⟨6,by decide⟩,⟨0,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_12 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 12 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 12) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_12,meanBasisColumnData_correct_12]
  change (√(meanScalarWeight (⟨6,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨0,by decide⟩:Fin 2) then meanScalarRaw ⟨6,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_12,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_12 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 12) p=meanRadicalEval (meanBKernelData 12 p) := by
  rw [meanFlatIndex_eq_12,meanBColumnData_correct_12]
  have hpartn : meanPartner (6:Fin 8)=(⟨5,by decide⟩:Fin 8) := by decide +kernel
  have hpart : meanPartner (⟨6,by decide⟩:Fin 8)=(⟨5,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_12,meanRadicalEval,
      hpart,hpartn,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_12
#print axioms meanBVertexKernel_data_12
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_13 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_13 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![(1/2),0,0,0]],![![0,0,0,0],![0,(-1/4),0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![(-1/2),0,0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,(-1/4),0,0]]]
def meanBColumnData_13 : Fin 8 → MeanRadical :=
![![0,0,(-1/2),(-1/2)],![0,0,(1/2),(1/4)],![0,0,0,0],![0,0,(-1/2),(-1/4)],![0,0,(1/2),(1/2)],![0,0,(-1/2),(-1/4)],![0,0,0,0],![0,0,(1/2),(1/4)]]

theorem meanBasisColumnData_correct_13 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 13=meanBasisColumnData_13 p b := by decide +kernel

theorem meanBColumnData_correct_13 : ∀p,meanBKernelData 13 p=meanBColumnData_13 p := by decide +kernel

theorem meanFlatIndex_eq_13 : meanFlatIndex 13=(⟨5,by decide⟩,⟨1,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_13 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 13 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 13) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_13,meanBasisColumnData_correct_13]
  change (√(meanScalarWeight (⟨5,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨1,by decide⟩:Fin 2) then meanScalarRaw ⟨5,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_13,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_13 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 13) p=meanRadicalEval (meanBKernelData 13 p) := by
  rw [meanFlatIndex_eq_13,meanBColumnData_correct_13]
  have hpart : meanPartner (⟨5,by decide⟩:Fin 8)=(⟨6,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_13,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_13
#print axioms meanBVertexKernel_data_13
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_14 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_14 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,(1/4),0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]],![![0,(1/4),0,0],![0,0,0,0]],![![0,(-1/4),0,0],![0,0,0,0]]]
def meanBColumnData_14 : Fin 8 → MeanRadical :=
![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]

theorem meanBasisColumnData_correct_14 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 14=meanBasisColumnData_14 p b := by decide +kernel

theorem meanBColumnData_correct_14 : ∀p,meanBKernelData 14 p=meanBColumnData_14 p := by decide +kernel

theorem meanFlatIndex_eq_14 : meanFlatIndex 14=(⟨7,by decide⟩,⟨0,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_14 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 14 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 14) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_14,meanBasisColumnData_correct_14]
  change (√(meanScalarWeight (⟨7,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨0,by decide⟩:Fin 2) then meanScalarRaw ⟨7,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_14,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_14 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 14) p=meanRadicalEval (meanBKernelData 14 p) := by
  rw [meanFlatIndex_eq_14,meanBColumnData_correct_14]
  have hpart : meanPartner (⟨7,by decide⟩:Fin 8)=(⟨7,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_14,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_14
#print axioms meanBVertexKernel_data_14
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_row_15 =====================
section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBasisColumnData_15 : Fin 8 → Fin 2 → MeanRadical :=
![![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(-1/4),0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(-1/4),0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(-1/4),0,0]],![![0,0,0,0],![0,(1/4),0,0]],![![0,0,0,0],![0,(-1/4),0,0]]]
def meanBColumnData_15 : Fin 8 → MeanRadical :=
![![0,0,-1,-1],![0,0,1,1],![0,0,-1,-1],![0,0,1,1],![0,0,-1,-1],![0,0,1,1],![0,0,-1,-1],![0,0,1,1]]

theorem meanBasisColumnData_correct_15 : ∀p b,
    meanBasisData (finProdFinEquiv (p,b)) 15=meanBasisColumnData_15 p b := by decide +kernel

theorem meanBColumnData_correct_15 : ∀p,meanBKernelData 15 p=meanBColumnData_15 p := by decide +kernel

theorem meanFlatIndex_eq_15 : meanFlatIndex 15=(⟨7,by decide⟩,⟨1,by decide⟩) := by decide +kernel

theorem meanFlatBasis_coordinates_15 (p : Fin 8) (b : Fin 2) :
    meanFlatBasis 15 (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) 15) := by
  rw [meanFlatBasis_apply,meanFlatIndex_eq_15,meanBasisColumnData_correct_15]
  change (√(meanScalarWeight (⟨7,by decide⟩:Fin 8)))⁻¹ *
    (if b=(⟨1,by decide⟩:Fin 2) then meanScalarRaw ⟨7,by decide⟩ p else 0)=_
  rw [meanNormalization_eq]
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;> fin_cases b <;>
    norm_num [meanTangentRaw,meanScalarRaw,meanNormalization,meanBasisColumnData_15,
      meanRadicalEval,angularCos,angularSin,layerSign,boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

theorem meanBVertexKernel_data_15 (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex 15) p=meanRadicalEval (meanBKernelData 15 p) := by
  rw [meanFlatIndex_eq_15,meanBColumnData_correct_15]
  have hpart : meanPartner (⟨7,by decide⟩:Fin 8)=(⟨7,by decide⟩:Fin 8) := by decide +kernel
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hi : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases p <;>
    norm_num [meanBVertexKernel,meanScalarRaw,meanNormalization,meanBColumnData_15,meanRadicalEval,
      hpart,meanSinSign,meanBetaFactor,meanRadialFactor,angularCos,angularSin,layerSign,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,
      Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,hi] <;>
    ring_nf <;> try simp only [hs] <;> ring_nf <;> try simp only [hs] <;> ring

#print axioms meanFlatBasis_coordinates_15
#print axioms meanBVertexKernel_data_15
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_coefficients =====================
section

noncomputable section
namespace Blueprint.Thomson.Tail.Implementation
theorem meanFlatBasis_coordinates (i : Fin 16) (p : Fin 8) (b : Fin 2) :
    meanFlatBasis i (p,b)=meanRadicalEval (meanBasisData (finProdFinEquiv (p,b)) i) := by
  fin_cases i
  · exact meanFlatBasis_coordinates_0 p b
  · exact meanFlatBasis_coordinates_1 p b
  · exact meanFlatBasis_coordinates_2 p b
  · exact meanFlatBasis_coordinates_3 p b
  · exact meanFlatBasis_coordinates_4 p b
  · exact meanFlatBasis_coordinates_5 p b
  · exact meanFlatBasis_coordinates_6 p b
  · exact meanFlatBasis_coordinates_7 p b
  · exact meanFlatBasis_coordinates_8 p b
  · exact meanFlatBasis_coordinates_9 p b
  · exact meanFlatBasis_coordinates_10 p b
  · exact meanFlatBasis_coordinates_11 p b
  · exact meanFlatBasis_coordinates_12 p b
  · exact meanFlatBasis_coordinates_13 p b
  · exact meanFlatBasis_coordinates_14 p b
  · exact meanFlatBasis_coordinates_15 p b
theorem meanBVertexKernel_data (i : Fin 16) (p : Fin 8) :
    meanBVertexKernel (meanFlatIndex i) p=meanRadicalEval (meanBKernelData i p) := by
  fin_cases i
  · exact meanBVertexKernel_data_0 p
  · exact meanBVertexKernel_data_1 p
  · exact meanBVertexKernel_data_2 p
  · exact meanBVertexKernel_data_3 p
  · exact meanBVertexKernel_data_4 p
  · exact meanBVertexKernel_data_5 p
  · exact meanBVertexKernel_data_6 p
  · exact meanBVertexKernel_data_7 p
  · exact meanBVertexKernel_data_8 p
  · exact meanBVertexKernel_data_9 p
  · exact meanBVertexKernel_data_10 p
  · exact meanBVertexKernel_data_11 p
  · exact meanBVertexKernel_data_12 p
  · exact meanBVertexKernel_data_13 p
  · exact meanBVertexKernel_data_14 p
  · exact meanBVertexKernel_data_15 p
#print axioms meanFlatBasis_coordinates
#print axioms meanBVertexKernel_data
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_tensor_physical_bridge =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem meanOrderedCubic_kernel (i j k : Fin 16) :
    meanOrderedCubic (meanFlatBasis i) (meanFlatBasis j) (meanFlatBasis k)=
      packingRadius*meanRadicalEval (meanOrderedKernelData i j k) := by
  unfold meanOrderedCubic
  rw [meanFlatBasis_apply i,stressB_vertex_kernel]
  simp only [tangentVector_self_inner,meanFlatBasis_coordinates,meanBVertexKernel_data]
  simp only [meanOrderedKernelData,meanRadicalEval_neg,meanRadicalEval_sum,
    meanRadicalEval_mul,meanDotKernelData,meanRadicalEval_add]
  ring

theorem meanPhysicalTensor_kernel (i j k : Fin 16) :
    meanPhysicalTensor meanFlatBasis i j k=packingRadius*meanRadicalEval (meanCubicKernelData i j k) := by
  simp only [meanPhysicalTensor,meanOrderedCubic_kernel,meanCubicKernelData,
    meanRadicalEval_smul,meanRadicalEval_add]
  norm_num
  ring

#print axioms meanPhysicalTensor_kernel
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_column_gram_geometry =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem finiteGram_sum {ι α : Type*} [Fintype ι] [Fintype α]
    (x : ι → ℝ) (u : ι → α → ℝ) :
    (∑a,(∑i,x i*u i a)^2)=∑i,∑j,x i*x j*(∑a,u i a*u j a) := by
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  ring

def meanUniformColumn (a : Fin 16 × Fin 16) : TangentCoordinates :=
  packingRadius • ∑i : Fin 8 × Fin 2,
    meanRadicalEval (meanUniformUData (finProdFinEquiv i) a.1 a.2) • meanBlockBasis i

theorem meanUniformColumn_A_inner (j : Fin 8) (b : Fin 2) (a : Fin 16 × Fin 16) :
    inner ℝ (meanBlockBasis (j,b)) (meanAbsorptionOperator (meanUniformColumn a))=
      packingRadius*(∑c : Fin 2,meanRadicalEval (meanBlockAData j b c)*
        meanRadicalEval (meanUniformUData (finProdFinEquiv (j,c)) a.1 a.2)) := by
  simp only [meanUniformColumn,map_smul,map_sum,inner_sum,real_inner_smul_right,
    meanAbsorptionOperator_block_entries,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [mul_ite,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem meanBlockBasis_repr_synthesis (v : TangentCoordinates) :
    (∑i : Fin 8 × Fin 2,meanBlockBasis.repr v i • meanBlockBasis i)=v := by
  simpa only [OrthonormalBasis.repr_apply_apply] using meanBlockBasis.sum_repr' v




















#print axioms meanUniformColumn_A_inner

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_column_gram_bound =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem finite_cross_gram_sum {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (x : ι → ℝ) (y : κ → ℝ) (u : ι → α → ℝ) (v : κ → α → ℝ) :
    (∑a,(∑i,x i*u i a)*(∑j,y j*v j a))=∑i,∑j,x i*y j*(∑a,u i a*v j a) := by
  have he (a : α) : (∑i,x i*u i a)*(∑j,y j*v j a)=
      ∑i,∑j,x i*y j*(u i a*v j a) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem meanRadiusSquared_eval : meanRadicalEval meanRadiusSquaredData=packingRadius^2 := by
  rw [packing_parameters.2.2.2]
  norm_num [meanRadiusSquaredData,meanRadicalEval,packingHeight,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons]
  ring

theorem meanUniformColumn_inner (i : Fin 8 × Fin 2) (a : Fin 16 × Fin 16) :
    inner ℝ (meanBlockBasis i) (meanUniformColumn a)=
      packingRadius*meanRadicalEval (meanUniformUData (finProdFinEquiv i) a.1 a.2) := by
  have hon := orthonormal_iff_ite.mp meanBlockBasis.orthonormal
  simp only [meanUniformColumn,real_inner_smul_right,inner_sum,hon,mul_ite,mul_one,mul_zero]
  simp

section Certificate

theorem meanUniformColumn_gram (hG : ∀i j,meanUniformGramFromU i j=meanUniformGramData i j) (i j : Fin 8 × Fin 2) :
    (∑a : Fin 16 × Fin 16,inner ℝ (meanBlockBasis i) (meanUniformColumn a)*
      inner ℝ (meanBlockBasis j) (meanUniformColumn a))=
        meanRadicalEval (meanUniformGramData (finProdFinEquiv i) (finProdFinEquiv j)) := by
  rw [← hG]
  simp only [meanUniformGramFromU,meanRadicalEval_mul,meanRadicalEval_sum,
    meanRadiusSquared_eval,meanUniformColumn_inner,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem meanUniformColumn_A_inner_sum (i : Fin 8 × Fin 2) (a : Fin 16 × Fin 16) :
    inner ℝ (meanBlockBasis i) (meanAbsorptionOperator (meanUniformColumn a))=
      ∑c : Fin 2,meanRadicalEval (meanBlockAData i.1 i.2 c)*
        inner ℝ (meanBlockBasis (i.1,c)) (meanUniformColumn a) := by
  rcases i with ⟨j,b⟩
  rw [meanUniformColumn_A_inner]
  simp only [meanUniformColumn_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem meanUniformColumn_metricGram (hG : ∀i j,meanUniformGramFromU i j=meanUniformGramData i j) (i j : Fin 8 × Fin 2) :
    (∑a : Fin 16 × Fin 16,
      inner ℝ (meanBlockBasis i) (meanAbsorptionOperator (meanUniformColumn a))*
      inner ℝ (meanBlockBasis j) (meanAbsorptionOperator (meanUniformColumn a)))=
    (22/5:ℝ)*inner ℝ (meanBlockBasis i) (meanAbsorptionOperator (meanBlockBasis j))-
      (if i.1=j.1 then meanRadicalEval (meanUniformSlackData i.1 i.2 j.2) else 0) := by
  simp only [meanUniformColumn_A_inner_sum]
  rw [finite_cross_gram_sum]
  simp only [meanUniformColumn_gram hG,meanAbsorptionOperator_block_entries]
  rcases i with ⟨f,b⟩
  rcases j with ⟨g,c⟩
  dsimp only
  by_cases hfg : f=g
  · subst g
    simp only [ite_true]
    have hs := congrArg meanRadicalEval (meanUniformSlack_data f b c)
    simp only [meanUniformSlackFromGram,meanRadicalEval_sub,meanRadicalEval_smul,
      meanRadicalEval_sum,meanRadicalEval_mul] at hs
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hs
    rw [← hs]
    have he : (∑s : Fin 2,∑t : Fin 2,meanRadicalEval (meanBlockAData f b s)*
        meanRadicalEval (meanBlockAData f c t)*
        meanRadicalEval (meanUniformGramData (finProdFinEquiv (f,s)) (finProdFinEquiv (f,t))))=
      ∑s : Fin 2,∑t : Fin 2,
        (meanRadicalEval (meanBlockAData f b s)*
        meanRadicalEval (meanUniformGramData (finProdFinEquiv (f,s)) (finProdFinEquiv (f,t))))*
        meanRadicalEval (meanBlockAData f t c) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      rw [meanBlockAData_symm f c t]
      ring
    rw [he]
    ring
  · have hz (s t : Fin 2) : meanUniformGramData (finProdFinEquiv (f,s)) (finProdFinEquiv (g,t))=0 := by
      rw [meanUniformGramData_block]
      simp [hfg]
    simp [hfg,hz,meanRadicalEval]

end Certificate
#print axioms meanUniformColumn_metricGram
end Blueprint.Thomson.Tail.Implementation
end
end
