import ThomsonNegative.Certificate.MatrixCellSound
import ThomsonNegative.Certificate.Correction.All
import ThomsonNegative.Structure.All
import ThomsonNegative.Geometry.All1
import ThomsonNegative.Certificate.Correction.All1
import ThomsonNegative.Certificate.Cells.q01.Semantics
import ThomsonNegative.Certificate.Cells.q03.Semantics
import ThomsonNegative.Certificate.Cells.q05.Semantics
import ThomsonNegative.Certificate.Cells.q07.Semantics
import ThomsonNegative.Certificate.Cells.q09.Semantics
import ThomsonNegative.Structure.Concrete.All1
import ThomsonNegative.Certificate.Correction.Inverse.All1

/-! Amalgamation (`tools/pilot/merge.py`) of 7 modules, in this order:
  ThomsonNegative.Finalization.PositiveCorrection
  ThomsonNegative.Finalization.SourceRepair
  ThomsonNegative.Finalization.Cell
  ThomsonNegative.Finalization.Cells
  ThomsonNegative.Finalization.Cellwise
  ThomsonNegative.Finalization.ExactSource
  ThomsonNegative.Finalization.Verified
-/

-- ===================== ThomsonNegative.Finalization.PositiveCorrection =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Finalization
open ThomsonNegative.Certificate

def factorSquare (n : Nat) (F : FactorData) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => F.square i.val j.val

def gramValueMatrix (n degree count : Nat) (K : FactorData) (F : Nat → FactorData)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j => gramValue degree count K F t i.val j.val

lemma factorSquare_eq_matrix (n : Nat) (F : FactorData) (hF : F.order=n) :
    factorSquare n F=F.matrix n*(F.matrix n).transpose := by
  ext i j
  simp only [factorSquare,FactorData.square,hF,Matrix.mul_apply,Matrix.transpose_apply,
    FactorData.matrix]
  exact (Fin.sum_univ_eq_sum_range (fun k => F.eval i.val k*F.eval j.val k) n).symm

lemma gramValue_split (n degree count : Nat) (K : FactorData) (F : Nat → FactorData)
    (t : ℝ) (hK : K.order=n) :
    gramValueMatrix n degree count K F t=
      (1/2:ℝ) • (K.matrix n*(K.matrix n).transpose)+
        ∑ r ∈ Finset.range count,bernsteinWeight degree r t • factorSquare n (F r) := by
  rw [← factorSquare_eq_matrix n K hK]
  ext i j
  simp [gramValueMatrix,gramValue,factorSquare,Matrix.smul_apply,Matrix.add_apply,Matrix.sum_apply,smul_eq_mul]

lemma bernstein_remainder_psd (n degree count : Nat) (F : Nat → FactorData)
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    (∑ r ∈ Finset.range count,bernsteinWeight degree r t • factorSquare n (F r)).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro r hr
  exact (factor_square_psd n (F r)).smul (Reduction.bernstein_weight_nonneg degree r t ht)

theorem floor_correction_posDef {n : Nat} (K J Δ : Matrix (Fin n) (Fin n) ℝ)
    (hKJ : K*J=1) (hΔ : ∀i j,Δ i j=Δ j i)
    (w : Fin n → ℝ) (hw : ∀i,0<w i)
    (hrow : ∀i,∑ j,|(J*Δ*J.transpose) i j| *w j/w i≤(1/3:ℝ)) :
    ((1/2:ℝ) • (K*K.transpose)+Δ).PosDef := by
  have h := Reduction.corrected_block_of_inverse (r := 0) (k := 0) K J Δ hKJ hΔ w hw
    (1/3) (1/2) hrow (by norm_num) (fun _ : Fin 0 => 0)
    (fun i => Fin.elim0 i) (fun i : Fin 0 => Fin.elim0 i)
  simpa using h

theorem gramValue_correction_posDef {n degree count : Nat} (K J : FactorData)
    (F : Nat → FactorData) (Δ : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.order=n) (hKJ : K.matrix n*J.matrix n=1)
    (hΔ : ∀i j,Δ i j=Δ j i) (w : Fin n → ℝ) (hw : ∀i,0<w i)
    (hrow : ∀i,∑ j,|(J.matrix n*Δ*(J.matrix n).transpose) i j| *w j/w i≤(1/3:ℝ))
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    (gramValueMatrix n degree count K F t+Δ).PosDef := by
  have hf := floor_correction_posDef (K.matrix n) (J.matrix n) Δ hKJ hΔ w hw hrow
  have hp := hf.posSemidef_add (bernstein_remainder_psd n degree count F t ht)
  rw [gramValue_split n degree count K F t hK]
  convert hp using 1
  abel

#print axioms gramValue_correction_posDef
end ThomsonNegative.Finalization
end
end

-- ===================== ThomsonNegative.Finalization.SourceRepair =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Finalization
open ThomsonNegative.Structure ThomsonNegative.Certificate
open ThomsonNegative.Geometry

def activeBlock : Fin 4 → Block := ![0,1,6,7]

lemma source_blockSize (b : Block) : Correction.Source.blockSize b.val=blockSize b := by fin_cases b <;> rfl

def sourceCorrection (u : ℝ) : ChartSpace →ₗ[ℝ] GramFamily where
  toFun x b i j := Correction.Source.rowLinear u (Correction.Source.blockIndex b.val i.val j.val) x
  map_add' x y := by funext b i j; exact (Correction.Source.rowLinear u _).map_add x y
  map_smul' c x := by funext b i j; exact (Correction.Source.rowLinear u _).map_smul c x

lemma sourceCorrection_shared (u : ℝ) (x : ChartSpace) (b : Block)
    (i j : Fin (blockSize b)) :
    sourceCorrection u x b i j=Correction.Source.blockLinear u b x
      (Fin.cast (source_blockSize b).symm i) (Fin.cast (source_blockSize b).symm j) := rfl

lemma sourceCorrection_symmetric (u : ℝ) (x : ChartSpace) (b : Block)
    (i j : Fin (blockSize b)) : sourceCorrection u x b i j=sourceCorrection u x b j i := by
  simp only [sourceCorrection_shared]
  exact Correction.Source.blockLinear_symmetric u b x _ _

lemma sourceCorrection_inactive (u : ℝ) (x : ChartSpace) (b : Block)
    (h0 : b≠0) (h1 : b≠1) (h6 : b≠6) (h7 : b≠7) : sourceCorrection u x b=0 := by
  funext i j
  change Correction.Source.rowLinear u (Correction.Source.blockIndex b.val i.val j.val) x=0
  fin_cases b <;> simp_all [Correction.Source.blockIndex,Correction.Source.rowLinear_sentinel]

def correctedFamily (d : MatrixCell) (c : Fin 5) (t : ℝ) : GramFamily :=
  d.initialFamily t+sourceCorrection (Compact.Target.ScalarCells.heightFunction c t-83/256) (d.sourceResidual c t)

/-- The four concrete metric inverses and weighted row estimates consumed by
the final PSD proof. All entries refer to the fixed source correction. -/
structure FourFloors (d : MatrixCell) (c : Fin 5) where
  inverse : Fin 4 → FactorData
  weight : (k : Fin 4) → Fin (blockSize (activeBlock k)) → ℝ
  metric_order : ∀ k,(d.metric (activeBlock k).val).order=blockSize (activeBlock k)
  metric_inverse : ∀ k,(d.metric (activeBlock k).val).matrix (blockSize (activeBlock k))*
    (inverse k).matrix (blockSize (activeBlock k))=1
  positive_weights : ∀ k i,0<weight k i
  rows : ∀ t ∈ Set.Icc (-1:ℝ) 1,∀ k i,
    ∑ j,|((inverse k).matrix (blockSize (activeBlock k))*
      sourceCorrection (Compact.Target.ScalarCells.heightFunction c t-83/256) (d.sourceResidual c t) (activeBlock k)*
      ((inverse k).matrix (blockSize (activeBlock k))).transpose) i j| * weight k j/weight k i≤(1/3:ℝ)

theorem correctedFamily_active_posDef (d : MatrixCell) (c : Fin 5) (f : FourFloors d c)
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) (k : Fin 4) :
    (correctedFamily d c t (activeBlock k)).PosDef := by
  exact gramValue_correction_posDef (d.metric (activeBlock k).val) (f.inverse k)
    (d.factor (activeBlock k).val) _ (f.metric_order k) (f.metric_inverse k)
    (sourceCorrection_symmetric _ _ _) (f.weight k) (f.positive_weights k)
    (f.rows t ht k) t ht

theorem correctedFamily_psd (d : MatrixCell) (c : Fin 5) (f : FourFloors d c)
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) (b : Block) :
    (correctedFamily d c t b).PosSemidef := by
  by_cases h : ∃ k,activeBlock k=b
  · obtain ⟨k,rfl⟩ := h
    exact (correctedFamily_active_posDef d c f t ht k).posSemidef
  · have h0 : b≠0 := by intro he; exact h ⟨0,he.symm⟩
    have h1 : b≠1 := by intro he; exact h ⟨1,he.symm⟩
    have h6 : b≠6 := by intro he; exact h ⟨2,he.symm⟩
    have h7 : b≠7 := by intro he; exact h ⟨3,he.symm⟩
    change (d.initialFamily t b+sourceCorrection _ _ b).PosSemidef
    rw [sourceCorrection_inactive _ _ b h0 h1 h6 h7,add_zero]
    exact d.initial_psd b t ht

end ThomsonNegative.Finalization
end
end

-- ===================== ThomsonNegative.Finalization.Cell =====================
section


noncomputable section
namespace ThomsonNegative.Finalization
open ThomsonNegative.Structure ThomsonNegative.Certificate ThomsonNegative.Geometry

/-- An exact right inverse together with explicit identifications of its fixed
source maps. No energy, positivity, or cell-certificate statement is a field. -/
structure ExactRepair (a : ℝ) where
  system : HybridCoefficientSystem
  inverse : HybridRightInverse system
  family_eq : system.family=Bridges.sourcePolynomialFamily a
  coefficient_eq : system.coefficientMap=Bridges.coefficientMap a
  value_eq : system.compatibility.ell0=coefficientEll0 a
  slope_eq : system.compatibility.ell1=coefficientEll1 a
  correction_eq : inverse.correction=sourceCorrection (a-83/256)

lemma scalar_interior (c : Fin 5) (t : ℝ)
    (hq : Compact.Target.ScalarCells.parameter c t ∈ Set.Ioo (0:ℝ) 1) :
    Compact.Target.ScalarCells.heightFunction c t=
        aStar (2*Compact.Target.ScalarCells.parameter c t-2) ∧
    Compact.Target.ScalarCells.polynomialFunction c t=
        concreteH (Compact.Target.ScalarCells.parameter c t) (Compact.Target.ScalarCells.heightFunction c t) := by
  obtain ⟨ha,hH⟩ := Compact.Target.ScalarCells.interior_bridge c t hq
  refine ⟨ha,?_⟩
  rw [hH,ha,Compact.Target.sourceContact_eq_contacts]
  rfl

theorem cell_certificate (d : MatrixCell) (c : Fin 5) (f : FourFloors d c)
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (hq : Compact.Target.ScalarCells.parameter c t ∈ Set.Ioo (0:ℝ) 1)
    (r : ExactRepair (Compact.Target.ScalarCells.heightFunction c t)) :
    Certificate (Compact.Target.ScalarCells.parameter c t)
      (aStar (2*Compact.Target.ScalarCells.parameter c t-2))
      (Bridges.sourcePolynomialFamily (aStar (2*Compact.Target.ScalarCells.parameter c t-2))) := by
  obtain ⟨ha,hH⟩ := scalar_interior c t hq
  let v := Bridges.targetCoefficients (Compact.Target.ScalarCells.polynomialFunction c t)
    (MatrixCell.energyFunction c t)
  have hcompatible : coefficientEll0 (Compact.Target.ScalarCells.heightFunction c t) v=0 ∧
      coefficientEll1 (Compact.Target.ScalarCells.heightFunction c t) v=0 := by
    dsimp [v,MatrixCell.energyFunction]
    rw [hH,ha]
    exact Bridges.targetCoefficients_compatible _ hq.1
  have hcorrected : r.inverse.corrected r.system v (d.initialFamily t)=correctedFamily d c t := by
    simp only [HybridRightInverse.corrected,r.coefficient_eq,r.correction_eq,correctedFamily,
      MatrixCell.sourceResidual,v]
  have hid := r.inverse.corrected_gram_identity r.system v (d.initialFamily t)
    (Bridges.targetCoefficients_highCompatible _ _)
    (by rw [r.value_eq]; exact hcompatible.1)
    (by rw [r.slope_eq]; exact hcompatible.2)
  rw [r.family_eq,hcorrected] at hid
  have htarget : physicalSynthesize v=centeredPolynomial
      (concreteH (Compact.Target.ScalarCells.parameter c t)
        (Compact.Target.ScalarCells.heightFunction c t)) (MatrixCell.energyFunction c t) := by
    dsimp [v]
    rw [hH]
    exact Bridges.targetCoefficients_physical _ (concreteH_degree _ _) _
  rw [htarget] at hid
  rw [← ha]
  refine ⟨correctedFamily d c t,fun b => correctedFamily_psd d c f t ht b,?_⟩
  exact hid




















#print axioms cell_certificate

end ThomsonNegative.Finalization
end
end

-- ===================== ThomsonNegative.Finalization.Cells =====================
section


noncomputable section
namespace ThomsonNegative.Finalization
open ThomsonNegative.Structure ThomsonNegative.Certificate
open ThomsonNegative.Compact.Packed
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def matrixData : Fin 5 → MatrixCell :=
  ![Cells.q01.matrixData,Cells.q03.matrixData,Cells.q05.matrixData,Cells.q07.matrixData,Cells.q09.matrixData]

theorem matrix_checked (c : Fin 5) : (matrixData c).Checked c := by
  fin_cases c
  · exact Cells.q01.matrix_checked
  · exact Cells.q03.matrix_checked
  · exact Cells.q05.matrix_checked
  · exact Cells.q07.matrix_checked
  · exact Cells.q09.matrix_checked

lemma correction_size (k : Fin 4) :
    Correction.Source.blockSize (Correction.Cells.physicalBlock k)=blockSize (activeBlock k) := by
  fin_cases k <;> rfl

lemma metric_match (c : Fin 5) (k : Fin 4) :
    (matrixData c).metric (activeBlock k).val=Correction.Cells.metric c k := by
  fin_cases c <;> fin_cases k <;> rfl

lemma residual_match (c : Fin 5) (j : Fin 68) :
    (matrixData c).residualCheckpoint.getD j.val zeroTM=Correction.Cells.residual c j.val := by
  fin_cases c <;> rfl

theorem residual_encl (c : Fin 5) (j : Fin 68) :
    Encl Correction.sourceContext (Correction.Cells.residual c j.val)
      (fun t => (matrixData c).sourceResidual c t j) := by
  rw [← residual_match]
  exact MatrixCell.residual_encl (matrix_checked c) j

def fourFloors (c : Fin 5) : FourFloors (matrixData c) c where
  inverse := Correction.Cells.inverse c
  weight := fun k i => (Correction.Cells.weight c k i.val:ℝ)
  metric_order := by
    intro k
    rw [metric_match,Correction.Cells.metric_order,correction_size]
  metric_inverse := by
    intro k
    rw [metric_match]
    have h := Correction.Cells.metric_inverse c k
    rw [correction_size] at h
    exact h
  positive_weights := by
    intro k
    have ht : (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 := by norm_num
    fin_cases k
    · exact (Correction.Cells.certified_floor c 0 ((matrixData c).sourceResidual c) (residual_encl c) 0 ht).1
    · exact (Correction.Cells.certified_floor c 1 ((matrixData c).sourceResidual c) (residual_encl c) 0 ht).1
    · exact (Correction.Cells.certified_floor c 2 ((matrixData c).sourceResidual c) (residual_encl c) 0 ht).1
    · exact (Correction.Cells.certified_floor c 3 ((matrixData c).sourceResidual c) (residual_encl c) 0 ht).1
  rows := by
    intro t ht k
    fin_cases k
    · exact (Correction.Cells.certified_floor c 0 ((matrixData c).sourceResidual c) (residual_encl c) t ht).2
    · exact (Correction.Cells.certified_floor c 1 ((matrixData c).sourceResidual c) (residual_encl c) t ht).2
    · exact (Correction.Cells.certified_floor c 2 ((matrixData c).sourceResidual c) (residual_encl c) t ht).2
    · exact (Correction.Cells.certified_floor c 3 ((matrixData c).sourceResidual c) (residual_encl c) t ht).2





#print axioms fourFloors

end ThomsonNegative.Finalization
end
end

-- ===================== ThomsonNegative.Finalization.Cellwise =====================
section


noncomputable section
namespace ThomsonNegative.Finalization
open ThomsonNegative.Structure ThomsonNegative.Certificate ThomsonNegative.Geometry

/-- Only the actually enclosed cell heights need regular source denominators. -/
theorem cellSpec_of_cellwiseRepair (d : MatrixCell) (c : Fin 5) (f : FourFloors d c)
    (repair : ∀ t : ℝ,t ∈ Set.Icc (-1:ℝ) 1 →
      ExactRepair (Compact.Target.ScalarCells.heightFunction c t)) :
    CellSpec (cellLower c) (cellUpper c)
      (fun q => Bridges.sourcePolynomialFamily (aStar (2*q-2))) := by
  intro q hc hq
  obtain ⟨t,ht,he⟩ := Compact.Target.ScalarCells.parameter_on_cell c q
    (by simpa [cellLower,cellUpper] using hc)
  simpa only [he] using cell_certificate d c f t ht (by rwa [he]) (repair t ht)

theorem negative_thomson_of_cellwiseRepair
    (repair : ∀ (c : Fin 5) (t : ℝ),t ∈ Set.Icc (-1:ℝ) 1 →
      ExactRepair (Compact.Target.ScalarCells.heightFunction c t))
    (s : ℝ) (hs : s ∈ Set.Ioo (-2:ℝ) 0) : IsUniqueMinimizer s (X (aStar s)) := by
  apply negative_thomson_of_five_cells
    (fun q => Bridges.sourcePolynomialFamily (aStar (2*q-2)))
    (fun q hq b => Bridges.sourcePolynomialFamily_realization _ b)
    (fun c => cellSpec_of_cellwiseRepair (matrixData c) c (fourFloors c) (repair c)) s hs

#print axioms negative_thomson_of_cellwiseRepair
end ThomsonNegative.Finalization
end
end

-- ===================== ThomsonNegative.Finalization.ExactSource =====================
section


noncomputable section
namespace ThomsonNegative.Finalization
open ThomsonNegative.Structure ThomsonNegative.Certificate ThomsonNegative.Geometry

/-- The only inputs are literal checks of the fixed source polynomial tables. -/
def exactRepairFromChecks (C : Concrete.SourceIdentityChecks) (c : Fin 5)
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    ExactRepair (Compact.Target.ScalarCells.heightFunction c t) := by
  let a := Compact.Target.ScalarCells.heightFunction c t
  have ha := Compact.Target.ScalarCells.height_range c t ht
  have hden : Packed.evalZ (Exact.recCoeffs (Correction.Source.rowDenominator 23)) (a-83/256)≠0 :=
    Correction.Cells.denominator_nonzero c (23:Fin 68) t ht
  let hi := C.matrix_inverse a ha.1.le ha.2 hden
  exact {
    system := Concrete.system a ha.1.le ha.2
    inverse := Concrete.rightInverseOfSourceIdentity a ha.1.le ha.2 hi
    family_eq := rfl
    coefficient_eq := rfl
    value_eq := rfl
    slope_eq := rfl
    correction_eq := rfl }






theorem negative_s_minimizer_from_checks (C : Concrete.SourceIdentityChecks)
    (s : ℝ) (hs : s ∈ Set.Ioo (-2:ℝ) 0) : IsUniqueMinimizer s (X (aStar s)) :=
  negative_thomson_of_cellwiseRepair (exactRepairFromChecks C) s hs

theorem negative_s_showcase_from_checks (C : Concrete.SourceIdentityChecks) :
    ∃ a : ℝ → ℝ,
      (∀ s ∈ Set.Ioo (-2:ℝ) 0,a s ∈ Set.Ioo 0 1 ∧
        ∀ b ∈ Set.Ioo (0:ℝ) 1,F s b=0 ↔ b=a s) ∧
      ∀ s ∈ Set.Ioo (-2:ℝ) 0,IsUniqueMinimizer s (X (a s)) := by
  refine ⟨aStar,?_,?_⟩
  · intro s hs
    exact aStar_spec s hs.1
  · exact negative_s_minimizer_from_checks C

#print axioms exactRepairFromChecks
#print axioms negative_s_showcase_from_checks
end ThomsonNegative.Finalization
end
end

-- ===================== ThomsonNegative.Finalization.Verified =====================
section


noncomputable section
namespace ThomsonNegative.Finalization
open ThomsonNegative.Structure ThomsonNegative.Certificate ThomsonNegative.Geometry

/-- Every fixed source-table identity is discharged by the kernel leaves. -/
def sourceIdentityChecks : Concrete.SourceIdentityChecks where
  denominators := Correction.Inverse.denominator_checks
  lifts := Correction.Inverse.lift_checks
  inverse := Correction.Inverse.inverse_checks
  shiftNumerators := Correction.Inverse.shift_numerator_checks
  shiftDenom := Correction.Inverse.shift_denominator_check












/-- The exact existential statement requested by the negative-s showcase. -/
theorem negative_s_global_optimality :
    ∃ a : ℝ → ℝ,
      (∀ s ∈ Set.Ioo (-2:ℝ) 0,a s ∈ Set.Ioo 0 1 ∧
        ∀ b ∈ Set.Ioo (0:ℝ) 1,F s b=0 ↔ b=a s) ∧
      ∀ s ∈ Set.Ioo (-2:ℝ) 0,IsUniqueMinimizer s (X (a s)) :=
  negative_s_showcase_from_checks sourceIdentityChecks



#print axioms negative_s_global_optimality
end ThomsonNegative.Finalization
end
end
