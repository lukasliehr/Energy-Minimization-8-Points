import ThomsonNegative.Certificate.Bridges.All2
import ThomsonNegative.Structure.All1
import ThomsonNegative.Structure.Factored.FunctionalData
import ThomsonNegative.Structure.Packed.All

/-! Amalgamation (`tools/pilot/merge.py`) of 10 modules, in this order:
  ThomsonNegative.Certificate.Bridges.RawEntries7_07
  ThomsonNegative.Certificate.Bridges.TargetCompatibility
  ThomsonNegative.Certificate.Bridges.TargetCoordinates
  ThomsonNegative.Certificate.Bridges.FunctionalBasic
  ThomsonNegative.Certificate.Bridges.FunctionalRows00
  ThomsonNegative.Certificate.Bridges.FunctionalRows01
  ThomsonNegative.Certificate.Bridges.FunctionalRows02
  ThomsonNegative.Certificate.Bridges.FunctionalRows03
  ThomsonNegative.Certificate.Bridges.FunctionalRows10
  ThomsonNegative.Certificate.Bridges.NullspaceDerivative
-/

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries7_07 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_7_10_15 : SparseEntry := [(60,162),(62,-54),(64,12)]
theorem rawEntry_7_10_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 15=sparseCoefficient rawEntry_7_10_15 r := by decide +kernel
theorem rawEntry_7_10_15_coordinates : sparsePolynomial 81 rawEntry_7_10_15=rawStandardCoordinates 10 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_10_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_10_15_physical : invariantSubst (rawCoordinate 7 10 15)=rawStandardPolynomial 10 15 := by
  rw [rawCoordinate_sparse 7 10 15 rawEntry_7_10_15 rawEntry_7_10_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_10_15)=_
  rw [rawEntry_7_10_15_coordinates]
  exact rawStandard_subst 10 15
theorem rawEntry_7_15_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 10=sparseCoefficient rawEntry_7_10_15 r := by decide +kernel
theorem rawEntry_7_15_10_physical : invariantSubst (rawCoordinate 7 15 10)=rawStandardPolynomial 15 10 := by
  have hh : rawCoordinate 7 15 10=rawCoordinate 7 10 15 := by
    rw [rawCoordinate_sparse 7 15 10 rawEntry_7_10_15 rawEntry_7_15_10_data,rawCoordinate_sparse 7 10 15 rawEntry_7_10_15 rawEntry_7_10_15_data]
  rw [hh,rawEntry_7_10_15_physical]
  exact rawStandardPolynomial_symm 10 15
def rawEntry_7_10_16 : SparseEntry := [(62,162),(63,-54),(65,12)]
theorem rawEntry_7_10_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 16=sparseCoefficient rawEntry_7_10_16 r := by decide +kernel
theorem rawEntry_7_10_16_coordinates : sparsePolynomial 81 rawEntry_7_10_16=rawStandardCoordinates 10 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_10_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_10_16_physical : invariantSubst (rawCoordinate 7 10 16)=rawStandardPolynomial 10 16 := by
  rw [rawCoordinate_sparse 7 10 16 rawEntry_7_10_16 rawEntry_7_10_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_10_16)=_
  rw [rawEntry_7_10_16_coordinates]
  exact rawStandard_subst 10 16
theorem rawEntry_7_16_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 10=sparseCoefficient rawEntry_7_10_16 r := by decide +kernel
theorem rawEntry_7_16_10_physical : invariantSubst (rawCoordinate 7 16 10)=rawStandardPolynomial 16 10 := by
  have hh : rawCoordinate 7 16 10=rawCoordinate 7 10 16 := by
    rw [rawCoordinate_sparse 7 16 10 rawEntry_7_10_16 rawEntry_7_16_10_data,rawCoordinate_sparse 7 10 16 rawEntry_7_10_16 rawEntry_7_10_16_data]
  rw [hh,rawEntry_7_10_16_physical]
  exact rawStandardPolynomial_symm 10 16
def rawEntry_7_10_17 : SparseEntry := [(64,162),(65,-54),(66,12)]
theorem rawEntry_7_10_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 17=sparseCoefficient rawEntry_7_10_17 r := by decide +kernel
theorem rawEntry_7_10_17_coordinates : sparsePolynomial 81 rawEntry_7_10_17=rawStandardCoordinates 10 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_10_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_10_17_physical : invariantSubst (rawCoordinate 7 10 17)=rawStandardPolynomial 10 17 := by
  rw [rawCoordinate_sparse 7 10 17 rawEntry_7_10_17 rawEntry_7_10_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_10_17)=_
  rw [rawEntry_7_10_17_coordinates]
  exact rawStandard_subst 10 17
theorem rawEntry_7_17_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 10=sparseCoefficient rawEntry_7_10_17 r := by decide +kernel
theorem rawEntry_7_17_10_physical : invariantSubst (rawCoordinate 7 17 10)=rawStandardPolynomial 17 10 := by
  have hh : rawCoordinate 7 17 10=rawCoordinate 7 10 17 := by
    rw [rawCoordinate_sparse 7 17 10 rawEntry_7_10_17 rawEntry_7_17_10_data,rawCoordinate_sparse 7 10 17 rawEntry_7_10_17 rawEntry_7_10_17_data]
  rw [hh,rawEntry_7_10_17_physical]
  exact rawStandardPolynomial_symm 10 17
def rawEntry_7_11_11 : SparseEntry := [(7,36),(9,-24),(10,4)]
theorem rawEntry_7_11_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 11=sparseCoefficient rawEntry_7_11_11 r := by decide +kernel
theorem rawEntry_7_11_11_coordinates : sparsePolynomial 81 rawEntry_7_11_11=rawStandardCoordinates 11 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_11_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_11_11_physical : invariantSubst (rawCoordinate 7 11 11)=rawStandardPolynomial 11 11 := by
  rw [rawCoordinate_sparse 7 11 11 rawEntry_7_11_11 rawEntry_7_11_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_11_11)=_
  rw [rawEntry_7_11_11_coordinates]
  exact rawStandard_subst 11 11
def rawEntry_7_11_12 : SparseEntry := [(12,36),(14,-24),(15,4)]
theorem rawEntry_7_11_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 12=sparseCoefficient rawEntry_7_11_12 r := by decide +kernel
theorem rawEntry_7_11_12_coordinates : sparsePolynomial 81 rawEntry_7_11_12=rawStandardCoordinates 11 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_11_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_11_12_physical : invariantSubst (rawCoordinate 7 11 12)=rawStandardPolynomial 11 12 := by
  rw [rawCoordinate_sparse 7 11 12 rawEntry_7_11_12 rawEntry_7_11_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_11_12)=_
  rw [rawEntry_7_11_12_coordinates]
  exact rawStandard_subst 11 12
theorem rawEntry_7_12_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 11=sparseCoefficient rawEntry_7_11_12 r := by decide +kernel
theorem rawEntry_7_12_11_physical : invariantSubst (rawCoordinate 7 12 11)=rawStandardPolynomial 12 11 := by
  have hh : rawCoordinate 7 12 11=rawCoordinate 7 11 12 := by
    rw [rawCoordinate_sparse 7 12 11 rawEntry_7_11_12 rawEntry_7_12_11_data,rawCoordinate_sparse 7 11 12 rawEntry_7_11_12 rawEntry_7_11_12_data]
  rw [hh,rawEntry_7_11_12_physical]
  exact rawStandardPolynomial_symm 11 12
def rawEntry_7_11_13 : SparseEntry := [(17,36),(19,-24),(21,4)]
theorem rawEntry_7_11_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 13=sparseCoefficient rawEntry_7_11_13 r := by decide +kernel
theorem rawEntry_7_11_13_coordinates : sparsePolynomial 81 rawEntry_7_11_13=rawStandardCoordinates 11 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_11_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_11_13_physical : invariantSubst (rawCoordinate 7 11 13)=rawStandardPolynomial 11 13 := by
  rw [rawCoordinate_sparse 7 11 13 rawEntry_7_11_13 rawEntry_7_11_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_11_13)=_
  rw [rawEntry_7_11_13_coordinates]
  exact rawStandard_subst 11 13
theorem rawEntry_7_13_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 11=sparseCoefficient rawEntry_7_11_13 r := by decide +kernel
theorem rawEntry_7_13_11_physical : invariantSubst (rawCoordinate 7 13 11)=rawStandardPolynomial 13 11 := by
  have hh : rawCoordinate 7 13 11=rawCoordinate 7 11 13 := by
    rw [rawCoordinate_sparse 7 13 11 rawEntry_7_11_13 rawEntry_7_13_11_data,rawCoordinate_sparse 7 11 13 rawEntry_7_11_13 rawEntry_7_11_13_data]
  rw [hh,rawEntry_7_11_13_physical]
  exact rawStandardPolynomial_symm 11 13
def rawEntry_7_11_14 : SparseEntry := [(19,36),(21,-24),(22,4)]
theorem rawEntry_7_11_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 14=sparseCoefficient rawEntry_7_11_14 r := by decide +kernel
theorem rawEntry_7_11_14_coordinates : sparsePolynomial 81 rawEntry_7_11_14=rawStandardCoordinates 11 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_11_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_11_14_physical : invariantSubst (rawCoordinate 7 11 14)=rawStandardPolynomial 11 14 := by
  rw [rawCoordinate_sparse 7 11 14 rawEntry_7_11_14 rawEntry_7_11_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_11_14)=_
  rw [rawEntry_7_11_14_coordinates]
  exact rawStandard_subst 11 14
theorem rawEntry_7_14_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 11=sparseCoefficient rawEntry_7_11_14 r := by decide +kernel
theorem rawEntry_7_14_11_physical : invariantSubst (rawCoordinate 7 14 11)=rawStandardPolynomial 14 11 := by
  have hh : rawCoordinate 7 14 11=rawCoordinate 7 11 14 := by
    rw [rawCoordinate_sparse 7 14 11 rawEntry_7_11_14 rawEntry_7_14_11_data,rawCoordinate_sparse 7 11 14 rawEntry_7_11_14 rawEntry_7_11_14_data]
  rw [hh,rawEntry_7_11_14_physical]
  exact rawStandardPolynomial_symm 11 14
def rawEntry_7_11_15 : SparseEntry := [(23,36),(26,-24),(28,4)]
theorem rawEntry_7_11_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 15=sparseCoefficient rawEntry_7_11_15 r := by decide +kernel
theorem rawEntry_7_11_15_coordinates : sparsePolynomial 81 rawEntry_7_11_15=rawStandardCoordinates 11 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_11_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_11_15_physical : invariantSubst (rawCoordinate 7 11 15)=rawStandardPolynomial 11 15 := by
  rw [rawCoordinate_sparse 7 11 15 rawEntry_7_11_15 rawEntry_7_11_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_11_15)=_
  rw [rawEntry_7_11_15_coordinates]
  exact rawStandard_subst 11 15
theorem rawEntry_7_15_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 11=sparseCoefficient rawEntry_7_11_15 r := by decide +kernel
theorem rawEntry_7_15_11_physical : invariantSubst (rawCoordinate 7 15 11)=rawStandardPolynomial 15 11 := by
  have hh : rawCoordinate 7 15 11=rawCoordinate 7 11 15 := by
    rw [rawCoordinate_sparse 7 15 11 rawEntry_7_11_15 rawEntry_7_15_11_data,rawCoordinate_sparse 7 11 15 rawEntry_7_11_15 rawEntry_7_11_15_data]
  rw [hh,rawEntry_7_11_15_physical]
  exact rawStandardPolynomial_symm 11 15
def rawEntry_7_11_16 : SparseEntry := [(25,36),(27,-24),(29,4)]
theorem rawEntry_7_11_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 16=sparseCoefficient rawEntry_7_11_16 r := by decide +kernel
theorem rawEntry_7_11_16_coordinates : sparsePolynomial 81 rawEntry_7_11_16=rawStandardCoordinates 11 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_11_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_11_16_physical : invariantSubst (rawCoordinate 7 11 16)=rawStandardPolynomial 11 16 := by
  rw [rawCoordinate_sparse 7 11 16 rawEntry_7_11_16 rawEntry_7_11_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_11_16)=_
  rw [rawEntry_7_11_16_coordinates]
  exact rawStandard_subst 11 16
theorem rawEntry_7_16_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 11=sparseCoefficient rawEntry_7_11_16 r := by decide +kernel
theorem rawEntry_7_16_11_physical : invariantSubst (rawCoordinate 7 16 11)=rawStandardPolynomial 16 11 := by
  have hh : rawCoordinate 7 16 11=rawCoordinate 7 11 16 := by
    rw [rawCoordinate_sparse 7 16 11 rawEntry_7_11_16 rawEntry_7_16_11_data,rawCoordinate_sparse 7 11 16 rawEntry_7_11_16 rawEntry_7_11_16_data]
  rw [hh,rawEntry_7_11_16_physical]
  exact rawStandardPolynomial_symm 11 16
def rawEntry_7_11_17 : SparseEntry := [(27,36),(29,-24),(30,4)]
theorem rawEntry_7_11_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 17=sparseCoefficient rawEntry_7_11_17 r := by decide +kernel
theorem rawEntry_7_11_17_coordinates : sparsePolynomial 81 rawEntry_7_11_17=rawStandardCoordinates 11 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_11_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_11_17_physical : invariantSubst (rawCoordinate 7 11 17)=rawStandardPolynomial 11 17 := by
  rw [rawCoordinate_sparse 7 11 17 rawEntry_7_11_17 rawEntry_7_11_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_11_17)=_
  rw [rawEntry_7_11_17_coordinates]
  exact rawStandard_subst 11 17
theorem rawEntry_7_17_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 11=sparseCoefficient rawEntry_7_11_17 r := by decide +kernel
theorem rawEntry_7_17_11_physical : invariantSubst (rawCoordinate 7 17 11)=rawStandardPolynomial 17 11 := by
  have hh : rawCoordinate 7 17 11=rawCoordinate 7 11 17 := by
    rw [rawCoordinate_sparse 7 17 11 rawEntry_7_11_17 rawEntry_7_17_11_data,rawCoordinate_sparse 7 11 17 rawEntry_7_11_17 rawEntry_7_11_17_data]
  rw [hh,rawEntry_7_11_17_physical]
  exact rawStandardPolynomial_symm 11 17
def rawEntry_7_12_12 : SparseEntry := [(19,36),(21,-24),(22,4)]
theorem rawEntry_7_12_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 12=sparseCoefficient rawEntry_7_12_12 r := by decide +kernel
theorem rawEntry_7_12_12_coordinates : sparsePolynomial 81 rawEntry_7_12_12=rawStandardCoordinates 12 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_12_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_12_12_physical : invariantSubst (rawCoordinate 7 12 12)=rawStandardPolynomial 12 12 := by
  rw [rawCoordinate_sparse 7 12 12 rawEntry_7_12_12 rawEntry_7_12_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_12_12)=_
  rw [rawEntry_7_12_12_coordinates]
  exact rawStandard_subst 12 12
def rawEntry_7_12_13 : SparseEntry := [(25,36),(27,-24),(29,4)]
theorem rawEntry_7_12_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 13=sparseCoefficient rawEntry_7_12_13 r := by decide +kernel
theorem rawEntry_7_12_13_coordinates : sparsePolynomial 81 rawEntry_7_12_13=rawStandardCoordinates 12 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_12_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_12_13_physical : invariantSubst (rawCoordinate 7 12 13)=rawStandardPolynomial 12 13 := by
  rw [rawCoordinate_sparse 7 12 13 rawEntry_7_12_13 rawEntry_7_12_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_12_13)=_
  rw [rawEntry_7_12_13_coordinates]
  exact rawStandard_subst 12 13
theorem rawEntry_7_13_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 12=sparseCoefficient rawEntry_7_12_13 r := by decide +kernel
theorem rawEntry_7_13_12_physical : invariantSubst (rawCoordinate 7 13 12)=rawStandardPolynomial 13 12 := by
  have hh : rawCoordinate 7 13 12=rawCoordinate 7 12 13 := by
    rw [rawCoordinate_sparse 7 13 12 rawEntry_7_12_13 rawEntry_7_13_12_data,rawCoordinate_sparse 7 12 13 rawEntry_7_12_13 rawEntry_7_12_13_data]
  rw [hh,rawEntry_7_12_13_physical]
  exact rawStandardPolynomial_symm 12 13
def rawEntry_7_12_14 : SparseEntry := [(27,36),(29,-24),(30,4)]
theorem rawEntry_7_12_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 14=sparseCoefficient rawEntry_7_12_14 r := by decide +kernel
theorem rawEntry_7_12_14_coordinates : sparsePolynomial 81 rawEntry_7_12_14=rawStandardCoordinates 12 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_12_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_12_14_physical : invariantSubst (rawCoordinate 7 12 14)=rawStandardPolynomial 12 14 := by
  rw [rawCoordinate_sparse 7 12 14 rawEntry_7_12_14 rawEntry_7_12_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_12_14)=_
  rw [rawEntry_7_12_14_coordinates]
  exact rawStandard_subst 12 14
theorem rawEntry_7_14_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 12=sparseCoefficient rawEntry_7_12_14 r := by decide +kernel
theorem rawEntry_7_14_12_physical : invariantSubst (rawCoordinate 7 14 12)=rawStandardPolynomial 14 12 := by
  have hh : rawCoordinate 7 14 12=rawCoordinate 7 12 14 := by
    rw [rawCoordinate_sparse 7 14 12 rawEntry_7_12_14 rawEntry_7_14_12_data,rawCoordinate_sparse 7 12 14 rawEntry_7_12_14 rawEntry_7_12_14_data]
  rw [hh,rawEntry_7_12_14_physical]
  exact rawStandardPolynomial_symm 12 14
def rawEntry_7_12_15 : SparseEntry := [(33,36),(36,-24),(38,4)]
theorem rawEntry_7_12_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 15=sparseCoefficient rawEntry_7_12_15 r := by decide +kernel
theorem rawEntry_7_12_15_coordinates : sparsePolynomial 81 rawEntry_7_12_15=rawStandardCoordinates 12 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_12_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_12_15_physical : invariantSubst (rawCoordinate 7 12 15)=rawStandardPolynomial 12 15 := by
  rw [rawCoordinate_sparse 7 12 15 rawEntry_7_12_15 rawEntry_7_12_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_12_15)=_
  rw [rawEntry_7_12_15_coordinates]
  exact rawStandard_subst 12 15
theorem rawEntry_7_15_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 12=sparseCoefficient rawEntry_7_12_15 r := by decide +kernel
theorem rawEntry_7_15_12_physical : invariantSubst (rawCoordinate 7 15 12)=rawStandardPolynomial 15 12 := by
  have hh : rawCoordinate 7 15 12=rawCoordinate 7 12 15 := by
    rw [rawCoordinate_sparse 7 15 12 rawEntry_7_12_15 rawEntry_7_15_12_data,rawCoordinate_sparse 7 12 15 rawEntry_7_12_15 rawEntry_7_12_15_data]
  rw [hh,rawEntry_7_12_15_physical]
  exact rawStandardPolynomial_symm 12 15
def rawEntry_7_12_16 : SparseEntry := [(35,36),(37,-24),(39,4)]
theorem rawEntry_7_12_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 16=sparseCoefficient rawEntry_7_12_16 r := by decide +kernel
theorem rawEntry_7_12_16_coordinates : sparsePolynomial 81 rawEntry_7_12_16=rawStandardCoordinates 12 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_12_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_12_16_physical : invariantSubst (rawCoordinate 7 12 16)=rawStandardPolynomial 12 16 := by
  rw [rawCoordinate_sparse 7 12 16 rawEntry_7_12_16 rawEntry_7_12_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_12_16)=_
  rw [rawEntry_7_12_16_coordinates]
  exact rawStandard_subst 12 16
theorem rawEntry_7_16_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 12=sparseCoefficient rawEntry_7_12_16 r := by decide +kernel
theorem rawEntry_7_16_12_physical : invariantSubst (rawCoordinate 7 16 12)=rawStandardPolynomial 16 12 := by
  have hh : rawCoordinate 7 16 12=rawCoordinate 7 12 16 := by
    rw [rawCoordinate_sparse 7 16 12 rawEntry_7_12_16 rawEntry_7_16_12_data,rawCoordinate_sparse 7 12 16 rawEntry_7_12_16 rawEntry_7_12_16_data]
  rw [hh,rawEntry_7_12_16_physical]
  exact rawStandardPolynomial_symm 12 16
def rawEntry_7_12_17 : SparseEntry := [(37,36),(39,-24),(40,4)]
theorem rawEntry_7_12_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 17=sparseCoefficient rawEntry_7_12_17 r := by decide +kernel
theorem rawEntry_7_12_17_coordinates : sparsePolynomial 81 rawEntry_7_12_17=rawStandardCoordinates 12 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_12_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_12_17_physical : invariantSubst (rawCoordinate 7 12 17)=rawStandardPolynomial 12 17 := by
  rw [rawCoordinate_sparse 7 12 17 rawEntry_7_12_17 rawEntry_7_12_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_12_17)=_
  rw [rawEntry_7_12_17_coordinates]
  exact rawStandard_subst 12 17
theorem rawEntry_7_17_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 12=sparseCoefficient rawEntry_7_12_17 r := by decide +kernel
theorem rawEntry_7_17_12_physical : invariantSubst (rawCoordinate 7 17 12)=rawStandardPolynomial 17 12 := by
  have hh : rawCoordinate 7 17 12=rawCoordinate 7 12 17 := by
    rw [rawCoordinate_sparse 7 17 12 rawEntry_7_12_17 rawEntry_7_17_12_data,rawCoordinate_sparse 7 12 17 rawEntry_7_12_17 rawEntry_7_12_17_data]
  rw [hh,rawEntry_7_12_17_physical]
  exact rawStandardPolynomial_symm 12 17
def rawEntry_7_13_13 : SparseEntry := [(32,36),(35,-24),(37,4)]
theorem rawEntry_7_13_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 13=sparseCoefficient rawEntry_7_13_13 r := by decide +kernel
theorem rawEntry_7_13_13_coordinates : sparsePolynomial 81 rawEntry_7_13_13=rawStandardCoordinates 13 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_13_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_13_13_physical : invariantSubst (rawCoordinate 7 13 13)=rawStandardPolynomial 13 13 := by
  rw [rawCoordinate_sparse 7 13 13 rawEntry_7_13_13 rawEntry_7_13_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_13_13)=_
  rw [rawEntry_7_13_13_coordinates]
  exact rawStandard_subst 13 13
def rawEntry_7_13_14 : SparseEntry := [(35,36),(37,-24),(39,4)]
theorem rawEntry_7_13_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 14=sparseCoefficient rawEntry_7_13_14 r := by decide +kernel
theorem rawEntry_7_13_14_coordinates : sparsePolynomial 81 rawEntry_7_13_14=rawStandardCoordinates 13 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_13_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_13_14_physical : invariantSubst (rawCoordinate 7 13 14)=rawStandardPolynomial 13 14 := by
  rw [rawCoordinate_sparse 7 13 14 rawEntry_7_13_14 rawEntry_7_13_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_13_14)=_
  rw [rawEntry_7_13_14_coordinates]
  exact rawStandard_subst 13 14
theorem rawEntry_7_14_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 13=sparseCoefficient rawEntry_7_13_14 r := by decide +kernel
theorem rawEntry_7_14_13_physical : invariantSubst (rawCoordinate 7 14 13)=rawStandardPolynomial 14 13 := by
  have hh : rawCoordinate 7 14 13=rawCoordinate 7 13 14 := by
    rw [rawCoordinate_sparse 7 14 13 rawEntry_7_13_14 rawEntry_7_14_13_data,rawCoordinate_sparse 7 13 14 rawEntry_7_13_14 rawEntry_7_13_14_data]
  rw [hh,rawEntry_7_13_14_physical]
  exact rawStandardPolynomial_symm 13 14
def rawEntry_7_13_15 : SparseEntry := [(42,36),(45,-24),(48,4)]
theorem rawEntry_7_13_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 15=sparseCoefficient rawEntry_7_13_15 r := by decide +kernel
theorem rawEntry_7_13_15_coordinates : sparsePolynomial 81 rawEntry_7_13_15=rawStandardCoordinates 13 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_13_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_13_15_physical : invariantSubst (rawCoordinate 7 13 15)=rawStandardPolynomial 13 15 := by
  rw [rawCoordinate_sparse 7 13 15 rawEntry_7_13_15 rawEntry_7_13_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_13_15)=_
  rw [rawEntry_7_13_15_coordinates]
  exact rawStandard_subst 13 15
theorem rawEntry_7_15_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 13=sparseCoefficient rawEntry_7_13_15 r := by decide +kernel
theorem rawEntry_7_15_13_physical : invariantSubst (rawCoordinate 7 15 13)=rawStandardPolynomial 15 13 := by
  have hh : rawCoordinate 7 15 13=rawCoordinate 7 13 15 := by
    rw [rawCoordinate_sparse 7 15 13 rawEntry_7_13_15 rawEntry_7_15_13_data,rawCoordinate_sparse 7 13 15 rawEntry_7_13_15 rawEntry_7_13_15_data]
  rw [hh,rawEntry_7_13_15_physical]
  exact rawStandardPolynomial_symm 13 15
def rawEntry_7_13_16 : SparseEntry := [(44,36),(47,-24),(49,4)]
theorem rawEntry_7_13_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 16=sparseCoefficient rawEntry_7_13_16 r := by decide +kernel
theorem rawEntry_7_13_16_coordinates : sparsePolynomial 81 rawEntry_7_13_16=rawStandardCoordinates 13 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_13_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_13_16_physical : invariantSubst (rawCoordinate 7 13 16)=rawStandardPolynomial 13 16 := by
  rw [rawCoordinate_sparse 7 13 16 rawEntry_7_13_16 rawEntry_7_13_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_13_16)=_
  rw [rawEntry_7_13_16_coordinates]
  exact rawStandard_subst 13 16
theorem rawEntry_7_16_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 13=sparseCoefficient rawEntry_7_13_16 r := by decide +kernel
theorem rawEntry_7_16_13_physical : invariantSubst (rawCoordinate 7 16 13)=rawStandardPolynomial 16 13 := by
  have hh : rawCoordinate 7 16 13=rawCoordinate 7 13 16 := by
    rw [rawCoordinate_sparse 7 16 13 rawEntry_7_13_16 rawEntry_7_16_13_data,rawCoordinate_sparse 7 13 16 rawEntry_7_13_16 rawEntry_7_13_16_data]
  rw [hh,rawEntry_7_13_16_physical]
  exact rawStandardPolynomial_symm 13 16
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.TargetCompatibility =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure ThomsonNegative.Geometry

lemma orbit_univariateLift_eval (r : Fin 5) (i : Fin 3) (H : Polynomial ℝ) (a : ℝ) :
    (orbitSubstitution r (univariateLift i H)).eval a=
      H.eval (contacts a (orbitLabels r i)) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => simp only [univariateLift,map_add,Polynomial.eval_add] at *; exact congrArg₂ (·+·) hp hq
  | monomial n c =>
    simp [univariateLift,orbitSubstitution,Polynomial.aeval_monomial,contactPolynomial_eval]

def candidatePairPolynomial (H : Polynomial ℝ) : Polynomial ℝ :=
  8*H.comp (contactPolynomial 0)+4*H.comp (contactPolynomial 1)+
    8*H.comp (contactPolynomial 2)+8*H.comp (contactPolynomial 3)

lemma familyPolynomial_centered (H : Polynomial ℝ) (e : ℝ) :
    familyPolynomial (centeredPolynomial H e)=2*(candidatePairPolynomial H-Polynomial.C e) := by
  apply Polynomial.funext
  intro a
  simp [familyPolynomial_apply,centeredPolynomial,averagedPolynomial,
    show ∀r c, orbitSubstitution r (MvPolynomial.C c)=Polynomial.C c by
      intro r c; simp [orbitSubstitution],
    orbit_univariateLift_eval,orbitCount,orbitLabels,Fin.sum_univ_succ,
    candidatePairPolynomial,contactPolynomial_eval]
  ring

lemma candidatePairPolynomial_eval (H : Polynomial ℝ) (a : ℝ) (ha : physical a) :
    (candidatePairPolynomial H).eval a=polyPairEnergy H (X a) := by
  rw [show polyPairEnergy H (X a)=PairSum (fun i j => H.eval (inner ℝ (X a i) (X a j))) from rfl,
    candidate_pair_sum a ha (fun t => H.eval t)]
  simp [candidatePairPolynomial,contactPolynomial_eval]

lemma ell0_centered (H : Polynomial ℝ) (e a : ℝ) (ha : physical a) :
    ell0 a (centeredPolynomial H e)=2*(polyPairEnergy H (X a)-e) := by
  simp [ell0,familyPolynomial_centered,candidatePairPolynomial_eval H a ha]

lemma candidatePairPolynomial_derivative (H : Polynomial ℝ) (a : ℝ) :
    (candidatePairPolynomial H).derivative.eval a=candidateSlope H a := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hn : Real.sqrt (2:ℝ)≠0 := by positivity
  have hi : (Real.sqrt (2:ℝ))⁻¹=Real.sqrt 2/2 := by field_simp; nlinarith
  have hd (i : Fin 4) : (contactPolynomial i).derivative.eval a=
      ![1,2,-1-1/Real.sqrt 2,-1+1/Real.sqrt 2] i := by
    fin_cases i <;> simp [contactPolynomial,one_div,hi] <;> ring
  simp only [candidatePairPolynomial,Polynomial.derivative_add,Polynomial.derivative_mul,
    Polynomial.derivative_ofNat,zero_mul,zero_add,Polynomial.derivative_comp,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_comp,
    contactPolynomial_eval,hd,candidateSlope]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons]
  ring

lemma ell1_centered (H : Polynomial ℝ) (e a : ℝ) :
    ell1 a (centeredPolynomial H e)=2*candidateSlope H a := by
  simp [ell1,familyPolynomial_centered,candidatePairPolynomial_derivative]

theorem target_compatibility (q : ℝ) (hq : 0<q) :
    let a := aStar (2*q-2)
    let p := centeredPolynomial (concreteH q a) (auxEnergy q (X a))
    ell0 a p=0 ∧ ell1 a p=0 := by
  dsimp
  rw [ell0_centered _ _ _ (root_physical q hq),ell1_centered,
    concreteH_candidate_pair q _ (root_physical q hq),root_concreteH_candidateSlope q hq]
  constructor <;> ring

#print axioms target_compatibility
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.TargetCoordinates =====================
section

noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure ThomsonNegative.Geometry
set_option maxRecDepth 100000
def targetPowerEntry : Fin 8 → SparseEntry := ![[(0,3)],
  [(1,1)],
  [(2,-2),(3,1)],
  [(4,3),(5,-3),(6,1)],
  [(7,2),(8,4),(9,-4),(10,1)],
  [(11,-5),(12,5),(13,5),(14,-5),(15,1)],
  [(16,3),(17,-2),(18,-12),(19,9),(20,6),(21,-6),(22,1)],
  [(23,7),(24,7),(25,-7),(26,-21),(27,14),(28,7),(29,-7),(30,1)]]
def targetPowerVector (n : Fin 8) : FullSpace := fun ℓ => (sparseCoefficient (targetPowerEntry n) ℓ:ℝ)

lemma targetPowerVector_synthesis (n : Fin 8) :
    synthesize (targetPowerVector n)=coordinatePowerSum n.val := by
  have hh := sparsePolynomial_synthesis 1 (targetPowerEntry n)
  norm_num only [Nat.cast_one,div_one] at hh
  change synthesize (targetPowerVector n)=_ at hh
  rw [hh]
  fin_cases n
  · rw [← powerTable00_eq]
    simp [targetPowerEntry,sparsePolynomial,powerTable00,coordinateMonomial] <;> ring
  · rw [← powerTable01_eq]
    simp [targetPowerEntry,sparsePolynomial,powerTable01,coordinateMonomial] <;> ring
  · rw [← powerTable02_eq]
    simp [targetPowerEntry,sparsePolynomial,powerTable02,coordinateMonomial] <;> ring
  · rw [← powerTable03_eq]
    simp [targetPowerEntry,sparsePolynomial,powerTable03,coordinateMonomial] <;> ring
  · rw [← powerTable04_eq]
    simp [targetPowerEntry,sparsePolynomial,powerTable04,coordinateMonomial] <;> ring
  · rw [← powerTable05_eq]
    simp [targetPowerEntry,sparsePolynomial,powerTable05,coordinateMonomial] <;> ring
  · rw [← powerTable06_eq]
    simp [targetPowerEntry,sparsePolynomial,powerTable06,coordinateMonomial] <;> ring
  · rw [← powerTable07_eq]
    simp [targetPowerEntry,sparsePolynomial,powerTable07,coordinateMonomial] <;> ring
lemma targetPowerVector_physical (n : Fin 8) :
    physicalSynthesize (targetPowerVector n)=rawPowerSum n.val := by
  change invariantSubst (synthesize (targetPowerVector n))=_
  rw [targetPowerVector_synthesis,coordinatePowerSum_subst]

def targetCoefficients (H : Polynomial ℝ) (e : ℝ) : FullSpace :=
  (1/3:ℝ) • (∑ n : Fin 8,H.coeff n.val • targetPowerVector n)-
    (e/28) • Pi.single (0:Fin 102) (1:ℝ)

lemma univariateLift_finite (H : Polynomial ℝ) (hH : H.degree<8) (i : Fin 3) :
    univariateLift i H=∑ n : Fin 8,MvPolynomial.C (H.coeff n.val)*MvPolynomial.X i^n.val := by
  have hn : H.natDegree<8 := by
    by_cases hzero : H=0
    · simp [hzero]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hH
  conv_lhs => rw [H.as_sum_range_C_mul_X_pow' hn]
  simp only [univariateLift,map_sum,map_mul,Polynomial.aeval_C,map_pow,
    Polynomial.aeval_X,MvPolynomial.algebraMap_eq]
  exact (Fin.sum_univ_eq_sum_range (fun n : Nat => MvPolynomial.C (H.coeff n)*MvPolynomial.X i^n) 8).symm

lemma targetCoefficients_physical (H : Polynomial ℝ) (hH : H.degree<8) (e : ℝ) :
    physicalSynthesize (targetCoefficients H e)=centeredPolynomial H e := by
  simp only [targetCoefficients,map_sub,map_smul,map_sum,targetPowerVector_physical,
    physicalSynthesize_one,smul_eq_mul]
  rw [centeredPolynomial,averagedPolynomial]
  simp only [univariateLift_finite H hH,rawPowerSum,MvPolynomial.smul_eq_C_mul]
  simp only [mul_add,Finset.sum_add_distrib]
  simp

lemma targetCoefficients_compatible (q : ℝ) (hq : 0<q) :
    let a := aStar (2*q-2)
    let v := targetCoefficients (concreteH q a) (auxEnergy q (X a))
    coefficientEll0 a v=0 ∧ coefficientEll1 a v=0 := by
  dsimp
  change ell0 _ (physicalSynthesize _)=0 ∧ ell1 _ (physicalSynthesize _)=0
  rw [targetCoefficients_physical _ (concreteH_degree q _) _]
  exact target_compatibility q hq

lemma targetPower_high : ∀ (n : Fin 8) (j : Fin 35),
    sparseCoefficient (targetPowerEntry n) (highIndex j)=0 := by decide +kernel

lemma targetCoefficients_high (H : Polynomial ℝ) (e : ℝ) (j : Fin 35) :
    targetCoefficients H e (highIndex j)=0 := by
  have hn : highIndex j≠0 := by
    intro he
    have hv := congrArg Fin.val he
    change 67+j.val=0 at hv
    omega
  simp [targetCoefficients,targetPowerVector,targetPower_high,Pi.single_apply,hn]

lemma targetCoefficients_highCompatible (H : Polynomial ℝ) (e : ℝ) :
    HighCompatible (targetCoefficients H e) := by
  intro i
  simp [targetCoefficients_high,highRebuild,highCoordinates]

#print axioms targetCoefficients_physical
#print axioms targetCoefficients_compatible
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalBasic =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure

def integerPolynomial : List Int → Polynomial ℝ
  | [] => 0
  | c::cs => Polynomial.C (c:ℝ)+Polynomial.X*integerPolynomial cs

lemma integerPolynomial_eval (L : List Int) (a : ℝ) :
    (integerPolynomial L).eval a=Packed.evalZ L a := by
  induction L with
  | nil => simp [integerPolynomial,Packed.evalZ]
  | cons c cs ih =>
    simp only [integerPolynomial,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
    rw [ih]
    rfl

def functionalPolynomial (i : Fin 102) : Polynomial ℝ :=
  Polynomial.C (1/(Factored.FunctionalData.denominator i.val:ℝ))*
    integerPolynomial (Exact.recCoeffs (Factored.FunctionalData.numerator i.val))

def functionalSlopePolynomial (i : Fin 102) : Polynomial ℝ :=
  Polynomial.C (1/(Factored.FunctionalData.denominator i.val:ℝ))*
    integerPolynomial (Exact.recCoeffs (Factored.FunctionalData.slopeNumerator i.val))

def orbitSigma (a : ℝ) : Fin 5 → ℝ :=
  ![4*a-1,-a+Real.sqrt 2*(1-a),-a-Real.sqrt 2*(1-a),-a,-1]
def orbitE2 (a : ℝ) : Fin 5 → ℝ :=
  ![5*a^2-2*a,-a^2/2-a+1/2,-a^2/2-a+1/2,-3*a^2/2+a-1/2,-7*a^2/2+3*a-1/2]
def orbitE3 (a : ℝ) : Fin 5 → ℝ :=
  ![2*a^3-a^2,3*a^3/2-a^2+a/2-Real.sqrt 2*a^2*(1-a),
    3*a^3/2-a^2+a/2+Real.sqrt 2*a^2*(1-a),a^3/2+a^2-a/2,a^3+3*a^2/2-2*a+1/2]

lemma orbit_sigma_eval (r : Fin 5) (a : ℝ) :
    (orbitSubstitution r sigma).eval a=orbitSigma a r := by
  fin_cases r <;>
    simp [orbitSubstitution,sigma,orbitLabels,contactPolynomial,orbitSigma] <;> ring

lemma orbit_e2_eval (r : Fin 5) (a : ℝ) :
    (orbitSubstitution r e2).eval a=orbitE2 a r := by
  fin_cases r <;>
    simp [orbitSubstitution,e2,orbitLabels,contactPolynomial,orbitE2] <;>
    ring_nf <;> norm_num [Real.sq_sqrt] <;> ring

lemma orbit_e3_eval (r : Fin 5) (a : ℝ) :
    (orbitSubstitution r e3).eval a=orbitE3 a r := by
  fin_cases r <;>
    simp [orbitSubstitution,e3,orbitLabels,contactPolynomial,orbitE3] <;>
    ring_nf <;> norm_num [Real.sq_sqrt] <;> ring

lemma familyPolynomial_eval (p : Poly3) (a : ℝ) :
    (familyPolynomial p).eval a=∑ r : Fin 5,orbitCount r*(orbitSubstitution r p).eval a := by
  rw [familyPolynomial_apply]
  simp [Fin.sum_univ_succ]

lemma familyPolynomial_invariant_eval (t : Tag) (a : ℝ) :
    (familyPolynomial (invariantMonomial t)).eval a=
      ∑ r : Fin 5,orbitCount r*(orbitSigma a r^t.1*orbitE2 a r^t.2.1*orbitE3 a r^t.2.2) := by
  rw [familyPolynomial_eval]
  simp only [invariantMonomial,map_mul,map_pow,Polynomial.eval_mul,Polynomial.eval_pow,
    orbit_sigma_eval,orbit_e2_eval,orbit_e3_eval]

lemma sqrt_two_pow_even (n : Nat) : (Real.sqrt (2:ℝ))^(2*n)=(2:ℝ)^n := by
  rw [pow_mul,Real.sq_sqrt (by norm_num)]

@[simp] lemma sqrt_two_pow02 : (Real.sqrt (2:ℝ))^2=(2:ℝ) := by
  convert sqrt_two_pow_even 1 using 1 <;> norm_num

@[simp] lemma sqrt_two_pow04 : (Real.sqrt (2:ℝ))^4=(4:ℝ) := by
  convert sqrt_two_pow_even 2 using 1 <;> norm_num

@[simp] lemma sqrt_two_pow06 : (Real.sqrt (2:ℝ))^6=(8:ℝ) := by
  convert sqrt_two_pow_even 3 using 1 <;> norm_num

@[simp] lemma sqrt_two_pow08 : (Real.sqrt (2:ℝ))^8=(16:ℝ) := by
  convert sqrt_two_pow_even 4 using 1 <;> norm_num

@[simp] lemma sqrt_two_pow10 : (Real.sqrt (2:ℝ))^10=(32:ℝ) := by
  convert sqrt_two_pow_even 5 using 1 <;> norm_num

@[simp] lemma sqrt_two_pow12 : (Real.sqrt (2:ℝ))^12=(64:ℝ) := by
  convert sqrt_two_pow_even 6 using 1 <;> norm_num
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalRows00 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRow000_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 0)=[56] := by decide +kernel

theorem functionalRow000_den : Factored.FunctionalData.denominator 0=1 := by decide +kernel
theorem functionalRow000_polynomial : familyPolynomial (invariantMonomial (fullTag (0:Fin 102)))=functionalPolynomial 0 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (0:Fin 102)=(0,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow000_decode,functionalRow000_den]
  norm_num [functionalRow000_decode,functionalRow000_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow001_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 1)=[-24] := by decide +kernel

theorem functionalRow001_den : Factored.FunctionalData.denominator 1=1 := by decide +kernel
theorem functionalRow001_polynomial : familyPolynomial (invariantMonomial (fullTag (1:Fin 102)))=functionalPolynomial 1 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (1:Fin 102)=(1,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow001_decode,functionalRow001_den]
  norm_num [functionalRow001_decode,functionalRow001_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow002_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 2)=[-8,32,-48] := by decide +kernel

theorem functionalRow002_den : Factored.FunctionalData.denominator 2=1 := by decide +kernel
theorem functionalRow002_polynomial : familyPolynomial (invariantMonomial (fullTag (2:Fin 102)))=functionalPolynomial 2 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (2:Fin 102)=(0,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow002_decode,functionalRow002_den]
  norm_num [functionalRow002_decode,functionalRow002_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow003_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 3)=[56,-128,192] := by decide +kernel

theorem functionalRow003_den : Factored.FunctionalData.denominator 3=1 := by decide +kernel
theorem functionalRow003_polynomial : familyPolynomial (invariantMonomial (fullTag (3:Fin 102)))=functionalPolynomial 3 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (3:Fin 102)=(2,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow003_decode,functionalRow003_den]
  norm_num [functionalRow003_decode,functionalRow003_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow004_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 4)=[8,-32,16,64] := by decide +kernel

theorem functionalRow004_den : Factored.FunctionalData.denominator 4=1 := by decide +kernel
theorem functionalRow004_polynomial : familyPolynomial (invariantMonomial (fullTag (4:Fin 102)))=functionalPolynomial 4 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (4:Fin 102)=(0,0,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow004_decode,functionalRow004_den]
  norm_num [functionalRow004_decode,functionalRow004_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow005_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 5)=[8,-32,-48,192] := by decide +kernel

theorem functionalRow005_den : Factored.FunctionalData.denominator 5=1 := by decide +kernel
theorem functionalRow005_polynomial : familyPolynomial (invariantMonomial (fullTag (5:Fin 102)))=functionalPolynomial 5 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (5:Fin 102)=(1,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow005_decode,functionalRow005_den]
  norm_num [functionalRow005_decode,functionalRow005_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow006_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 6)=[-24,0,-192,384] := by decide +kernel

theorem functionalRow006_den : Factored.FunctionalData.denominator 6=1 := by decide +kernel
theorem functionalRow006_polynomial : familyPolynomial (invariantMonomial (fullTag (6:Fin 102)))=functionalPolynomial 6 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (6:Fin 102)=(3,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow006_decode,functionalRow006_den]
  norm_num [functionalRow006_decode,functionalRow006_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow007_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 7)=[12,-80,280,-528,436] := by decide +kernel

theorem functionalRow007_den : Factored.FunctionalData.denominator 7=1 := by decide +kernel
theorem functionalRow007_polynomial : familyPolynomial (invariantMonomial (fullTag (7:Fin 102)))=functionalPolynomial 7 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (7:Fin 102)=(0,2,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow007_decode,functionalRow007_den]
  norm_num [functionalRow007_decode,functionalRow007_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow008_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 8)=[-8,32,-48] := by decide +kernel

theorem functionalRow008_den : Factored.FunctionalData.denominator 8=1 := by decide +kernel
theorem functionalRow008_polynomial : familyPolynomial (invariantMonomial (fullTag (8:Fin 102)))=functionalPolynomial 8 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (8:Fin 102)=(1,0,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow008_decode,functionalRow008_den]
  norm_num [functionalRow008_decode,functionalRow008_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow009_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 9)=[8,-32,176,-576,592] := by decide +kernel

theorem functionalRow009_den : Factored.FunctionalData.denominator 9=1 := by decide +kernel
theorem functionalRow009_polynomial : familyPolynomial (invariantMonomial (fullTag (9:Fin 102)))=functionalPolynomial 9 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (9:Fin 102)=(2,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow009_decode,functionalRow009_den]
  norm_num [functionalRow009_decode,functionalRow009_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalRows01 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRow010_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 10)=[88,-384,1344,-2688,2336] := by decide +kernel

theorem functionalRow010_den : Factored.FunctionalData.denominator 10=1 := by decide +kernel
theorem functionalRow010_polynomial : familyPolynomial (invariantMonomial (fullTag (10:Fin 102)))=functionalPolynomial 10 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (10:Fin 102)=(4,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow010_decode,functionalRow010_den]
  norm_num [functionalRow010_decode,functionalRow010_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow011_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 11)=[-4,48,-168,240,-140] := by decide +kernel

theorem functionalRow011_den : Factored.FunctionalData.denominator 11=1 := by decide +kernel
theorem functionalRow011_polynomial : familyPolynomial (invariantMonomial (fullTag (11:Fin 102)))=functionalPolynomial 11 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (11:Fin 102)=(0,1,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow011_decode,functionalRow011_den]
  norm_num [functionalRow011_decode,functionalRow011_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow012_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 12)=[-4,40,-200,576,-1004,760] := by decide +kernel

theorem functionalRow012_den : Factored.FunctionalData.denominator 12=1 := by decide +kernel
theorem functionalRow012_polynomial : familyPolynomial (invariantMonomial (fullTag (12:Fin 102)))=functionalPolynomial 12 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (12:Fin 102)=(1,2,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow012_decode,functionalRow012_den]
  norm_num [functionalRow012_decode,functionalRow012_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow013_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 13)=[8,-16,-48,288,-512,400] := by decide +kernel

theorem functionalRow013_den : Factored.FunctionalData.denominator 13=1 := by decide +kernel
theorem functionalRow013_polynomial : familyPolynomial (invariantMonomial (fullTag (13:Fin 102)))=functionalPolynomial 13 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (13:Fin 102)=(2,0,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow013_decode,functionalRow013_den]
  norm_num [functionalRow013_decode,functionalRow013_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow014_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 14)=[8,-80,16,1056,-2944,2640] := by decide +kernel

theorem functionalRow014_den : Factored.FunctionalData.denominator 14=1 := by decide +kernel
theorem functionalRow014_polynomial : familyPolynomial (invariantMonomial (fullTag (14:Fin 102)))=functionalPolynomial 14 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (14:Fin 102)=(3,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow014_decode,functionalRow014_den]
  norm_num [functionalRow014_decode,functionalRow014_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow015_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 15)=[-24,-160,0,2880,-8320,7520] := by decide +kernel

theorem functionalRow015_den : Factored.FunctionalData.denominator 15=1 := by decide +kernel
theorem functionalRow015_polynomial : familyPolynomial (invariantMonomial (fullTag (15:Fin 102)))=functionalPolynomial 15 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (15:Fin 102)=(5,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow015_decode,functionalRow015_den]
  norm_num [functionalRow015_decode,functionalRow015_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow016_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 16)=[4,-32,96,-112,60,-80,120] := by decide +kernel

theorem functionalRow016_den : Factored.FunctionalData.denominator 16=1 := by decide +kernel
theorem functionalRow016_polynomial : familyPolynomial (invariantMonomial (fullTag (16:Fin 102)))=functionalPolynomial 16 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (16:Fin 102)=(0,0,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow016_decode,functionalRow016_den]
  norm_num [functionalRow016_decode,functionalRow016_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow017_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 17)=[-2,36,-282,968,-1470,660,258] := by decide +kernel

theorem functionalRow017_den : Factored.FunctionalData.denominator 17=1 := by decide +kernel
theorem functionalRow017_polynomial : familyPolynomial (invariantMonomial (fullTag (17:Fin 102)))=functionalPolynomial 17 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (17:Fin 102)=(0,3,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow017_decode,functionalRow017_den]
  norm_num [functionalRow017_decode,functionalRow017_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow018_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 18)=[4,-40,112,-96,60,-280,360] := by decide +kernel

theorem functionalRow018_den : Factored.FunctionalData.denominator 18=1 := by decide +kernel
theorem functionalRow018_polynomial : familyPolynomial (invariantMonomial (fullTag (18:Fin 102)))=functionalPolynomial 18 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (18:Fin 102)=(1,1,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow018_decode,functionalRow018_den]
  norm_num [functionalRow018_decode,functionalRow018_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow019_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 19)=[12,-96,328,-816,2196,-4176,3248] := by decide +kernel

theorem functionalRow019_den : Factored.FunctionalData.denominator 19=1 := by decide +kernel
theorem functionalRow019_polynomial : familyPolynomial (invariantMonomial (fullTag (19:Fin 102)))=functionalPolynomial 19 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (19:Fin 102)=(2,2,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow019_decode,functionalRow019_den]
  norm_num [functionalRow019_decode,functionalRow019_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalRows02 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRow020_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 20)=[-8,32,-128,320,-288,-448,688] := by decide +kernel

theorem functionalRow020_den : Factored.FunctionalData.denominator 20=1 := by decide +kernel
theorem functionalRow020_polynomial : familyPolynomial (invariantMonomial (fullTag (20:Fin 102)))=functionalPolynomial 20 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (20:Fin 102)=(3,0,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow020_decode,functionalRow020_den]
  norm_num [functionalRow020_decode,functionalRow020_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow021_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 21)=[24,-160,752,-2944,8416,-14272,10080] := by decide +kernel

theorem functionalRow021_den : Factored.FunctionalData.denominator 21=1 := by decide +kernel
theorem functionalRow021_polynomial : familyPolynomial (invariantMonomial (fullTag (21:Fin 102)))=functionalPolynomial 21 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (21:Fin 102)=(4,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow021_decode,functionalRow021_den]
  norm_num [functionalRow021_decode,functionalRow021_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow022_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 22)=[152,-960,4800,-16640,38880,-54720,34368] := by decide +kernel

theorem functionalRow022_den : Factored.FunctionalData.denominator 22=1 := by decide +kernel
theorem functionalRow022_polynomial : familyPolynomial (invariantMonomial (fullTag (22:Fin 102)))=functionalPolynomial 22 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (22:Fin 102)=(6,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow022_decode,functionalRow022_den]
  norm_num [functionalRow022_decode,functionalRow022_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow023_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 23)=[2,-32,202,-644,1022,-520,-530,620] := by decide +kernel

theorem functionalRow023_den : Factored.FunctionalData.denominator 23=1 := by decide +kernel
theorem functionalRow023_polynomial : familyPolynomial (invariantMonomial (fullTag (23:Fin 102)))=functionalPolynomial 23 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (23:Fin 102)=(0,2,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow023_decode,functionalRow023_den]
  norm_num [functionalRow023_decode,functionalRow023_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow024_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 24)=[-4,32,-88,40,180,-320,176,-40] := by decide +kernel

theorem functionalRow024_den : Factored.FunctionalData.denominator 24=1 := by decide +kernel
theorem functionalRow024_polynomial : familyPolynomial (invariantMonomial (fullTag (24:Fin 102)))=functionalPolynomial 24 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (24:Fin 102)=(1,0,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow024_decode,functionalRow024_den]
  norm_num [functionalRow024_decode,functionalRow024_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow025_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 25)=[2,-36,258,-848,974,1500,-5210,4056] := by decide +kernel

theorem functionalRow025_den : Factored.FunctionalData.denominator 25=1 := by decide +kernel
theorem functionalRow025_polynomial : familyPolynomial (invariantMonomial (fullTag (25:Fin 102)))=functionalPolynomial 25 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (25:Fin 102)=(1,3,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow025_decode,functionalRow025_den]
  norm_num [functionalRow025_decode,functionalRow025_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow026_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 26)=[-4,48,-184,352,-556,1120,-1808,1200] := by decide +kernel

theorem functionalRow026_den : Factored.FunctionalData.denominator 26=1 := by decide +kernel
theorem functionalRow026_polynomial : familyPolynomial (invariantMonomial (fullTag (26:Fin 102)))=functionalPolynomial 26 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (26:Fin 102)=(2,1,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow026_decode,functionalRow026_den]
  norm_num [functionalRow026_decode,functionalRow026_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow027_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 27)=[-4,24,-88,608,-3724,12200,-19856,12736] := by decide +kernel

theorem functionalRow027_den : Factored.FunctionalData.denominator 27=1 := by decide +kernel
theorem functionalRow027_polynomial : familyPolynomial (invariantMonomial (fullTag (27:Fin 102)))=functionalPolynomial 27 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (27:Fin 102)=(3,2,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow027_decode,functionalRow027_den]
  norm_num [functionalRow027_decode,functionalRow027_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow028_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 28)=[8,0,-176,1056,-3328,6880,-8640,4896] := by decide +kernel

theorem functionalRow028_den : Factored.FunctionalData.denominator 28=1 := by decide +kernel
theorem functionalRow028_polynomial : familyPolynomial (invariantMonomial (fullTag (28:Fin 102)))=functionalPolynomial 28 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (28:Fin 102)=(4,0,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow028_decode,functionalRow028_den]
  norm_num [functionalRow028_decode,functionalRow028_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow029_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 29)=[8,-192,656,1120,-14080,44960,-67904,41312] := by decide +kernel

theorem functionalRow029_den : Factored.FunctionalData.denominator 29=1 := by decide +kernel
theorem functionalRow029_polynomial : familyPolynomial (invariantMonomial (fullTag (29:Fin 102)))=functionalPolynomial 29 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (29:Fin 102)=(5,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow029_decode,functionalRow029_den]
  norm_num [functionalRow029_decode,functionalRow029_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalRows03 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRow030_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 30)=[-24,-672,2688,2240,-44800,144480,-213696,127232] := by decide +kernel

theorem functionalRow030_den : Factored.FunctionalData.denominator 30=1 := by decide +kernel
theorem functionalRow030_polynomial : familyPolynomial (invariantMonomial (fullTag (30:Fin 102)))=functionalPolynomial 30 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (30:Fin 102)=(7,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow030_decode,functionalRow030_den]
  norm_num [functionalRow030_decode,functionalRow030_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow031_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 31)=[-2,28,-154,416,-510,60,450,-376,64] := by decide +kernel

theorem functionalRow031_den : Factored.FunctionalData.denominator 31=1 := by decide +kernel
theorem functionalRow031_polynomial : familyPolynomial (invariantMonomial (fullTag (31:Fin 102)))=functionalPolynomial 31 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (31:Fin 102)=(0,1,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow031_decode,functionalRow031_den]
  norm_num [functionalRow031_decode,functionalRow031_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow032_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 32)=[3,-40,300,-1480,4930,-11160,17100,-16440,7483] := by decide +kernel

theorem functionalRow032_den : Factored.FunctionalData.denominator 32=1 := by decide +kernel
theorem functionalRow032_polynomial : familyPolynomial (invariantMonomial (fullTag (32:Fin 102)))=functionalPolynomial 32 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (32:Fin 102)=(0,4,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow032_decode,functionalRow032_den]
  norm_num [functionalRow032_decode,functionalRow032_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow033_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 33)=[-2,32,-210,684,-1070,344,1546,-2724,1568] := by decide +kernel

theorem functionalRow033_den : Factored.FunctionalData.denominator 33=1 := by decide +kernel
theorem functionalRow033_polynomial : familyPolynomial (invariantMonomial (fullTag (33:Fin 102)))=functionalPolynomial 33 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (33:Fin 102)=(1,2,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow033_decode,functionalRow033_den]
  norm_num [functionalRow033_decode,functionalRow033_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow034_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 34)=[4,-32,96,-128,268,-880,1752,-1872,912] := by decide +kernel

theorem functionalRow034_den : Factored.FunctionalData.denominator 34=1 := by decide +kernel
theorem functionalRow034_polynomial : familyPolynomial (invariantMonomial (fullTag (34:Fin 102)))=functionalPolynomial 34 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (34:Fin 102)=(2,0,2) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow034_decode,functionalRow034_den]
  norm_num [functionalRow034_decode,functionalRow034_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow035_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 35)=[2,4,-170,792,-870,-4140,17458,-27120,15940] := by decide +kernel

theorem functionalRow035_den : Factored.FunctionalData.denominator 35=1 := by decide +kernel
theorem functionalRow035_polynomial : familyPolynomial (invariantMonomial (fullTag (35:Fin 102)))=functionalPolynomial 35 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (35:Fin 102)=(2,3,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow035_decode,functionalRow035_den]
  norm_num [functionalRow035_decode,functionalRow035_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow036_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 36)=[4,-40,80,144,-532,-568,4840,-8528,5296] := by decide +kernel

theorem functionalRow036_den : Factored.FunctionalData.denominator 36=1 := by decide +kernel
theorem functionalRow036_polynomial : familyPolynomial (invariantMonomial (fullTag (36:Fin 102)))=functionalPolynomial 36 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (36:Fin 102)=(3,1,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow036_decode,functionalRow036_den]
  norm_num [functionalRow036_decode,functionalRow036_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow037_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 37)=[20,-176,664,-1808,6788,-26848,68032,-92096,51304] := by decide +kernel

theorem functionalRow037_den : Factored.FunctionalData.denominator 37=1 := by decide +kernel
theorem functionalRow037_polynomial : familyPolynomial (invariantMonomial (fullTag (37:Fin 102)))=functionalPolynomial 37 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (37:Fin 102)=(4,2,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow037_decode,functionalRow037_den]
  norm_num [functionalRow037_decode,functionalRow037_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow038_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 38)=[-8,32,-304,1536,-3840,2560,8960,-21504,14464] := by decide +kernel

theorem functionalRow038_den : Factored.FunctionalData.denominator 38=1 := by decide +kernel
theorem functionalRow038_polynomial : familyPolynomial (invariantMonomial (fullTag (38:Fin 102)))=functionalPolynomial 38 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (38:Fin 102)=(5,0,1) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow038_decode,functionalRow038_den]
  norm_num [functionalRow038_decode,functionalRow038_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow039_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 39)=[56,-480,2512,-10496,39120,-120384,254176,-310080,163024] := by decide +kernel

theorem functionalRow039_den : Factored.FunctionalData.denominator 39=1 := by decide +kernel
theorem functionalRow039_polynomial : familyPolynomial (invariantMonomial (fullTag (39:Fin 102)))=functionalPolynomial 39 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (39:Fin 102)=(6,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow039_decode,functionalRow039_den]
  norm_num [functionalRow039_decode,functionalRow039_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.FunctionalRows10 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem functionalRow100_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 100)=[248,-3040,22768,-121920,516480,-2015232,7651392,-25596288,66911760,-126168640,159834496,-121531008,41916112] := by decide +kernel

theorem functionalRow100_den : Factored.FunctionalData.denominator 100=1 := by decide +kernel
theorem functionalRow100_polynomial : familyPolynomial (invariantMonomial (fullTag (100:Fin 102)))=functionalPolynomial 100 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (100:Fin 102)=(10,1,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow100_decode,functionalRow100_den]
  norm_num [functionalRow100_decode,functionalRow100_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







theorem functionalRow101_decode : Exact.recCoeffs (Factored.FunctionalData.numerator 101)=[1048,-12672,109824,-675840,3168000,-12367872,41986560,-120941568,277801920,-475242240,560750784,-404857728,134531360] := by decide +kernel

theorem functionalRow101_den : Factored.FunctionalData.denominator 101=1 := by decide +kernel
theorem functionalRow101_polynomial : familyPolynomial (invariantMonomial (fullTag (101:Fin 102)))=functionalPolynomial 101 := by
  apply Polynomial.funext
  intro a
  rw [show fullTag (101:Fin 102)=(12,0,0) from rfl,familyPolynomial_invariant_eval]
  simp only [functionalPolynomial,Fin.val_natCast,Nat.reduceMod,Polynomial.eval_mul,Polynomial.eval_C,integerPolynomial_eval,
    functionalRow101_decode,functionalRow101_den]
  norm_num [functionalRow101_decode,functionalRow101_den,orbitCount,orbitSigma,orbitE2,orbitE3,Fin.sum_univ_succ,Packed.evalZ,Packed.horner] <;>
    ring_nf <;> norm_num <;> ring







end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.NullspaceDerivative =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure

theorem coefficientEll_hasDerivAt (v : FullSpace) (a : ℝ) :
    HasDerivAt (fun t => coefficientEll0 t v) (coefficientEll1 a v) a :=
  (familyPolynomial (physicalSynthesize v)).hasDerivAt a

theorem matrix_nullspace_derivative {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ℝ → Matrix ι ι ℝ) (U : ℝ → Matrix ι κ ℝ)
    (T1 : Matrix ι ι ℝ) (U1 : Matrix ι κ ℝ) (a : ℝ)
    (hs : (T a).IsSymm)
    (hT : ∀ r s,HasDerivAt (fun t => T t r s) (T1 r s) a)
    (hU : ∀ s j,HasDerivAt (fun t => U t s j) (U1 s j) a)
    (hnull : ∀ t,T t*U t=0) :
    (U a).transpose*T1*U a=0 := by
  classical
  have hd : T1*U a+T a*U1=0 := by
    ext r j
    have hf : (fun t => ∑ s,T t r s*U t s j)=(fun _ : ℝ => 0) := by
      funext t
      exact congrFun (congrFun (hnull t) r) j
    have hh := HasDerivAt.fun_sum (fun s (_ : s ∈ Finset.univ) => (hT r s).mul (hU s j))
    simp only [Pi.mul_apply] at hh
    rw [hf] at hh
    have he := hh.unique (hasDerivAt_const a (0:ℝ))
    simpa only [Matrix.add_apply,Matrix.mul_apply,Matrix.zero_apply,Finset.sum_add_distrib] using he
  have hleft : (U a).transpose*T a=0 := by
    have hh := congrArg Matrix.transpose (hnull a)
    simpa only [Matrix.transpose_mul,hs.eq,Matrix.transpose_zero] using hh
  have hh := congrArg (fun M => (U a).transpose*M) hd
  simpa only [Matrix.mul_add,← Matrix.mul_assoc,hleft,Matrix.zero_mul,add_zero,Matrix.mul_zero] using hh

theorem differentiable_matrix_nullspace_derivative {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ℝ → Matrix ι ι ℝ) (U : ℝ → Matrix ι κ ℝ)
    (T1 : Matrix ι ι ℝ) (a : ℝ)
    (hs : (T a).IsSymm)
    (hT : ∀ r s,HasDerivAt (fun t => T t r s) (T1 r s) a)
    (hU : ∀ s j,DifferentiableAt ℝ (fun t => U t s j) a)
    (hnull : ∀ t,T t*U t=0) :
    (U a).transpose*T1*U a=0 :=
  matrix_nullspace_derivative T U T1 (fun s j => deriv (fun t => U t s j) a) a hs hT
    (fun s j => (hU s j).hasDerivAt) hnull

#print axioms matrix_nullspace_derivative
#print axioms coefficientEll_hasDerivAt
end ThomsonNegative.Certificate.Bridges
end
end
