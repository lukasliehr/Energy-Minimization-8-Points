import ThomsonNegative.Certificate.Bridges.All2

/-! Amalgamation (`tools/pilot/merge.py`) of 6 modules, in this order:
  ThomsonNegative.Certificate.Bridges.RawEntries7_02
  ThomsonNegative.Certificate.Bridges.RawEntries7_03
  ThomsonNegative.Certificate.Bridges.RawEntries7_04
  ThomsonNegative.Certificate.Bridges.RawEntries7_05
  ThomsonNegative.Certificate.Bridges.RawEntries7_06
  ThomsonNegative.Certificate.Bridges.RawEntries7_08
-/

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries7_02 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_7_02_07 : SparseEntry := [(32,-108),(35,36)]
theorem rawEntry_7_02_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 7=sparseCoefficient rawEntry_7_02_07 r := by decide +kernel
theorem rawEntry_7_02_07_coordinates : sparsePolynomial 81 rawEntry_7_02_07=rawStandardCoordinates 2 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_07,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_07_physical : invariantSubst (rawCoordinate 7 2 7)=rawStandardPolynomial 2 7 := by
  rw [rawCoordinate_sparse 7 2 7 rawEntry_7_02_07 rawEntry_7_02_07_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_07)=_
  rw [rawEntry_7_02_07_coordinates]
  exact rawStandard_subst 2 7
theorem rawEntry_7_07_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 2=sparseCoefficient rawEntry_7_02_07 r := by decide +kernel
theorem rawEntry_7_07_02_physical : invariantSubst (rawCoordinate 7 7 2)=rawStandardPolynomial 7 2 := by
  have hh : rawCoordinate 7 7 2=rawCoordinate 7 2 7 := by
    rw [rawCoordinate_sparse 7 7 2 rawEntry_7_02_07 rawEntry_7_07_02_data,rawCoordinate_sparse 7 2 7 rawEntry_7_02_07 rawEntry_7_02_07_data]
  rw [hh,rawEntry_7_02_07_physical]
  exact rawStandardPolynomial_symm 2 7
def rawEntry_7_02_08 : SparseEntry := [(33,-108),(36,36)]
theorem rawEntry_7_02_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 8=sparseCoefficient rawEntry_7_02_08 r := by decide +kernel
theorem rawEntry_7_02_08_coordinates : sparsePolynomial 81 rawEntry_7_02_08=rawStandardCoordinates 2 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_08,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_08_physical : invariantSubst (rawCoordinate 7 2 8)=rawStandardPolynomial 2 8 := by
  rw [rawCoordinate_sparse 7 2 8 rawEntry_7_02_08 rawEntry_7_02_08_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_08)=_
  rw [rawEntry_7_02_08_coordinates]
  exact rawStandard_subst 2 8
theorem rawEntry_7_08_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 2=sparseCoefficient rawEntry_7_02_08 r := by decide +kernel
theorem rawEntry_7_08_02_physical : invariantSubst (rawCoordinate 7 8 2)=rawStandardPolynomial 8 2 := by
  have hh : rawCoordinate 7 8 2=rawCoordinate 7 2 8 := by
    rw [rawCoordinate_sparse 7 8 2 rawEntry_7_02_08 rawEntry_7_08_02_data,rawCoordinate_sparse 7 2 8 rawEntry_7_02_08 rawEntry_7_02_08_data]
  rw [hh,rawEntry_7_02_08_physical]
  exact rawStandardPolynomial_symm 2 8
def rawEntry_7_02_09 : SparseEntry := [(35,-108),(37,36)]
theorem rawEntry_7_02_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 9=sparseCoefficient rawEntry_7_02_09 r := by decide +kernel
theorem rawEntry_7_02_09_coordinates : sparsePolynomial 81 rawEntry_7_02_09=rawStandardCoordinates 2 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_09,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_09_physical : invariantSubst (rawCoordinate 7 2 9)=rawStandardPolynomial 2 9 := by
  rw [rawCoordinate_sparse 7 2 9 rawEntry_7_02_09 rawEntry_7_02_09_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_09)=_
  rw [rawEntry_7_02_09_coordinates]
  exact rawStandard_subst 2 9
theorem rawEntry_7_09_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 2=sparseCoefficient rawEntry_7_02_09 r := by decide +kernel
theorem rawEntry_7_09_02_physical : invariantSubst (rawCoordinate 7 9 2)=rawStandardPolynomial 9 2 := by
  have hh : rawCoordinate 7 9 2=rawCoordinate 7 2 9 := by
    rw [rawCoordinate_sparse 7 9 2 rawEntry_7_02_09 rawEntry_7_09_02_data,rawCoordinate_sparse 7 2 9 rawEntry_7_02_09 rawEntry_7_02_09_data]
  rw [hh,rawEntry_7_02_09_physical]
  exact rawStandardPolynomial_symm 2 9
def rawEntry_7_02_10 : SparseEntry := [(37,-108),(39,36)]
theorem rawEntry_7_02_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 10=sparseCoefficient rawEntry_7_02_10 r := by decide +kernel
theorem rawEntry_7_02_10_coordinates : sparsePolynomial 81 rawEntry_7_02_10=rawStandardCoordinates 2 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_10_physical : invariantSubst (rawCoordinate 7 2 10)=rawStandardPolynomial 2 10 := by
  rw [rawCoordinate_sparse 7 2 10 rawEntry_7_02_10 rawEntry_7_02_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_10)=_
  rw [rawEntry_7_02_10_coordinates]
  exact rawStandard_subst 2 10
theorem rawEntry_7_10_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 2=sparseCoefficient rawEntry_7_02_10 r := by decide +kernel
theorem rawEntry_7_10_02_physical : invariantSubst (rawCoordinate 7 10 2)=rawStandardPolynomial 10 2 := by
  have hh : rawCoordinate 7 10 2=rawCoordinate 7 2 10 := by
    rw [rawCoordinate_sparse 7 10 2 rawEntry_7_02_10 rawEntry_7_10_02_data,rawCoordinate_sparse 7 2 10 rawEntry_7_02_10 rawEntry_7_02_10_data]
  rw [hh,rawEntry_7_02_10_physical]
  exact rawStandardPolynomial_symm 2 10
def rawEntry_7_02_11 : SparseEntry := [(11,162),(12,-54),(14,12)]
theorem rawEntry_7_02_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 11=sparseCoefficient rawEntry_7_02_11 r := by decide +kernel
theorem rawEntry_7_02_11_coordinates : sparsePolynomial 81 rawEntry_7_02_11=rawStandardCoordinates 2 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_11_physical : invariantSubst (rawCoordinate 7 2 11)=rawStandardPolynomial 2 11 := by
  rw [rawCoordinate_sparse 7 2 11 rawEntry_7_02_11 rawEntry_7_02_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_11)=_
  rw [rawEntry_7_02_11_coordinates]
  exact rawStandard_subst 2 11
theorem rawEntry_7_11_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 2=sparseCoefficient rawEntry_7_02_11 r := by decide +kernel
theorem rawEntry_7_11_02_physical : invariantSubst (rawCoordinate 7 11 2)=rawStandardPolynomial 11 2 := by
  have hh : rawCoordinate 7 11 2=rawCoordinate 7 2 11 := by
    rw [rawCoordinate_sparse 7 11 2 rawEntry_7_02_11 rawEntry_7_11_02_data,rawCoordinate_sparse 7 2 11 rawEntry_7_02_11 rawEntry_7_02_11_data]
  rw [hh,rawEntry_7_02_11_physical]
  exact rawStandardPolynomial_symm 2 11
def rawEntry_7_02_12 : SparseEntry := [(18,162),(19,-54),(21,12)]
theorem rawEntry_7_02_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 12=sparseCoefficient rawEntry_7_02_12 r := by decide +kernel
theorem rawEntry_7_02_12_coordinates : sparsePolynomial 81 rawEntry_7_02_12=rawStandardCoordinates 2 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_12_physical : invariantSubst (rawCoordinate 7 2 12)=rawStandardPolynomial 2 12 := by
  rw [rawCoordinate_sparse 7 2 12 rawEntry_7_02_12 rawEntry_7_02_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_12)=_
  rw [rawEntry_7_02_12_coordinates]
  exact rawStandard_subst 2 12
theorem rawEntry_7_12_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 2=sparseCoefficient rawEntry_7_02_12 r := by decide +kernel
theorem rawEntry_7_12_02_physical : invariantSubst (rawCoordinate 7 12 2)=rawStandardPolynomial 12 2 := by
  have hh : rawCoordinate 7 12 2=rawCoordinate 7 2 12 := by
    rw [rawCoordinate_sparse 7 12 2 rawEntry_7_02_12 rawEntry_7_12_02_data,rawCoordinate_sparse 7 2 12 rawEntry_7_02_12 rawEntry_7_02_12_data]
  rw [hh,rawEntry_7_02_12_physical]
  exact rawStandardPolynomial_symm 2 12
def rawEntry_7_02_13 : SparseEntry := [(23,162),(25,-54),(27,12)]
theorem rawEntry_7_02_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 13=sparseCoefficient rawEntry_7_02_13 r := by decide +kernel
theorem rawEntry_7_02_13_coordinates : sparsePolynomial 81 rawEntry_7_02_13=rawStandardCoordinates 2 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_13_physical : invariantSubst (rawCoordinate 7 2 13)=rawStandardPolynomial 2 13 := by
  rw [rawCoordinate_sparse 7 2 13 rawEntry_7_02_13 rawEntry_7_02_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_13)=_
  rw [rawEntry_7_02_13_coordinates]
  exact rawStandard_subst 2 13
theorem rawEntry_7_13_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 2=sparseCoefficient rawEntry_7_02_13 r := by decide +kernel
theorem rawEntry_7_13_02_physical : invariantSubst (rawCoordinate 7 13 2)=rawStandardPolynomial 13 2 := by
  have hh : rawCoordinate 7 13 2=rawCoordinate 7 2 13 := by
    rw [rawCoordinate_sparse 7 13 2 rawEntry_7_02_13 rawEntry_7_13_02_data,rawCoordinate_sparse 7 2 13 rawEntry_7_02_13 rawEntry_7_02_13_data]
  rw [hh,rawEntry_7_02_13_physical]
  exact rawStandardPolynomial_symm 2 13
def rawEntry_7_02_14 : SparseEntry := [(26,162),(27,-54),(29,12)]
theorem rawEntry_7_02_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 14=sparseCoefficient rawEntry_7_02_14 r := by decide +kernel
theorem rawEntry_7_02_14_coordinates : sparsePolynomial 81 rawEntry_7_02_14=rawStandardCoordinates 2 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_14_physical : invariantSubst (rawCoordinate 7 2 14)=rawStandardPolynomial 2 14 := by
  rw [rawCoordinate_sparse 7 2 14 rawEntry_7_02_14 rawEntry_7_02_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_14)=_
  rw [rawEntry_7_02_14_coordinates]
  exact rawStandard_subst 2 14
theorem rawEntry_7_14_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 2=sparseCoefficient rawEntry_7_02_14 r := by decide +kernel
theorem rawEntry_7_14_02_physical : invariantSubst (rawCoordinate 7 14 2)=rawStandardPolynomial 14 2 := by
  have hh : rawCoordinate 7 14 2=rawCoordinate 7 2 14 := by
    rw [rawCoordinate_sparse 7 14 2 rawEntry_7_02_14 rawEntry_7_14_02_data,rawCoordinate_sparse 7 2 14 rawEntry_7_02_14 rawEntry_7_02_14_data]
  rw [hh,rawEntry_7_02_14_physical]
  exact rawStandardPolynomial_symm 2 14
def rawEntry_7_02_15 : SparseEntry := [(31,162),(33,-54),(36,12)]
theorem rawEntry_7_02_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 15=sparseCoefficient rawEntry_7_02_15 r := by decide +kernel
theorem rawEntry_7_02_15_coordinates : sparsePolynomial 81 rawEntry_7_02_15=rawStandardCoordinates 2 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_15_physical : invariantSubst (rawCoordinate 7 2 15)=rawStandardPolynomial 2 15 := by
  rw [rawCoordinate_sparse 7 2 15 rawEntry_7_02_15 rawEntry_7_02_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_15)=_
  rw [rawEntry_7_02_15_coordinates]
  exact rawStandard_subst 2 15
theorem rawEntry_7_15_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 2=sparseCoefficient rawEntry_7_02_15 r := by decide +kernel
theorem rawEntry_7_15_02_physical : invariantSubst (rawCoordinate 7 15 2)=rawStandardPolynomial 15 2 := by
  have hh : rawCoordinate 7 15 2=rawCoordinate 7 2 15 := by
    rw [rawCoordinate_sparse 7 15 2 rawEntry_7_02_15 rawEntry_7_15_02_data,rawCoordinate_sparse 7 2 15 rawEntry_7_02_15 rawEntry_7_02_15_data]
  rw [hh,rawEntry_7_02_15_physical]
  exact rawStandardPolynomial_symm 2 15
def rawEntry_7_02_16 : SparseEntry := [(33,162),(35,-54),(37,12)]
theorem rawEntry_7_02_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 16=sparseCoefficient rawEntry_7_02_16 r := by decide +kernel
theorem rawEntry_7_02_16_coordinates : sparsePolynomial 81 rawEntry_7_02_16=rawStandardCoordinates 2 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_16_physical : invariantSubst (rawCoordinate 7 2 16)=rawStandardPolynomial 2 16 := by
  rw [rawCoordinate_sparse 7 2 16 rawEntry_7_02_16 rawEntry_7_02_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_16)=_
  rw [rawEntry_7_02_16_coordinates]
  exact rawStandard_subst 2 16
theorem rawEntry_7_16_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 2=sparseCoefficient rawEntry_7_02_16 r := by decide +kernel
theorem rawEntry_7_16_02_physical : invariantSubst (rawCoordinate 7 16 2)=rawStandardPolynomial 16 2 := by
  have hh : rawCoordinate 7 16 2=rawCoordinate 7 2 16 := by
    rw [rawCoordinate_sparse 7 16 2 rawEntry_7_02_16 rawEntry_7_16_02_data,rawCoordinate_sparse 7 2 16 rawEntry_7_02_16 rawEntry_7_02_16_data]
  rw [hh,rawEntry_7_02_16_physical]
  exact rawStandardPolynomial_symm 2 16
def rawEntry_7_02_17 : SparseEntry := [(36,162),(37,-54),(39,12)]
theorem rawEntry_7_02_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 17=sparseCoefficient rawEntry_7_02_17 r := by decide +kernel
theorem rawEntry_7_02_17_coordinates : sparsePolynomial 81 rawEntry_7_02_17=rawStandardCoordinates 2 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_17_physical : invariantSubst (rawCoordinate 7 2 17)=rawStandardPolynomial 2 17 := by
  rw [rawCoordinate_sparse 7 2 17 rawEntry_7_02_17 rawEntry_7_02_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_17)=_
  rw [rawEntry_7_02_17_coordinates]
  exact rawStandard_subst 2 17
theorem rawEntry_7_17_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 2=sparseCoefficient rawEntry_7_02_17 r := by decide +kernel
theorem rawEntry_7_17_02_physical : invariantSubst (rawCoordinate 7 17 2)=rawStandardPolynomial 17 2 := by
  have hh : rawCoordinate 7 17 2=rawCoordinate 7 2 17 := by
    rw [rawCoordinate_sparse 7 17 2 rawEntry_7_02_17 rawEntry_7_17_02_data,rawCoordinate_sparse 7 2 17 rawEntry_7_02_17 rawEntry_7_02_17_data]
  rw [hh,rawEntry_7_02_17_physical]
  exact rawStandardPolynomial_symm 2 17
def rawEntry_7_03_03 : SparseEntry := [(21,-108),(22,36)]
theorem rawEntry_7_03_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 3=sparseCoefficient rawEntry_7_03_03 r := by decide +kernel
theorem rawEntry_7_03_03_coordinates : sparsePolynomial 81 rawEntry_7_03_03=rawStandardCoordinates 3 3 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_03,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_03_physical : invariantSubst (rawCoordinate 7 3 3)=rawStandardPolynomial 3 3 := by
  rw [rawCoordinate_sparse 7 3 3 rawEntry_7_03_03 rawEntry_7_03_03_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_03)=_
  rw [rawEntry_7_03_03_coordinates]
  exact rawStandard_subst 3 3
def rawEntry_7_03_04 : SparseEntry := [(26,-108),(28,36)]
theorem rawEntry_7_03_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 4=sparseCoefficient rawEntry_7_03_04 r := by decide +kernel
theorem rawEntry_7_03_04_coordinates : sparsePolynomial 81 rawEntry_7_03_04=rawStandardCoordinates 3 4 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_04,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_04_physical : invariantSubst (rawCoordinate 7 3 4)=rawStandardPolynomial 3 4 := by
  rw [rawCoordinate_sparse 7 3 4 rawEntry_7_03_04 rawEntry_7_03_04_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_04)=_
  rw [rawEntry_7_03_04_coordinates]
  exact rawStandard_subst 3 4
theorem rawEntry_7_04_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 3=sparseCoefficient rawEntry_7_03_04 r := by decide +kernel
theorem rawEntry_7_04_03_physical : invariantSubst (rawCoordinate 7 4 3)=rawStandardPolynomial 4 3 := by
  have hh : rawCoordinate 7 4 3=rawCoordinate 7 3 4 := by
    rw [rawCoordinate_sparse 7 4 3 rawEntry_7_03_04 rawEntry_7_04_03_data,rawCoordinate_sparse 7 3 4 rawEntry_7_03_04 rawEntry_7_03_04_data]
  rw [hh,rawEntry_7_03_04_physical]
  exact rawStandardPolynomial_symm 3 4
def rawEntry_7_03_05 : SparseEntry := [(27,-108),(29,36)]
theorem rawEntry_7_03_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 5=sparseCoefficient rawEntry_7_03_05 r := by decide +kernel
theorem rawEntry_7_03_05_coordinates : sparsePolynomial 81 rawEntry_7_03_05=rawStandardCoordinates 3 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_05,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_05_physical : invariantSubst (rawCoordinate 7 3 5)=rawStandardPolynomial 3 5 := by
  rw [rawCoordinate_sparse 7 3 5 rawEntry_7_03_05 rawEntry_7_03_05_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_05)=_
  rw [rawEntry_7_03_05_coordinates]
  exact rawStandard_subst 3 5
theorem rawEntry_7_05_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 3=sparseCoefficient rawEntry_7_03_05 r := by decide +kernel
theorem rawEntry_7_05_03_physical : invariantSubst (rawCoordinate 7 5 3)=rawStandardPolynomial 5 3 := by
  have hh : rawCoordinate 7 5 3=rawCoordinate 7 3 5 := by
    rw [rawCoordinate_sparse 7 5 3 rawEntry_7_03_05 rawEntry_7_05_03_data,rawCoordinate_sparse 7 3 5 rawEntry_7_03_05 rawEntry_7_03_05_data]
  rw [hh,rawEntry_7_03_05_physical]
  exact rawStandardPolynomial_symm 3 5
def rawEntry_7_03_06 : SparseEntry := [(29,-108),(30,36)]
theorem rawEntry_7_03_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 6=sparseCoefficient rawEntry_7_03_06 r := by decide +kernel
theorem rawEntry_7_03_06_coordinates : sparsePolynomial 81 rawEntry_7_03_06=rawStandardCoordinates 3 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_06,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_06_physical : invariantSubst (rawCoordinate 7 3 6)=rawStandardPolynomial 3 6 := by
  rw [rawCoordinate_sparse 7 3 6 rawEntry_7_03_06 rawEntry_7_03_06_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_06)=_
  rw [rawEntry_7_03_06_coordinates]
  exact rawStandard_subst 3 6
theorem rawEntry_7_06_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 3=sparseCoefficient rawEntry_7_03_06 r := by decide +kernel
theorem rawEntry_7_06_03_physical : invariantSubst (rawCoordinate 7 6 3)=rawStandardPolynomial 6 3 := by
  have hh : rawCoordinate 7 6 3=rawCoordinate 7 3 6 := by
    rw [rawCoordinate_sparse 7 6 3 rawEntry_7_03_06 rawEntry_7_06_03_data,rawCoordinate_sparse 7 3 6 rawEntry_7_03_06 rawEntry_7_03_06_data]
  rw [hh,rawEntry_7_03_06_physical]
  exact rawStandardPolynomial_symm 3 6
def rawEntry_7_03_07 : SparseEntry := [(35,-108),(37,36)]
theorem rawEntry_7_03_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 7=sparseCoefficient rawEntry_7_03_07 r := by decide +kernel
theorem rawEntry_7_03_07_coordinates : sparsePolynomial 81 rawEntry_7_03_07=rawStandardCoordinates 3 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_07,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_07_physical : invariantSubst (rawCoordinate 7 3 7)=rawStandardPolynomial 3 7 := by
  rw [rawCoordinate_sparse 7 3 7 rawEntry_7_03_07 rawEntry_7_03_07_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_07)=_
  rw [rawEntry_7_03_07_coordinates]
  exact rawStandard_subst 3 7
theorem rawEntry_7_07_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 3=sparseCoefficient rawEntry_7_03_07 r := by decide +kernel
theorem rawEntry_7_07_03_physical : invariantSubst (rawCoordinate 7 7 3)=rawStandardPolynomial 7 3 := by
  have hh : rawCoordinate 7 7 3=rawCoordinate 7 3 7 := by
    rw [rawCoordinate_sparse 7 7 3 rawEntry_7_03_07 rawEntry_7_07_03_data,rawCoordinate_sparse 7 3 7 rawEntry_7_03_07 rawEntry_7_03_07_data]
  rw [hh,rawEntry_7_03_07_physical]
  exact rawStandardPolynomial_symm 3 7
def rawEntry_7_03_08 : SparseEntry := [(36,-108),(38,36)]
theorem rawEntry_7_03_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 8=sparseCoefficient rawEntry_7_03_08 r := by decide +kernel
theorem rawEntry_7_03_08_coordinates : sparsePolynomial 81 rawEntry_7_03_08=rawStandardCoordinates 3 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_08,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_08_physical : invariantSubst (rawCoordinate 7 3 8)=rawStandardPolynomial 3 8 := by
  rw [rawCoordinate_sparse 7 3 8 rawEntry_7_03_08 rawEntry_7_03_08_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_08)=_
  rw [rawEntry_7_03_08_coordinates]
  exact rawStandard_subst 3 8
theorem rawEntry_7_08_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 3=sparseCoefficient rawEntry_7_03_08 r := by decide +kernel
theorem rawEntry_7_08_03_physical : invariantSubst (rawCoordinate 7 8 3)=rawStandardPolynomial 8 3 := by
  have hh : rawCoordinate 7 8 3=rawCoordinate 7 3 8 := by
    rw [rawCoordinate_sparse 7 8 3 rawEntry_7_03_08 rawEntry_7_08_03_data,rawCoordinate_sparse 7 3 8 rawEntry_7_03_08 rawEntry_7_03_08_data]
  rw [hh,rawEntry_7_03_08_physical]
  exact rawStandardPolynomial_symm 3 8
def rawEntry_7_03_09 : SparseEntry := [(37,-108),(39,36)]
theorem rawEntry_7_03_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 9=sparseCoefficient rawEntry_7_03_09 r := by decide +kernel
theorem rawEntry_7_03_09_coordinates : sparsePolynomial 81 rawEntry_7_03_09=rawStandardCoordinates 3 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_09,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_09_physical : invariantSubst (rawCoordinate 7 3 9)=rawStandardPolynomial 3 9 := by
  rw [rawCoordinate_sparse 7 3 9 rawEntry_7_03_09 rawEntry_7_03_09_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_09)=_
  rw [rawEntry_7_03_09_coordinates]
  exact rawStandard_subst 3 9
theorem rawEntry_7_09_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 3=sparseCoefficient rawEntry_7_03_09 r := by decide +kernel
theorem rawEntry_7_09_03_physical : invariantSubst (rawCoordinate 7 9 3)=rawStandardPolynomial 9 3 := by
  have hh : rawCoordinate 7 9 3=rawCoordinate 7 3 9 := by
    rw [rawCoordinate_sparse 7 9 3 rawEntry_7_03_09 rawEntry_7_09_03_data,rawCoordinate_sparse 7 3 9 rawEntry_7_03_09 rawEntry_7_03_09_data]
  rw [hh,rawEntry_7_03_09_physical]
  exact rawStandardPolynomial_symm 3 9
def rawEntry_7_03_10 : SparseEntry := [(39,-108),(40,36)]
theorem rawEntry_7_03_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 10=sparseCoefficient rawEntry_7_03_10 r := by decide +kernel
theorem rawEntry_7_03_10_coordinates : sparsePolynomial 81 rawEntry_7_03_10=rawStandardCoordinates 3 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_10_physical : invariantSubst (rawCoordinate 7 3 10)=rawStandardPolynomial 3 10 := by
  rw [rawCoordinate_sparse 7 3 10 rawEntry_7_03_10 rawEntry_7_03_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_10)=_
  rw [rawEntry_7_03_10_coordinates]
  exact rawStandard_subst 3 10
theorem rawEntry_7_10_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 3=sparseCoefficient rawEntry_7_03_10 r := by decide +kernel
theorem rawEntry_7_10_03_physical : invariantSubst (rawCoordinate 7 10 3)=rawStandardPolynomial 10 3 := by
  have hh : rawCoordinate 7 10 3=rawCoordinate 7 3 10 := by
    rw [rawCoordinate_sparse 7 10 3 rawEntry_7_03_10 rawEntry_7_10_03_data,rawCoordinate_sparse 7 3 10 rawEntry_7_03_10 rawEntry_7_03_10_data]
  rw [hh,rawEntry_7_03_10_physical]
  exact rawStandardPolynomial_symm 3 10
def rawEntry_7_03_11 : SparseEntry := [(13,162),(14,-54),(15,12)]
theorem rawEntry_7_03_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 11=sparseCoefficient rawEntry_7_03_11 r := by decide +kernel
theorem rawEntry_7_03_11_coordinates : sparsePolynomial 81 rawEntry_7_03_11=rawStandardCoordinates 3 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_11_physical : invariantSubst (rawCoordinate 7 3 11)=rawStandardPolynomial 3 11 := by
  rw [rawCoordinate_sparse 7 3 11 rawEntry_7_03_11 rawEntry_7_03_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_11)=_
  rw [rawEntry_7_03_11_coordinates]
  exact rawStandard_subst 3 11
theorem rawEntry_7_11_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 3=sparseCoefficient rawEntry_7_03_11 r := by decide +kernel
theorem rawEntry_7_11_03_physical : invariantSubst (rawCoordinate 7 11 3)=rawStandardPolynomial 11 3 := by
  have hh : rawCoordinate 7 11 3=rawCoordinate 7 3 11 := by
    rw [rawCoordinate_sparse 7 11 3 rawEntry_7_03_11 rawEntry_7_11_03_data,rawCoordinate_sparse 7 3 11 rawEntry_7_03_11 rawEntry_7_03_11_data]
  rw [hh,rawEntry_7_03_11_physical]
  exact rawStandardPolynomial_symm 3 11
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries7_03 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_7_03_12 : SparseEntry := [(20,162),(21,-54),(22,12)]
theorem rawEntry_7_03_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 12=sparseCoefficient rawEntry_7_03_12 r := by decide +kernel
theorem rawEntry_7_03_12_coordinates : sparsePolynomial 81 rawEntry_7_03_12=rawStandardCoordinates 3 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_12_physical : invariantSubst (rawCoordinate 7 3 12)=rawStandardPolynomial 3 12 := by
  rw [rawCoordinate_sparse 7 3 12 rawEntry_7_03_12 rawEntry_7_03_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_12)=_
  rw [rawEntry_7_03_12_coordinates]
  exact rawStandard_subst 3 12
theorem rawEntry_7_12_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 3=sparseCoefficient rawEntry_7_03_12 r := by decide +kernel
theorem rawEntry_7_12_03_physical : invariantSubst (rawCoordinate 7 12 3)=rawStandardPolynomial 12 3 := by
  have hh : rawCoordinate 7 12 3=rawCoordinate 7 3 12 := by
    rw [rawCoordinate_sparse 7 12 3 rawEntry_7_03_12 rawEntry_7_12_03_data,rawCoordinate_sparse 7 3 12 rawEntry_7_03_12 rawEntry_7_03_12_data]
  rw [hh,rawEntry_7_03_12_physical]
  exact rawStandardPolynomial_symm 3 12
def rawEntry_7_03_13 : SparseEntry := [(26,162),(27,-54),(29,12)]
theorem rawEntry_7_03_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 13=sparseCoefficient rawEntry_7_03_13 r := by decide +kernel
theorem rawEntry_7_03_13_coordinates : sparsePolynomial 81 rawEntry_7_03_13=rawStandardCoordinates 3 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_13_physical : invariantSubst (rawCoordinate 7 3 13)=rawStandardPolynomial 3 13 := by
  rw [rawCoordinate_sparse 7 3 13 rawEntry_7_03_13 rawEntry_7_03_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_13)=_
  rw [rawEntry_7_03_13_coordinates]
  exact rawStandard_subst 3 13
theorem rawEntry_7_13_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 3=sparseCoefficient rawEntry_7_03_13 r := by decide +kernel
theorem rawEntry_7_13_03_physical : invariantSubst (rawCoordinate 7 13 3)=rawStandardPolynomial 13 3 := by
  have hh : rawCoordinate 7 13 3=rawCoordinate 7 3 13 := by
    rw [rawCoordinate_sparse 7 13 3 rawEntry_7_03_13 rawEntry_7_13_03_data,rawCoordinate_sparse 7 3 13 rawEntry_7_03_13 rawEntry_7_03_13_data]
  rw [hh,rawEntry_7_03_13_physical]
  exact rawStandardPolynomial_symm 3 13
def rawEntry_7_03_14 : SparseEntry := [(28,162),(29,-54),(30,12)]
theorem rawEntry_7_03_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 14=sparseCoefficient rawEntry_7_03_14 r := by decide +kernel
theorem rawEntry_7_03_14_coordinates : sparsePolynomial 81 rawEntry_7_03_14=rawStandardCoordinates 3 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_14_physical : invariantSubst (rawCoordinate 7 3 14)=rawStandardPolynomial 3 14 := by
  rw [rawCoordinate_sparse 7 3 14 rawEntry_7_03_14 rawEntry_7_03_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_14)=_
  rw [rawEntry_7_03_14_coordinates]
  exact rawStandard_subst 3 14
theorem rawEntry_7_14_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 3=sparseCoefficient rawEntry_7_03_14 r := by decide +kernel
theorem rawEntry_7_14_03_physical : invariantSubst (rawCoordinate 7 14 3)=rawStandardPolynomial 14 3 := by
  have hh : rawCoordinate 7 14 3=rawCoordinate 7 3 14 := by
    rw [rawCoordinate_sparse 7 14 3 rawEntry_7_03_14 rawEntry_7_14_03_data,rawCoordinate_sparse 7 3 14 rawEntry_7_03_14 rawEntry_7_03_14_data]
  rw [hh,rawEntry_7_03_14_physical]
  exact rawStandardPolynomial_symm 3 14
def rawEntry_7_03_15 : SparseEntry := [(34,162),(36,-54),(38,12)]
theorem rawEntry_7_03_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 15=sparseCoefficient rawEntry_7_03_15 r := by decide +kernel
theorem rawEntry_7_03_15_coordinates : sparsePolynomial 81 rawEntry_7_03_15=rawStandardCoordinates 3 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_15_physical : invariantSubst (rawCoordinate 7 3 15)=rawStandardPolynomial 3 15 := by
  rw [rawCoordinate_sparse 7 3 15 rawEntry_7_03_15 rawEntry_7_03_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_15)=_
  rw [rawEntry_7_03_15_coordinates]
  exact rawStandard_subst 3 15
theorem rawEntry_7_15_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 3=sparseCoefficient rawEntry_7_03_15 r := by decide +kernel
theorem rawEntry_7_15_03_physical : invariantSubst (rawCoordinate 7 15 3)=rawStandardPolynomial 15 3 := by
  have hh : rawCoordinate 7 15 3=rawCoordinate 7 3 15 := by
    rw [rawCoordinate_sparse 7 15 3 rawEntry_7_03_15 rawEntry_7_15_03_data,rawCoordinate_sparse 7 3 15 rawEntry_7_03_15 rawEntry_7_03_15_data]
  rw [hh,rawEntry_7_03_15_physical]
  exact rawStandardPolynomial_symm 3 15
def rawEntry_7_03_16 : SparseEntry := [(36,162),(37,-54),(39,12)]
theorem rawEntry_7_03_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 16=sparseCoefficient rawEntry_7_03_16 r := by decide +kernel
theorem rawEntry_7_03_16_coordinates : sparsePolynomial 81 rawEntry_7_03_16=rawStandardCoordinates 3 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_16_physical : invariantSubst (rawCoordinate 7 3 16)=rawStandardPolynomial 3 16 := by
  rw [rawCoordinate_sparse 7 3 16 rawEntry_7_03_16 rawEntry_7_03_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_16)=_
  rw [rawEntry_7_03_16_coordinates]
  exact rawStandard_subst 3 16
theorem rawEntry_7_16_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 3=sparseCoefficient rawEntry_7_03_16 r := by decide +kernel
theorem rawEntry_7_16_03_physical : invariantSubst (rawCoordinate 7 16 3)=rawStandardPolynomial 16 3 := by
  have hh : rawCoordinate 7 16 3=rawCoordinate 7 3 16 := by
    rw [rawCoordinate_sparse 7 16 3 rawEntry_7_03_16 rawEntry_7_16_03_data,rawCoordinate_sparse 7 3 16 rawEntry_7_03_16 rawEntry_7_03_16_data]
  rw [hh,rawEntry_7_03_16_physical]
  exact rawStandardPolynomial_symm 3 16
def rawEntry_7_03_17 : SparseEntry := [(38,162),(39,-54),(40,12)]
theorem rawEntry_7_03_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 17=sparseCoefficient rawEntry_7_03_17 r := by decide +kernel
theorem rawEntry_7_03_17_coordinates : sparsePolynomial 81 rawEntry_7_03_17=rawStandardCoordinates 3 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_03_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_03_17_physical : invariantSubst (rawCoordinate 7 3 17)=rawStandardPolynomial 3 17 := by
  rw [rawCoordinate_sparse 7 3 17 rawEntry_7_03_17 rawEntry_7_03_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_03_17)=_
  rw [rawEntry_7_03_17_coordinates]
  exact rawStandard_subst 3 17
theorem rawEntry_7_17_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 3=sparseCoefficient rawEntry_7_03_17 r := by decide +kernel
theorem rawEntry_7_17_03_physical : invariantSubst (rawCoordinate 7 17 3)=rawStandardPolynomial 17 3 := by
  have hh : rawCoordinate 7 17 3=rawCoordinate 7 3 17 := by
    rw [rawCoordinate_sparse 7 17 3 rawEntry_7_03_17 rawEntry_7_17_03_data,rawCoordinate_sparse 7 3 17 rawEntry_7_03_17 rawEntry_7_03_17_data]
  rw [hh,rawEntry_7_03_17_physical]
  exact rawStandardPolynomial_symm 3 17
def rawEntry_7_04_04 : SparseEntry := [(31,-108),(34,36)]
theorem rawEntry_7_04_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 4=sparseCoefficient rawEntry_7_04_04 r := by decide +kernel
theorem rawEntry_7_04_04_coordinates : sparsePolynomial 81 rawEntry_7_04_04=rawStandardCoordinates 4 4 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_04,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_04_physical : invariantSubst (rawCoordinate 7 4 4)=rawStandardPolynomial 4 4 := by
  rw [rawCoordinate_sparse 7 4 4 rawEntry_7_04_04 rawEntry_7_04_04_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_04)=_
  rw [rawEntry_7_04_04_coordinates]
  exact rawStandard_subst 4 4
def rawEntry_7_04_05 : SparseEntry := [(33,-108),(36,36)]
theorem rawEntry_7_04_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 5=sparseCoefficient rawEntry_7_04_05 r := by decide +kernel
theorem rawEntry_7_04_05_coordinates : sparsePolynomial 81 rawEntry_7_04_05=rawStandardCoordinates 4 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_05,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_05_physical : invariantSubst (rawCoordinate 7 4 5)=rawStandardPolynomial 4 5 := by
  rw [rawCoordinate_sparse 7 4 5 rawEntry_7_04_05 rawEntry_7_04_05_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_05)=_
  rw [rawEntry_7_04_05_coordinates]
  exact rawStandard_subst 4 5
theorem rawEntry_7_05_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 4=sparseCoefficient rawEntry_7_04_05 r := by decide +kernel
theorem rawEntry_7_05_04_physical : invariantSubst (rawCoordinate 7 5 4)=rawStandardPolynomial 5 4 := by
  have hh : rawCoordinate 7 5 4=rawCoordinate 7 4 5 := by
    rw [rawCoordinate_sparse 7 5 4 rawEntry_7_04_05 rawEntry_7_05_04_data,rawCoordinate_sparse 7 4 5 rawEntry_7_04_05 rawEntry_7_04_05_data]
  rw [hh,rawEntry_7_04_05_physical]
  exact rawStandardPolynomial_symm 4 5
def rawEntry_7_04_06 : SparseEntry := [(36,-108),(38,36)]
theorem rawEntry_7_04_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 6=sparseCoefficient rawEntry_7_04_06 r := by decide +kernel
theorem rawEntry_7_04_06_coordinates : sparsePolynomial 81 rawEntry_7_04_06=rawStandardCoordinates 4 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_06,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_06_physical : invariantSubst (rawCoordinate 7 4 6)=rawStandardPolynomial 4 6 := by
  rw [rawCoordinate_sparse 7 4 6 rawEntry_7_04_06 rawEntry_7_04_06_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_06)=_
  rw [rawEntry_7_04_06_coordinates]
  exact rawStandard_subst 4 6
theorem rawEntry_7_06_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 4=sparseCoefficient rawEntry_7_04_06 r := by decide +kernel
theorem rawEntry_7_06_04_physical : invariantSubst (rawCoordinate 7 6 4)=rawStandardPolynomial 6 4 := by
  have hh : rawCoordinate 7 6 4=rawCoordinate 7 4 6 := by
    rw [rawCoordinate_sparse 7 6 4 rawEntry_7_04_06 rawEntry_7_06_04_data,rawCoordinate_sparse 7 4 6 rawEntry_7_04_06 rawEntry_7_04_06_data]
  rw [hh,rawEntry_7_04_06_physical]
  exact rawStandardPolynomial_symm 4 6
def rawEntry_7_04_07 : SparseEntry := [(42,-108),(45,36)]
theorem rawEntry_7_04_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 7=sparseCoefficient rawEntry_7_04_07 r := by decide +kernel
theorem rawEntry_7_04_07_coordinates : sparsePolynomial 81 rawEntry_7_04_07=rawStandardCoordinates 4 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_07,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_07_physical : invariantSubst (rawCoordinate 7 4 7)=rawStandardPolynomial 4 7 := by
  rw [rawCoordinate_sparse 7 4 7 rawEntry_7_04_07 rawEntry_7_04_07_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_07)=_
  rw [rawEntry_7_04_07_coordinates]
  exact rawStandard_subst 4 7
theorem rawEntry_7_07_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 4=sparseCoefficient rawEntry_7_04_07 r := by decide +kernel
theorem rawEntry_7_07_04_physical : invariantSubst (rawCoordinate 7 7 4)=rawStandardPolynomial 7 4 := by
  have hh : rawCoordinate 7 7 4=rawCoordinate 7 4 7 := by
    rw [rawCoordinate_sparse 7 7 4 rawEntry_7_04_07 rawEntry_7_07_04_data,rawCoordinate_sparse 7 4 7 rawEntry_7_04_07 rawEntry_7_04_07_data]
  rw [hh,rawEntry_7_04_07_physical]
  exact rawStandardPolynomial_symm 4 7
def rawEntry_7_04_08 : SparseEntry := [(43,-108),(46,36)]
theorem rawEntry_7_04_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 8=sparseCoefficient rawEntry_7_04_08 r := by decide +kernel
theorem rawEntry_7_04_08_coordinates : sparsePolynomial 81 rawEntry_7_04_08=rawStandardCoordinates 4 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_08,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_08_physical : invariantSubst (rawCoordinate 7 4 8)=rawStandardPolynomial 4 8 := by
  rw [rawCoordinate_sparse 7 4 8 rawEntry_7_04_08 rawEntry_7_04_08_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_08)=_
  rw [rawEntry_7_04_08_coordinates]
  exact rawStandard_subst 4 8
theorem rawEntry_7_08_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 4=sparseCoefficient rawEntry_7_04_08 r := by decide +kernel
theorem rawEntry_7_08_04_physical : invariantSubst (rawCoordinate 7 8 4)=rawStandardPolynomial 8 4 := by
  have hh : rawCoordinate 7 8 4=rawCoordinate 7 4 8 := by
    rw [rawCoordinate_sparse 7 8 4 rawEntry_7_04_08 rawEntry_7_08_04_data,rawCoordinate_sparse 7 4 8 rawEntry_7_04_08 rawEntry_7_04_08_data]
  rw [hh,rawEntry_7_04_08_physical]
  exact rawStandardPolynomial_symm 4 8
def rawEntry_7_04_09 : SparseEntry := [(45,-108),(48,36)]
theorem rawEntry_7_04_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 9=sparseCoefficient rawEntry_7_04_09 r := by decide +kernel
theorem rawEntry_7_04_09_coordinates : sparsePolynomial 81 rawEntry_7_04_09=rawStandardCoordinates 4 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_09,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_09_physical : invariantSubst (rawCoordinate 7 4 9)=rawStandardPolynomial 4 9 := by
  rw [rawCoordinate_sparse 7 4 9 rawEntry_7_04_09 rawEntry_7_04_09_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_09)=_
  rw [rawEntry_7_04_09_coordinates]
  exact rawStandard_subst 4 9
theorem rawEntry_7_09_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 4=sparseCoefficient rawEntry_7_04_09 r := by decide +kernel
theorem rawEntry_7_09_04_physical : invariantSubst (rawCoordinate 7 9 4)=rawStandardPolynomial 9 4 := by
  have hh : rawCoordinate 7 9 4=rawCoordinate 7 4 9 := by
    rw [rawCoordinate_sparse 7 9 4 rawEntry_7_04_09 rawEntry_7_09_04_data,rawCoordinate_sparse 7 4 9 rawEntry_7_04_09 rawEntry_7_04_09_data]
  rw [hh,rawEntry_7_04_09_physical]
  exact rawStandardPolynomial_symm 4 9
def rawEntry_7_04_10 : SparseEntry := [(48,-108),(50,36)]
theorem rawEntry_7_04_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 10=sparseCoefficient rawEntry_7_04_10 r := by decide +kernel
theorem rawEntry_7_04_10_coordinates : sparsePolynomial 81 rawEntry_7_04_10=rawStandardCoordinates 4 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_10_physical : invariantSubst (rawCoordinate 7 4 10)=rawStandardPolynomial 4 10 := by
  rw [rawCoordinate_sparse 7 4 10 rawEntry_7_04_10 rawEntry_7_04_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_10)=_
  rw [rawEntry_7_04_10_coordinates]
  exact rawStandard_subst 4 10
theorem rawEntry_7_10_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 4=sparseCoefficient rawEntry_7_04_10 r := by decide +kernel
theorem rawEntry_7_10_04_physical : invariantSubst (rawCoordinate 7 10 4)=rawStandardPolynomial 10 4 := by
  have hh : rawCoordinate 7 10 4=rawCoordinate 7 4 10 := by
    rw [rawCoordinate_sparse 7 10 4 rawEntry_7_04_10 rawEntry_7_10_04_data,rawCoordinate_sparse 7 4 10 rawEntry_7_04_10 rawEntry_7_04_10_data]
  rw [hh,rawEntry_7_04_10_physical]
  exact rawStandardPolynomial_symm 4 10
def rawEntry_7_04_11 : SparseEntry := [(16,162),(18,-54),(20,12)]
theorem rawEntry_7_04_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 11=sparseCoefficient rawEntry_7_04_11 r := by decide +kernel
theorem rawEntry_7_04_11_coordinates : sparsePolynomial 81 rawEntry_7_04_11=rawStandardCoordinates 4 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_11_physical : invariantSubst (rawCoordinate 7 4 11)=rawStandardPolynomial 4 11 := by
  rw [rawCoordinate_sparse 7 4 11 rawEntry_7_04_11 rawEntry_7_04_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_11)=_
  rw [rawEntry_7_04_11_coordinates]
  exact rawStandard_subst 4 11
theorem rawEntry_7_11_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 4=sparseCoefficient rawEntry_7_04_11 r := by decide +kernel
theorem rawEntry_7_11_04_physical : invariantSubst (rawCoordinate 7 11 4)=rawStandardPolynomial 11 4 := by
  have hh : rawCoordinate 7 11 4=rawCoordinate 7 4 11 := by
    rw [rawCoordinate_sparse 7 11 4 rawEntry_7_04_11 rawEntry_7_11_04_data,rawCoordinate_sparse 7 4 11 rawEntry_7_04_11 rawEntry_7_04_11_data]
  rw [hh,rawEntry_7_04_11_physical]
  exact rawStandardPolynomial_symm 4 11
def rawEntry_7_04_12 : SparseEntry := [(24,162),(26,-54),(28,12)]
theorem rawEntry_7_04_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 12=sparseCoefficient rawEntry_7_04_12 r := by decide +kernel
theorem rawEntry_7_04_12_coordinates : sparsePolynomial 81 rawEntry_7_04_12=rawStandardCoordinates 4 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_12_physical : invariantSubst (rawCoordinate 7 4 12)=rawStandardPolynomial 4 12 := by
  rw [rawCoordinate_sparse 7 4 12 rawEntry_7_04_12 rawEntry_7_04_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_12)=_
  rw [rawEntry_7_04_12_coordinates]
  exact rawStandard_subst 4 12
theorem rawEntry_7_12_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 4=sparseCoefficient rawEntry_7_04_12 r := by decide +kernel
theorem rawEntry_7_12_04_physical : invariantSubst (rawCoordinate 7 12 4)=rawStandardPolynomial 12 4 := by
  have hh : rawCoordinate 7 12 4=rawCoordinate 7 4 12 := by
    rw [rawCoordinate_sparse 7 12 4 rawEntry_7_04_12 rawEntry_7_12_04_data,rawCoordinate_sparse 7 4 12 rawEntry_7_04_12 rawEntry_7_04_12_data]
  rw [hh,rawEntry_7_04_12_physical]
  exact rawStandardPolynomial_symm 4 12
def rawEntry_7_04_13 : SparseEntry := [(31,162),(33,-54),(36,12)]
theorem rawEntry_7_04_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 13=sparseCoefficient rawEntry_7_04_13 r := by decide +kernel
theorem rawEntry_7_04_13_coordinates : sparsePolynomial 81 rawEntry_7_04_13=rawStandardCoordinates 4 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_13_physical : invariantSubst (rawCoordinate 7 4 13)=rawStandardPolynomial 4 13 := by
  rw [rawCoordinate_sparse 7 4 13 rawEntry_7_04_13 rawEntry_7_04_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_13)=_
  rw [rawEntry_7_04_13_coordinates]
  exact rawStandard_subst 4 13
theorem rawEntry_7_13_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 4=sparseCoefficient rawEntry_7_04_13 r := by decide +kernel
theorem rawEntry_7_13_04_physical : invariantSubst (rawCoordinate 7 13 4)=rawStandardPolynomial 13 4 := by
  have hh : rawCoordinate 7 13 4=rawCoordinate 7 4 13 := by
    rw [rawCoordinate_sparse 7 13 4 rawEntry_7_04_13 rawEntry_7_13_04_data,rawCoordinate_sparse 7 4 13 rawEntry_7_04_13 rawEntry_7_04_13_data]
  rw [hh,rawEntry_7_04_13_physical]
  exact rawStandardPolynomial_symm 4 13
def rawEntry_7_04_14 : SparseEntry := [(34,162),(36,-54),(38,12)]
theorem rawEntry_7_04_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 14=sparseCoefficient rawEntry_7_04_14 r := by decide +kernel
theorem rawEntry_7_04_14_coordinates : sparsePolynomial 81 rawEntry_7_04_14=rawStandardCoordinates 4 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_14_physical : invariantSubst (rawCoordinate 7 4 14)=rawStandardPolynomial 4 14 := by
  rw [rawCoordinate_sparse 7 4 14 rawEntry_7_04_14 rawEntry_7_04_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_14)=_
  rw [rawEntry_7_04_14_coordinates]
  exact rawStandard_subst 4 14
theorem rawEntry_7_14_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 4=sparseCoefficient rawEntry_7_04_14 r := by decide +kernel
theorem rawEntry_7_14_04_physical : invariantSubst (rawCoordinate 7 14 4)=rawStandardPolynomial 14 4 := by
  have hh : rawCoordinate 7 14 4=rawCoordinate 7 4 14 := by
    rw [rawCoordinate_sparse 7 14 4 rawEntry_7_04_14 rawEntry_7_14_04_data,rawCoordinate_sparse 7 4 14 rawEntry_7_04_14 rawEntry_7_04_14_data]
  rw [hh,rawEntry_7_04_14_physical]
  exact rawStandardPolynomial_symm 4 14
def rawEntry_7_04_15 : SparseEntry := [(41,162),(43,-54),(46,12)]
theorem rawEntry_7_04_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 15=sparseCoefficient rawEntry_7_04_15 r := by decide +kernel
theorem rawEntry_7_04_15_coordinates : sparsePolynomial 81 rawEntry_7_04_15=rawStandardCoordinates 4 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_15_physical : invariantSubst (rawCoordinate 7 4 15)=rawStandardPolynomial 4 15 := by
  rw [rawCoordinate_sparse 7 4 15 rawEntry_7_04_15 rawEntry_7_04_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_15)=_
  rw [rawEntry_7_04_15_coordinates]
  exact rawStandard_subst 4 15
theorem rawEntry_7_15_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 4=sparseCoefficient rawEntry_7_04_15 r := by decide +kernel
theorem rawEntry_7_15_04_physical : invariantSubst (rawCoordinate 7 15 4)=rawStandardPolynomial 15 4 := by
  have hh : rawCoordinate 7 15 4=rawCoordinate 7 4 15 := by
    rw [rawCoordinate_sparse 7 15 4 rawEntry_7_04_15 rawEntry_7_15_04_data,rawCoordinate_sparse 7 4 15 rawEntry_7_04_15 rawEntry_7_04_15_data]
  rw [hh,rawEntry_7_04_15_physical]
  exact rawStandardPolynomial_symm 4 15
def rawEntry_7_04_16 : SparseEntry := [(43,162),(45,-54),(48,12)]
theorem rawEntry_7_04_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 16=sparseCoefficient rawEntry_7_04_16 r := by decide +kernel
theorem rawEntry_7_04_16_coordinates : sparsePolynomial 81 rawEntry_7_04_16=rawStandardCoordinates 4 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_16_physical : invariantSubst (rawCoordinate 7 4 16)=rawStandardPolynomial 4 16 := by
  rw [rawCoordinate_sparse 7 4 16 rawEntry_7_04_16 rawEntry_7_04_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_16)=_
  rw [rawEntry_7_04_16_coordinates]
  exact rawStandard_subst 4 16
theorem rawEntry_7_16_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 4=sparseCoefficient rawEntry_7_04_16 r := by decide +kernel
theorem rawEntry_7_16_04_physical : invariantSubst (rawCoordinate 7 16 4)=rawStandardPolynomial 16 4 := by
  have hh : rawCoordinate 7 16 4=rawCoordinate 7 4 16 := by
    rw [rawCoordinate_sparse 7 16 4 rawEntry_7_04_16 rawEntry_7_16_04_data,rawCoordinate_sparse 7 4 16 rawEntry_7_04_16 rawEntry_7_04_16_data]
  rw [hh,rawEntry_7_04_16_physical]
  exact rawStandardPolynomial_symm 4 16
def rawEntry_7_04_17 : SparseEntry := [(46,162),(48,-54),(50,12)]
theorem rawEntry_7_04_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 17=sparseCoefficient rawEntry_7_04_17 r := by decide +kernel
theorem rawEntry_7_04_17_coordinates : sparsePolynomial 81 rawEntry_7_04_17=rawStandardCoordinates 4 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_04_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_04_17_physical : invariantSubst (rawCoordinate 7 4 17)=rawStandardPolynomial 4 17 := by
  rw [rawCoordinate_sparse 7 4 17 rawEntry_7_04_17 rawEntry_7_04_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_04_17)=_
  rw [rawEntry_7_04_17_coordinates]
  exact rawStandard_subst 4 17
theorem rawEntry_7_17_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 4=sparseCoefficient rawEntry_7_04_17 r := by decide +kernel
theorem rawEntry_7_17_04_physical : invariantSubst (rawCoordinate 7 17 4)=rawStandardPolynomial 17 4 := by
  have hh : rawCoordinate 7 17 4=rawCoordinate 7 4 17 := by
    rw [rawCoordinate_sparse 7 17 4 rawEntry_7_04_17 rawEntry_7_17_04_data,rawCoordinate_sparse 7 4 17 rawEntry_7_04_17 rawEntry_7_04_17_data]
  rw [hh,rawEntry_7_04_17_physical]
  exact rawStandardPolynomial_symm 4 17
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries7_04 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_7_05_05 : SparseEntry := [(35,-108),(37,36)]
theorem rawEntry_7_05_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 5=sparseCoefficient rawEntry_7_05_05 r := by decide +kernel
theorem rawEntry_7_05_05_coordinates : sparsePolynomial 81 rawEntry_7_05_05=rawStandardCoordinates 5 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_05,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_05_physical : invariantSubst (rawCoordinate 7 5 5)=rawStandardPolynomial 5 5 := by
  rw [rawCoordinate_sparse 7 5 5 rawEntry_7_05_05 rawEntry_7_05_05_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_05)=_
  rw [rawEntry_7_05_05_coordinates]
  exact rawStandard_subst 5 5
def rawEntry_7_05_06 : SparseEntry := [(37,-108),(39,36)]
theorem rawEntry_7_05_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 6=sparseCoefficient rawEntry_7_05_06 r := by decide +kernel
theorem rawEntry_7_05_06_coordinates : sparsePolynomial 81 rawEntry_7_05_06=rawStandardCoordinates 5 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_06,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_06_physical : invariantSubst (rawCoordinate 7 5 6)=rawStandardPolynomial 5 6 := by
  rw [rawCoordinate_sparse 7 5 6 rawEntry_7_05_06 rawEntry_7_05_06_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_06)=_
  rw [rawEntry_7_05_06_coordinates]
  exact rawStandard_subst 5 6
theorem rawEntry_7_06_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 5=sparseCoefficient rawEntry_7_05_06 r := by decide +kernel
theorem rawEntry_7_06_05_physical : invariantSubst (rawCoordinate 7 6 5)=rawStandardPolynomial 6 5 := by
  have hh : rawCoordinate 7 6 5=rawCoordinate 7 5 6 := by
    rw [rawCoordinate_sparse 7 6 5 rawEntry_7_05_06 rawEntry_7_06_05_data,rawCoordinate_sparse 7 5 6 rawEntry_7_05_06 rawEntry_7_05_06_data]
  rw [hh,rawEntry_7_05_06_physical]
  exact rawStandardPolynomial_symm 5 6
def rawEntry_7_05_07 : SparseEntry := [(44,-108),(47,36)]
theorem rawEntry_7_05_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 7=sparseCoefficient rawEntry_7_05_07 r := by decide +kernel
theorem rawEntry_7_05_07_coordinates : sparsePolynomial 81 rawEntry_7_05_07=rawStandardCoordinates 5 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_07,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_07_physical : invariantSubst (rawCoordinate 7 5 7)=rawStandardPolynomial 5 7 := by
  rw [rawCoordinate_sparse 7 5 7 rawEntry_7_05_07 rawEntry_7_05_07_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_07)=_
  rw [rawEntry_7_05_07_coordinates]
  exact rawStandard_subst 5 7
theorem rawEntry_7_07_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 5=sparseCoefficient rawEntry_7_05_07 r := by decide +kernel
theorem rawEntry_7_07_05_physical : invariantSubst (rawCoordinate 7 7 5)=rawStandardPolynomial 7 5 := by
  have hh : rawCoordinate 7 7 5=rawCoordinate 7 5 7 := by
    rw [rawCoordinate_sparse 7 7 5 rawEntry_7_05_07 rawEntry_7_07_05_data,rawCoordinate_sparse 7 5 7 rawEntry_7_05_07 rawEntry_7_05_07_data]
  rw [hh,rawEntry_7_05_07_physical]
  exact rawStandardPolynomial_symm 5 7
def rawEntry_7_05_08 : SparseEntry := [(45,-108),(48,36)]
theorem rawEntry_7_05_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 8=sparseCoefficient rawEntry_7_05_08 r := by decide +kernel
theorem rawEntry_7_05_08_coordinates : sparsePolynomial 81 rawEntry_7_05_08=rawStandardCoordinates 5 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_08,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_08_physical : invariantSubst (rawCoordinate 7 5 8)=rawStandardPolynomial 5 8 := by
  rw [rawCoordinate_sparse 7 5 8 rawEntry_7_05_08 rawEntry_7_05_08_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_08)=_
  rw [rawEntry_7_05_08_coordinates]
  exact rawStandard_subst 5 8
theorem rawEntry_7_08_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 5=sparseCoefficient rawEntry_7_05_08 r := by decide +kernel
theorem rawEntry_7_08_05_physical : invariantSubst (rawCoordinate 7 8 5)=rawStandardPolynomial 8 5 := by
  have hh : rawCoordinate 7 8 5=rawCoordinate 7 5 8 := by
    rw [rawCoordinate_sparse 7 8 5 rawEntry_7_05_08 rawEntry_7_08_05_data,rawCoordinate_sparse 7 5 8 rawEntry_7_05_08 rawEntry_7_05_08_data]
  rw [hh,rawEntry_7_05_08_physical]
  exact rawStandardPolynomial_symm 5 8
def rawEntry_7_05_09 : SparseEntry := [(47,-108),(49,36)]
theorem rawEntry_7_05_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 9=sparseCoefficient rawEntry_7_05_09 r := by decide +kernel
theorem rawEntry_7_05_09_coordinates : sparsePolynomial 81 rawEntry_7_05_09=rawStandardCoordinates 5 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_09,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_09_physical : invariantSubst (rawCoordinate 7 5 9)=rawStandardPolynomial 5 9 := by
  rw [rawCoordinate_sparse 7 5 9 rawEntry_7_05_09 rawEntry_7_05_09_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_09)=_
  rw [rawEntry_7_05_09_coordinates]
  exact rawStandard_subst 5 9
theorem rawEntry_7_09_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 5=sparseCoefficient rawEntry_7_05_09 r := by decide +kernel
theorem rawEntry_7_09_05_physical : invariantSubst (rawCoordinate 7 9 5)=rawStandardPolynomial 9 5 := by
  have hh : rawCoordinate 7 9 5=rawCoordinate 7 5 9 := by
    rw [rawCoordinate_sparse 7 9 5 rawEntry_7_05_09 rawEntry_7_09_05_data,rawCoordinate_sparse 7 5 9 rawEntry_7_05_09 rawEntry_7_05_09_data]
  rw [hh,rawEntry_7_05_09_physical]
  exact rawStandardPolynomial_symm 5 9
def rawEntry_7_05_10 : SparseEntry := [(49,-108),(51,36)]
theorem rawEntry_7_05_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 10=sparseCoefficient rawEntry_7_05_10 r := by decide +kernel
theorem rawEntry_7_05_10_coordinates : sparsePolynomial 81 rawEntry_7_05_10=rawStandardCoordinates 5 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_10_physical : invariantSubst (rawCoordinate 7 5 10)=rawStandardPolynomial 5 10 := by
  rw [rawCoordinate_sparse 7 5 10 rawEntry_7_05_10 rawEntry_7_05_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_10)=_
  rw [rawEntry_7_05_10_coordinates]
  exact rawStandard_subst 5 10
theorem rawEntry_7_10_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 5=sparseCoefficient rawEntry_7_05_10 r := by decide +kernel
theorem rawEntry_7_10_05_physical : invariantSubst (rawCoordinate 7 10 5)=rawStandardPolynomial 10 5 := by
  have hh : rawCoordinate 7 10 5=rawCoordinate 7 5 10 := by
    rw [rawCoordinate_sparse 7 10 5 rawEntry_7_05_10 rawEntry_7_10_05_data,rawCoordinate_sparse 7 5 10 rawEntry_7_05_10 rawEntry_7_05_10_data]
  rw [hh,rawEntry_7_05_10_physical]
  exact rawStandardPolynomial_symm 5 10
def rawEntry_7_05_11 : SparseEntry := [(18,162),(19,-54),(21,12)]
theorem rawEntry_7_05_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 11=sparseCoefficient rawEntry_7_05_11 r := by decide +kernel
theorem rawEntry_7_05_11_coordinates : sparsePolynomial 81 rawEntry_7_05_11=rawStandardCoordinates 5 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_11_physical : invariantSubst (rawCoordinate 7 5 11)=rawStandardPolynomial 5 11 := by
  rw [rawCoordinate_sparse 7 5 11 rawEntry_7_05_11 rawEntry_7_05_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_11)=_
  rw [rawEntry_7_05_11_coordinates]
  exact rawStandard_subst 5 11
theorem rawEntry_7_11_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 5=sparseCoefficient rawEntry_7_05_11 r := by decide +kernel
theorem rawEntry_7_11_05_physical : invariantSubst (rawCoordinate 7 11 5)=rawStandardPolynomial 11 5 := by
  have hh : rawCoordinate 7 11 5=rawCoordinate 7 5 11 := by
    rw [rawCoordinate_sparse 7 11 5 rawEntry_7_05_11 rawEntry_7_11_05_data,rawCoordinate_sparse 7 5 11 rawEntry_7_05_11 rawEntry_7_05_11_data]
  rw [hh,rawEntry_7_05_11_physical]
  exact rawStandardPolynomial_symm 5 11
def rawEntry_7_05_12 : SparseEntry := [(26,162),(27,-54),(29,12)]
theorem rawEntry_7_05_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 12=sparseCoefficient rawEntry_7_05_12 r := by decide +kernel
theorem rawEntry_7_05_12_coordinates : sparsePolynomial 81 rawEntry_7_05_12=rawStandardCoordinates 5 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_12_physical : invariantSubst (rawCoordinate 7 5 12)=rawStandardPolynomial 5 12 := by
  rw [rawCoordinate_sparse 7 5 12 rawEntry_7_05_12 rawEntry_7_05_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_12)=_
  rw [rawEntry_7_05_12_coordinates]
  exact rawStandard_subst 5 12
theorem rawEntry_7_12_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 5=sparseCoefficient rawEntry_7_05_12 r := by decide +kernel
theorem rawEntry_7_12_05_physical : invariantSubst (rawCoordinate 7 12 5)=rawStandardPolynomial 12 5 := by
  have hh : rawCoordinate 7 12 5=rawCoordinate 7 5 12 := by
    rw [rawCoordinate_sparse 7 12 5 rawEntry_7_05_12 rawEntry_7_12_05_data,rawCoordinate_sparse 7 5 12 rawEntry_7_05_12 rawEntry_7_05_12_data]
  rw [hh,rawEntry_7_05_12_physical]
  exact rawStandardPolynomial_symm 5 12
def rawEntry_7_05_13 : SparseEntry := [(33,162),(35,-54),(37,12)]
theorem rawEntry_7_05_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 13=sparseCoefficient rawEntry_7_05_13 r := by decide +kernel
theorem rawEntry_7_05_13_coordinates : sparsePolynomial 81 rawEntry_7_05_13=rawStandardCoordinates 5 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_13_physical : invariantSubst (rawCoordinate 7 5 13)=rawStandardPolynomial 5 13 := by
  rw [rawCoordinate_sparse 7 5 13 rawEntry_7_05_13 rawEntry_7_05_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_13)=_
  rw [rawEntry_7_05_13_coordinates]
  exact rawStandard_subst 5 13
theorem rawEntry_7_13_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 5=sparseCoefficient rawEntry_7_05_13 r := by decide +kernel
theorem rawEntry_7_13_05_physical : invariantSubst (rawCoordinate 7 13 5)=rawStandardPolynomial 13 5 := by
  have hh : rawCoordinate 7 13 5=rawCoordinate 7 5 13 := by
    rw [rawCoordinate_sparse 7 13 5 rawEntry_7_05_13 rawEntry_7_13_05_data,rawCoordinate_sparse 7 5 13 rawEntry_7_05_13 rawEntry_7_05_13_data]
  rw [hh,rawEntry_7_05_13_physical]
  exact rawStandardPolynomial_symm 5 13
def rawEntry_7_05_14 : SparseEntry := [(36,162),(37,-54),(39,12)]
theorem rawEntry_7_05_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 14=sparseCoefficient rawEntry_7_05_14 r := by decide +kernel
theorem rawEntry_7_05_14_coordinates : sparsePolynomial 81 rawEntry_7_05_14=rawStandardCoordinates 5 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_14_physical : invariantSubst (rawCoordinate 7 5 14)=rawStandardPolynomial 5 14 := by
  rw [rawCoordinate_sparse 7 5 14 rawEntry_7_05_14 rawEntry_7_05_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_14)=_
  rw [rawEntry_7_05_14_coordinates]
  exact rawStandard_subst 5 14
theorem rawEntry_7_14_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 5=sparseCoefficient rawEntry_7_05_14 r := by decide +kernel
theorem rawEntry_7_14_05_physical : invariantSubst (rawCoordinate 7 14 5)=rawStandardPolynomial 14 5 := by
  have hh : rawCoordinate 7 14 5=rawCoordinate 7 5 14 := by
    rw [rawCoordinate_sparse 7 14 5 rawEntry_7_05_14 rawEntry_7_14_05_data,rawCoordinate_sparse 7 5 14 rawEntry_7_05_14 rawEntry_7_05_14_data]
  rw [hh,rawEntry_7_05_14_physical]
  exact rawStandardPolynomial_symm 5 14
def rawEntry_7_05_15 : SparseEntry := [(43,162),(45,-54),(48,12)]
theorem rawEntry_7_05_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 15=sparseCoefficient rawEntry_7_05_15 r := by decide +kernel
theorem rawEntry_7_05_15_coordinates : sparsePolynomial 81 rawEntry_7_05_15=rawStandardCoordinates 5 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_15_physical : invariantSubst (rawCoordinate 7 5 15)=rawStandardPolynomial 5 15 := by
  rw [rawCoordinate_sparse 7 5 15 rawEntry_7_05_15 rawEntry_7_05_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_15)=_
  rw [rawEntry_7_05_15_coordinates]
  exact rawStandard_subst 5 15
theorem rawEntry_7_15_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 5=sparseCoefficient rawEntry_7_05_15 r := by decide +kernel
theorem rawEntry_7_15_05_physical : invariantSubst (rawCoordinate 7 15 5)=rawStandardPolynomial 15 5 := by
  have hh : rawCoordinate 7 15 5=rawCoordinate 7 5 15 := by
    rw [rawCoordinate_sparse 7 15 5 rawEntry_7_05_15 rawEntry_7_15_05_data,rawCoordinate_sparse 7 5 15 rawEntry_7_05_15 rawEntry_7_05_15_data]
  rw [hh,rawEntry_7_05_15_physical]
  exact rawStandardPolynomial_symm 5 15
def rawEntry_7_05_16 : SparseEntry := [(45,162),(47,-54),(49,12)]
theorem rawEntry_7_05_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 16=sparseCoefficient rawEntry_7_05_16 r := by decide +kernel
theorem rawEntry_7_05_16_coordinates : sparsePolynomial 81 rawEntry_7_05_16=rawStandardCoordinates 5 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_16_physical : invariantSubst (rawCoordinate 7 5 16)=rawStandardPolynomial 5 16 := by
  rw [rawCoordinate_sparse 7 5 16 rawEntry_7_05_16 rawEntry_7_05_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_16)=_
  rw [rawEntry_7_05_16_coordinates]
  exact rawStandard_subst 5 16
theorem rawEntry_7_16_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 5=sparseCoefficient rawEntry_7_05_16 r := by decide +kernel
theorem rawEntry_7_16_05_physical : invariantSubst (rawCoordinate 7 16 5)=rawStandardPolynomial 16 5 := by
  have hh : rawCoordinate 7 16 5=rawCoordinate 7 5 16 := by
    rw [rawCoordinate_sparse 7 16 5 rawEntry_7_05_16 rawEntry_7_16_05_data,rawCoordinate_sparse 7 5 16 rawEntry_7_05_16 rawEntry_7_05_16_data]
  rw [hh,rawEntry_7_05_16_physical]
  exact rawStandardPolynomial_symm 5 16
def rawEntry_7_05_17 : SparseEntry := [(48,162),(49,-54),(51,12)]
theorem rawEntry_7_05_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 17=sparseCoefficient rawEntry_7_05_17 r := by decide +kernel
theorem rawEntry_7_05_17_coordinates : sparsePolynomial 81 rawEntry_7_05_17=rawStandardCoordinates 5 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_05_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_05_17_physical : invariantSubst (rawCoordinate 7 5 17)=rawStandardPolynomial 5 17 := by
  rw [rawCoordinate_sparse 7 5 17 rawEntry_7_05_17 rawEntry_7_05_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_05_17)=_
  rw [rawEntry_7_05_17_coordinates]
  exact rawStandard_subst 5 17
theorem rawEntry_7_17_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 5=sparseCoefficient rawEntry_7_05_17 r := by decide +kernel
theorem rawEntry_7_17_05_physical : invariantSubst (rawCoordinate 7 17 5)=rawStandardPolynomial 17 5 := by
  have hh : rawCoordinate 7 17 5=rawCoordinate 7 5 17 := by
    rw [rawCoordinate_sparse 7 17 5 rawEntry_7_05_17 rawEntry_7_17_05_data,rawCoordinate_sparse 7 5 17 rawEntry_7_05_17 rawEntry_7_05_17_data]
  rw [hh,rawEntry_7_05_17_physical]
  exact rawStandardPolynomial_symm 5 17
def rawEntry_7_06_06 : SparseEntry := [(39,-108),(40,36)]
theorem rawEntry_7_06_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 6=sparseCoefficient rawEntry_7_06_06 r := by decide +kernel
theorem rawEntry_7_06_06_coordinates : sparsePolynomial 81 rawEntry_7_06_06=rawStandardCoordinates 6 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_06,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_06_physical : invariantSubst (rawCoordinate 7 6 6)=rawStandardPolynomial 6 6 := by
  rw [rawCoordinate_sparse 7 6 6 rawEntry_7_06_06 rawEntry_7_06_06_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_06)=_
  rw [rawEntry_7_06_06_coordinates]
  exact rawStandard_subst 6 6
def rawEntry_7_06_07 : SparseEntry := [(47,-108),(49,36)]
theorem rawEntry_7_06_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 7=sparseCoefficient rawEntry_7_06_07 r := by decide +kernel
theorem rawEntry_7_06_07_coordinates : sparsePolynomial 81 rawEntry_7_06_07=rawStandardCoordinates 6 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_07,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_07_physical : invariantSubst (rawCoordinate 7 6 7)=rawStandardPolynomial 6 7 := by
  rw [rawCoordinate_sparse 7 6 7 rawEntry_7_06_07 rawEntry_7_06_07_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_07)=_
  rw [rawEntry_7_06_07_coordinates]
  exact rawStandard_subst 6 7
theorem rawEntry_7_07_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 6=sparseCoefficient rawEntry_7_06_07 r := by decide +kernel
theorem rawEntry_7_07_06_physical : invariantSubst (rawCoordinate 7 7 6)=rawStandardPolynomial 7 6 := by
  have hh : rawCoordinate 7 7 6=rawCoordinate 7 6 7 := by
    rw [rawCoordinate_sparse 7 7 6 rawEntry_7_06_07 rawEntry_7_07_06_data,rawCoordinate_sparse 7 6 7 rawEntry_7_06_07 rawEntry_7_06_07_data]
  rw [hh,rawEntry_7_06_07_physical]
  exact rawStandardPolynomial_symm 6 7
def rawEntry_7_06_08 : SparseEntry := [(48,-108),(50,36)]
theorem rawEntry_7_06_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 8=sparseCoefficient rawEntry_7_06_08 r := by decide +kernel
theorem rawEntry_7_06_08_coordinates : sparsePolynomial 81 rawEntry_7_06_08=rawStandardCoordinates 6 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_08,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_08_physical : invariantSubst (rawCoordinate 7 6 8)=rawStandardPolynomial 6 8 := by
  rw [rawCoordinate_sparse 7 6 8 rawEntry_7_06_08 rawEntry_7_06_08_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_08)=_
  rw [rawEntry_7_06_08_coordinates]
  exact rawStandard_subst 6 8
theorem rawEntry_7_08_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 6=sparseCoefficient rawEntry_7_06_08 r := by decide +kernel
theorem rawEntry_7_08_06_physical : invariantSubst (rawCoordinate 7 8 6)=rawStandardPolynomial 8 6 := by
  have hh : rawCoordinate 7 8 6=rawCoordinate 7 6 8 := by
    rw [rawCoordinate_sparse 7 8 6 rawEntry_7_06_08 rawEntry_7_08_06_data,rawCoordinate_sparse 7 6 8 rawEntry_7_06_08 rawEntry_7_06_08_data]
  rw [hh,rawEntry_7_06_08_physical]
  exact rawStandardPolynomial_symm 6 8
def rawEntry_7_06_09 : SparseEntry := [(49,-108),(51,36)]
theorem rawEntry_7_06_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 9=sparseCoefficient rawEntry_7_06_09 r := by decide +kernel
theorem rawEntry_7_06_09_coordinates : sparsePolynomial 81 rawEntry_7_06_09=rawStandardCoordinates 6 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_09,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_09_physical : invariantSubst (rawCoordinate 7 6 9)=rawStandardPolynomial 6 9 := by
  rw [rawCoordinate_sparse 7 6 9 rawEntry_7_06_09 rawEntry_7_06_09_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_09)=_
  rw [rawEntry_7_06_09_coordinates]
  exact rawStandard_subst 6 9
theorem rawEntry_7_09_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 6=sparseCoefficient rawEntry_7_06_09 r := by decide +kernel
theorem rawEntry_7_09_06_physical : invariantSubst (rawCoordinate 7 9 6)=rawStandardPolynomial 9 6 := by
  have hh : rawCoordinate 7 9 6=rawCoordinate 7 6 9 := by
    rw [rawCoordinate_sparse 7 9 6 rawEntry_7_06_09 rawEntry_7_09_06_data,rawCoordinate_sparse 7 6 9 rawEntry_7_06_09 rawEntry_7_06_09_data]
  rw [hh,rawEntry_7_06_09_physical]
  exact rawStandardPolynomial_symm 6 9
def rawEntry_7_06_10 : SparseEntry := [(51,-108),(52,36)]
theorem rawEntry_7_06_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 10=sparseCoefficient rawEntry_7_06_10 r := by decide +kernel
theorem rawEntry_7_06_10_coordinates : sparsePolynomial 81 rawEntry_7_06_10=rawStandardCoordinates 6 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_10_physical : invariantSubst (rawCoordinate 7 6 10)=rawStandardPolynomial 6 10 := by
  rw [rawCoordinate_sparse 7 6 10 rawEntry_7_06_10 rawEntry_7_06_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_10)=_
  rw [rawEntry_7_06_10_coordinates]
  exact rawStandard_subst 6 10
theorem rawEntry_7_10_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 6=sparseCoefficient rawEntry_7_06_10 r := by decide +kernel
theorem rawEntry_7_10_06_physical : invariantSubst (rawCoordinate 7 10 6)=rawStandardPolynomial 10 6 := by
  have hh : rawCoordinate 7 10 6=rawCoordinate 7 6 10 := by
    rw [rawCoordinate_sparse 7 10 6 rawEntry_7_06_10 rawEntry_7_10_06_data,rawCoordinate_sparse 7 6 10 rawEntry_7_06_10 rawEntry_7_06_10_data]
  rw [hh,rawEntry_7_06_10_physical]
  exact rawStandardPolynomial_symm 6 10
def rawEntry_7_06_11 : SparseEntry := [(20,162),(21,-54),(22,12)]
theorem rawEntry_7_06_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 11=sparseCoefficient rawEntry_7_06_11 r := by decide +kernel
theorem rawEntry_7_06_11_coordinates : sparsePolynomial 81 rawEntry_7_06_11=rawStandardCoordinates 6 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_11_physical : invariantSubst (rawCoordinate 7 6 11)=rawStandardPolynomial 6 11 := by
  rw [rawCoordinate_sparse 7 6 11 rawEntry_7_06_11 rawEntry_7_06_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_11)=_
  rw [rawEntry_7_06_11_coordinates]
  exact rawStandard_subst 6 11
theorem rawEntry_7_11_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 6=sparseCoefficient rawEntry_7_06_11 r := by decide +kernel
theorem rawEntry_7_11_06_physical : invariantSubst (rawCoordinate 7 11 6)=rawStandardPolynomial 11 6 := by
  have hh : rawCoordinate 7 11 6=rawCoordinate 7 6 11 := by
    rw [rawCoordinate_sparse 7 11 6 rawEntry_7_06_11 rawEntry_7_11_06_data,rawCoordinate_sparse 7 6 11 rawEntry_7_06_11 rawEntry_7_06_11_data]
  rw [hh,rawEntry_7_06_11_physical]
  exact rawStandardPolynomial_symm 6 11
def rawEntry_7_06_12 : SparseEntry := [(28,162),(29,-54),(30,12)]
theorem rawEntry_7_06_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 12=sparseCoefficient rawEntry_7_06_12 r := by decide +kernel
theorem rawEntry_7_06_12_coordinates : sparsePolynomial 81 rawEntry_7_06_12=rawStandardCoordinates 6 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_12_physical : invariantSubst (rawCoordinate 7 6 12)=rawStandardPolynomial 6 12 := by
  rw [rawCoordinate_sparse 7 6 12 rawEntry_7_06_12 rawEntry_7_06_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_12)=_
  rw [rawEntry_7_06_12_coordinates]
  exact rawStandard_subst 6 12
theorem rawEntry_7_12_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 6=sparseCoefficient rawEntry_7_06_12 r := by decide +kernel
theorem rawEntry_7_12_06_physical : invariantSubst (rawCoordinate 7 12 6)=rawStandardPolynomial 12 6 := by
  have hh : rawCoordinate 7 12 6=rawCoordinate 7 6 12 := by
    rw [rawCoordinate_sparse 7 12 6 rawEntry_7_06_12 rawEntry_7_12_06_data,rawCoordinate_sparse 7 6 12 rawEntry_7_06_12 rawEntry_7_06_12_data]
  rw [hh,rawEntry_7_06_12_physical]
  exact rawStandardPolynomial_symm 6 12
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries7_05 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_7_06_13 : SparseEntry := [(36,162),(37,-54),(39,12)]
theorem rawEntry_7_06_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 13=sparseCoefficient rawEntry_7_06_13 r := by decide +kernel
theorem rawEntry_7_06_13_coordinates : sparsePolynomial 81 rawEntry_7_06_13=rawStandardCoordinates 6 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_13_physical : invariantSubst (rawCoordinate 7 6 13)=rawStandardPolynomial 6 13 := by
  rw [rawCoordinate_sparse 7 6 13 rawEntry_7_06_13 rawEntry_7_06_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_13)=_
  rw [rawEntry_7_06_13_coordinates]
  exact rawStandard_subst 6 13
theorem rawEntry_7_13_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 6=sparseCoefficient rawEntry_7_06_13 r := by decide +kernel
theorem rawEntry_7_13_06_physical : invariantSubst (rawCoordinate 7 13 6)=rawStandardPolynomial 13 6 := by
  have hh : rawCoordinate 7 13 6=rawCoordinate 7 6 13 := by
    rw [rawCoordinate_sparse 7 13 6 rawEntry_7_06_13 rawEntry_7_13_06_data,rawCoordinate_sparse 7 6 13 rawEntry_7_06_13 rawEntry_7_06_13_data]
  rw [hh,rawEntry_7_06_13_physical]
  exact rawStandardPolynomial_symm 6 13
def rawEntry_7_06_14 : SparseEntry := [(38,162),(39,-54),(40,12)]
theorem rawEntry_7_06_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 14=sparseCoefficient rawEntry_7_06_14 r := by decide +kernel
theorem rawEntry_7_06_14_coordinates : sparsePolynomial 81 rawEntry_7_06_14=rawStandardCoordinates 6 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_14_physical : invariantSubst (rawCoordinate 7 6 14)=rawStandardPolynomial 6 14 := by
  rw [rawCoordinate_sparse 7 6 14 rawEntry_7_06_14 rawEntry_7_06_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_14)=_
  rw [rawEntry_7_06_14_coordinates]
  exact rawStandard_subst 6 14
theorem rawEntry_7_14_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 6=sparseCoefficient rawEntry_7_06_14 r := by decide +kernel
theorem rawEntry_7_14_06_physical : invariantSubst (rawCoordinate 7 14 6)=rawStandardPolynomial 14 6 := by
  have hh : rawCoordinate 7 14 6=rawCoordinate 7 6 14 := by
    rw [rawCoordinate_sparse 7 14 6 rawEntry_7_06_14 rawEntry_7_14_06_data,rawCoordinate_sparse 7 6 14 rawEntry_7_06_14 rawEntry_7_06_14_data]
  rw [hh,rawEntry_7_06_14_physical]
  exact rawStandardPolynomial_symm 6 14
def rawEntry_7_06_15 : SparseEntry := [(46,162),(48,-54),(50,12)]
theorem rawEntry_7_06_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 15=sparseCoefficient rawEntry_7_06_15 r := by decide +kernel
theorem rawEntry_7_06_15_coordinates : sparsePolynomial 81 rawEntry_7_06_15=rawStandardCoordinates 6 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_15_physical : invariantSubst (rawCoordinate 7 6 15)=rawStandardPolynomial 6 15 := by
  rw [rawCoordinate_sparse 7 6 15 rawEntry_7_06_15 rawEntry_7_06_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_15)=_
  rw [rawEntry_7_06_15_coordinates]
  exact rawStandard_subst 6 15
theorem rawEntry_7_15_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 6=sparseCoefficient rawEntry_7_06_15 r := by decide +kernel
theorem rawEntry_7_15_06_physical : invariantSubst (rawCoordinate 7 15 6)=rawStandardPolynomial 15 6 := by
  have hh : rawCoordinate 7 15 6=rawCoordinate 7 6 15 := by
    rw [rawCoordinate_sparse 7 15 6 rawEntry_7_06_15 rawEntry_7_15_06_data,rawCoordinate_sparse 7 6 15 rawEntry_7_06_15 rawEntry_7_06_15_data]
  rw [hh,rawEntry_7_06_15_physical]
  exact rawStandardPolynomial_symm 6 15
def rawEntry_7_06_16 : SparseEntry := [(48,162),(49,-54),(51,12)]
theorem rawEntry_7_06_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 16=sparseCoefficient rawEntry_7_06_16 r := by decide +kernel
theorem rawEntry_7_06_16_coordinates : sparsePolynomial 81 rawEntry_7_06_16=rawStandardCoordinates 6 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_16_physical : invariantSubst (rawCoordinate 7 6 16)=rawStandardPolynomial 6 16 := by
  rw [rawCoordinate_sparse 7 6 16 rawEntry_7_06_16 rawEntry_7_06_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_16)=_
  rw [rawEntry_7_06_16_coordinates]
  exact rawStandard_subst 6 16
theorem rawEntry_7_16_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 6=sparseCoefficient rawEntry_7_06_16 r := by decide +kernel
theorem rawEntry_7_16_06_physical : invariantSubst (rawCoordinate 7 16 6)=rawStandardPolynomial 16 6 := by
  have hh : rawCoordinate 7 16 6=rawCoordinate 7 6 16 := by
    rw [rawCoordinate_sparse 7 16 6 rawEntry_7_06_16 rawEntry_7_16_06_data,rawCoordinate_sparse 7 6 16 rawEntry_7_06_16 rawEntry_7_06_16_data]
  rw [hh,rawEntry_7_06_16_physical]
  exact rawStandardPolynomial_symm 6 16
def rawEntry_7_06_17 : SparseEntry := [(50,162),(51,-54),(52,12)]
theorem rawEntry_7_06_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 17=sparseCoefficient rawEntry_7_06_17 r := by decide +kernel
theorem rawEntry_7_06_17_coordinates : sparsePolynomial 81 rawEntry_7_06_17=rawStandardCoordinates 6 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_06_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_06_17_physical : invariantSubst (rawCoordinate 7 6 17)=rawStandardPolynomial 6 17 := by
  rw [rawCoordinate_sparse 7 6 17 rawEntry_7_06_17 rawEntry_7_06_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_06_17)=_
  rw [rawEntry_7_06_17_coordinates]
  exact rawStandard_subst 6 17
theorem rawEntry_7_17_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 6=sparseCoefficient rawEntry_7_06_17 r := by decide +kernel
theorem rawEntry_7_17_06_physical : invariantSubst (rawCoordinate 7 17 6)=rawStandardPolynomial 17 6 := by
  have hh : rawCoordinate 7 17 6=rawCoordinate 7 6 17 := by
    rw [rawCoordinate_sparse 7 17 6 rawEntry_7_06_17 rawEntry_7_17_06_data,rawCoordinate_sparse 7 6 17 rawEntry_7_06_17 rawEntry_7_06_17_data]
  rw [hh,rawEntry_7_06_17_physical]
  exact rawStandardPolynomial_symm 6 17
def rawEntry_7_07_07 : SparseEntry := [(54,-108),(58,36)]
theorem rawEntry_7_07_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 7=sparseCoefficient rawEntry_7_07_07 r := by decide +kernel
theorem rawEntry_7_07_07_coordinates : sparsePolynomial 81 rawEntry_7_07_07=rawStandardCoordinates 7 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_07,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_07_physical : invariantSubst (rawCoordinate 7 7 7)=rawStandardPolynomial 7 7 := by
  rw [rawCoordinate_sparse 7 7 7 rawEntry_7_07_07 rawEntry_7_07_07_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_07)=_
  rw [rawEntry_7_07_07_coordinates]
  exact rawStandard_subst 7 7
def rawEntry_7_07_08 : SparseEntry := [(56,-108),(59,36)]
theorem rawEntry_7_07_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 8=sparseCoefficient rawEntry_7_07_08 r := by decide +kernel
theorem rawEntry_7_07_08_coordinates : sparsePolynomial 81 rawEntry_7_07_08=rawStandardCoordinates 7 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_08,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_08_physical : invariantSubst (rawCoordinate 7 7 8)=rawStandardPolynomial 7 8 := by
  rw [rawCoordinate_sparse 7 7 8 rawEntry_7_07_08 rawEntry_7_07_08_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_08)=_
  rw [rawEntry_7_07_08_coordinates]
  exact rawStandard_subst 7 8
theorem rawEntry_7_08_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 7=sparseCoefficient rawEntry_7_07_08 r := by decide +kernel
theorem rawEntry_7_08_07_physical : invariantSubst (rawCoordinate 7 8 7)=rawStandardPolynomial 8 7 := by
  have hh : rawCoordinate 7 8 7=rawCoordinate 7 7 8 := by
    rw [rawCoordinate_sparse 7 8 7 rawEntry_7_07_08 rawEntry_7_08_07_data,rawCoordinate_sparse 7 7 8 rawEntry_7_07_08 rawEntry_7_07_08_data]
  rw [hh,rawEntry_7_07_08_physical]
  exact rawStandardPolynomial_symm 7 8
def rawEntry_7_07_09 : SparseEntry := [(58,-108),(61,36)]
theorem rawEntry_7_07_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 9=sparseCoefficient rawEntry_7_07_09 r := by decide +kernel
theorem rawEntry_7_07_09_coordinates : sparsePolynomial 81 rawEntry_7_07_09=rawStandardCoordinates 7 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_09,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_09_physical : invariantSubst (rawCoordinate 7 7 9)=rawStandardPolynomial 7 9 := by
  rw [rawCoordinate_sparse 7 7 9 rawEntry_7_07_09 rawEntry_7_07_09_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_09)=_
  rw [rawEntry_7_07_09_coordinates]
  exact rawStandard_subst 7 9
theorem rawEntry_7_09_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 7=sparseCoefficient rawEntry_7_07_09 r := by decide +kernel
theorem rawEntry_7_09_07_physical : invariantSubst (rawCoordinate 7 9 7)=rawStandardPolynomial 9 7 := by
  have hh : rawCoordinate 7 9 7=rawCoordinate 7 7 9 := by
    rw [rawCoordinate_sparse 7 9 7 rawEntry_7_07_09 rawEntry_7_09_07_data,rawCoordinate_sparse 7 7 9 rawEntry_7_07_09 rawEntry_7_07_09_data]
  rw [hh,rawEntry_7_07_09_physical]
  exact rawStandardPolynomial_symm 7 9
def rawEntry_7_07_10 : SparseEntry := [(61,-108),(63,36)]
theorem rawEntry_7_07_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 10=sparseCoefficient rawEntry_7_07_10 r := by decide +kernel
theorem rawEntry_7_07_10_coordinates : sparsePolynomial 81 rawEntry_7_07_10=rawStandardCoordinates 7 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_10_physical : invariantSubst (rawCoordinate 7 7 10)=rawStandardPolynomial 7 10 := by
  rw [rawCoordinate_sparse 7 7 10 rawEntry_7_07_10 rawEntry_7_07_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_10)=_
  rw [rawEntry_7_07_10_coordinates]
  exact rawStandard_subst 7 10
theorem rawEntry_7_10_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 7=sparseCoefficient rawEntry_7_07_10 r := by decide +kernel
theorem rawEntry_7_10_07_physical : invariantSubst (rawCoordinate 7 10 7)=rawStandardPolynomial 10 7 := by
  have hh : rawCoordinate 7 10 7=rawCoordinate 7 7 10 := by
    rw [rawCoordinate_sparse 7 10 7 rawEntry_7_07_10 rawEntry_7_10_07_data,rawCoordinate_sparse 7 7 10 rawEntry_7_07_10 rawEntry_7_07_10_data]
  rw [hh,rawEntry_7_07_10_physical]
  exact rawStandardPolynomial_symm 7 10
def rawEntry_7_07_11 : SparseEntry := [(23,162),(25,-54),(27,12)]
theorem rawEntry_7_07_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 11=sparseCoefficient rawEntry_7_07_11 r := by decide +kernel
theorem rawEntry_7_07_11_coordinates : sparsePolynomial 81 rawEntry_7_07_11=rawStandardCoordinates 7 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_11_physical : invariantSubst (rawCoordinate 7 7 11)=rawStandardPolynomial 7 11 := by
  rw [rawCoordinate_sparse 7 7 11 rawEntry_7_07_11 rawEntry_7_07_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_11)=_
  rw [rawEntry_7_07_11_coordinates]
  exact rawStandard_subst 7 11
theorem rawEntry_7_11_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 7=sparseCoefficient rawEntry_7_07_11 r := by decide +kernel
theorem rawEntry_7_11_07_physical : invariantSubst (rawCoordinate 7 11 7)=rawStandardPolynomial 11 7 := by
  have hh : rawCoordinate 7 11 7=rawCoordinate 7 7 11 := by
    rw [rawCoordinate_sparse 7 11 7 rawEntry_7_07_11 rawEntry_7_11_07_data,rawCoordinate_sparse 7 7 11 rawEntry_7_07_11 rawEntry_7_07_11_data]
  rw [hh,rawEntry_7_07_11_physical]
  exact rawStandardPolynomial_symm 7 11
def rawEntry_7_07_12 : SparseEntry := [(33,162),(35,-54),(37,12)]
theorem rawEntry_7_07_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 12=sparseCoefficient rawEntry_7_07_12 r := by decide +kernel
theorem rawEntry_7_07_12_coordinates : sparsePolynomial 81 rawEntry_7_07_12=rawStandardCoordinates 7 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_12_physical : invariantSubst (rawCoordinate 7 7 12)=rawStandardPolynomial 7 12 := by
  rw [rawCoordinate_sparse 7 7 12 rawEntry_7_07_12 rawEntry_7_07_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_12)=_
  rw [rawEntry_7_07_12_coordinates]
  exact rawStandard_subst 7 12
theorem rawEntry_7_12_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 7=sparseCoefficient rawEntry_7_07_12 r := by decide +kernel
theorem rawEntry_7_12_07_physical : invariantSubst (rawCoordinate 7 12 7)=rawStandardPolynomial 12 7 := by
  have hh : rawCoordinate 7 12 7=rawCoordinate 7 7 12 := by
    rw [rawCoordinate_sparse 7 12 7 rawEntry_7_07_12 rawEntry_7_12_07_data,rawCoordinate_sparse 7 7 12 rawEntry_7_07_12 rawEntry_7_07_12_data]
  rw [hh,rawEntry_7_07_12_physical]
  exact rawStandardPolynomial_symm 7 12
def rawEntry_7_07_13 : SparseEntry := [(42,162),(44,-54),(47,12)]
theorem rawEntry_7_07_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 13=sparseCoefficient rawEntry_7_07_13 r := by decide +kernel
theorem rawEntry_7_07_13_coordinates : sparsePolynomial 81 rawEntry_7_07_13=rawStandardCoordinates 7 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_13_physical : invariantSubst (rawCoordinate 7 7 13)=rawStandardPolynomial 7 13 := by
  rw [rawCoordinate_sparse 7 7 13 rawEntry_7_07_13 rawEntry_7_07_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_13)=_
  rw [rawEntry_7_07_13_coordinates]
  exact rawStandard_subst 7 13
theorem rawEntry_7_13_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 7=sparseCoefficient rawEntry_7_07_13 r := by decide +kernel
theorem rawEntry_7_13_07_physical : invariantSubst (rawCoordinate 7 13 7)=rawStandardPolynomial 13 7 := by
  have hh : rawCoordinate 7 13 7=rawCoordinate 7 7 13 := by
    rw [rawCoordinate_sparse 7 13 7 rawEntry_7_07_13 rawEntry_7_13_07_data,rawCoordinate_sparse 7 7 13 rawEntry_7_07_13 rawEntry_7_07_13_data]
  rw [hh,rawEntry_7_07_13_physical]
  exact rawStandardPolynomial_symm 7 13
def rawEntry_7_07_14 : SparseEntry := [(45,162),(47,-54),(49,12)]
theorem rawEntry_7_07_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 14=sparseCoefficient rawEntry_7_07_14 r := by decide +kernel
theorem rawEntry_7_07_14_coordinates : sparsePolynomial 81 rawEntry_7_07_14=rawStandardCoordinates 7 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_14_physical : invariantSubst (rawCoordinate 7 7 14)=rawStandardPolynomial 7 14 := by
  rw [rawCoordinate_sparse 7 7 14 rawEntry_7_07_14 rawEntry_7_07_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_14)=_
  rw [rawEntry_7_07_14_coordinates]
  exact rawStandard_subst 7 14
theorem rawEntry_7_14_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 7=sparseCoefficient rawEntry_7_07_14 r := by decide +kernel
theorem rawEntry_7_14_07_physical : invariantSubst (rawCoordinate 7 14 7)=rawStandardPolynomial 14 7 := by
  have hh : rawCoordinate 7 14 7=rawCoordinate 7 7 14 := by
    rw [rawCoordinate_sparse 7 14 7 rawEntry_7_07_14 rawEntry_7_14_07_data,rawCoordinate_sparse 7 7 14 rawEntry_7_07_14 rawEntry_7_07_14_data]
  rw [hh,rawEntry_7_07_14_physical]
  exact rawStandardPolynomial_symm 7 14
def rawEntry_7_07_15 : SparseEntry := [(53,162),(56,-54),(59,12)]
theorem rawEntry_7_07_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 15=sparseCoefficient rawEntry_7_07_15 r := by decide +kernel
theorem rawEntry_7_07_15_coordinates : sparsePolynomial 81 rawEntry_7_07_15=rawStandardCoordinates 7 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_15_physical : invariantSubst (rawCoordinate 7 7 15)=rawStandardPolynomial 7 15 := by
  rw [rawCoordinate_sparse 7 7 15 rawEntry_7_07_15 rawEntry_7_07_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_15)=_
  rw [rawEntry_7_07_15_coordinates]
  exact rawStandard_subst 7 15
theorem rawEntry_7_15_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 7=sparseCoefficient rawEntry_7_07_15 r := by decide +kernel
theorem rawEntry_7_15_07_physical : invariantSubst (rawCoordinate 7 15 7)=rawStandardPolynomial 15 7 := by
  have hh : rawCoordinate 7 15 7=rawCoordinate 7 7 15 := by
    rw [rawCoordinate_sparse 7 15 7 rawEntry_7_07_15 rawEntry_7_15_07_data,rawCoordinate_sparse 7 7 15 rawEntry_7_07_15 rawEntry_7_07_15_data]
  rw [hh,rawEntry_7_07_15_physical]
  exact rawStandardPolynomial_symm 7 15
def rawEntry_7_07_16 : SparseEntry := [(56,162),(58,-54),(61,12)]
theorem rawEntry_7_07_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 16=sparseCoefficient rawEntry_7_07_16 r := by decide +kernel
theorem rawEntry_7_07_16_coordinates : sparsePolynomial 81 rawEntry_7_07_16=rawStandardCoordinates 7 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_16_physical : invariantSubst (rawCoordinate 7 7 16)=rawStandardPolynomial 7 16 := by
  rw [rawCoordinate_sparse 7 7 16 rawEntry_7_07_16 rawEntry_7_07_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_16)=_
  rw [rawEntry_7_07_16_coordinates]
  exact rawStandard_subst 7 16
theorem rawEntry_7_16_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 7=sparseCoefficient rawEntry_7_07_16 r := by decide +kernel
theorem rawEntry_7_16_07_physical : invariantSubst (rawCoordinate 7 16 7)=rawStandardPolynomial 16 7 := by
  have hh : rawCoordinate 7 16 7=rawCoordinate 7 7 16 := by
    rw [rawCoordinate_sparse 7 16 7 rawEntry_7_07_16 rawEntry_7_16_07_data,rawCoordinate_sparse 7 7 16 rawEntry_7_07_16 rawEntry_7_07_16_data]
  rw [hh,rawEntry_7_07_16_physical]
  exact rawStandardPolynomial_symm 7 16
def rawEntry_7_07_17 : SparseEntry := [(59,162),(61,-54),(63,12)]
theorem rawEntry_7_07_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 17=sparseCoefficient rawEntry_7_07_17 r := by decide +kernel
theorem rawEntry_7_07_17_coordinates : sparsePolynomial 81 rawEntry_7_07_17=rawStandardCoordinates 7 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_07_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_07_17_physical : invariantSubst (rawCoordinate 7 7 17)=rawStandardPolynomial 7 17 := by
  rw [rawCoordinate_sparse 7 7 17 rawEntry_7_07_17 rawEntry_7_07_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_07_17)=_
  rw [rawEntry_7_07_17_coordinates]
  exact rawStandard_subst 7 17
theorem rawEntry_7_17_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 7=sparseCoefficient rawEntry_7_07_17 r := by decide +kernel
theorem rawEntry_7_17_07_physical : invariantSubst (rawCoordinate 7 17 7)=rawStandardPolynomial 17 7 := by
  have hh : rawCoordinate 7 17 7=rawCoordinate 7 7 17 := by
    rw [rawCoordinate_sparse 7 17 7 rawEntry_7_07_17 rawEntry_7_17_07_data,rawCoordinate_sparse 7 7 17 rawEntry_7_07_17 rawEntry_7_07_17_data]
  rw [hh,rawEntry_7_07_17_physical]
  exact rawStandardPolynomial_symm 7 17
def rawEntry_7_08_08 : SparseEntry := [(57,-108),(60,36)]
theorem rawEntry_7_08_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 8=sparseCoefficient rawEntry_7_08_08 r := by decide +kernel
theorem rawEntry_7_08_08_coordinates : sparsePolynomial 81 rawEntry_7_08_08=rawStandardCoordinates 8 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_08_08,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_08_08_physical : invariantSubst (rawCoordinate 7 8 8)=rawStandardPolynomial 8 8 := by
  rw [rawCoordinate_sparse 7 8 8 rawEntry_7_08_08 rawEntry_7_08_08_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_08_08)=_
  rw [rawEntry_7_08_08_coordinates]
  exact rawStandard_subst 8 8
def rawEntry_7_08_09 : SparseEntry := [(59,-108),(62,36)]
theorem rawEntry_7_08_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 9=sparseCoefficient rawEntry_7_08_09 r := by decide +kernel
theorem rawEntry_7_08_09_coordinates : sparsePolynomial 81 rawEntry_7_08_09=rawStandardCoordinates 8 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_08_09,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_08_09_physical : invariantSubst (rawCoordinate 7 8 9)=rawStandardPolynomial 8 9 := by
  rw [rawCoordinate_sparse 7 8 9 rawEntry_7_08_09 rawEntry_7_08_09_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_08_09)=_
  rw [rawEntry_7_08_09_coordinates]
  exact rawStandard_subst 8 9
theorem rawEntry_7_09_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 8=sparseCoefficient rawEntry_7_08_09 r := by decide +kernel
theorem rawEntry_7_09_08_physical : invariantSubst (rawCoordinate 7 9 8)=rawStandardPolynomial 9 8 := by
  have hh : rawCoordinate 7 9 8=rawCoordinate 7 8 9 := by
    rw [rawCoordinate_sparse 7 9 8 rawEntry_7_08_09 rawEntry_7_09_08_data,rawCoordinate_sparse 7 8 9 rawEntry_7_08_09 rawEntry_7_08_09_data]
  rw [hh,rawEntry_7_08_09_physical]
  exact rawStandardPolynomial_symm 8 9
def rawEntry_7_08_10 : SparseEntry := [(62,-108),(64,36)]
theorem rawEntry_7_08_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 10=sparseCoefficient rawEntry_7_08_10 r := by decide +kernel
theorem rawEntry_7_08_10_coordinates : sparsePolynomial 81 rawEntry_7_08_10=rawStandardCoordinates 8 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_08_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_08_10_physical : invariantSubst (rawCoordinate 7 8 10)=rawStandardPolynomial 8 10 := by
  rw [rawCoordinate_sparse 7 8 10 rawEntry_7_08_10 rawEntry_7_08_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_08_10)=_
  rw [rawEntry_7_08_10_coordinates]
  exact rawStandard_subst 8 10
theorem rawEntry_7_10_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 8=sparseCoefficient rawEntry_7_08_10 r := by decide +kernel
theorem rawEntry_7_10_08_physical : invariantSubst (rawCoordinate 7 10 8)=rawStandardPolynomial 10 8 := by
  have hh : rawCoordinate 7 10 8=rawCoordinate 7 8 10 := by
    rw [rawCoordinate_sparse 7 10 8 rawEntry_7_08_10 rawEntry_7_10_08_data,rawCoordinate_sparse 7 8 10 rawEntry_7_08_10 rawEntry_7_08_10_data]
  rw [hh,rawEntry_7_08_10_physical]
  exact rawStandardPolynomial_symm 8 10
def rawEntry_7_08_11 : SparseEntry := [(24,162),(26,-54),(28,12)]
theorem rawEntry_7_08_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 11=sparseCoefficient rawEntry_7_08_11 r := by decide +kernel
theorem rawEntry_7_08_11_coordinates : sparsePolynomial 81 rawEntry_7_08_11=rawStandardCoordinates 8 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_08_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_08_11_physical : invariantSubst (rawCoordinate 7 8 11)=rawStandardPolynomial 8 11 := by
  rw [rawCoordinate_sparse 7 8 11 rawEntry_7_08_11 rawEntry_7_08_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_08_11)=_
  rw [rawEntry_7_08_11_coordinates]
  exact rawStandard_subst 8 11
theorem rawEntry_7_11_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 8=sparseCoefficient rawEntry_7_08_11 r := by decide +kernel
theorem rawEntry_7_11_08_physical : invariantSubst (rawCoordinate 7 11 8)=rawStandardPolynomial 11 8 := by
  have hh : rawCoordinate 7 11 8=rawCoordinate 7 8 11 := by
    rw [rawCoordinate_sparse 7 11 8 rawEntry_7_08_11 rawEntry_7_11_08_data,rawCoordinate_sparse 7 8 11 rawEntry_7_08_11 rawEntry_7_08_11_data]
  rw [hh,rawEntry_7_08_11_physical]
  exact rawStandardPolynomial_symm 8 11
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries7_06 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_7_08_12 : SparseEntry := [(34,162),(36,-54),(38,12)]
theorem rawEntry_7_08_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 12=sparseCoefficient rawEntry_7_08_12 r := by decide +kernel
theorem rawEntry_7_08_12_coordinates : sparsePolynomial 81 rawEntry_7_08_12=rawStandardCoordinates 8 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_08_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_08_12_physical : invariantSubst (rawCoordinate 7 8 12)=rawStandardPolynomial 8 12 := by
  rw [rawCoordinate_sparse 7 8 12 rawEntry_7_08_12 rawEntry_7_08_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_08_12)=_
  rw [rawEntry_7_08_12_coordinates]
  exact rawStandard_subst 8 12
theorem rawEntry_7_12_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 8=sparseCoefficient rawEntry_7_08_12 r := by decide +kernel
theorem rawEntry_7_12_08_physical : invariantSubst (rawCoordinate 7 12 8)=rawStandardPolynomial 12 8 := by
  have hh : rawCoordinate 7 12 8=rawCoordinate 7 8 12 := by
    rw [rawCoordinate_sparse 7 12 8 rawEntry_7_08_12 rawEntry_7_12_08_data,rawCoordinate_sparse 7 8 12 rawEntry_7_08_12 rawEntry_7_08_12_data]
  rw [hh,rawEntry_7_08_12_physical]
  exact rawStandardPolynomial_symm 8 12
def rawEntry_7_08_13 : SparseEntry := [(43,162),(45,-54),(48,12)]
theorem rawEntry_7_08_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 13=sparseCoefficient rawEntry_7_08_13 r := by decide +kernel
theorem rawEntry_7_08_13_coordinates : sparsePolynomial 81 rawEntry_7_08_13=rawStandardCoordinates 8 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_08_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_08_13_physical : invariantSubst (rawCoordinate 7 8 13)=rawStandardPolynomial 8 13 := by
  rw [rawCoordinate_sparse 7 8 13 rawEntry_7_08_13 rawEntry_7_08_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_08_13)=_
  rw [rawEntry_7_08_13_coordinates]
  exact rawStandard_subst 8 13
theorem rawEntry_7_13_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 8=sparseCoefficient rawEntry_7_08_13 r := by decide +kernel
theorem rawEntry_7_13_08_physical : invariantSubst (rawCoordinate 7 13 8)=rawStandardPolynomial 13 8 := by
  have hh : rawCoordinate 7 13 8=rawCoordinate 7 8 13 := by
    rw [rawCoordinate_sparse 7 13 8 rawEntry_7_08_13 rawEntry_7_13_08_data,rawCoordinate_sparse 7 8 13 rawEntry_7_08_13 rawEntry_7_08_13_data]
  rw [hh,rawEntry_7_08_13_physical]
  exact rawStandardPolynomial_symm 8 13
def rawEntry_7_08_14 : SparseEntry := [(46,162),(48,-54),(50,12)]
theorem rawEntry_7_08_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 14=sparseCoefficient rawEntry_7_08_14 r := by decide +kernel
theorem rawEntry_7_08_14_coordinates : sparsePolynomial 81 rawEntry_7_08_14=rawStandardCoordinates 8 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_08_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_08_14_physical : invariantSubst (rawCoordinate 7 8 14)=rawStandardPolynomial 8 14 := by
  rw [rawCoordinate_sparse 7 8 14 rawEntry_7_08_14 rawEntry_7_08_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_08_14)=_
  rw [rawEntry_7_08_14_coordinates]
  exact rawStandard_subst 8 14
theorem rawEntry_7_14_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 8=sparseCoefficient rawEntry_7_08_14 r := by decide +kernel
theorem rawEntry_7_14_08_physical : invariantSubst (rawCoordinate 7 14 8)=rawStandardPolynomial 14 8 := by
  have hh : rawCoordinate 7 14 8=rawCoordinate 7 8 14 := by
    rw [rawCoordinate_sparse 7 14 8 rawEntry_7_08_14 rawEntry_7_14_08_data,rawCoordinate_sparse 7 8 14 rawEntry_7_08_14 rawEntry_7_08_14_data]
  rw [hh,rawEntry_7_08_14_physical]
  exact rawStandardPolynomial_symm 8 14
def rawEntry_7_08_15 : SparseEntry := [(55,162),(57,-54),(60,12)]
theorem rawEntry_7_08_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 15=sparseCoefficient rawEntry_7_08_15 r := by decide +kernel
theorem rawEntry_7_08_15_coordinates : sparsePolynomial 81 rawEntry_7_08_15=rawStandardCoordinates 8 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_08_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_08_15_physical : invariantSubst (rawCoordinate 7 8 15)=rawStandardPolynomial 8 15 := by
  rw [rawCoordinate_sparse 7 8 15 rawEntry_7_08_15 rawEntry_7_08_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_08_15)=_
  rw [rawEntry_7_08_15_coordinates]
  exact rawStandard_subst 8 15
theorem rawEntry_7_15_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 8=sparseCoefficient rawEntry_7_08_15 r := by decide +kernel
theorem rawEntry_7_15_08_physical : invariantSubst (rawCoordinate 7 15 8)=rawStandardPolynomial 15 8 := by
  have hh : rawCoordinate 7 15 8=rawCoordinate 7 8 15 := by
    rw [rawCoordinate_sparse 7 15 8 rawEntry_7_08_15 rawEntry_7_15_08_data,rawCoordinate_sparse 7 8 15 rawEntry_7_08_15 rawEntry_7_08_15_data]
  rw [hh,rawEntry_7_08_15_physical]
  exact rawStandardPolynomial_symm 8 15
def rawEntry_7_08_16 : SparseEntry := [(57,162),(59,-54),(62,12)]
theorem rawEntry_7_08_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 16=sparseCoefficient rawEntry_7_08_16 r := by decide +kernel
theorem rawEntry_7_08_16_coordinates : sparsePolynomial 81 rawEntry_7_08_16=rawStandardCoordinates 8 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_08_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_08_16_physical : invariantSubst (rawCoordinate 7 8 16)=rawStandardPolynomial 8 16 := by
  rw [rawCoordinate_sparse 7 8 16 rawEntry_7_08_16 rawEntry_7_08_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_08_16)=_
  rw [rawEntry_7_08_16_coordinates]
  exact rawStandard_subst 8 16
theorem rawEntry_7_16_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 8=sparseCoefficient rawEntry_7_08_16 r := by decide +kernel
theorem rawEntry_7_16_08_physical : invariantSubst (rawCoordinate 7 16 8)=rawStandardPolynomial 16 8 := by
  have hh : rawCoordinate 7 16 8=rawCoordinate 7 8 16 := by
    rw [rawCoordinate_sparse 7 16 8 rawEntry_7_08_16 rawEntry_7_16_08_data,rawCoordinate_sparse 7 8 16 rawEntry_7_08_16 rawEntry_7_08_16_data]
  rw [hh,rawEntry_7_08_16_physical]
  exact rawStandardPolynomial_symm 8 16
def rawEntry_7_08_17 : SparseEntry := [(60,162),(62,-54),(64,12)]
theorem rawEntry_7_08_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 17=sparseCoefficient rawEntry_7_08_17 r := by decide +kernel
theorem rawEntry_7_08_17_coordinates : sparsePolynomial 81 rawEntry_7_08_17=rawStandardCoordinates 8 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_08_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_08_17_physical : invariantSubst (rawCoordinate 7 8 17)=rawStandardPolynomial 8 17 := by
  rw [rawCoordinate_sparse 7 8 17 rawEntry_7_08_17 rawEntry_7_08_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_08_17)=_
  rw [rawEntry_7_08_17_coordinates]
  exact rawStandard_subst 8 17
theorem rawEntry_7_17_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 8=sparseCoefficient rawEntry_7_08_17 r := by decide +kernel
theorem rawEntry_7_17_08_physical : invariantSubst (rawCoordinate 7 17 8)=rawStandardPolynomial 17 8 := by
  have hh : rawCoordinate 7 17 8=rawCoordinate 7 8 17 := by
    rw [rawCoordinate_sparse 7 17 8 rawEntry_7_08_17 rawEntry_7_17_08_data,rawCoordinate_sparse 7 8 17 rawEntry_7_08_17 rawEntry_7_08_17_data]
  rw [hh,rawEntry_7_08_17_physical]
  exact rawStandardPolynomial_symm 8 17
def rawEntry_7_09_09 : SparseEntry := [(61,-108),(63,36)]
theorem rawEntry_7_09_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 9=sparseCoefficient rawEntry_7_09_09 r := by decide +kernel
theorem rawEntry_7_09_09_coordinates : sparsePolynomial 81 rawEntry_7_09_09=rawStandardCoordinates 9 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_09_09,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_09_09_physical : invariantSubst (rawCoordinate 7 9 9)=rawStandardPolynomial 9 9 := by
  rw [rawCoordinate_sparse 7 9 9 rawEntry_7_09_09 rawEntry_7_09_09_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_09_09)=_
  rw [rawEntry_7_09_09_coordinates]
  exact rawStandard_subst 9 9
def rawEntry_7_09_10 : SparseEntry := [(63,-108),(65,36)]
theorem rawEntry_7_09_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 10=sparseCoefficient rawEntry_7_09_10 r := by decide +kernel
theorem rawEntry_7_09_10_coordinates : sparsePolynomial 81 rawEntry_7_09_10=rawStandardCoordinates 9 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_09_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_09_10_physical : invariantSubst (rawCoordinate 7 9 10)=rawStandardPolynomial 9 10 := by
  rw [rawCoordinate_sparse 7 9 10 rawEntry_7_09_10 rawEntry_7_09_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_09_10)=_
  rw [rawEntry_7_09_10_coordinates]
  exact rawStandard_subst 9 10
theorem rawEntry_7_10_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 9=sparseCoefficient rawEntry_7_09_10 r := by decide +kernel
theorem rawEntry_7_10_09_physical : invariantSubst (rawCoordinate 7 10 9)=rawStandardPolynomial 10 9 := by
  have hh : rawCoordinate 7 10 9=rawCoordinate 7 9 10 := by
    rw [rawCoordinate_sparse 7 10 9 rawEntry_7_09_10 rawEntry_7_10_09_data,rawCoordinate_sparse 7 9 10 rawEntry_7_09_10 rawEntry_7_09_10_data]
  rw [hh,rawEntry_7_09_10_physical]
  exact rawStandardPolynomial_symm 9 10
def rawEntry_7_09_11 : SparseEntry := [(26,162),(27,-54),(29,12)]
theorem rawEntry_7_09_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 11=sparseCoefficient rawEntry_7_09_11 r := by decide +kernel
theorem rawEntry_7_09_11_coordinates : sparsePolynomial 81 rawEntry_7_09_11=rawStandardCoordinates 9 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_09_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_09_11_physical : invariantSubst (rawCoordinate 7 9 11)=rawStandardPolynomial 9 11 := by
  rw [rawCoordinate_sparse 7 9 11 rawEntry_7_09_11 rawEntry_7_09_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_09_11)=_
  rw [rawEntry_7_09_11_coordinates]
  exact rawStandard_subst 9 11
theorem rawEntry_7_11_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 9=sparseCoefficient rawEntry_7_09_11 r := by decide +kernel
theorem rawEntry_7_11_09_physical : invariantSubst (rawCoordinate 7 11 9)=rawStandardPolynomial 11 9 := by
  have hh : rawCoordinate 7 11 9=rawCoordinate 7 9 11 := by
    rw [rawCoordinate_sparse 7 11 9 rawEntry_7_09_11 rawEntry_7_11_09_data,rawCoordinate_sparse 7 9 11 rawEntry_7_09_11 rawEntry_7_09_11_data]
  rw [hh,rawEntry_7_09_11_physical]
  exact rawStandardPolynomial_symm 9 11
def rawEntry_7_09_12 : SparseEntry := [(36,162),(37,-54),(39,12)]
theorem rawEntry_7_09_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 12=sparseCoefficient rawEntry_7_09_12 r := by decide +kernel
theorem rawEntry_7_09_12_coordinates : sparsePolynomial 81 rawEntry_7_09_12=rawStandardCoordinates 9 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_09_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_09_12_physical : invariantSubst (rawCoordinate 7 9 12)=rawStandardPolynomial 9 12 := by
  rw [rawCoordinate_sparse 7 9 12 rawEntry_7_09_12 rawEntry_7_09_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_09_12)=_
  rw [rawEntry_7_09_12_coordinates]
  exact rawStandard_subst 9 12
theorem rawEntry_7_12_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 9=sparseCoefficient rawEntry_7_09_12 r := by decide +kernel
theorem rawEntry_7_12_09_physical : invariantSubst (rawCoordinate 7 12 9)=rawStandardPolynomial 12 9 := by
  have hh : rawCoordinate 7 12 9=rawCoordinate 7 9 12 := by
    rw [rawCoordinate_sparse 7 12 9 rawEntry_7_09_12 rawEntry_7_12_09_data,rawCoordinate_sparse 7 9 12 rawEntry_7_09_12 rawEntry_7_09_12_data]
  rw [hh,rawEntry_7_09_12_physical]
  exact rawStandardPolynomial_symm 9 12
def rawEntry_7_09_13 : SparseEntry := [(45,162),(47,-54),(49,12)]
theorem rawEntry_7_09_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 13=sparseCoefficient rawEntry_7_09_13 r := by decide +kernel
theorem rawEntry_7_09_13_coordinates : sparsePolynomial 81 rawEntry_7_09_13=rawStandardCoordinates 9 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_09_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_09_13_physical : invariantSubst (rawCoordinate 7 9 13)=rawStandardPolynomial 9 13 := by
  rw [rawCoordinate_sparse 7 9 13 rawEntry_7_09_13 rawEntry_7_09_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_09_13)=_
  rw [rawEntry_7_09_13_coordinates]
  exact rawStandard_subst 9 13
theorem rawEntry_7_13_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 9=sparseCoefficient rawEntry_7_09_13 r := by decide +kernel
theorem rawEntry_7_13_09_physical : invariantSubst (rawCoordinate 7 13 9)=rawStandardPolynomial 13 9 := by
  have hh : rawCoordinate 7 13 9=rawCoordinate 7 9 13 := by
    rw [rawCoordinate_sparse 7 13 9 rawEntry_7_09_13 rawEntry_7_13_09_data,rawCoordinate_sparse 7 9 13 rawEntry_7_09_13 rawEntry_7_09_13_data]
  rw [hh,rawEntry_7_09_13_physical]
  exact rawStandardPolynomial_symm 9 13
def rawEntry_7_09_14 : SparseEntry := [(48,162),(49,-54),(51,12)]
theorem rawEntry_7_09_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 14=sparseCoefficient rawEntry_7_09_14 r := by decide +kernel
theorem rawEntry_7_09_14_coordinates : sparsePolynomial 81 rawEntry_7_09_14=rawStandardCoordinates 9 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_09_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_09_14_physical : invariantSubst (rawCoordinate 7 9 14)=rawStandardPolynomial 9 14 := by
  rw [rawCoordinate_sparse 7 9 14 rawEntry_7_09_14 rawEntry_7_09_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_09_14)=_
  rw [rawEntry_7_09_14_coordinates]
  exact rawStandard_subst 9 14
theorem rawEntry_7_14_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 9=sparseCoefficient rawEntry_7_09_14 r := by decide +kernel
theorem rawEntry_7_14_09_physical : invariantSubst (rawCoordinate 7 14 9)=rawStandardPolynomial 14 9 := by
  have hh : rawCoordinate 7 14 9=rawCoordinate 7 9 14 := by
    rw [rawCoordinate_sparse 7 14 9 rawEntry_7_09_14 rawEntry_7_14_09_data,rawCoordinate_sparse 7 9 14 rawEntry_7_09_14 rawEntry_7_09_14_data]
  rw [hh,rawEntry_7_09_14_physical]
  exact rawStandardPolynomial_symm 9 14
def rawEntry_7_09_15 : SparseEntry := [(57,162),(59,-54),(62,12)]
theorem rawEntry_7_09_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 15=sparseCoefficient rawEntry_7_09_15 r := by decide +kernel
theorem rawEntry_7_09_15_coordinates : sparsePolynomial 81 rawEntry_7_09_15=rawStandardCoordinates 9 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_09_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_09_15_physical : invariantSubst (rawCoordinate 7 9 15)=rawStandardPolynomial 9 15 := by
  rw [rawCoordinate_sparse 7 9 15 rawEntry_7_09_15 rawEntry_7_09_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_09_15)=_
  rw [rawEntry_7_09_15_coordinates]
  exact rawStandard_subst 9 15
theorem rawEntry_7_15_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 9=sparseCoefficient rawEntry_7_09_15 r := by decide +kernel
theorem rawEntry_7_15_09_physical : invariantSubst (rawCoordinate 7 15 9)=rawStandardPolynomial 15 9 := by
  have hh : rawCoordinate 7 15 9=rawCoordinate 7 9 15 := by
    rw [rawCoordinate_sparse 7 15 9 rawEntry_7_09_15 rawEntry_7_15_09_data,rawCoordinate_sparse 7 9 15 rawEntry_7_09_15 rawEntry_7_09_15_data]
  rw [hh,rawEntry_7_09_15_physical]
  exact rawStandardPolynomial_symm 9 15
def rawEntry_7_09_16 : SparseEntry := [(59,162),(61,-54),(63,12)]
theorem rawEntry_7_09_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 16=sparseCoefficient rawEntry_7_09_16 r := by decide +kernel
theorem rawEntry_7_09_16_coordinates : sparsePolynomial 81 rawEntry_7_09_16=rawStandardCoordinates 9 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_09_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_09_16_physical : invariantSubst (rawCoordinate 7 9 16)=rawStandardPolynomial 9 16 := by
  rw [rawCoordinate_sparse 7 9 16 rawEntry_7_09_16 rawEntry_7_09_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_09_16)=_
  rw [rawEntry_7_09_16_coordinates]
  exact rawStandard_subst 9 16
theorem rawEntry_7_16_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 9=sparseCoefficient rawEntry_7_09_16 r := by decide +kernel
theorem rawEntry_7_16_09_physical : invariantSubst (rawCoordinate 7 16 9)=rawStandardPolynomial 16 9 := by
  have hh : rawCoordinate 7 16 9=rawCoordinate 7 9 16 := by
    rw [rawCoordinate_sparse 7 16 9 rawEntry_7_09_16 rawEntry_7_16_09_data,rawCoordinate_sparse 7 9 16 rawEntry_7_09_16 rawEntry_7_09_16_data]
  rw [hh,rawEntry_7_09_16_physical]
  exact rawStandardPolynomial_symm 9 16
def rawEntry_7_09_17 : SparseEntry := [(62,162),(63,-54),(65,12)]
theorem rawEntry_7_09_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 17=sparseCoefficient rawEntry_7_09_17 r := by decide +kernel
theorem rawEntry_7_09_17_coordinates : sparsePolynomial 81 rawEntry_7_09_17=rawStandardCoordinates 9 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_09_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_09_17_physical : invariantSubst (rawCoordinate 7 9 17)=rawStandardPolynomial 9 17 := by
  rw [rawCoordinate_sparse 7 9 17 rawEntry_7_09_17 rawEntry_7_09_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_09_17)=_
  rw [rawEntry_7_09_17_coordinates]
  exact rawStandard_subst 9 17
theorem rawEntry_7_17_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 9=sparseCoefficient rawEntry_7_09_17 r := by decide +kernel
theorem rawEntry_7_17_09_physical : invariantSubst (rawCoordinate 7 17 9)=rawStandardPolynomial 17 9 := by
  have hh : rawCoordinate 7 17 9=rawCoordinate 7 9 17 := by
    rw [rawCoordinate_sparse 7 17 9 rawEntry_7_09_17 rawEntry_7_17_09_data,rawCoordinate_sparse 7 9 17 rawEntry_7_09_17 rawEntry_7_09_17_data]
  rw [hh,rawEntry_7_09_17_physical]
  exact rawStandardPolynomial_symm 9 17
def rawEntry_7_10_10 : SparseEntry := [(65,-108),(66,36)]
theorem rawEntry_7_10_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 10=sparseCoefficient rawEntry_7_10_10 r := by decide +kernel
theorem rawEntry_7_10_10_coordinates : sparsePolynomial 81 rawEntry_7_10_10=rawStandardCoordinates 10 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_10_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_10_10_physical : invariantSubst (rawCoordinate 7 10 10)=rawStandardPolynomial 10 10 := by
  rw [rawCoordinate_sparse 7 10 10 rawEntry_7_10_10 rawEntry_7_10_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_10_10)=_
  rw [rawEntry_7_10_10_coordinates]
  exact rawStandard_subst 10 10
def rawEntry_7_10_11 : SparseEntry := [(28,162),(29,-54),(30,12)]
theorem rawEntry_7_10_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 11=sparseCoefficient rawEntry_7_10_11 r := by decide +kernel
theorem rawEntry_7_10_11_coordinates : sparsePolynomial 81 rawEntry_7_10_11=rawStandardCoordinates 10 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_10_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_10_11_physical : invariantSubst (rawCoordinate 7 10 11)=rawStandardPolynomial 10 11 := by
  rw [rawCoordinate_sparse 7 10 11 rawEntry_7_10_11 rawEntry_7_10_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_10_11)=_
  rw [rawEntry_7_10_11_coordinates]
  exact rawStandard_subst 10 11
theorem rawEntry_7_11_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 10=sparseCoefficient rawEntry_7_10_11 r := by decide +kernel
theorem rawEntry_7_11_10_physical : invariantSubst (rawCoordinate 7 11 10)=rawStandardPolynomial 11 10 := by
  have hh : rawCoordinate 7 11 10=rawCoordinate 7 10 11 := by
    rw [rawCoordinate_sparse 7 11 10 rawEntry_7_10_11 rawEntry_7_11_10_data,rawCoordinate_sparse 7 10 11 rawEntry_7_10_11 rawEntry_7_10_11_data]
  rw [hh,rawEntry_7_10_11_physical]
  exact rawStandardPolynomial_symm 10 11
def rawEntry_7_10_12 : SparseEntry := [(38,162),(39,-54),(40,12)]
theorem rawEntry_7_10_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 12=sparseCoefficient rawEntry_7_10_12 r := by decide +kernel
theorem rawEntry_7_10_12_coordinates : sparsePolynomial 81 rawEntry_7_10_12=rawStandardCoordinates 10 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_10_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_10_12_physical : invariantSubst (rawCoordinate 7 10 12)=rawStandardPolynomial 10 12 := by
  rw [rawCoordinate_sparse 7 10 12 rawEntry_7_10_12 rawEntry_7_10_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_10_12)=_
  rw [rawEntry_7_10_12_coordinates]
  exact rawStandard_subst 10 12
theorem rawEntry_7_12_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 10=sparseCoefficient rawEntry_7_10_12 r := by decide +kernel
theorem rawEntry_7_12_10_physical : invariantSubst (rawCoordinate 7 12 10)=rawStandardPolynomial 12 10 := by
  have hh : rawCoordinate 7 12 10=rawCoordinate 7 10 12 := by
    rw [rawCoordinate_sparse 7 12 10 rawEntry_7_10_12 rawEntry_7_12_10_data,rawCoordinate_sparse 7 10 12 rawEntry_7_10_12 rawEntry_7_10_12_data]
  rw [hh,rawEntry_7_10_12_physical]
  exact rawStandardPolynomial_symm 10 12
def rawEntry_7_10_13 : SparseEntry := [(48,162),(49,-54),(51,12)]
theorem rawEntry_7_10_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 13=sparseCoefficient rawEntry_7_10_13 r := by decide +kernel
theorem rawEntry_7_10_13_coordinates : sparsePolynomial 81 rawEntry_7_10_13=rawStandardCoordinates 10 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_10_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_10_13_physical : invariantSubst (rawCoordinate 7 10 13)=rawStandardPolynomial 10 13 := by
  rw [rawCoordinate_sparse 7 10 13 rawEntry_7_10_13 rawEntry_7_10_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_10_13)=_
  rw [rawEntry_7_10_13_coordinates]
  exact rawStandard_subst 10 13
theorem rawEntry_7_13_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 10=sparseCoefficient rawEntry_7_10_13 r := by decide +kernel
theorem rawEntry_7_13_10_physical : invariantSubst (rawCoordinate 7 13 10)=rawStandardPolynomial 13 10 := by
  have hh : rawCoordinate 7 13 10=rawCoordinate 7 10 13 := by
    rw [rawCoordinate_sparse 7 13 10 rawEntry_7_10_13 rawEntry_7_13_10_data,rawCoordinate_sparse 7 10 13 rawEntry_7_10_13 rawEntry_7_10_13_data]
  rw [hh,rawEntry_7_10_13_physical]
  exact rawStandardPolynomial_symm 10 13
def rawEntry_7_10_14 : SparseEntry := [(50,162),(51,-54),(52,12)]
theorem rawEntry_7_10_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 14=sparseCoefficient rawEntry_7_10_14 r := by decide +kernel
theorem rawEntry_7_10_14_coordinates : sparsePolynomial 81 rawEntry_7_10_14=rawStandardCoordinates 10 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_10_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_10_14_physical : invariantSubst (rawCoordinate 7 10 14)=rawStandardPolynomial 10 14 := by
  rw [rawCoordinate_sparse 7 10 14 rawEntry_7_10_14 rawEntry_7_10_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_10_14)=_
  rw [rawEntry_7_10_14_coordinates]
  exact rawStandard_subst 10 14
theorem rawEntry_7_14_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 10=sparseCoefficient rawEntry_7_10_14 r := by decide +kernel
theorem rawEntry_7_14_10_physical : invariantSubst (rawCoordinate 7 14 10)=rawStandardPolynomial 14 10 := by
  have hh : rawCoordinate 7 14 10=rawCoordinate 7 10 14 := by
    rw [rawCoordinate_sparse 7 14 10 rawEntry_7_10_14 rawEntry_7_14_10_data,rawCoordinate_sparse 7 10 14 rawEntry_7_10_14 rawEntry_7_10_14_data]
  rw [hh,rawEntry_7_10_14_physical]
  exact rawStandardPolynomial_symm 10 14
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries7_08 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_7_13_17 : SparseEntry := [(47,36),(49,-24),(51,4)]
theorem rawEntry_7_13_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 17=sparseCoefficient rawEntry_7_13_17 r := by decide +kernel
theorem rawEntry_7_13_17_coordinates : sparsePolynomial 81 rawEntry_7_13_17=rawStandardCoordinates 13 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_13_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_13_17_physical : invariantSubst (rawCoordinate 7 13 17)=rawStandardPolynomial 13 17 := by
  rw [rawCoordinate_sparse 7 13 17 rawEntry_7_13_17 rawEntry_7_13_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_13_17)=_
  rw [rawEntry_7_13_17_coordinates]
  exact rawStandard_subst 13 17
theorem rawEntry_7_17_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 13=sparseCoefficient rawEntry_7_13_17 r := by decide +kernel
theorem rawEntry_7_17_13_physical : invariantSubst (rawCoordinate 7 17 13)=rawStandardPolynomial 17 13 := by
  have hh : rawCoordinate 7 17 13=rawCoordinate 7 13 17 := by
    rw [rawCoordinate_sparse 7 17 13 rawEntry_7_13_17 rawEntry_7_17_13_data,rawCoordinate_sparse 7 13 17 rawEntry_7_13_17 rawEntry_7_13_17_data]
  rw [hh,rawEntry_7_13_17_physical]
  exact rawStandardPolynomial_symm 13 17
def rawEntry_7_14_14 : SparseEntry := [(37,36),(39,-24),(40,4)]
theorem rawEntry_7_14_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 14=sparseCoefficient rawEntry_7_14_14 r := by decide +kernel
theorem rawEntry_7_14_14_coordinates : sparsePolynomial 81 rawEntry_7_14_14=rawStandardCoordinates 14 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_14_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_14_14_physical : invariantSubst (rawCoordinate 7 14 14)=rawStandardPolynomial 14 14 := by
  rw [rawCoordinate_sparse 7 14 14 rawEntry_7_14_14 rawEntry_7_14_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_14_14)=_
  rw [rawEntry_7_14_14_coordinates]
  exact rawStandard_subst 14 14
def rawEntry_7_14_15 : SparseEntry := [(45,36),(48,-24),(50,4)]
theorem rawEntry_7_14_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 15=sparseCoefficient rawEntry_7_14_15 r := by decide +kernel
theorem rawEntry_7_14_15_coordinates : sparsePolynomial 81 rawEntry_7_14_15=rawStandardCoordinates 14 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_14_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_14_15_physical : invariantSubst (rawCoordinate 7 14 15)=rawStandardPolynomial 14 15 := by
  rw [rawCoordinate_sparse 7 14 15 rawEntry_7_14_15 rawEntry_7_14_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_14_15)=_
  rw [rawEntry_7_14_15_coordinates]
  exact rawStandard_subst 14 15
theorem rawEntry_7_15_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 14=sparseCoefficient rawEntry_7_14_15 r := by decide +kernel
theorem rawEntry_7_15_14_physical : invariantSubst (rawCoordinate 7 15 14)=rawStandardPolynomial 15 14 := by
  have hh : rawCoordinate 7 15 14=rawCoordinate 7 14 15 := by
    rw [rawCoordinate_sparse 7 15 14 rawEntry_7_14_15 rawEntry_7_15_14_data,rawCoordinate_sparse 7 14 15 rawEntry_7_14_15 rawEntry_7_14_15_data]
  rw [hh,rawEntry_7_14_15_physical]
  exact rawStandardPolynomial_symm 14 15
def rawEntry_7_14_16 : SparseEntry := [(47,36),(49,-24),(51,4)]
theorem rawEntry_7_14_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 16=sparseCoefficient rawEntry_7_14_16 r := by decide +kernel
theorem rawEntry_7_14_16_coordinates : sparsePolynomial 81 rawEntry_7_14_16=rawStandardCoordinates 14 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_14_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_14_16_physical : invariantSubst (rawCoordinate 7 14 16)=rawStandardPolynomial 14 16 := by
  rw [rawCoordinate_sparse 7 14 16 rawEntry_7_14_16 rawEntry_7_14_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_14_16)=_
  rw [rawEntry_7_14_16_coordinates]
  exact rawStandard_subst 14 16
theorem rawEntry_7_16_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 14=sparseCoefficient rawEntry_7_14_16 r := by decide +kernel
theorem rawEntry_7_16_14_physical : invariantSubst (rawCoordinate 7 16 14)=rawStandardPolynomial 16 14 := by
  have hh : rawCoordinate 7 16 14=rawCoordinate 7 14 16 := by
    rw [rawCoordinate_sparse 7 16 14 rawEntry_7_14_16 rawEntry_7_16_14_data,rawCoordinate_sparse 7 14 16 rawEntry_7_14_16 rawEntry_7_14_16_data]
  rw [hh,rawEntry_7_14_16_physical]
  exact rawStandardPolynomial_symm 14 16
def rawEntry_7_14_17 : SparseEntry := [(49,36),(51,-24),(52,4)]
theorem rawEntry_7_14_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 17=sparseCoefficient rawEntry_7_14_17 r := by decide +kernel
theorem rawEntry_7_14_17_coordinates : sparsePolynomial 81 rawEntry_7_14_17=rawStandardCoordinates 14 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_14_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_14_17_physical : invariantSubst (rawCoordinate 7 14 17)=rawStandardPolynomial 14 17 := by
  rw [rawCoordinate_sparse 7 14 17 rawEntry_7_14_17 rawEntry_7_14_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_14_17)=_
  rw [rawEntry_7_14_17_coordinates]
  exact rawStandard_subst 14 17
theorem rawEntry_7_17_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 14=sparseCoefficient rawEntry_7_14_17 r := by decide +kernel
theorem rawEntry_7_17_14_physical : invariantSubst (rawCoordinate 7 17 14)=rawStandardPolynomial 17 14 := by
  have hh : rawCoordinate 7 17 14=rawCoordinate 7 14 17 := by
    rw [rawCoordinate_sparse 7 17 14 rawEntry_7_14_17 rawEntry_7_17_14_data,rawCoordinate_sparse 7 14 17 rawEntry_7_14_17 rawEntry_7_14_17_data]
  rw [hh,rawEntry_7_14_17_physical]
  exact rawStandardPolynomial_symm 14 17
def rawEntry_7_15_15 : SparseEntry := [(53,36),(57,-24),(60,4)]
theorem rawEntry_7_15_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 15=sparseCoefficient rawEntry_7_15_15 r := by decide +kernel
theorem rawEntry_7_15_15_coordinates : sparsePolynomial 81 rawEntry_7_15_15=rawStandardCoordinates 15 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_15_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_15_15_physical : invariantSubst (rawCoordinate 7 15 15)=rawStandardPolynomial 15 15 := by
  rw [rawCoordinate_sparse 7 15 15 rawEntry_7_15_15 rawEntry_7_15_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_15_15)=_
  rw [rawEntry_7_15_15_coordinates]
  exact rawStandard_subst 15 15
def rawEntry_7_15_16 : SparseEntry := [(56,36),(59,-24),(62,4)]
theorem rawEntry_7_15_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 16=sparseCoefficient rawEntry_7_15_16 r := by decide +kernel
theorem rawEntry_7_15_16_coordinates : sparsePolynomial 81 rawEntry_7_15_16=rawStandardCoordinates 15 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_15_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_15_16_physical : invariantSubst (rawCoordinate 7 15 16)=rawStandardPolynomial 15 16 := by
  rw [rawCoordinate_sparse 7 15 16 rawEntry_7_15_16 rawEntry_7_15_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_15_16)=_
  rw [rawEntry_7_15_16_coordinates]
  exact rawStandard_subst 15 16
theorem rawEntry_7_16_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 15=sparseCoefficient rawEntry_7_15_16 r := by decide +kernel
theorem rawEntry_7_16_15_physical : invariantSubst (rawCoordinate 7 16 15)=rawStandardPolynomial 16 15 := by
  have hh : rawCoordinate 7 16 15=rawCoordinate 7 15 16 := by
    rw [rawCoordinate_sparse 7 16 15 rawEntry_7_15_16 rawEntry_7_16_15_data,rawCoordinate_sparse 7 15 16 rawEntry_7_15_16 rawEntry_7_15_16_data]
  rw [hh,rawEntry_7_15_16_physical]
  exact rawStandardPolynomial_symm 15 16
def rawEntry_7_15_17 : SparseEntry := [(59,36),(62,-24),(64,4)]
theorem rawEntry_7_15_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 17=sparseCoefficient rawEntry_7_15_17 r := by decide +kernel
theorem rawEntry_7_15_17_coordinates : sparsePolynomial 81 rawEntry_7_15_17=rawStandardCoordinates 15 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_15_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_15_17_physical : invariantSubst (rawCoordinate 7 15 17)=rawStandardPolynomial 15 17 := by
  rw [rawCoordinate_sparse 7 15 17 rawEntry_7_15_17 rawEntry_7_15_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_15_17)=_
  rw [rawEntry_7_15_17_coordinates]
  exact rawStandard_subst 15 17
theorem rawEntry_7_17_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 15=sparseCoefficient rawEntry_7_15_17 r := by decide +kernel
theorem rawEntry_7_17_15_physical : invariantSubst (rawCoordinate 7 17 15)=rawStandardPolynomial 17 15 := by
  have hh : rawCoordinate 7 17 15=rawCoordinate 7 15 17 := by
    rw [rawCoordinate_sparse 7 17 15 rawEntry_7_15_17 rawEntry_7_17_15_data,rawCoordinate_sparse 7 15 17 rawEntry_7_15_17 rawEntry_7_15_17_data]
  rw [hh,rawEntry_7_15_17_physical]
  exact rawStandardPolynomial_symm 15 17
def rawEntry_7_16_16 : SparseEntry := [(58,36),(61,-24),(63,4)]
theorem rawEntry_7_16_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 16=sparseCoefficient rawEntry_7_16_16 r := by decide +kernel
theorem rawEntry_7_16_16_coordinates : sparsePolynomial 81 rawEntry_7_16_16=rawStandardCoordinates 16 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_16_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_16_16_physical : invariantSubst (rawCoordinate 7 16 16)=rawStandardPolynomial 16 16 := by
  rw [rawCoordinate_sparse 7 16 16 rawEntry_7_16_16 rawEntry_7_16_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_16_16)=_
  rw [rawEntry_7_16_16_coordinates]
  exact rawStandard_subst 16 16
def rawEntry_7_16_17 : SparseEntry := [(61,36),(63,-24),(65,4)]
theorem rawEntry_7_16_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 17=sparseCoefficient rawEntry_7_16_17 r := by decide +kernel
theorem rawEntry_7_16_17_coordinates : sparsePolynomial 81 rawEntry_7_16_17=rawStandardCoordinates 16 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_16_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_16_17_physical : invariantSubst (rawCoordinate 7 16 17)=rawStandardPolynomial 16 17 := by
  rw [rawCoordinate_sparse 7 16 17 rawEntry_7_16_17 rawEntry_7_16_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_16_17)=_
  rw [rawEntry_7_16_17_coordinates]
  exact rawStandard_subst 16 17
theorem rawEntry_7_17_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 16=sparseCoefficient rawEntry_7_16_17 r := by decide +kernel
theorem rawEntry_7_17_16_physical : invariantSubst (rawCoordinate 7 17 16)=rawStandardPolynomial 17 16 := by
  have hh : rawCoordinate 7 17 16=rawCoordinate 7 16 17 := by
    rw [rawCoordinate_sparse 7 17 16 rawEntry_7_16_17 rawEntry_7_17_16_data,rawCoordinate_sparse 7 16 17 rawEntry_7_16_17 rawEntry_7_16_17_data]
  rw [hh,rawEntry_7_16_17_physical]
  exact rawStandardPolynomial_symm 16 17
def rawEntry_7_17_17 : SparseEntry := [(63,36),(65,-24),(66,4)]
theorem rawEntry_7_17_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 17=sparseCoefficient rawEntry_7_17_17 r := by decide +kernel
theorem rawEntry_7_17_17_coordinates : sparsePolynomial 81 rawEntry_7_17_17=rawStandardCoordinates 17 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_17_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_17_17_physical : invariantSubst (rawCoordinate 7 17 17)=rawStandardPolynomial 17 17 := by
  rw [rawCoordinate_sparse 7 17 17 rawEntry_7_17_17 rawEntry_7_17_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_17_17)=_
  rw [rawEntry_7_17_17_coordinates]
  exact rawStandard_subst 17 17
end ThomsonNegative.Certificate.Bridges
end
end
