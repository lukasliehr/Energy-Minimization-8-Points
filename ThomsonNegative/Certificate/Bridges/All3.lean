import ThomsonNegative.Certificate.Bridges.RawEntries0_00
import ThomsonNegative.Certificate.Bridges.All2
import ThomsonNegative.Certificate.Bridges.RawEntries1_00
import ThomsonNegative.Certificate.Bridges.RawEntries2_00
import ThomsonNegative.Certificate.Bridges.RawEntries3_00
import ThomsonNegative.Certificate.Bridges.RawEntries4_00
import ThomsonNegative.Certificate.Bridges.RawEntries5_00
import ThomsonNegative.Certificate.Bridges.All4
import ThomsonNegative.Certificate.Bridges.All5

/-! Amalgamation (`tools/pilot/merge.py`) of 15 modules, in this order:
  ThomsonNegative.Certificate.Bridges.RawBlock0
  ThomsonNegative.Certificate.Bridges.RawBlock1
  ThomsonNegative.Certificate.Bridges.RawBlock2
  ThomsonNegative.Certificate.Bridges.RawBlock3
  ThomsonNegative.Certificate.Bridges.RawBlock4
  ThomsonNegative.Certificate.Bridges.RawBlock5
  ThomsonNegative.Certificate.Bridges.RawEntries6_03
  ThomsonNegative.Certificate.Bridges.RawEntries6_04
  ThomsonNegative.Certificate.Bridges.RawEntries6_05
  ThomsonNegative.Certificate.Bridges.RawEntries6_06
  ThomsonNegative.Certificate.Bridges.RawBlock6
  ThomsonNegative.Certificate.Bridges.RawEntries7_00
  ThomsonNegative.Certificate.Bridges.RawEntries7_01
  ThomsonNegative.Certificate.Bridges.RawBlock7
  ThomsonNegative.Certificate.Bridges.RawCatalogue
-/

-- ===================== ThomsonNegative.Certificate.Bridges.RawBlock0 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
theorem rawBlock0_physical (i j : Fin 7) : invariantSubst (rawCoordinate 0 i.val j.val)=kernelRPolynomial 0 i.val j.val := by
  fin_cases i <;> fin_cases j
  · exact rawEntry_0_00_00_physical
  · exact rawEntry_0_00_01_physical
  · exact rawEntry_0_00_02_physical
  · exact rawEntry_0_00_03_physical
  · exact rawEntry_0_00_04_physical
  · exact rawEntry_0_00_05_physical
  · exact rawEntry_0_00_06_physical
  · exact rawEntry_0_01_00_physical
  · exact rawEntry_0_01_01_physical
  · exact rawEntry_0_01_02_physical
  · exact rawEntry_0_01_03_physical
  · exact rawEntry_0_01_04_physical
  · exact rawEntry_0_01_05_physical
  · exact rawEntry_0_01_06_physical
  · exact rawEntry_0_02_00_physical
  · exact rawEntry_0_02_01_physical
  · exact rawEntry_0_02_02_physical
  · exact rawEntry_0_02_03_physical
  · exact rawEntry_0_02_04_physical
  · exact rawEntry_0_02_05_physical
  · exact rawEntry_0_02_06_physical
  · exact rawEntry_0_03_00_physical
  · exact rawEntry_0_03_01_physical
  · exact rawEntry_0_03_02_physical
  · exact rawEntry_0_03_03_physical
  · exact rawEntry_0_03_04_physical
  · exact rawEntry_0_03_05_physical
  · exact rawEntry_0_03_06_physical
  · exact rawEntry_0_04_00_physical
  · exact rawEntry_0_04_01_physical
  · exact rawEntry_0_04_02_physical
  · exact rawEntry_0_04_03_physical
  · exact rawEntry_0_04_04_physical
  · exact rawEntry_0_04_05_physical
  · exact rawEntry_0_04_06_physical
  · exact rawEntry_0_05_00_physical
  · exact rawEntry_0_05_01_physical
  · exact rawEntry_0_05_02_physical
  · exact rawEntry_0_05_03_physical
  · exact rawEntry_0_05_04_physical
  · exact rawEntry_0_05_05_physical
  · exact rawEntry_0_05_06_physical
  · exact rawEntry_0_06_00_physical
  · exact rawEntry_0_06_01_physical
  · exact rawEntry_0_06_02_physical
  · exact rawEntry_0_06_03_physical
  · exact rawEntry_0_06_04_physical
  · exact rawEntry_0_06_05_physical
  · exact rawEntry_0_06_06_physical
#print axioms rawBlock0_physical
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawBlock1 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
theorem rawBlock1_physical (i j : Fin 6) : invariantSubst (rawCoordinate 1 i.val j.val)=kernelRPolynomial 1 i.val j.val := by
  fin_cases i <;> fin_cases j
  · exact rawEntry_1_00_00_physical
  · exact rawEntry_1_00_01_physical
  · exact rawEntry_1_00_02_physical
  · exact rawEntry_1_00_03_physical
  · exact rawEntry_1_00_04_physical
  · exact rawEntry_1_00_05_physical
  · exact rawEntry_1_01_00_physical
  · exact rawEntry_1_01_01_physical
  · exact rawEntry_1_01_02_physical
  · exact rawEntry_1_01_03_physical
  · exact rawEntry_1_01_04_physical
  · exact rawEntry_1_01_05_physical
  · exact rawEntry_1_02_00_physical
  · exact rawEntry_1_02_01_physical
  · exact rawEntry_1_02_02_physical
  · exact rawEntry_1_02_03_physical
  · exact rawEntry_1_02_04_physical
  · exact rawEntry_1_02_05_physical
  · exact rawEntry_1_03_00_physical
  · exact rawEntry_1_03_01_physical
  · exact rawEntry_1_03_02_physical
  · exact rawEntry_1_03_03_physical
  · exact rawEntry_1_03_04_physical
  · exact rawEntry_1_03_05_physical
  · exact rawEntry_1_04_00_physical
  · exact rawEntry_1_04_01_physical
  · exact rawEntry_1_04_02_physical
  · exact rawEntry_1_04_03_physical
  · exact rawEntry_1_04_04_physical
  · exact rawEntry_1_04_05_physical
  · exact rawEntry_1_05_00_physical
  · exact rawEntry_1_05_01_physical
  · exact rawEntry_1_05_02_physical
  · exact rawEntry_1_05_03_physical
  · exact rawEntry_1_05_04_physical
  · exact rawEntry_1_05_05_physical
#print axioms rawBlock1_physical
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawBlock2 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
theorem rawBlock2_physical (i j : Fin 5) : invariantSubst (rawCoordinate 2 i.val j.val)=kernelRPolynomial 2 i.val j.val := by
  fin_cases i <;> fin_cases j
  · exact rawEntry_2_00_00_physical
  · exact rawEntry_2_00_01_physical
  · exact rawEntry_2_00_02_physical
  · exact rawEntry_2_00_03_physical
  · exact rawEntry_2_00_04_physical
  · exact rawEntry_2_01_00_physical
  · exact rawEntry_2_01_01_physical
  · exact rawEntry_2_01_02_physical
  · exact rawEntry_2_01_03_physical
  · exact rawEntry_2_01_04_physical
  · exact rawEntry_2_02_00_physical
  · exact rawEntry_2_02_01_physical
  · exact rawEntry_2_02_02_physical
  · exact rawEntry_2_02_03_physical
  · exact rawEntry_2_02_04_physical
  · exact rawEntry_2_03_00_physical
  · exact rawEntry_2_03_01_physical
  · exact rawEntry_2_03_02_physical
  · exact rawEntry_2_03_03_physical
  · exact rawEntry_2_03_04_physical
  · exact rawEntry_2_04_00_physical
  · exact rawEntry_2_04_01_physical
  · exact rawEntry_2_04_02_physical
  · exact rawEntry_2_04_03_physical
  · exact rawEntry_2_04_04_physical
#print axioms rawBlock2_physical
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawBlock3 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
theorem rawBlock3_physical (i j : Fin 4) : invariantSubst (rawCoordinate 3 i.val j.val)=kernelRPolynomial 3 i.val j.val := by
  fin_cases i <;> fin_cases j
  · exact rawEntry_3_00_00_physical
  · exact rawEntry_3_00_01_physical
  · exact rawEntry_3_00_02_physical
  · exact rawEntry_3_00_03_physical
  · exact rawEntry_3_01_00_physical
  · exact rawEntry_3_01_01_physical
  · exact rawEntry_3_01_02_physical
  · exact rawEntry_3_01_03_physical
  · exact rawEntry_3_02_00_physical
  · exact rawEntry_3_02_01_physical
  · exact rawEntry_3_02_02_physical
  · exact rawEntry_3_02_03_physical
  · exact rawEntry_3_03_00_physical
  · exact rawEntry_3_03_01_physical
  · exact rawEntry_3_03_02_physical
  · exact rawEntry_3_03_03_physical
#print axioms rawBlock3_physical
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawBlock4 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
theorem rawBlock4_physical (i j : Fin 3) : invariantSubst (rawCoordinate 4 i.val j.val)=kernelRPolynomial 4 i.val j.val := by
  fin_cases i <;> fin_cases j
  · exact rawEntry_4_00_00_physical
  · exact rawEntry_4_00_01_physical
  · exact rawEntry_4_00_02_physical
  · exact rawEntry_4_01_00_physical
  · exact rawEntry_4_01_01_physical
  · exact rawEntry_4_01_02_physical
  · exact rawEntry_4_02_00_physical
  · exact rawEntry_4_02_01_physical
  · exact rawEntry_4_02_02_physical
#print axioms rawBlock4_physical
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawBlock5 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
theorem rawBlock5_physical (i j : Fin 2) : invariantSubst (rawCoordinate 5 i.val j.val)=kernelRPolynomial 5 i.val j.val := by
  fin_cases i <;> fin_cases j
  · exact rawEntry_5_00_00_physical
  · exact rawEntry_5_00_01_physical
  · exact rawEntry_5_01_00_physical
  · exact rawEntry_5_01_01_physical
#print axioms rawBlock5_physical
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries6_03 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_6_04_06 : SparseEntry := [(20,1)]
theorem rawEntry_6_04_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 6=sparseCoefficient rawEntry_6_04_06 r := by decide +kernel
theorem rawEntry_6_04_06_coordinates : sparsePolynomial 1 rawEntry_6_04_06=rawPlusCoordinates 4 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_06,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_06_physical : invariantSubst (rawCoordinate 6 4 6)=rawPlusPolynomial 4 6 := by
  rw [rawCoordinate_sparse 6 4 6 rawEntry_6_04_06 rawEntry_6_04_06_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_06)=_
  rw [rawEntry_6_04_06_coordinates]
  exact rawPlus_subst 4 6
theorem rawEntry_6_06_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 4=sparseCoefficient rawEntry_6_04_06 r := by decide +kernel
theorem rawEntry_6_06_04_physical : invariantSubst (rawCoordinate 6 6 4)=rawPlusPolynomial 6 4 := by
  have hh : rawCoordinate 6 6 4=rawCoordinate 6 4 6 := by
    rw [rawCoordinate_sparse 6 6 4 rawEntry_6_04_06 rawEntry_6_06_04_data,rawCoordinate_sparse 6 4 6 rawEntry_6_04_06 rawEntry_6_04_06_data]
  rw [hh,rawEntry_6_04_06_physical]
  exact rawPlusPolynomial_symm 4 6
def rawEntry_6_04_07 : SparseEntry := [(23,1)]
theorem rawEntry_6_04_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 7=sparseCoefficient rawEntry_6_04_07 r := by decide +kernel
theorem rawEntry_6_04_07_coordinates : sparsePolynomial 1 rawEntry_6_04_07=rawPlusCoordinates 4 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_07,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_07_physical : invariantSubst (rawCoordinate 6 4 7)=rawPlusPolynomial 4 7 := by
  rw [rawCoordinate_sparse 6 4 7 rawEntry_6_04_07 rawEntry_6_04_07_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_07)=_
  rw [rawEntry_6_04_07_coordinates]
  exact rawPlus_subst 4 7
theorem rawEntry_6_07_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 4=sparseCoefficient rawEntry_6_04_07 r := by decide +kernel
theorem rawEntry_6_07_04_physical : invariantSubst (rawCoordinate 6 7 4)=rawPlusPolynomial 7 4 := by
  have hh : rawCoordinate 6 7 4=rawCoordinate 6 4 7 := by
    rw [rawCoordinate_sparse 6 7 4 rawEntry_6_04_07 rawEntry_6_07_04_data,rawCoordinate_sparse 6 4 7 rawEntry_6_04_07 rawEntry_6_04_07_data]
  rw [hh,rawEntry_6_04_07_physical]
  exact rawPlusPolynomial_symm 4 7
def rawEntry_6_04_08 : SparseEntry := [(24,1)]
theorem rawEntry_6_04_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 8=sparseCoefficient rawEntry_6_04_08 r := by decide +kernel
theorem rawEntry_6_04_08_coordinates : sparsePolynomial 1 rawEntry_6_04_08=rawPlusCoordinates 4 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_08,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_08_physical : invariantSubst (rawCoordinate 6 4 8)=rawPlusPolynomial 4 8 := by
  rw [rawCoordinate_sparse 6 4 8 rawEntry_6_04_08 rawEntry_6_04_08_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_08)=_
  rw [rawEntry_6_04_08_coordinates]
  exact rawPlus_subst 4 8
theorem rawEntry_6_08_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 4=sparseCoefficient rawEntry_6_04_08 r := by decide +kernel
theorem rawEntry_6_08_04_physical : invariantSubst (rawCoordinate 6 8 4)=rawPlusPolynomial 8 4 := by
  have hh : rawCoordinate 6 8 4=rawCoordinate 6 4 8 := by
    rw [rawCoordinate_sparse 6 8 4 rawEntry_6_04_08 rawEntry_6_08_04_data,rawCoordinate_sparse 6 4 8 rawEntry_6_04_08 rawEntry_6_04_08_data]
  rw [hh,rawEntry_6_04_08_physical]
  exact rawPlusPolynomial_symm 4 8
def rawEntry_6_04_09 : SparseEntry := [(26,1)]
theorem rawEntry_6_04_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 9=sparseCoefficient rawEntry_6_04_09 r := by decide +kernel
theorem rawEntry_6_04_09_coordinates : sparsePolynomial 1 rawEntry_6_04_09=rawPlusCoordinates 4 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_09,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_09_physical : invariantSubst (rawCoordinate 6 4 9)=rawPlusPolynomial 4 9 := by
  rw [rawCoordinate_sparse 6 4 9 rawEntry_6_04_09 rawEntry_6_04_09_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_09)=_
  rw [rawEntry_6_04_09_coordinates]
  exact rawPlus_subst 4 9
theorem rawEntry_6_09_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 4=sparseCoefficient rawEntry_6_04_09 r := by decide +kernel
theorem rawEntry_6_09_04_physical : invariantSubst (rawCoordinate 6 9 4)=rawPlusPolynomial 9 4 := by
  have hh : rawCoordinate 6 9 4=rawCoordinate 6 4 9 := by
    rw [rawCoordinate_sparse 6 9 4 rawEntry_6_04_09 rawEntry_6_09_04_data,rawCoordinate_sparse 6 4 9 rawEntry_6_04_09 rawEntry_6_04_09_data]
  rw [hh,rawEntry_6_04_09_physical]
  exact rawPlusPolynomial_symm 4 9
def rawEntry_6_04_10 : SparseEntry := [(28,1)]
theorem rawEntry_6_04_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 10=sparseCoefficient rawEntry_6_04_10 r := by decide +kernel
theorem rawEntry_6_04_10_coordinates : sparsePolynomial 1 rawEntry_6_04_10=rawPlusCoordinates 4 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_10_physical : invariantSubst (rawCoordinate 6 4 10)=rawPlusPolynomial 4 10 := by
  rw [rawCoordinate_sparse 6 4 10 rawEntry_6_04_10 rawEntry_6_04_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_10)=_
  rw [rawEntry_6_04_10_coordinates]
  exact rawPlus_subst 4 10
theorem rawEntry_6_10_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 4=sparseCoefficient rawEntry_6_04_10 r := by decide +kernel
theorem rawEntry_6_10_04_physical : invariantSubst (rawCoordinate 6 10 4)=rawPlusPolynomial 10 4 := by
  have hh : rawCoordinate 6 10 4=rawCoordinate 6 4 10 := by
    rw [rawCoordinate_sparse 6 10 4 rawEntry_6_04_10 rawEntry_6_10_04_data,rawCoordinate_sparse 6 4 10 rawEntry_6_04_10 rawEntry_6_04_10_data]
  rw [hh,rawEntry_6_04_10_physical]
  exact rawPlusPolynomial_symm 4 10
def rawEntry_6_04_11 : SparseEntry := [(31,1)]
theorem rawEntry_6_04_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 11=sparseCoefficient rawEntry_6_04_11 r := by decide +kernel
theorem rawEntry_6_04_11_coordinates : sparsePolynomial 1 rawEntry_6_04_11=rawPlusCoordinates 4 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_11_physical : invariantSubst (rawCoordinate 6 4 11)=rawPlusPolynomial 4 11 := by
  rw [rawCoordinate_sparse 6 4 11 rawEntry_6_04_11 rawEntry_6_04_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_11)=_
  rw [rawEntry_6_04_11_coordinates]
  exact rawPlus_subst 4 11
theorem rawEntry_6_11_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 4=sparseCoefficient rawEntry_6_04_11 r := by decide +kernel
theorem rawEntry_6_11_04_physical : invariantSubst (rawCoordinate 6 11 4)=rawPlusPolynomial 11 4 := by
  have hh : rawCoordinate 6 11 4=rawCoordinate 6 4 11 := by
    rw [rawCoordinate_sparse 6 11 4 rawEntry_6_04_11 rawEntry_6_11_04_data,rawCoordinate_sparse 6 4 11 rawEntry_6_04_11 rawEntry_6_04_11_data]
  rw [hh,rawEntry_6_04_11_physical]
  exact rawPlusPolynomial_symm 4 11
def rawEntry_6_04_12 : SparseEntry := [(33,1)]
theorem rawEntry_6_04_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 12=sparseCoefficient rawEntry_6_04_12 r := by decide +kernel
theorem rawEntry_6_04_12_coordinates : sparsePolynomial 1 rawEntry_6_04_12=rawPlusCoordinates 4 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_12_physical : invariantSubst (rawCoordinate 6 4 12)=rawPlusPolynomial 4 12 := by
  rw [rawCoordinate_sparse 6 4 12 rawEntry_6_04_12 rawEntry_6_04_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_12)=_
  rw [rawEntry_6_04_12_coordinates]
  exact rawPlus_subst 4 12
theorem rawEntry_6_12_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 4=sparseCoefficient rawEntry_6_04_12 r := by decide +kernel
theorem rawEntry_6_12_04_physical : invariantSubst (rawCoordinate 6 12 4)=rawPlusPolynomial 12 4 := by
  have hh : rawCoordinate 6 12 4=rawCoordinate 6 4 12 := by
    rw [rawCoordinate_sparse 6 12 4 rawEntry_6_04_12 rawEntry_6_12_04_data,rawCoordinate_sparse 6 4 12 rawEntry_6_04_12 rawEntry_6_04_12_data]
  rw [hh,rawEntry_6_04_12_physical]
  exact rawPlusPolynomial_symm 4 12
def rawEntry_6_04_13 : SparseEntry := [(34,1)]
theorem rawEntry_6_04_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 13=sparseCoefficient rawEntry_6_04_13 r := by decide +kernel
theorem rawEntry_6_04_13_coordinates : sparsePolynomial 1 rawEntry_6_04_13=rawPlusCoordinates 4 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_13_physical : invariantSubst (rawCoordinate 6 4 13)=rawPlusPolynomial 4 13 := by
  rw [rawCoordinate_sparse 6 4 13 rawEntry_6_04_13 rawEntry_6_04_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_13)=_
  rw [rawEntry_6_04_13_coordinates]
  exact rawPlus_subst 4 13
theorem rawEntry_6_13_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 4=sparseCoefficient rawEntry_6_04_13 r := by decide +kernel
theorem rawEntry_6_13_04_physical : invariantSubst (rawCoordinate 6 13 4)=rawPlusPolynomial 13 4 := by
  have hh : rawCoordinate 6 13 4=rawCoordinate 6 4 13 := by
    rw [rawCoordinate_sparse 6 13 4 rawEntry_6_04_13 rawEntry_6_13_04_data,rawCoordinate_sparse 6 4 13 rawEntry_6_04_13 rawEntry_6_04_13_data]
  rw [hh,rawEntry_6_04_13_physical]
  exact rawPlusPolynomial_symm 4 13
def rawEntry_6_04_14 : SparseEntry := [(36,1)]
theorem rawEntry_6_04_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 14=sparseCoefficient rawEntry_6_04_14 r := by decide +kernel
theorem rawEntry_6_04_14_coordinates : sparsePolynomial 1 rawEntry_6_04_14=rawPlusCoordinates 4 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_14_physical : invariantSubst (rawCoordinate 6 4 14)=rawPlusPolynomial 4 14 := by
  rw [rawCoordinate_sparse 6 4 14 rawEntry_6_04_14 rawEntry_6_04_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_14)=_
  rw [rawEntry_6_04_14_coordinates]
  exact rawPlus_subst 4 14
theorem rawEntry_6_14_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 4=sparseCoefficient rawEntry_6_04_14 r := by decide +kernel
theorem rawEntry_6_14_04_physical : invariantSubst (rawCoordinate 6 14 4)=rawPlusPolynomial 14 4 := by
  have hh : rawCoordinate 6 14 4=rawCoordinate 6 4 14 := by
    rw [rawCoordinate_sparse 6 14 4 rawEntry_6_04_14 rawEntry_6_14_04_data,rawCoordinate_sparse 6 4 14 rawEntry_6_04_14 rawEntry_6_04_14_data]
  rw [hh,rawEntry_6_04_14_physical]
  exact rawPlusPolynomial_symm 4 14
def rawEntry_6_04_15 : SparseEntry := [(38,1)]
theorem rawEntry_6_04_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 15=sparseCoefficient rawEntry_6_04_15 r := by decide +kernel
theorem rawEntry_6_04_15_coordinates : sparsePolynomial 1 rawEntry_6_04_15=rawPlusCoordinates 4 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_15_physical : invariantSubst (rawCoordinate 6 4 15)=rawPlusPolynomial 4 15 := by
  rw [rawCoordinate_sparse 6 4 15 rawEntry_6_04_15 rawEntry_6_04_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_15)=_
  rw [rawEntry_6_04_15_coordinates]
  exact rawPlus_subst 4 15
theorem rawEntry_6_15_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 4=sparseCoefficient rawEntry_6_04_15 r := by decide +kernel
theorem rawEntry_6_15_04_physical : invariantSubst (rawCoordinate 6 15 4)=rawPlusPolynomial 15 4 := by
  have hh : rawCoordinate 6 15 4=rawCoordinate 6 4 15 := by
    rw [rawCoordinate_sparse 6 15 4 rawEntry_6_04_15 rawEntry_6_15_04_data,rawCoordinate_sparse 6 4 15 rawEntry_6_04_15 rawEntry_6_04_15_data]
  rw [hh,rawEntry_6_04_15_physical]
  exact rawPlusPolynomial_symm 4 15
def rawEntry_6_05_05 : SparseEntry := [(19,1)]
theorem rawEntry_6_05_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 5=sparseCoefficient rawEntry_6_05_05 r := by decide +kernel
theorem rawEntry_6_05_05_coordinates : sparsePolynomial 1 rawEntry_6_05_05=rawPlusCoordinates 5 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_05,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_05_physical : invariantSubst (rawCoordinate 6 5 5)=rawPlusPolynomial 5 5 := by
  rw [rawCoordinate_sparse 6 5 5 rawEntry_6_05_05 rawEntry_6_05_05_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_05)=_
  rw [rawEntry_6_05_05_coordinates]
  exact rawPlus_subst 5 5
def rawEntry_6_05_06 : SparseEntry := [(21,1)]
theorem rawEntry_6_05_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 6=sparseCoefficient rawEntry_6_05_06 r := by decide +kernel
theorem rawEntry_6_05_06_coordinates : sparsePolynomial 1 rawEntry_6_05_06=rawPlusCoordinates 5 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_06,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_06_physical : invariantSubst (rawCoordinate 6 5 6)=rawPlusPolynomial 5 6 := by
  rw [rawCoordinate_sparse 6 5 6 rawEntry_6_05_06 rawEntry_6_05_06_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_06)=_
  rw [rawEntry_6_05_06_coordinates]
  exact rawPlus_subst 5 6
theorem rawEntry_6_06_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 5=sparseCoefficient rawEntry_6_05_06 r := by decide +kernel
theorem rawEntry_6_06_05_physical : invariantSubst (rawCoordinate 6 6 5)=rawPlusPolynomial 6 5 := by
  have hh : rawCoordinate 6 6 5=rawCoordinate 6 5 6 := by
    rw [rawCoordinate_sparse 6 6 5 rawEntry_6_05_06 rawEntry_6_06_05_data,rawCoordinate_sparse 6 5 6 rawEntry_6_05_06 rawEntry_6_05_06_data]
  rw [hh,rawEntry_6_05_06_physical]
  exact rawPlusPolynomial_symm 5 6
def rawEntry_6_05_07 : SparseEntry := [(25,1)]
theorem rawEntry_6_05_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 7=sparseCoefficient rawEntry_6_05_07 r := by decide +kernel
theorem rawEntry_6_05_07_coordinates : sparsePolynomial 1 rawEntry_6_05_07=rawPlusCoordinates 5 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_07,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_07_physical : invariantSubst (rawCoordinate 6 5 7)=rawPlusPolynomial 5 7 := by
  rw [rawCoordinate_sparse 6 5 7 rawEntry_6_05_07 rawEntry_6_05_07_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_07)=_
  rw [rawEntry_6_05_07_coordinates]
  exact rawPlus_subst 5 7
theorem rawEntry_6_07_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 5=sparseCoefficient rawEntry_6_05_07 r := by decide +kernel
theorem rawEntry_6_07_05_physical : invariantSubst (rawCoordinate 6 7 5)=rawPlusPolynomial 7 5 := by
  have hh : rawCoordinate 6 7 5=rawCoordinate 6 5 7 := by
    rw [rawCoordinate_sparse 6 7 5 rawEntry_6_05_07 rawEntry_6_07_05_data,rawCoordinate_sparse 6 5 7 rawEntry_6_05_07 rawEntry_6_05_07_data]
  rw [hh,rawEntry_6_05_07_physical]
  exact rawPlusPolynomial_symm 5 7
def rawEntry_6_05_08 : SparseEntry := [(26,1)]
theorem rawEntry_6_05_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 8=sparseCoefficient rawEntry_6_05_08 r := by decide +kernel
theorem rawEntry_6_05_08_coordinates : sparsePolynomial 1 rawEntry_6_05_08=rawPlusCoordinates 5 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_08,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_08_physical : invariantSubst (rawCoordinate 6 5 8)=rawPlusPolynomial 5 8 := by
  rw [rawCoordinate_sparse 6 5 8 rawEntry_6_05_08 rawEntry_6_05_08_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_08)=_
  rw [rawEntry_6_05_08_coordinates]
  exact rawPlus_subst 5 8
theorem rawEntry_6_08_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 5=sparseCoefficient rawEntry_6_05_08 r := by decide +kernel
theorem rawEntry_6_08_05_physical : invariantSubst (rawCoordinate 6 8 5)=rawPlusPolynomial 8 5 := by
  have hh : rawCoordinate 6 8 5=rawCoordinate 6 5 8 := by
    rw [rawCoordinate_sparse 6 8 5 rawEntry_6_05_08 rawEntry_6_08_05_data,rawCoordinate_sparse 6 5 8 rawEntry_6_05_08 rawEntry_6_05_08_data]
  rw [hh,rawEntry_6_05_08_physical]
  exact rawPlusPolynomial_symm 5 8
def rawEntry_6_05_09 : SparseEntry := [(27,1)]
theorem rawEntry_6_05_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 9=sparseCoefficient rawEntry_6_05_09 r := by decide +kernel
theorem rawEntry_6_05_09_coordinates : sparsePolynomial 1 rawEntry_6_05_09=rawPlusCoordinates 5 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_09,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_09_physical : invariantSubst (rawCoordinate 6 5 9)=rawPlusPolynomial 5 9 := by
  rw [rawCoordinate_sparse 6 5 9 rawEntry_6_05_09 rawEntry_6_05_09_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_09)=_
  rw [rawEntry_6_05_09_coordinates]
  exact rawPlus_subst 5 9
theorem rawEntry_6_09_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 5=sparseCoefficient rawEntry_6_05_09 r := by decide +kernel
theorem rawEntry_6_09_05_physical : invariantSubst (rawCoordinate 6 9 5)=rawPlusPolynomial 9 5 := by
  have hh : rawCoordinate 6 9 5=rawCoordinate 6 5 9 := by
    rw [rawCoordinate_sparse 6 9 5 rawEntry_6_05_09 rawEntry_6_09_05_data,rawCoordinate_sparse 6 5 9 rawEntry_6_05_09 rawEntry_6_05_09_data]
  rw [hh,rawEntry_6_05_09_physical]
  exact rawPlusPolynomial_symm 5 9
def rawEntry_6_05_10 : SparseEntry := [(29,1)]
theorem rawEntry_6_05_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 10=sparseCoefficient rawEntry_6_05_10 r := by decide +kernel
theorem rawEntry_6_05_10_coordinates : sparsePolynomial 1 rawEntry_6_05_10=rawPlusCoordinates 5 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_10_physical : invariantSubst (rawCoordinate 6 5 10)=rawPlusPolynomial 5 10 := by
  rw [rawCoordinate_sparse 6 5 10 rawEntry_6_05_10 rawEntry_6_05_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_10)=_
  rw [rawEntry_6_05_10_coordinates]
  exact rawPlus_subst 5 10
theorem rawEntry_6_10_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 5=sparseCoefficient rawEntry_6_05_10 r := by decide +kernel
theorem rawEntry_6_10_05_physical : invariantSubst (rawCoordinate 6 10 5)=rawPlusPolynomial 10 5 := by
  have hh : rawCoordinate 6 10 5=rawCoordinate 6 5 10 := by
    rw [rawCoordinate_sparse 6 10 5 rawEntry_6_05_10 rawEntry_6_10_05_data,rawCoordinate_sparse 6 5 10 rawEntry_6_05_10 rawEntry_6_05_10_data]
  rw [hh,rawEntry_6_05_10_physical]
  exact rawPlusPolynomial_symm 5 10
def rawEntry_6_05_11 : SparseEntry := [(33,1)]
theorem rawEntry_6_05_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 11=sparseCoefficient rawEntry_6_05_11 r := by decide +kernel
theorem rawEntry_6_05_11_coordinates : sparsePolynomial 1 rawEntry_6_05_11=rawPlusCoordinates 5 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_11_physical : invariantSubst (rawCoordinate 6 5 11)=rawPlusPolynomial 5 11 := by
  rw [rawCoordinate_sparse 6 5 11 rawEntry_6_05_11 rawEntry_6_05_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_11)=_
  rw [rawEntry_6_05_11_coordinates]
  exact rawPlus_subst 5 11
theorem rawEntry_6_11_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 5=sparseCoefficient rawEntry_6_05_11 r := by decide +kernel
theorem rawEntry_6_11_05_physical : invariantSubst (rawCoordinate 6 11 5)=rawPlusPolynomial 11 5 := by
  have hh : rawCoordinate 6 11 5=rawCoordinate 6 5 11 := by
    rw [rawCoordinate_sparse 6 11 5 rawEntry_6_05_11 rawEntry_6_11_05_data,rawCoordinate_sparse 6 5 11 rawEntry_6_05_11 rawEntry_6_05_11_data]
  rw [hh,rawEntry_6_05_11_physical]
  exact rawPlusPolynomial_symm 5 11
def rawEntry_6_05_12 : SparseEntry := [(35,1)]
theorem rawEntry_6_05_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 12=sparseCoefficient rawEntry_6_05_12 r := by decide +kernel
theorem rawEntry_6_05_12_coordinates : sparsePolynomial 1 rawEntry_6_05_12=rawPlusCoordinates 5 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_12_physical : invariantSubst (rawCoordinate 6 5 12)=rawPlusPolynomial 5 12 := by
  rw [rawCoordinate_sparse 6 5 12 rawEntry_6_05_12 rawEntry_6_05_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_12)=_
  rw [rawEntry_6_05_12_coordinates]
  exact rawPlus_subst 5 12
theorem rawEntry_6_12_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 5=sparseCoefficient rawEntry_6_05_12 r := by decide +kernel
theorem rawEntry_6_12_05_physical : invariantSubst (rawCoordinate 6 12 5)=rawPlusPolynomial 12 5 := by
  have hh : rawCoordinate 6 12 5=rawCoordinate 6 5 12 := by
    rw [rawCoordinate_sparse 6 12 5 rawEntry_6_05_12 rawEntry_6_12_05_data,rawCoordinate_sparse 6 5 12 rawEntry_6_05_12 rawEntry_6_05_12_data]
  rw [hh,rawEntry_6_05_12_physical]
  exact rawPlusPolynomial_symm 5 12
def rawEntry_6_05_13 : SparseEntry := [(36,1)]
theorem rawEntry_6_05_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 13=sparseCoefficient rawEntry_6_05_13 r := by decide +kernel
theorem rawEntry_6_05_13_coordinates : sparsePolynomial 1 rawEntry_6_05_13=rawPlusCoordinates 5 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_13_physical : invariantSubst (rawCoordinate 6 5 13)=rawPlusPolynomial 5 13 := by
  rw [rawCoordinate_sparse 6 5 13 rawEntry_6_05_13 rawEntry_6_05_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_13)=_
  rw [rawEntry_6_05_13_coordinates]
  exact rawPlus_subst 5 13
theorem rawEntry_6_13_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 5=sparseCoefficient rawEntry_6_05_13 r := by decide +kernel
theorem rawEntry_6_13_05_physical : invariantSubst (rawCoordinate 6 13 5)=rawPlusPolynomial 13 5 := by
  have hh : rawCoordinate 6 13 5=rawCoordinate 6 5 13 := by
    rw [rawCoordinate_sparse 6 13 5 rawEntry_6_05_13 rawEntry_6_13_05_data,rawCoordinate_sparse 6 5 13 rawEntry_6_05_13 rawEntry_6_05_13_data]
  rw [hh,rawEntry_6_05_13_physical]
  exact rawPlusPolynomial_symm 5 13
def rawEntry_6_05_14 : SparseEntry := [(37,1)]
theorem rawEntry_6_05_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 14=sparseCoefficient rawEntry_6_05_14 r := by decide +kernel
theorem rawEntry_6_05_14_coordinates : sparsePolynomial 1 rawEntry_6_05_14=rawPlusCoordinates 5 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_14_physical : invariantSubst (rawCoordinate 6 5 14)=rawPlusPolynomial 5 14 := by
  rw [rawCoordinate_sparse 6 5 14 rawEntry_6_05_14 rawEntry_6_05_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_14)=_
  rw [rawEntry_6_05_14_coordinates]
  exact rawPlus_subst 5 14
theorem rawEntry_6_14_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 5=sparseCoefficient rawEntry_6_05_14 r := by decide +kernel
theorem rawEntry_6_14_05_physical : invariantSubst (rawCoordinate 6 14 5)=rawPlusPolynomial 14 5 := by
  have hh : rawCoordinate 6 14 5=rawCoordinate 6 5 14 := by
    rw [rawCoordinate_sparse 6 14 5 rawEntry_6_05_14 rawEntry_6_14_05_data,rawCoordinate_sparse 6 5 14 rawEntry_6_05_14 rawEntry_6_05_14_data]
  rw [hh,rawEntry_6_05_14_physical]
  exact rawPlusPolynomial_symm 5 14
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries6_04 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_6_05_15 : SparseEntry := [(39,1)]
theorem rawEntry_6_05_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 15=sparseCoefficient rawEntry_6_05_15 r := by decide +kernel
theorem rawEntry_6_05_15_coordinates : sparsePolynomial 1 rawEntry_6_05_15=rawPlusCoordinates 5 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_05_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_05_15_physical : invariantSubst (rawCoordinate 6 5 15)=rawPlusPolynomial 5 15 := by
  rw [rawCoordinate_sparse 6 5 15 rawEntry_6_05_15 rawEntry_6_05_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_05_15)=_
  rw [rawEntry_6_05_15_coordinates]
  exact rawPlus_subst 5 15
theorem rawEntry_6_15_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 5=sparseCoefficient rawEntry_6_05_15 r := by decide +kernel
theorem rawEntry_6_15_05_physical : invariantSubst (rawCoordinate 6 15 5)=rawPlusPolynomial 15 5 := by
  have hh : rawCoordinate 6 15 5=rawCoordinate 6 5 15 := by
    rw [rawCoordinate_sparse 6 15 5 rawEntry_6_05_15 rawEntry_6_15_05_data,rawCoordinate_sparse 6 5 15 rawEntry_6_05_15 rawEntry_6_05_15_data]
  rw [hh,rawEntry_6_05_15_physical]
  exact rawPlusPolynomial_symm 5 15
def rawEntry_6_06_06 : SparseEntry := [(22,1)]
theorem rawEntry_6_06_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 6=sparseCoefficient rawEntry_6_06_06 r := by decide +kernel
theorem rawEntry_6_06_06_coordinates : sparsePolynomial 1 rawEntry_6_06_06=rawPlusCoordinates 6 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_06_06,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_06_06_physical : invariantSubst (rawCoordinate 6 6 6)=rawPlusPolynomial 6 6 := by
  rw [rawCoordinate_sparse 6 6 6 rawEntry_6_06_06 rawEntry_6_06_06_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_06_06)=_
  rw [rawEntry_6_06_06_coordinates]
  exact rawPlus_subst 6 6
def rawEntry_6_06_07 : SparseEntry := [(27,1)]
theorem rawEntry_6_06_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 7=sparseCoefficient rawEntry_6_06_07 r := by decide +kernel
theorem rawEntry_6_06_07_coordinates : sparsePolynomial 1 rawEntry_6_06_07=rawPlusCoordinates 6 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_06_07,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_06_07_physical : invariantSubst (rawCoordinate 6 6 7)=rawPlusPolynomial 6 7 := by
  rw [rawCoordinate_sparse 6 6 7 rawEntry_6_06_07 rawEntry_6_06_07_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_06_07)=_
  rw [rawEntry_6_06_07_coordinates]
  exact rawPlus_subst 6 7
theorem rawEntry_6_07_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 6=sparseCoefficient rawEntry_6_06_07 r := by decide +kernel
theorem rawEntry_6_07_06_physical : invariantSubst (rawCoordinate 6 7 6)=rawPlusPolynomial 7 6 := by
  have hh : rawCoordinate 6 7 6=rawCoordinate 6 6 7 := by
    rw [rawCoordinate_sparse 6 7 6 rawEntry_6_06_07 rawEntry_6_07_06_data,rawCoordinate_sparse 6 6 7 rawEntry_6_06_07 rawEntry_6_06_07_data]
  rw [hh,rawEntry_6_06_07_physical]
  exact rawPlusPolynomial_symm 6 7
def rawEntry_6_06_08 : SparseEntry := [(28,1)]
theorem rawEntry_6_06_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 8=sparseCoefficient rawEntry_6_06_08 r := by decide +kernel
theorem rawEntry_6_06_08_coordinates : sparsePolynomial 1 rawEntry_6_06_08=rawPlusCoordinates 6 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_06_08,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_06_08_physical : invariantSubst (rawCoordinate 6 6 8)=rawPlusPolynomial 6 8 := by
  rw [rawCoordinate_sparse 6 6 8 rawEntry_6_06_08 rawEntry_6_06_08_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_06_08)=_
  rw [rawEntry_6_06_08_coordinates]
  exact rawPlus_subst 6 8
theorem rawEntry_6_08_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 6=sparseCoefficient rawEntry_6_06_08 r := by decide +kernel
theorem rawEntry_6_08_06_physical : invariantSubst (rawCoordinate 6 8 6)=rawPlusPolynomial 8 6 := by
  have hh : rawCoordinate 6 8 6=rawCoordinate 6 6 8 := by
    rw [rawCoordinate_sparse 6 8 6 rawEntry_6_06_08 rawEntry_6_08_06_data,rawCoordinate_sparse 6 6 8 rawEntry_6_06_08 rawEntry_6_06_08_data]
  rw [hh,rawEntry_6_06_08_physical]
  exact rawPlusPolynomial_symm 6 8
def rawEntry_6_06_09 : SparseEntry := [(29,1)]
theorem rawEntry_6_06_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 9=sparseCoefficient rawEntry_6_06_09 r := by decide +kernel
theorem rawEntry_6_06_09_coordinates : sparsePolynomial 1 rawEntry_6_06_09=rawPlusCoordinates 6 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_06_09,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_06_09_physical : invariantSubst (rawCoordinate 6 6 9)=rawPlusPolynomial 6 9 := by
  rw [rawCoordinate_sparse 6 6 9 rawEntry_6_06_09 rawEntry_6_06_09_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_06_09)=_
  rw [rawEntry_6_06_09_coordinates]
  exact rawPlus_subst 6 9
theorem rawEntry_6_09_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 6=sparseCoefficient rawEntry_6_06_09 r := by decide +kernel
theorem rawEntry_6_09_06_physical : invariantSubst (rawCoordinate 6 9 6)=rawPlusPolynomial 9 6 := by
  have hh : rawCoordinate 6 9 6=rawCoordinate 6 6 9 := by
    rw [rawCoordinate_sparse 6 9 6 rawEntry_6_06_09 rawEntry_6_09_06_data,rawCoordinate_sparse 6 6 9 rawEntry_6_06_09 rawEntry_6_06_09_data]
  rw [hh,rawEntry_6_06_09_physical]
  exact rawPlusPolynomial_symm 6 9
def rawEntry_6_06_10 : SparseEntry := [(30,1)]
theorem rawEntry_6_06_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 10=sparseCoefficient rawEntry_6_06_10 r := by decide +kernel
theorem rawEntry_6_06_10_coordinates : sparsePolynomial 1 rawEntry_6_06_10=rawPlusCoordinates 6 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_06_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_06_10_physical : invariantSubst (rawCoordinate 6 6 10)=rawPlusPolynomial 6 10 := by
  rw [rawCoordinate_sparse 6 6 10 rawEntry_6_06_10 rawEntry_6_06_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_06_10)=_
  rw [rawEntry_6_06_10_coordinates]
  exact rawPlus_subst 6 10
theorem rawEntry_6_10_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 6=sparseCoefficient rawEntry_6_06_10 r := by decide +kernel
theorem rawEntry_6_10_06_physical : invariantSubst (rawCoordinate 6 10 6)=rawPlusPolynomial 10 6 := by
  have hh : rawCoordinate 6 10 6=rawCoordinate 6 6 10 := by
    rw [rawCoordinate_sparse 6 10 6 rawEntry_6_06_10 rawEntry_6_10_06_data,rawCoordinate_sparse 6 6 10 rawEntry_6_06_10 rawEntry_6_06_10_data]
  rw [hh,rawEntry_6_06_10_physical]
  exact rawPlusPolynomial_symm 6 10
def rawEntry_6_06_11 : SparseEntry := [(36,1)]
theorem rawEntry_6_06_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 11=sparseCoefficient rawEntry_6_06_11 r := by decide +kernel
theorem rawEntry_6_06_11_coordinates : sparsePolynomial 1 rawEntry_6_06_11=rawPlusCoordinates 6 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_06_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_06_11_physical : invariantSubst (rawCoordinate 6 6 11)=rawPlusPolynomial 6 11 := by
  rw [rawCoordinate_sparse 6 6 11 rawEntry_6_06_11 rawEntry_6_06_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_06_11)=_
  rw [rawEntry_6_06_11_coordinates]
  exact rawPlus_subst 6 11
theorem rawEntry_6_11_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 6=sparseCoefficient rawEntry_6_06_11 r := by decide +kernel
theorem rawEntry_6_11_06_physical : invariantSubst (rawCoordinate 6 11 6)=rawPlusPolynomial 11 6 := by
  have hh : rawCoordinate 6 11 6=rawCoordinate 6 6 11 := by
    rw [rawCoordinate_sparse 6 11 6 rawEntry_6_06_11 rawEntry_6_11_06_data,rawCoordinate_sparse 6 6 11 rawEntry_6_06_11 rawEntry_6_06_11_data]
  rw [hh,rawEntry_6_06_11_physical]
  exact rawPlusPolynomial_symm 6 11
def rawEntry_6_06_12 : SparseEntry := [(37,1)]
theorem rawEntry_6_06_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 12=sparseCoefficient rawEntry_6_06_12 r := by decide +kernel
theorem rawEntry_6_06_12_coordinates : sparsePolynomial 1 rawEntry_6_06_12=rawPlusCoordinates 6 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_06_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_06_12_physical : invariantSubst (rawCoordinate 6 6 12)=rawPlusPolynomial 6 12 := by
  rw [rawCoordinate_sparse 6 6 12 rawEntry_6_06_12 rawEntry_6_06_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_06_12)=_
  rw [rawEntry_6_06_12_coordinates]
  exact rawPlus_subst 6 12
theorem rawEntry_6_12_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 6=sparseCoefficient rawEntry_6_06_12 r := by decide +kernel
theorem rawEntry_6_12_06_physical : invariantSubst (rawCoordinate 6 12 6)=rawPlusPolynomial 12 6 := by
  have hh : rawCoordinate 6 12 6=rawCoordinate 6 6 12 := by
    rw [rawCoordinate_sparse 6 12 6 rawEntry_6_06_12 rawEntry_6_12_06_data,rawCoordinate_sparse 6 6 12 rawEntry_6_06_12 rawEntry_6_06_12_data]
  rw [hh,rawEntry_6_06_12_physical]
  exact rawPlusPolynomial_symm 6 12
def rawEntry_6_06_13 : SparseEntry := [(38,1)]
theorem rawEntry_6_06_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 13=sparseCoefficient rawEntry_6_06_13 r := by decide +kernel
theorem rawEntry_6_06_13_coordinates : sparsePolynomial 1 rawEntry_6_06_13=rawPlusCoordinates 6 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_06_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_06_13_physical : invariantSubst (rawCoordinate 6 6 13)=rawPlusPolynomial 6 13 := by
  rw [rawCoordinate_sparse 6 6 13 rawEntry_6_06_13 rawEntry_6_06_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_06_13)=_
  rw [rawEntry_6_06_13_coordinates]
  exact rawPlus_subst 6 13
theorem rawEntry_6_13_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 6=sparseCoefficient rawEntry_6_06_13 r := by decide +kernel
theorem rawEntry_6_13_06_physical : invariantSubst (rawCoordinate 6 13 6)=rawPlusPolynomial 13 6 := by
  have hh : rawCoordinate 6 13 6=rawCoordinate 6 6 13 := by
    rw [rawCoordinate_sparse 6 13 6 rawEntry_6_06_13 rawEntry_6_13_06_data,rawCoordinate_sparse 6 6 13 rawEntry_6_06_13 rawEntry_6_06_13_data]
  rw [hh,rawEntry_6_06_13_physical]
  exact rawPlusPolynomial_symm 6 13
def rawEntry_6_06_14 : SparseEntry := [(39,1)]
theorem rawEntry_6_06_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 14=sparseCoefficient rawEntry_6_06_14 r := by decide +kernel
theorem rawEntry_6_06_14_coordinates : sparsePolynomial 1 rawEntry_6_06_14=rawPlusCoordinates 6 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_06_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_06_14_physical : invariantSubst (rawCoordinate 6 6 14)=rawPlusPolynomial 6 14 := by
  rw [rawCoordinate_sparse 6 6 14 rawEntry_6_06_14 rawEntry_6_06_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_06_14)=_
  rw [rawEntry_6_06_14_coordinates]
  exact rawPlus_subst 6 14
theorem rawEntry_6_14_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 6=sparseCoefficient rawEntry_6_06_14 r := by decide +kernel
theorem rawEntry_6_14_06_physical : invariantSubst (rawCoordinate 6 14 6)=rawPlusPolynomial 14 6 := by
  have hh : rawCoordinate 6 14 6=rawCoordinate 6 6 14 := by
    rw [rawCoordinate_sparse 6 14 6 rawEntry_6_06_14 rawEntry_6_14_06_data,rawCoordinate_sparse 6 6 14 rawEntry_6_06_14 rawEntry_6_06_14_data]
  rw [hh,rawEntry_6_06_14_physical]
  exact rawPlusPolynomial_symm 6 14
def rawEntry_6_06_15 : SparseEntry := [(40,1)]
theorem rawEntry_6_06_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 15=sparseCoefficient rawEntry_6_06_15 r := by decide +kernel
theorem rawEntry_6_06_15_coordinates : sparsePolynomial 1 rawEntry_6_06_15=rawPlusCoordinates 6 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_06_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_06_15_physical : invariantSubst (rawCoordinate 6 6 15)=rawPlusPolynomial 6 15 := by
  rw [rawCoordinate_sparse 6 6 15 rawEntry_6_06_15 rawEntry_6_06_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_06_15)=_
  rw [rawEntry_6_06_15_coordinates]
  exact rawPlus_subst 6 15
theorem rawEntry_6_15_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 6=sparseCoefficient rawEntry_6_06_15 r := by decide +kernel
theorem rawEntry_6_15_06_physical : invariantSubst (rawCoordinate 6 15 6)=rawPlusPolynomial 15 6 := by
  have hh : rawCoordinate 6 15 6=rawCoordinate 6 6 15 := by
    rw [rawCoordinate_sparse 6 15 6 rawEntry_6_06_15 rawEntry_6_15_06_data,rawCoordinate_sparse 6 6 15 rawEntry_6_06_15 rawEntry_6_06_15_data]
  rw [hh,rawEntry_6_06_15_physical]
  exact rawPlusPolynomial_symm 6 15
def rawEntry_6_07_07 : SparseEntry := [(32,1)]
theorem rawEntry_6_07_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 7=sparseCoefficient rawEntry_6_07_07 r := by decide +kernel
theorem rawEntry_6_07_07_coordinates : sparsePolynomial 1 rawEntry_6_07_07=rawPlusCoordinates 7 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_07_07,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_07_07_physical : invariantSubst (rawCoordinate 6 7 7)=rawPlusPolynomial 7 7 := by
  rw [rawCoordinate_sparse 6 7 7 rawEntry_6_07_07 rawEntry_6_07_07_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_07_07)=_
  rw [rawEntry_6_07_07_coordinates]
  exact rawPlus_subst 7 7
def rawEntry_6_07_08 : SparseEntry := [(33,1)]
theorem rawEntry_6_07_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 8=sparseCoefficient rawEntry_6_07_08 r := by decide +kernel
theorem rawEntry_6_07_08_coordinates : sparsePolynomial 1 rawEntry_6_07_08=rawPlusCoordinates 7 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_07_08,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_07_08_physical : invariantSubst (rawCoordinate 6 7 8)=rawPlusPolynomial 7 8 := by
  rw [rawCoordinate_sparse 6 7 8 rawEntry_6_07_08 rawEntry_6_07_08_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_07_08)=_
  rw [rawEntry_6_07_08_coordinates]
  exact rawPlus_subst 7 8
theorem rawEntry_6_08_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 7=sparseCoefficient rawEntry_6_07_08 r := by decide +kernel
theorem rawEntry_6_08_07_physical : invariantSubst (rawCoordinate 6 8 7)=rawPlusPolynomial 8 7 := by
  have hh : rawCoordinate 6 8 7=rawCoordinate 6 7 8 := by
    rw [rawCoordinate_sparse 6 8 7 rawEntry_6_07_08 rawEntry_6_08_07_data,rawCoordinate_sparse 6 7 8 rawEntry_6_07_08 rawEntry_6_07_08_data]
  rw [hh,rawEntry_6_07_08_physical]
  exact rawPlusPolynomial_symm 7 8
def rawEntry_6_07_09 : SparseEntry := [(35,1)]
theorem rawEntry_6_07_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 9=sparseCoefficient rawEntry_6_07_09 r := by decide +kernel
theorem rawEntry_6_07_09_coordinates : sparsePolynomial 1 rawEntry_6_07_09=rawPlusCoordinates 7 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_07_09,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_07_09_physical : invariantSubst (rawCoordinate 6 7 9)=rawPlusPolynomial 7 9 := by
  rw [rawCoordinate_sparse 6 7 9 rawEntry_6_07_09 rawEntry_6_07_09_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_07_09)=_
  rw [rawEntry_6_07_09_coordinates]
  exact rawPlus_subst 7 9
theorem rawEntry_6_09_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 7=sparseCoefficient rawEntry_6_07_09 r := by decide +kernel
theorem rawEntry_6_09_07_physical : invariantSubst (rawCoordinate 6 9 7)=rawPlusPolynomial 9 7 := by
  have hh : rawCoordinate 6 9 7=rawCoordinate 6 7 9 := by
    rw [rawCoordinate_sparse 6 9 7 rawEntry_6_07_09 rawEntry_6_09_07_data,rawCoordinate_sparse 6 7 9 rawEntry_6_07_09 rawEntry_6_07_09_data]
  rw [hh,rawEntry_6_07_09_physical]
  exact rawPlusPolynomial_symm 7 9
def rawEntry_6_07_10 : SparseEntry := [(37,1)]
theorem rawEntry_6_07_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 10=sparseCoefficient rawEntry_6_07_10 r := by decide +kernel
theorem rawEntry_6_07_10_coordinates : sparsePolynomial 1 rawEntry_6_07_10=rawPlusCoordinates 7 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_07_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_07_10_physical : invariantSubst (rawCoordinate 6 7 10)=rawPlusPolynomial 7 10 := by
  rw [rawCoordinate_sparse 6 7 10 rawEntry_6_07_10 rawEntry_6_07_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_07_10)=_
  rw [rawEntry_6_07_10_coordinates]
  exact rawPlus_subst 7 10
theorem rawEntry_6_10_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 7=sparseCoefficient rawEntry_6_07_10 r := by decide +kernel
theorem rawEntry_6_10_07_physical : invariantSubst (rawCoordinate 6 10 7)=rawPlusPolynomial 10 7 := by
  have hh : rawCoordinate 6 10 7=rawCoordinate 6 7 10 := by
    rw [rawCoordinate_sparse 6 10 7 rawEntry_6_07_10 rawEntry_6_10_07_data,rawCoordinate_sparse 6 7 10 rawEntry_6_07_10 rawEntry_6_07_10_data]
  rw [hh,rawEntry_6_07_10_physical]
  exact rawPlusPolynomial_symm 7 10
def rawEntry_6_07_11 : SparseEntry := [(42,1)]
theorem rawEntry_6_07_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 11=sparseCoefficient rawEntry_6_07_11 r := by decide +kernel
theorem rawEntry_6_07_11_coordinates : sparsePolynomial 1 rawEntry_6_07_11=rawPlusCoordinates 7 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_07_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_07_11_physical : invariantSubst (rawCoordinate 6 7 11)=rawPlusPolynomial 7 11 := by
  rw [rawCoordinate_sparse 6 7 11 rawEntry_6_07_11 rawEntry_6_07_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_07_11)=_
  rw [rawEntry_6_07_11_coordinates]
  exact rawPlus_subst 7 11
theorem rawEntry_6_11_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 7=sparseCoefficient rawEntry_6_07_11 r := by decide +kernel
theorem rawEntry_6_11_07_physical : invariantSubst (rawCoordinate 6 11 7)=rawPlusPolynomial 11 7 := by
  have hh : rawCoordinate 6 11 7=rawCoordinate 6 7 11 := by
    rw [rawCoordinate_sparse 6 11 7 rawEntry_6_07_11 rawEntry_6_11_07_data,rawCoordinate_sparse 6 7 11 rawEntry_6_07_11 rawEntry_6_07_11_data]
  rw [hh,rawEntry_6_07_11_physical]
  exact rawPlusPolynomial_symm 7 11
def rawEntry_6_07_12 : SparseEntry := [(44,1)]
theorem rawEntry_6_07_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 12=sparseCoefficient rawEntry_6_07_12 r := by decide +kernel
theorem rawEntry_6_07_12_coordinates : sparsePolynomial 1 rawEntry_6_07_12=rawPlusCoordinates 7 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_07_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_07_12_physical : invariantSubst (rawCoordinate 6 7 12)=rawPlusPolynomial 7 12 := by
  rw [rawCoordinate_sparse 6 7 12 rawEntry_6_07_12 rawEntry_6_07_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_07_12)=_
  rw [rawEntry_6_07_12_coordinates]
  exact rawPlus_subst 7 12
theorem rawEntry_6_12_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 7=sparseCoefficient rawEntry_6_07_12 r := by decide +kernel
theorem rawEntry_6_12_07_physical : invariantSubst (rawCoordinate 6 12 7)=rawPlusPolynomial 12 7 := by
  have hh : rawCoordinate 6 12 7=rawCoordinate 6 7 12 := by
    rw [rawCoordinate_sparse 6 12 7 rawEntry_6_07_12 rawEntry_6_12_07_data,rawCoordinate_sparse 6 7 12 rawEntry_6_07_12 rawEntry_6_07_12_data]
  rw [hh,rawEntry_6_07_12_physical]
  exact rawPlusPolynomial_symm 7 12
def rawEntry_6_07_13 : SparseEntry := [(45,1)]
theorem rawEntry_6_07_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 13=sparseCoefficient rawEntry_6_07_13 r := by decide +kernel
theorem rawEntry_6_07_13_coordinates : sparsePolynomial 1 rawEntry_6_07_13=rawPlusCoordinates 7 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_07_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_07_13_physical : invariantSubst (rawCoordinate 6 7 13)=rawPlusPolynomial 7 13 := by
  rw [rawCoordinate_sparse 6 7 13 rawEntry_6_07_13 rawEntry_6_07_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_07_13)=_
  rw [rawEntry_6_07_13_coordinates]
  exact rawPlus_subst 7 13
theorem rawEntry_6_13_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 7=sparseCoefficient rawEntry_6_07_13 r := by decide +kernel
theorem rawEntry_6_13_07_physical : invariantSubst (rawCoordinate 6 13 7)=rawPlusPolynomial 13 7 := by
  have hh : rawCoordinate 6 13 7=rawCoordinate 6 7 13 := by
    rw [rawCoordinate_sparse 6 13 7 rawEntry_6_07_13 rawEntry_6_13_07_data,rawCoordinate_sparse 6 7 13 rawEntry_6_07_13 rawEntry_6_07_13_data]
  rw [hh,rawEntry_6_07_13_physical]
  exact rawPlusPolynomial_symm 7 13
def rawEntry_6_07_14 : SparseEntry := [(47,1)]
theorem rawEntry_6_07_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 14=sparseCoefficient rawEntry_6_07_14 r := by decide +kernel
theorem rawEntry_6_07_14_coordinates : sparsePolynomial 1 rawEntry_6_07_14=rawPlusCoordinates 7 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_07_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_07_14_physical : invariantSubst (rawCoordinate 6 7 14)=rawPlusPolynomial 7 14 := by
  rw [rawCoordinate_sparse 6 7 14 rawEntry_6_07_14 rawEntry_6_07_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_07_14)=_
  rw [rawEntry_6_07_14_coordinates]
  exact rawPlus_subst 7 14
theorem rawEntry_6_14_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 7=sparseCoefficient rawEntry_6_07_14 r := by decide +kernel
theorem rawEntry_6_14_07_physical : invariantSubst (rawCoordinate 6 14 7)=rawPlusPolynomial 14 7 := by
  have hh : rawCoordinate 6 14 7=rawCoordinate 6 7 14 := by
    rw [rawCoordinate_sparse 6 14 7 rawEntry_6_07_14 rawEntry_6_14_07_data,rawCoordinate_sparse 6 7 14 rawEntry_6_07_14 rawEntry_6_07_14_data]
  rw [hh,rawEntry_6_07_14_physical]
  exact rawPlusPolynomial_symm 7 14
def rawEntry_6_07_15 : SparseEntry := [(49,1)]
theorem rawEntry_6_07_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 15=sparseCoefficient rawEntry_6_07_15 r := by decide +kernel
theorem rawEntry_6_07_15_coordinates : sparsePolynomial 1 rawEntry_6_07_15=rawPlusCoordinates 7 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_07_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_07_15_physical : invariantSubst (rawCoordinate 6 7 15)=rawPlusPolynomial 7 15 := by
  rw [rawCoordinate_sparse 6 7 15 rawEntry_6_07_15 rawEntry_6_07_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_07_15)=_
  rw [rawEntry_6_07_15_coordinates]
  exact rawPlus_subst 7 15
theorem rawEntry_6_15_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 7=sparseCoefficient rawEntry_6_07_15 r := by decide +kernel
theorem rawEntry_6_15_07_physical : invariantSubst (rawCoordinate 6 15 7)=rawPlusPolynomial 15 7 := by
  have hh : rawCoordinate 6 15 7=rawCoordinate 6 7 15 := by
    rw [rawCoordinate_sparse 6 15 7 rawEntry_6_07_15 rawEntry_6_15_07_data,rawCoordinate_sparse 6 7 15 rawEntry_6_07_15 rawEntry_6_07_15_data]
  rw [hh,rawEntry_6_07_15_physical]
  exact rawPlusPolynomial_symm 7 15
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries6_05 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_6_08_08 : SparseEntry := [(34,1)]
theorem rawEntry_6_08_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 8=sparseCoefficient rawEntry_6_08_08 r := by decide +kernel
theorem rawEntry_6_08_08_coordinates : sparsePolynomial 1 rawEntry_6_08_08=rawPlusCoordinates 8 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_08_08,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_08_08_physical : invariantSubst (rawCoordinate 6 8 8)=rawPlusPolynomial 8 8 := by
  rw [rawCoordinate_sparse 6 8 8 rawEntry_6_08_08 rawEntry_6_08_08_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_08_08)=_
  rw [rawEntry_6_08_08_coordinates]
  exact rawPlus_subst 8 8
def rawEntry_6_08_09 : SparseEntry := [(36,1)]
theorem rawEntry_6_08_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 9=sparseCoefficient rawEntry_6_08_09 r := by decide +kernel
theorem rawEntry_6_08_09_coordinates : sparsePolynomial 1 rawEntry_6_08_09=rawPlusCoordinates 8 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_08_09,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_08_09_physical : invariantSubst (rawCoordinate 6 8 9)=rawPlusPolynomial 8 9 := by
  rw [rawCoordinate_sparse 6 8 9 rawEntry_6_08_09 rawEntry_6_08_09_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_08_09)=_
  rw [rawEntry_6_08_09_coordinates]
  exact rawPlus_subst 8 9
theorem rawEntry_6_09_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 8=sparseCoefficient rawEntry_6_08_09 r := by decide +kernel
theorem rawEntry_6_09_08_physical : invariantSubst (rawCoordinate 6 9 8)=rawPlusPolynomial 9 8 := by
  have hh : rawCoordinate 6 9 8=rawCoordinate 6 8 9 := by
    rw [rawCoordinate_sparse 6 9 8 rawEntry_6_08_09 rawEntry_6_09_08_data,rawCoordinate_sparse 6 8 9 rawEntry_6_08_09 rawEntry_6_08_09_data]
  rw [hh,rawEntry_6_08_09_physical]
  exact rawPlusPolynomial_symm 8 9
def rawEntry_6_08_10 : SparseEntry := [(38,1)]
theorem rawEntry_6_08_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 10=sparseCoefficient rawEntry_6_08_10 r := by decide +kernel
theorem rawEntry_6_08_10_coordinates : sparsePolynomial 1 rawEntry_6_08_10=rawPlusCoordinates 8 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_08_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_08_10_physical : invariantSubst (rawCoordinate 6 8 10)=rawPlusPolynomial 8 10 := by
  rw [rawCoordinate_sparse 6 8 10 rawEntry_6_08_10 rawEntry_6_08_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_08_10)=_
  rw [rawEntry_6_08_10_coordinates]
  exact rawPlus_subst 8 10
theorem rawEntry_6_10_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 8=sparseCoefficient rawEntry_6_08_10 r := by decide +kernel
theorem rawEntry_6_10_08_physical : invariantSubst (rawCoordinate 6 10 8)=rawPlusPolynomial 10 8 := by
  have hh : rawCoordinate 6 10 8=rawCoordinate 6 8 10 := by
    rw [rawCoordinate_sparse 6 10 8 rawEntry_6_08_10 rawEntry_6_10_08_data,rawCoordinate_sparse 6 8 10 rawEntry_6_08_10 rawEntry_6_08_10_data]
  rw [hh,rawEntry_6_08_10_physical]
  exact rawPlusPolynomial_symm 8 10
def rawEntry_6_08_11 : SparseEntry := [(43,1)]
theorem rawEntry_6_08_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 11=sparseCoefficient rawEntry_6_08_11 r := by decide +kernel
theorem rawEntry_6_08_11_coordinates : sparsePolynomial 1 rawEntry_6_08_11=rawPlusCoordinates 8 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_08_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_08_11_physical : invariantSubst (rawCoordinate 6 8 11)=rawPlusPolynomial 8 11 := by
  rw [rawCoordinate_sparse 6 8 11 rawEntry_6_08_11 rawEntry_6_08_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_08_11)=_
  rw [rawEntry_6_08_11_coordinates]
  exact rawPlus_subst 8 11
theorem rawEntry_6_11_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 8=sparseCoefficient rawEntry_6_08_11 r := by decide +kernel
theorem rawEntry_6_11_08_physical : invariantSubst (rawCoordinate 6 11 8)=rawPlusPolynomial 11 8 := by
  have hh : rawCoordinate 6 11 8=rawCoordinate 6 8 11 := by
    rw [rawCoordinate_sparse 6 11 8 rawEntry_6_08_11 rawEntry_6_11_08_data,rawCoordinate_sparse 6 8 11 rawEntry_6_08_11 rawEntry_6_08_11_data]
  rw [hh,rawEntry_6_08_11_physical]
  exact rawPlusPolynomial_symm 8 11
def rawEntry_6_08_12 : SparseEntry := [(45,1)]
theorem rawEntry_6_08_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 12=sparseCoefficient rawEntry_6_08_12 r := by decide +kernel
theorem rawEntry_6_08_12_coordinates : sparsePolynomial 1 rawEntry_6_08_12=rawPlusCoordinates 8 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_08_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_08_12_physical : invariantSubst (rawCoordinate 6 8 12)=rawPlusPolynomial 8 12 := by
  rw [rawCoordinate_sparse 6 8 12 rawEntry_6_08_12 rawEntry_6_08_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_08_12)=_
  rw [rawEntry_6_08_12_coordinates]
  exact rawPlus_subst 8 12
theorem rawEntry_6_12_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 8=sparseCoefficient rawEntry_6_08_12 r := by decide +kernel
theorem rawEntry_6_12_08_physical : invariantSubst (rawCoordinate 6 12 8)=rawPlusPolynomial 12 8 := by
  have hh : rawCoordinate 6 12 8=rawCoordinate 6 8 12 := by
    rw [rawCoordinate_sparse 6 12 8 rawEntry_6_08_12 rawEntry_6_12_08_data,rawCoordinate_sparse 6 8 12 rawEntry_6_08_12 rawEntry_6_08_12_data]
  rw [hh,rawEntry_6_08_12_physical]
  exact rawPlusPolynomial_symm 8 12
def rawEntry_6_08_13 : SparseEntry := [(46,1)]
theorem rawEntry_6_08_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 13=sparseCoefficient rawEntry_6_08_13 r := by decide +kernel
theorem rawEntry_6_08_13_coordinates : sparsePolynomial 1 rawEntry_6_08_13=rawPlusCoordinates 8 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_08_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_08_13_physical : invariantSubst (rawCoordinate 6 8 13)=rawPlusPolynomial 8 13 := by
  rw [rawCoordinate_sparse 6 8 13 rawEntry_6_08_13 rawEntry_6_08_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_08_13)=_
  rw [rawEntry_6_08_13_coordinates]
  exact rawPlus_subst 8 13
theorem rawEntry_6_13_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 8=sparseCoefficient rawEntry_6_08_13 r := by decide +kernel
theorem rawEntry_6_13_08_physical : invariantSubst (rawCoordinate 6 13 8)=rawPlusPolynomial 13 8 := by
  have hh : rawCoordinate 6 13 8=rawCoordinate 6 8 13 := by
    rw [rawCoordinate_sparse 6 13 8 rawEntry_6_08_13 rawEntry_6_13_08_data,rawCoordinate_sparse 6 8 13 rawEntry_6_08_13 rawEntry_6_08_13_data]
  rw [hh,rawEntry_6_08_13_physical]
  exact rawPlusPolynomial_symm 8 13
def rawEntry_6_08_14 : SparseEntry := [(48,1)]
theorem rawEntry_6_08_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 14=sparseCoefficient rawEntry_6_08_14 r := by decide +kernel
theorem rawEntry_6_08_14_coordinates : sparsePolynomial 1 rawEntry_6_08_14=rawPlusCoordinates 8 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_08_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_08_14_physical : invariantSubst (rawCoordinate 6 8 14)=rawPlusPolynomial 8 14 := by
  rw [rawCoordinate_sparse 6 8 14 rawEntry_6_08_14 rawEntry_6_08_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_08_14)=_
  rw [rawEntry_6_08_14_coordinates]
  exact rawPlus_subst 8 14
theorem rawEntry_6_14_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 8=sparseCoefficient rawEntry_6_08_14 r := by decide +kernel
theorem rawEntry_6_14_08_physical : invariantSubst (rawCoordinate 6 14 8)=rawPlusPolynomial 14 8 := by
  have hh : rawCoordinate 6 14 8=rawCoordinate 6 8 14 := by
    rw [rawCoordinate_sparse 6 14 8 rawEntry_6_08_14 rawEntry_6_14_08_data,rawCoordinate_sparse 6 8 14 rawEntry_6_08_14 rawEntry_6_08_14_data]
  rw [hh,rawEntry_6_08_14_physical]
  exact rawPlusPolynomial_symm 8 14
def rawEntry_6_08_15 : SparseEntry := [(50,1)]
theorem rawEntry_6_08_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 15=sparseCoefficient rawEntry_6_08_15 r := by decide +kernel
theorem rawEntry_6_08_15_coordinates : sparsePolynomial 1 rawEntry_6_08_15=rawPlusCoordinates 8 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_08_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_08_15_physical : invariantSubst (rawCoordinate 6 8 15)=rawPlusPolynomial 8 15 := by
  rw [rawCoordinate_sparse 6 8 15 rawEntry_6_08_15 rawEntry_6_08_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_08_15)=_
  rw [rawEntry_6_08_15_coordinates]
  exact rawPlus_subst 8 15
theorem rawEntry_6_15_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 8=sparseCoefficient rawEntry_6_08_15 r := by decide +kernel
theorem rawEntry_6_15_08_physical : invariantSubst (rawCoordinate 6 15 8)=rawPlusPolynomial 15 8 := by
  have hh : rawCoordinate 6 15 8=rawCoordinate 6 8 15 := by
    rw [rawCoordinate_sparse 6 15 8 rawEntry_6_08_15 rawEntry_6_15_08_data,rawCoordinate_sparse 6 8 15 rawEntry_6_08_15 rawEntry_6_08_15_data]
  rw [hh,rawEntry_6_08_15_physical]
  exact rawPlusPolynomial_symm 8 15
def rawEntry_6_09_09 : SparseEntry := [(37,1)]
theorem rawEntry_6_09_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 9=sparseCoefficient rawEntry_6_09_09 r := by decide +kernel
theorem rawEntry_6_09_09_coordinates : sparsePolynomial 1 rawEntry_6_09_09=rawPlusCoordinates 9 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_09_09,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_09_09_physical : invariantSubst (rawCoordinate 6 9 9)=rawPlusPolynomial 9 9 := by
  rw [rawCoordinate_sparse 6 9 9 rawEntry_6_09_09 rawEntry_6_09_09_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_09_09)=_
  rw [rawEntry_6_09_09_coordinates]
  exact rawPlus_subst 9 9
def rawEntry_6_09_10 : SparseEntry := [(39,1)]
theorem rawEntry_6_09_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 10=sparseCoefficient rawEntry_6_09_10 r := by decide +kernel
theorem rawEntry_6_09_10_coordinates : sparsePolynomial 1 rawEntry_6_09_10=rawPlusCoordinates 9 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_09_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_09_10_physical : invariantSubst (rawCoordinate 6 9 10)=rawPlusPolynomial 9 10 := by
  rw [rawCoordinate_sparse 6 9 10 rawEntry_6_09_10 rawEntry_6_09_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_09_10)=_
  rw [rawEntry_6_09_10_coordinates]
  exact rawPlus_subst 9 10
theorem rawEntry_6_10_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 9=sparseCoefficient rawEntry_6_09_10 r := by decide +kernel
theorem rawEntry_6_10_09_physical : invariantSubst (rawCoordinate 6 10 9)=rawPlusPolynomial 10 9 := by
  have hh : rawCoordinate 6 10 9=rawCoordinate 6 9 10 := by
    rw [rawCoordinate_sparse 6 10 9 rawEntry_6_09_10 rawEntry_6_10_09_data,rawCoordinate_sparse 6 9 10 rawEntry_6_09_10 rawEntry_6_09_10_data]
  rw [hh,rawEntry_6_09_10_physical]
  exact rawPlusPolynomial_symm 9 10
def rawEntry_6_09_11 : SparseEntry := [(45,1)]
theorem rawEntry_6_09_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 11=sparseCoefficient rawEntry_6_09_11 r := by decide +kernel
theorem rawEntry_6_09_11_coordinates : sparsePolynomial 1 rawEntry_6_09_11=rawPlusCoordinates 9 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_09_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_09_11_physical : invariantSubst (rawCoordinate 6 9 11)=rawPlusPolynomial 9 11 := by
  rw [rawCoordinate_sparse 6 9 11 rawEntry_6_09_11 rawEntry_6_09_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_09_11)=_
  rw [rawEntry_6_09_11_coordinates]
  exact rawPlus_subst 9 11
theorem rawEntry_6_11_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 9=sparseCoefficient rawEntry_6_09_11 r := by decide +kernel
theorem rawEntry_6_11_09_physical : invariantSubst (rawCoordinate 6 11 9)=rawPlusPolynomial 11 9 := by
  have hh : rawCoordinate 6 11 9=rawCoordinate 6 9 11 := by
    rw [rawCoordinate_sparse 6 11 9 rawEntry_6_09_11 rawEntry_6_11_09_data,rawCoordinate_sparse 6 9 11 rawEntry_6_09_11 rawEntry_6_09_11_data]
  rw [hh,rawEntry_6_09_11_physical]
  exact rawPlusPolynomial_symm 9 11
def rawEntry_6_09_12 : SparseEntry := [(47,1)]
theorem rawEntry_6_09_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 12=sparseCoefficient rawEntry_6_09_12 r := by decide +kernel
theorem rawEntry_6_09_12_coordinates : sparsePolynomial 1 rawEntry_6_09_12=rawPlusCoordinates 9 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_09_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_09_12_physical : invariantSubst (rawCoordinate 6 9 12)=rawPlusPolynomial 9 12 := by
  rw [rawCoordinate_sparse 6 9 12 rawEntry_6_09_12 rawEntry_6_09_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_09_12)=_
  rw [rawEntry_6_09_12_coordinates]
  exact rawPlus_subst 9 12
theorem rawEntry_6_12_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 9=sparseCoefficient rawEntry_6_09_12 r := by decide +kernel
theorem rawEntry_6_12_09_physical : invariantSubst (rawCoordinate 6 12 9)=rawPlusPolynomial 12 9 := by
  have hh : rawCoordinate 6 12 9=rawCoordinate 6 9 12 := by
    rw [rawCoordinate_sparse 6 12 9 rawEntry_6_09_12 rawEntry_6_12_09_data,rawCoordinate_sparse 6 9 12 rawEntry_6_09_12 rawEntry_6_09_12_data]
  rw [hh,rawEntry_6_09_12_physical]
  exact rawPlusPolynomial_symm 9 12
def rawEntry_6_09_13 : SparseEntry := [(48,1)]
theorem rawEntry_6_09_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 13=sparseCoefficient rawEntry_6_09_13 r := by decide +kernel
theorem rawEntry_6_09_13_coordinates : sparsePolynomial 1 rawEntry_6_09_13=rawPlusCoordinates 9 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_09_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_09_13_physical : invariantSubst (rawCoordinate 6 9 13)=rawPlusPolynomial 9 13 := by
  rw [rawCoordinate_sparse 6 9 13 rawEntry_6_09_13 rawEntry_6_09_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_09_13)=_
  rw [rawEntry_6_09_13_coordinates]
  exact rawPlus_subst 9 13
theorem rawEntry_6_13_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 9=sparseCoefficient rawEntry_6_09_13 r := by decide +kernel
theorem rawEntry_6_13_09_physical : invariantSubst (rawCoordinate 6 13 9)=rawPlusPolynomial 13 9 := by
  have hh : rawCoordinate 6 13 9=rawCoordinate 6 9 13 := by
    rw [rawCoordinate_sparse 6 13 9 rawEntry_6_09_13 rawEntry_6_13_09_data,rawCoordinate_sparse 6 9 13 rawEntry_6_09_13 rawEntry_6_09_13_data]
  rw [hh,rawEntry_6_09_13_physical]
  exact rawPlusPolynomial_symm 9 13
def rawEntry_6_09_14 : SparseEntry := [(49,1)]
theorem rawEntry_6_09_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 14=sparseCoefficient rawEntry_6_09_14 r := by decide +kernel
theorem rawEntry_6_09_14_coordinates : sparsePolynomial 1 rawEntry_6_09_14=rawPlusCoordinates 9 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_09_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_09_14_physical : invariantSubst (rawCoordinate 6 9 14)=rawPlusPolynomial 9 14 := by
  rw [rawCoordinate_sparse 6 9 14 rawEntry_6_09_14 rawEntry_6_09_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_09_14)=_
  rw [rawEntry_6_09_14_coordinates]
  exact rawPlus_subst 9 14
theorem rawEntry_6_14_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 9=sparseCoefficient rawEntry_6_09_14 r := by decide +kernel
theorem rawEntry_6_14_09_physical : invariantSubst (rawCoordinate 6 14 9)=rawPlusPolynomial 14 9 := by
  have hh : rawCoordinate 6 14 9=rawCoordinate 6 9 14 := by
    rw [rawCoordinate_sparse 6 14 9 rawEntry_6_09_14 rawEntry_6_14_09_data,rawCoordinate_sparse 6 9 14 rawEntry_6_09_14 rawEntry_6_09_14_data]
  rw [hh,rawEntry_6_09_14_physical]
  exact rawPlusPolynomial_symm 9 14
def rawEntry_6_09_15 : SparseEntry := [(51,1)]
theorem rawEntry_6_09_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 15=sparseCoefficient rawEntry_6_09_15 r := by decide +kernel
theorem rawEntry_6_09_15_coordinates : sparsePolynomial 1 rawEntry_6_09_15=rawPlusCoordinates 9 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_09_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_09_15_physical : invariantSubst (rawCoordinate 6 9 15)=rawPlusPolynomial 9 15 := by
  rw [rawCoordinate_sparse 6 9 15 rawEntry_6_09_15 rawEntry_6_09_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_09_15)=_
  rw [rawEntry_6_09_15_coordinates]
  exact rawPlus_subst 9 15
theorem rawEntry_6_15_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 9=sparseCoefficient rawEntry_6_09_15 r := by decide +kernel
theorem rawEntry_6_15_09_physical : invariantSubst (rawCoordinate 6 15 9)=rawPlusPolynomial 15 9 := by
  have hh : rawCoordinate 6 15 9=rawCoordinate 6 9 15 := by
    rw [rawCoordinate_sparse 6 15 9 rawEntry_6_09_15 rawEntry_6_15_09_data,rawCoordinate_sparse 6 9 15 rawEntry_6_09_15 rawEntry_6_09_15_data]
  rw [hh,rawEntry_6_09_15_physical]
  exact rawPlusPolynomial_symm 9 15
def rawEntry_6_10_10 : SparseEntry := [(40,1)]
theorem rawEntry_6_10_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 10=sparseCoefficient rawEntry_6_10_10 r := by decide +kernel
theorem rawEntry_6_10_10_coordinates : sparsePolynomial 1 rawEntry_6_10_10=rawPlusCoordinates 10 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_10_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_10_10_physical : invariantSubst (rawCoordinate 6 10 10)=rawPlusPolynomial 10 10 := by
  rw [rawCoordinate_sparse 6 10 10 rawEntry_6_10_10 rawEntry_6_10_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_10_10)=_
  rw [rawEntry_6_10_10_coordinates]
  exact rawPlus_subst 10 10
def rawEntry_6_10_11 : SparseEntry := [(48,1)]
theorem rawEntry_6_10_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 11=sparseCoefficient rawEntry_6_10_11 r := by decide +kernel
theorem rawEntry_6_10_11_coordinates : sparsePolynomial 1 rawEntry_6_10_11=rawPlusCoordinates 10 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_10_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_10_11_physical : invariantSubst (rawCoordinate 6 10 11)=rawPlusPolynomial 10 11 := by
  rw [rawCoordinate_sparse 6 10 11 rawEntry_6_10_11 rawEntry_6_10_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_10_11)=_
  rw [rawEntry_6_10_11_coordinates]
  exact rawPlus_subst 10 11
theorem rawEntry_6_11_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 10=sparseCoefficient rawEntry_6_10_11 r := by decide +kernel
theorem rawEntry_6_11_10_physical : invariantSubst (rawCoordinate 6 11 10)=rawPlusPolynomial 11 10 := by
  have hh : rawCoordinate 6 11 10=rawCoordinate 6 10 11 := by
    rw [rawCoordinate_sparse 6 11 10 rawEntry_6_10_11 rawEntry_6_11_10_data,rawCoordinate_sparse 6 10 11 rawEntry_6_10_11 rawEntry_6_10_11_data]
  rw [hh,rawEntry_6_10_11_physical]
  exact rawPlusPolynomial_symm 10 11
def rawEntry_6_10_12 : SparseEntry := [(49,1)]
theorem rawEntry_6_10_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 12=sparseCoefficient rawEntry_6_10_12 r := by decide +kernel
theorem rawEntry_6_10_12_coordinates : sparsePolynomial 1 rawEntry_6_10_12=rawPlusCoordinates 10 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_10_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_10_12_physical : invariantSubst (rawCoordinate 6 10 12)=rawPlusPolynomial 10 12 := by
  rw [rawCoordinate_sparse 6 10 12 rawEntry_6_10_12 rawEntry_6_10_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_10_12)=_
  rw [rawEntry_6_10_12_coordinates]
  exact rawPlus_subst 10 12
theorem rawEntry_6_12_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 10=sparseCoefficient rawEntry_6_10_12 r := by decide +kernel
theorem rawEntry_6_12_10_physical : invariantSubst (rawCoordinate 6 12 10)=rawPlusPolynomial 12 10 := by
  have hh : rawCoordinate 6 12 10=rawCoordinate 6 10 12 := by
    rw [rawCoordinate_sparse 6 12 10 rawEntry_6_10_12 rawEntry_6_12_10_data,rawCoordinate_sparse 6 10 12 rawEntry_6_10_12 rawEntry_6_10_12_data]
  rw [hh,rawEntry_6_10_12_physical]
  exact rawPlusPolynomial_symm 10 12
def rawEntry_6_10_13 : SparseEntry := [(50,1)]
theorem rawEntry_6_10_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 13=sparseCoefficient rawEntry_6_10_13 r := by decide +kernel
theorem rawEntry_6_10_13_coordinates : sparsePolynomial 1 rawEntry_6_10_13=rawPlusCoordinates 10 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_10_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_10_13_physical : invariantSubst (rawCoordinate 6 10 13)=rawPlusPolynomial 10 13 := by
  rw [rawCoordinate_sparse 6 10 13 rawEntry_6_10_13 rawEntry_6_10_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_10_13)=_
  rw [rawEntry_6_10_13_coordinates]
  exact rawPlus_subst 10 13
theorem rawEntry_6_13_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 10=sparseCoefficient rawEntry_6_10_13 r := by decide +kernel
theorem rawEntry_6_13_10_physical : invariantSubst (rawCoordinate 6 13 10)=rawPlusPolynomial 13 10 := by
  have hh : rawCoordinate 6 13 10=rawCoordinate 6 10 13 := by
    rw [rawCoordinate_sparse 6 13 10 rawEntry_6_10_13 rawEntry_6_13_10_data,rawCoordinate_sparse 6 10 13 rawEntry_6_10_13 rawEntry_6_10_13_data]
  rw [hh,rawEntry_6_10_13_physical]
  exact rawPlusPolynomial_symm 10 13
def rawEntry_6_10_14 : SparseEntry := [(51,1)]
theorem rawEntry_6_10_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 14=sparseCoefficient rawEntry_6_10_14 r := by decide +kernel
theorem rawEntry_6_10_14_coordinates : sparsePolynomial 1 rawEntry_6_10_14=rawPlusCoordinates 10 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_10_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_10_14_physical : invariantSubst (rawCoordinate 6 10 14)=rawPlusPolynomial 10 14 := by
  rw [rawCoordinate_sparse 6 10 14 rawEntry_6_10_14 rawEntry_6_10_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_10_14)=_
  rw [rawEntry_6_10_14_coordinates]
  exact rawPlus_subst 10 14
theorem rawEntry_6_14_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 10=sparseCoefficient rawEntry_6_10_14 r := by decide +kernel
theorem rawEntry_6_14_10_physical : invariantSubst (rawCoordinate 6 14 10)=rawPlusPolynomial 14 10 := by
  have hh : rawCoordinate 6 14 10=rawCoordinate 6 10 14 := by
    rw [rawCoordinate_sparse 6 14 10 rawEntry_6_10_14 rawEntry_6_14_10_data,rawCoordinate_sparse 6 10 14 rawEntry_6_10_14 rawEntry_6_10_14_data]
  rw [hh,rawEntry_6_10_14_physical]
  exact rawPlusPolynomial_symm 10 14
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries6_06 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_6_10_15 : SparseEntry := [(52,1)]
theorem rawEntry_6_10_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 15=sparseCoefficient rawEntry_6_10_15 r := by decide +kernel
theorem rawEntry_6_10_15_coordinates : sparsePolynomial 1 rawEntry_6_10_15=rawPlusCoordinates 10 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_10_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_10_15_physical : invariantSubst (rawCoordinate 6 10 15)=rawPlusPolynomial 10 15 := by
  rw [rawCoordinate_sparse 6 10 15 rawEntry_6_10_15 rawEntry_6_10_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_10_15)=_
  rw [rawEntry_6_10_15_coordinates]
  exact rawPlus_subst 10 15
theorem rawEntry_6_15_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 10=sparseCoefficient rawEntry_6_10_15 r := by decide +kernel
theorem rawEntry_6_15_10_physical : invariantSubst (rawCoordinate 6 15 10)=rawPlusPolynomial 15 10 := by
  have hh : rawCoordinate 6 15 10=rawCoordinate 6 10 15 := by
    rw [rawCoordinate_sparse 6 15 10 rawEntry_6_10_15 rawEntry_6_15_10_data,rawCoordinate_sparse 6 10 15 rawEntry_6_10_15 rawEntry_6_10_15_data]
  rw [hh,rawEntry_6_10_15_physical]
  exact rawPlusPolynomial_symm 10 15
def rawEntry_6_11_11 : SparseEntry := [(53,1)]
theorem rawEntry_6_11_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 11=sparseCoefficient rawEntry_6_11_11 r := by decide +kernel
theorem rawEntry_6_11_11_coordinates : sparsePolynomial 1 rawEntry_6_11_11=rawPlusCoordinates 11 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_11_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_11_11_physical : invariantSubst (rawCoordinate 6 11 11)=rawPlusPolynomial 11 11 := by
  rw [rawCoordinate_sparse 6 11 11 rawEntry_6_11_11 rawEntry_6_11_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_11_11)=_
  rw [rawEntry_6_11_11_coordinates]
  exact rawPlus_subst 11 11
def rawEntry_6_11_12 : SparseEntry := [(56,1)]
theorem rawEntry_6_11_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 12=sparseCoefficient rawEntry_6_11_12 r := by decide +kernel
theorem rawEntry_6_11_12_coordinates : sparsePolynomial 1 rawEntry_6_11_12=rawPlusCoordinates 11 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_11_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_11_12_physical : invariantSubst (rawCoordinate 6 11 12)=rawPlusPolynomial 11 12 := by
  rw [rawCoordinate_sparse 6 11 12 rawEntry_6_11_12 rawEntry_6_11_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_11_12)=_
  rw [rawEntry_6_11_12_coordinates]
  exact rawPlus_subst 11 12
theorem rawEntry_6_12_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 11=sparseCoefficient rawEntry_6_11_12 r := by decide +kernel
theorem rawEntry_6_12_11_physical : invariantSubst (rawCoordinate 6 12 11)=rawPlusPolynomial 12 11 := by
  have hh : rawCoordinate 6 12 11=rawCoordinate 6 11 12 := by
    rw [rawCoordinate_sparse 6 12 11 rawEntry_6_11_12 rawEntry_6_12_11_data,rawCoordinate_sparse 6 11 12 rawEntry_6_11_12 rawEntry_6_11_12_data]
  rw [hh,rawEntry_6_11_12_physical]
  exact rawPlusPolynomial_symm 11 12
def rawEntry_6_11_13 : SparseEntry := [(57,1)]
theorem rawEntry_6_11_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 13=sparseCoefficient rawEntry_6_11_13 r := by decide +kernel
theorem rawEntry_6_11_13_coordinates : sparsePolynomial 1 rawEntry_6_11_13=rawPlusCoordinates 11 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_11_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_11_13_physical : invariantSubst (rawCoordinate 6 11 13)=rawPlusPolynomial 11 13 := by
  rw [rawCoordinate_sparse 6 11 13 rawEntry_6_11_13 rawEntry_6_11_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_11_13)=_
  rw [rawEntry_6_11_13_coordinates]
  exact rawPlus_subst 11 13
theorem rawEntry_6_13_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 11=sparseCoefficient rawEntry_6_11_13 r := by decide +kernel
theorem rawEntry_6_13_11_physical : invariantSubst (rawCoordinate 6 13 11)=rawPlusPolynomial 13 11 := by
  have hh : rawCoordinate 6 13 11=rawCoordinate 6 11 13 := by
    rw [rawCoordinate_sparse 6 13 11 rawEntry_6_11_13 rawEntry_6_13_11_data,rawCoordinate_sparse 6 11 13 rawEntry_6_11_13 rawEntry_6_11_13_data]
  rw [hh,rawEntry_6_11_13_physical]
  exact rawPlusPolynomial_symm 11 13
def rawEntry_6_11_14 : SparseEntry := [(59,1)]
theorem rawEntry_6_11_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 14=sparseCoefficient rawEntry_6_11_14 r := by decide +kernel
theorem rawEntry_6_11_14_coordinates : sparsePolynomial 1 rawEntry_6_11_14=rawPlusCoordinates 11 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_11_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_11_14_physical : invariantSubst (rawCoordinate 6 11 14)=rawPlusPolynomial 11 14 := by
  rw [rawCoordinate_sparse 6 11 14 rawEntry_6_11_14 rawEntry_6_11_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_11_14)=_
  rw [rawEntry_6_11_14_coordinates]
  exact rawPlus_subst 11 14
theorem rawEntry_6_14_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 11=sparseCoefficient rawEntry_6_11_14 r := by decide +kernel
theorem rawEntry_6_14_11_physical : invariantSubst (rawCoordinate 6 14 11)=rawPlusPolynomial 14 11 := by
  have hh : rawCoordinate 6 14 11=rawCoordinate 6 11 14 := by
    rw [rawCoordinate_sparse 6 14 11 rawEntry_6_11_14 rawEntry_6_14_11_data,rawCoordinate_sparse 6 11 14 rawEntry_6_11_14 rawEntry_6_11_14_data]
  rw [hh,rawEntry_6_11_14_physical]
  exact rawPlusPolynomial_symm 11 14
def rawEntry_6_11_15 : SparseEntry := [(62,1)]
theorem rawEntry_6_11_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 15=sparseCoefficient rawEntry_6_11_15 r := by decide +kernel
theorem rawEntry_6_11_15_coordinates : sparsePolynomial 1 rawEntry_6_11_15=rawPlusCoordinates 11 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_11_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_11_15_physical : invariantSubst (rawCoordinate 6 11 15)=rawPlusPolynomial 11 15 := by
  rw [rawCoordinate_sparse 6 11 15 rawEntry_6_11_15 rawEntry_6_11_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_11_15)=_
  rw [rawEntry_6_11_15_coordinates]
  exact rawPlus_subst 11 15
theorem rawEntry_6_15_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 11=sparseCoefficient rawEntry_6_11_15 r := by decide +kernel
theorem rawEntry_6_15_11_physical : invariantSubst (rawCoordinate 6 15 11)=rawPlusPolynomial 15 11 := by
  have hh : rawCoordinate 6 15 11=rawCoordinate 6 11 15 := by
    rw [rawCoordinate_sparse 6 15 11 rawEntry_6_11_15 rawEntry_6_15_11_data,rawCoordinate_sparse 6 11 15 rawEntry_6_11_15 rawEntry_6_11_15_data]
  rw [hh,rawEntry_6_11_15_physical]
  exact rawPlusPolynomial_symm 11 15
def rawEntry_6_12_12 : SparseEntry := [(58,1)]
theorem rawEntry_6_12_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 12=sparseCoefficient rawEntry_6_12_12 r := by decide +kernel
theorem rawEntry_6_12_12_coordinates : sparsePolynomial 1 rawEntry_6_12_12=rawPlusCoordinates 12 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_12_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_12_12_physical : invariantSubst (rawCoordinate 6 12 12)=rawPlusPolynomial 12 12 := by
  rw [rawCoordinate_sparse 6 12 12 rawEntry_6_12_12 rawEntry_6_12_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_12_12)=_
  rw [rawEntry_6_12_12_coordinates]
  exact rawPlus_subst 12 12
def rawEntry_6_12_13 : SparseEntry := [(59,1)]
theorem rawEntry_6_12_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 13=sparseCoefficient rawEntry_6_12_13 r := by decide +kernel
theorem rawEntry_6_12_13_coordinates : sparsePolynomial 1 rawEntry_6_12_13=rawPlusCoordinates 12 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_12_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_12_13_physical : invariantSubst (rawCoordinate 6 12 13)=rawPlusPolynomial 12 13 := by
  rw [rawCoordinate_sparse 6 12 13 rawEntry_6_12_13 rawEntry_6_12_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_12_13)=_
  rw [rawEntry_6_12_13_coordinates]
  exact rawPlus_subst 12 13
theorem rawEntry_6_13_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 12=sparseCoefficient rawEntry_6_12_13 r := by decide +kernel
theorem rawEntry_6_13_12_physical : invariantSubst (rawCoordinate 6 13 12)=rawPlusPolynomial 13 12 := by
  have hh : rawCoordinate 6 13 12=rawCoordinate 6 12 13 := by
    rw [rawCoordinate_sparse 6 13 12 rawEntry_6_12_13 rawEntry_6_13_12_data,rawCoordinate_sparse 6 12 13 rawEntry_6_12_13 rawEntry_6_12_13_data]
  rw [hh,rawEntry_6_12_13_physical]
  exact rawPlusPolynomial_symm 12 13
def rawEntry_6_12_14 : SparseEntry := [(61,1)]
theorem rawEntry_6_12_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 14=sparseCoefficient rawEntry_6_12_14 r := by decide +kernel
theorem rawEntry_6_12_14_coordinates : sparsePolynomial 1 rawEntry_6_12_14=rawPlusCoordinates 12 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_12_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_12_14_physical : invariantSubst (rawCoordinate 6 12 14)=rawPlusPolynomial 12 14 := by
  rw [rawCoordinate_sparse 6 12 14 rawEntry_6_12_14 rawEntry_6_12_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_12_14)=_
  rw [rawEntry_6_12_14_coordinates]
  exact rawPlus_subst 12 14
theorem rawEntry_6_14_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 12=sparseCoefficient rawEntry_6_12_14 r := by decide +kernel
theorem rawEntry_6_14_12_physical : invariantSubst (rawCoordinate 6 14 12)=rawPlusPolynomial 14 12 := by
  have hh : rawCoordinate 6 14 12=rawCoordinate 6 12 14 := by
    rw [rawCoordinate_sparse 6 14 12 rawEntry_6_12_14 rawEntry_6_14_12_data,rawCoordinate_sparse 6 12 14 rawEntry_6_12_14 rawEntry_6_12_14_data]
  rw [hh,rawEntry_6_12_14_physical]
  exact rawPlusPolynomial_symm 12 14
def rawEntry_6_12_15 : SparseEntry := [(63,1)]
theorem rawEntry_6_12_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 15=sparseCoefficient rawEntry_6_12_15 r := by decide +kernel
theorem rawEntry_6_12_15_coordinates : sparsePolynomial 1 rawEntry_6_12_15=rawPlusCoordinates 12 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_12_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_12_15_physical : invariantSubst (rawCoordinate 6 12 15)=rawPlusPolynomial 12 15 := by
  rw [rawCoordinate_sparse 6 12 15 rawEntry_6_12_15 rawEntry_6_12_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_12_15)=_
  rw [rawEntry_6_12_15_coordinates]
  exact rawPlus_subst 12 15
theorem rawEntry_6_15_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 12=sparseCoefficient rawEntry_6_12_15 r := by decide +kernel
theorem rawEntry_6_15_12_physical : invariantSubst (rawCoordinate 6 15 12)=rawPlusPolynomial 15 12 := by
  have hh : rawCoordinate 6 15 12=rawCoordinate 6 12 15 := by
    rw [rawCoordinate_sparse 6 15 12 rawEntry_6_12_15 rawEntry_6_15_12_data,rawCoordinate_sparse 6 12 15 rawEntry_6_12_15 rawEntry_6_12_15_data]
  rw [hh,rawEntry_6_12_15_physical]
  exact rawPlusPolynomial_symm 12 15
def rawEntry_6_13_13 : SparseEntry := [(60,1)]
theorem rawEntry_6_13_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 13=sparseCoefficient rawEntry_6_13_13 r := by decide +kernel
theorem rawEntry_6_13_13_coordinates : sparsePolynomial 1 rawEntry_6_13_13=rawPlusCoordinates 13 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_13_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_13_13_physical : invariantSubst (rawCoordinate 6 13 13)=rawPlusPolynomial 13 13 := by
  rw [rawCoordinate_sparse 6 13 13 rawEntry_6_13_13 rawEntry_6_13_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_13_13)=_
  rw [rawEntry_6_13_13_coordinates]
  exact rawPlus_subst 13 13
def rawEntry_6_13_14 : SparseEntry := [(62,1)]
theorem rawEntry_6_13_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 14=sparseCoefficient rawEntry_6_13_14 r := by decide +kernel
theorem rawEntry_6_13_14_coordinates : sparsePolynomial 1 rawEntry_6_13_14=rawPlusCoordinates 13 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_13_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_13_14_physical : invariantSubst (rawCoordinate 6 13 14)=rawPlusPolynomial 13 14 := by
  rw [rawCoordinate_sparse 6 13 14 rawEntry_6_13_14 rawEntry_6_13_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_13_14)=_
  rw [rawEntry_6_13_14_coordinates]
  exact rawPlus_subst 13 14
theorem rawEntry_6_14_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 13=sparseCoefficient rawEntry_6_13_14 r := by decide +kernel
theorem rawEntry_6_14_13_physical : invariantSubst (rawCoordinate 6 14 13)=rawPlusPolynomial 14 13 := by
  have hh : rawCoordinate 6 14 13=rawCoordinate 6 13 14 := by
    rw [rawCoordinate_sparse 6 14 13 rawEntry_6_13_14 rawEntry_6_14_13_data,rawCoordinate_sparse 6 13 14 rawEntry_6_13_14 rawEntry_6_13_14_data]
  rw [hh,rawEntry_6_13_14_physical]
  exact rawPlusPolynomial_symm 13 14
def rawEntry_6_13_15 : SparseEntry := [(64,1)]
theorem rawEntry_6_13_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 15=sparseCoefficient rawEntry_6_13_15 r := by decide +kernel
theorem rawEntry_6_13_15_coordinates : sparsePolynomial 1 rawEntry_6_13_15=rawPlusCoordinates 13 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_13_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_13_15_physical : invariantSubst (rawCoordinate 6 13 15)=rawPlusPolynomial 13 15 := by
  rw [rawCoordinate_sparse 6 13 15 rawEntry_6_13_15 rawEntry_6_13_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_13_15)=_
  rw [rawEntry_6_13_15_coordinates]
  exact rawPlus_subst 13 15
theorem rawEntry_6_15_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 13=sparseCoefficient rawEntry_6_13_15 r := by decide +kernel
theorem rawEntry_6_15_13_physical : invariantSubst (rawCoordinate 6 15 13)=rawPlusPolynomial 15 13 := by
  have hh : rawCoordinate 6 15 13=rawCoordinate 6 13 15 := by
    rw [rawCoordinate_sparse 6 15 13 rawEntry_6_13_15 rawEntry_6_15_13_data,rawCoordinate_sparse 6 13 15 rawEntry_6_13_15 rawEntry_6_13_15_data]
  rw [hh,rawEntry_6_13_15_physical]
  exact rawPlusPolynomial_symm 13 15
def rawEntry_6_14_14 : SparseEntry := [(63,1)]
theorem rawEntry_6_14_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 14=sparseCoefficient rawEntry_6_14_14 r := by decide +kernel
theorem rawEntry_6_14_14_coordinates : sparsePolynomial 1 rawEntry_6_14_14=rawPlusCoordinates 14 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_14_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_14_14_physical : invariantSubst (rawCoordinate 6 14 14)=rawPlusPolynomial 14 14 := by
  rw [rawCoordinate_sparse 6 14 14 rawEntry_6_14_14 rawEntry_6_14_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_14_14)=_
  rw [rawEntry_6_14_14_coordinates]
  exact rawPlus_subst 14 14
def rawEntry_6_14_15 : SparseEntry := [(65,1)]
theorem rawEntry_6_14_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 15=sparseCoefficient rawEntry_6_14_15 r := by decide +kernel
theorem rawEntry_6_14_15_coordinates : sparsePolynomial 1 rawEntry_6_14_15=rawPlusCoordinates 14 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_14_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_14_15_physical : invariantSubst (rawCoordinate 6 14 15)=rawPlusPolynomial 14 15 := by
  rw [rawCoordinate_sparse 6 14 15 rawEntry_6_14_15 rawEntry_6_14_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_14_15)=_
  rw [rawEntry_6_14_15_coordinates]
  exact rawPlus_subst 14 15
theorem rawEntry_6_15_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 14=sparseCoefficient rawEntry_6_14_15 r := by decide +kernel
theorem rawEntry_6_15_14_physical : invariantSubst (rawCoordinate 6 15 14)=rawPlusPolynomial 15 14 := by
  have hh : rawCoordinate 6 15 14=rawCoordinate 6 14 15 := by
    rw [rawCoordinate_sparse 6 15 14 rawEntry_6_14_15 rawEntry_6_15_14_data,rawCoordinate_sparse 6 14 15 rawEntry_6_14_15 rawEntry_6_14_15_data]
  rw [hh,rawEntry_6_14_15_physical]
  exact rawPlusPolynomial_symm 14 15
def rawEntry_6_15_15 : SparseEntry := [(66,1)]
theorem rawEntry_6_15_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 15=sparseCoefficient rawEntry_6_15_15 r := by decide +kernel
theorem rawEntry_6_15_15_coordinates : sparsePolynomial 1 rawEntry_6_15_15=rawPlusCoordinates 15 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_15_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_15_15_physical : invariantSubst (rawCoordinate 6 15 15)=rawPlusPolynomial 15 15 := by
  rw [rawCoordinate_sparse 6 15 15 rawEntry_6_15_15 rawEntry_6_15_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_15_15)=_
  rw [rawEntry_6_15_15_coordinates]
  exact rawPlus_subst 15 15
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawBlock6 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
theorem rawBlock6_physical (i j : Fin 16) : invariantSubst (rawCoordinate 6 i.val j.val)=rawPlusPolynomial i j := by
  fin_cases i <;> fin_cases j
  · exact rawEntry_6_00_00_physical
  · exact rawEntry_6_00_01_physical
  · exact rawEntry_6_00_02_physical
  · exact rawEntry_6_00_03_physical
  · exact rawEntry_6_00_04_physical
  · exact rawEntry_6_00_05_physical
  · exact rawEntry_6_00_06_physical
  · exact rawEntry_6_00_07_physical
  · exact rawEntry_6_00_08_physical
  · exact rawEntry_6_00_09_physical
  · exact rawEntry_6_00_10_physical
  · exact rawEntry_6_00_11_physical
  · exact rawEntry_6_00_12_physical
  · exact rawEntry_6_00_13_physical
  · exact rawEntry_6_00_14_physical
  · exact rawEntry_6_00_15_physical
  · exact rawEntry_6_01_00_physical
  · exact rawEntry_6_01_01_physical
  · exact rawEntry_6_01_02_physical
  · exact rawEntry_6_01_03_physical
  · exact rawEntry_6_01_04_physical
  · exact rawEntry_6_01_05_physical
  · exact rawEntry_6_01_06_physical
  · exact rawEntry_6_01_07_physical
  · exact rawEntry_6_01_08_physical
  · exact rawEntry_6_01_09_physical
  · exact rawEntry_6_01_10_physical
  · exact rawEntry_6_01_11_physical
  · exact rawEntry_6_01_12_physical
  · exact rawEntry_6_01_13_physical
  · exact rawEntry_6_01_14_physical
  · exact rawEntry_6_01_15_physical
  · exact rawEntry_6_02_00_physical
  · exact rawEntry_6_02_01_physical
  · exact rawEntry_6_02_02_physical
  · exact rawEntry_6_02_03_physical
  · exact rawEntry_6_02_04_physical
  · exact rawEntry_6_02_05_physical
  · exact rawEntry_6_02_06_physical
  · exact rawEntry_6_02_07_physical
  · exact rawEntry_6_02_08_physical
  · exact rawEntry_6_02_09_physical
  · exact rawEntry_6_02_10_physical
  · exact rawEntry_6_02_11_physical
  · exact rawEntry_6_02_12_physical
  · exact rawEntry_6_02_13_physical
  · exact rawEntry_6_02_14_physical
  · exact rawEntry_6_02_15_physical
  · exact rawEntry_6_03_00_physical
  · exact rawEntry_6_03_01_physical
  · exact rawEntry_6_03_02_physical
  · exact rawEntry_6_03_03_physical
  · exact rawEntry_6_03_04_physical
  · exact rawEntry_6_03_05_physical
  · exact rawEntry_6_03_06_physical
  · exact rawEntry_6_03_07_physical
  · exact rawEntry_6_03_08_physical
  · exact rawEntry_6_03_09_physical
  · exact rawEntry_6_03_10_physical
  · exact rawEntry_6_03_11_physical
  · exact rawEntry_6_03_12_physical
  · exact rawEntry_6_03_13_physical
  · exact rawEntry_6_03_14_physical
  · exact rawEntry_6_03_15_physical
  · exact rawEntry_6_04_00_physical
  · exact rawEntry_6_04_01_physical
  · exact rawEntry_6_04_02_physical
  · exact rawEntry_6_04_03_physical
  · exact rawEntry_6_04_04_physical
  · exact rawEntry_6_04_05_physical
  · exact rawEntry_6_04_06_physical
  · exact rawEntry_6_04_07_physical
  · exact rawEntry_6_04_08_physical
  · exact rawEntry_6_04_09_physical
  · exact rawEntry_6_04_10_physical
  · exact rawEntry_6_04_11_physical
  · exact rawEntry_6_04_12_physical
  · exact rawEntry_6_04_13_physical
  · exact rawEntry_6_04_14_physical
  · exact rawEntry_6_04_15_physical
  · exact rawEntry_6_05_00_physical
  · exact rawEntry_6_05_01_physical
  · exact rawEntry_6_05_02_physical
  · exact rawEntry_6_05_03_physical
  · exact rawEntry_6_05_04_physical
  · exact rawEntry_6_05_05_physical
  · exact rawEntry_6_05_06_physical
  · exact rawEntry_6_05_07_physical
  · exact rawEntry_6_05_08_physical
  · exact rawEntry_6_05_09_physical
  · exact rawEntry_6_05_10_physical
  · exact rawEntry_6_05_11_physical
  · exact rawEntry_6_05_12_physical
  · exact rawEntry_6_05_13_physical
  · exact rawEntry_6_05_14_physical
  · exact rawEntry_6_05_15_physical
  · exact rawEntry_6_06_00_physical
  · exact rawEntry_6_06_01_physical
  · exact rawEntry_6_06_02_physical
  · exact rawEntry_6_06_03_physical
  · exact rawEntry_6_06_04_physical
  · exact rawEntry_6_06_05_physical
  · exact rawEntry_6_06_06_physical
  · exact rawEntry_6_06_07_physical
  · exact rawEntry_6_06_08_physical
  · exact rawEntry_6_06_09_physical
  · exact rawEntry_6_06_10_physical
  · exact rawEntry_6_06_11_physical
  · exact rawEntry_6_06_12_physical
  · exact rawEntry_6_06_13_physical
  · exact rawEntry_6_06_14_physical
  · exact rawEntry_6_06_15_physical
  · exact rawEntry_6_07_00_physical
  · exact rawEntry_6_07_01_physical
  · exact rawEntry_6_07_02_physical
  · exact rawEntry_6_07_03_physical
  · exact rawEntry_6_07_04_physical
  · exact rawEntry_6_07_05_physical
  · exact rawEntry_6_07_06_physical
  · exact rawEntry_6_07_07_physical
  · exact rawEntry_6_07_08_physical
  · exact rawEntry_6_07_09_physical
  · exact rawEntry_6_07_10_physical
  · exact rawEntry_6_07_11_physical
  · exact rawEntry_6_07_12_physical
  · exact rawEntry_6_07_13_physical
  · exact rawEntry_6_07_14_physical
  · exact rawEntry_6_07_15_physical
  · exact rawEntry_6_08_00_physical
  · exact rawEntry_6_08_01_physical
  · exact rawEntry_6_08_02_physical
  · exact rawEntry_6_08_03_physical
  · exact rawEntry_6_08_04_physical
  · exact rawEntry_6_08_05_physical
  · exact rawEntry_6_08_06_physical
  · exact rawEntry_6_08_07_physical
  · exact rawEntry_6_08_08_physical
  · exact rawEntry_6_08_09_physical
  · exact rawEntry_6_08_10_physical
  · exact rawEntry_6_08_11_physical
  · exact rawEntry_6_08_12_physical
  · exact rawEntry_6_08_13_physical
  · exact rawEntry_6_08_14_physical
  · exact rawEntry_6_08_15_physical
  · exact rawEntry_6_09_00_physical
  · exact rawEntry_6_09_01_physical
  · exact rawEntry_6_09_02_physical
  · exact rawEntry_6_09_03_physical
  · exact rawEntry_6_09_04_physical
  · exact rawEntry_6_09_05_physical
  · exact rawEntry_6_09_06_physical
  · exact rawEntry_6_09_07_physical
  · exact rawEntry_6_09_08_physical
  · exact rawEntry_6_09_09_physical
  · exact rawEntry_6_09_10_physical
  · exact rawEntry_6_09_11_physical
  · exact rawEntry_6_09_12_physical
  · exact rawEntry_6_09_13_physical
  · exact rawEntry_6_09_14_physical
  · exact rawEntry_6_09_15_physical
  · exact rawEntry_6_10_00_physical
  · exact rawEntry_6_10_01_physical
  · exact rawEntry_6_10_02_physical
  · exact rawEntry_6_10_03_physical
  · exact rawEntry_6_10_04_physical
  · exact rawEntry_6_10_05_physical
  · exact rawEntry_6_10_06_physical
  · exact rawEntry_6_10_07_physical
  · exact rawEntry_6_10_08_physical
  · exact rawEntry_6_10_09_physical
  · exact rawEntry_6_10_10_physical
  · exact rawEntry_6_10_11_physical
  · exact rawEntry_6_10_12_physical
  · exact rawEntry_6_10_13_physical
  · exact rawEntry_6_10_14_physical
  · exact rawEntry_6_10_15_physical
  · exact rawEntry_6_11_00_physical
  · exact rawEntry_6_11_01_physical
  · exact rawEntry_6_11_02_physical
  · exact rawEntry_6_11_03_physical
  · exact rawEntry_6_11_04_physical
  · exact rawEntry_6_11_05_physical
  · exact rawEntry_6_11_06_physical
  · exact rawEntry_6_11_07_physical
  · exact rawEntry_6_11_08_physical
  · exact rawEntry_6_11_09_physical
  · exact rawEntry_6_11_10_physical
  · exact rawEntry_6_11_11_physical
  · exact rawEntry_6_11_12_physical
  · exact rawEntry_6_11_13_physical
  · exact rawEntry_6_11_14_physical
  · exact rawEntry_6_11_15_physical
  · exact rawEntry_6_12_00_physical
  · exact rawEntry_6_12_01_physical
  · exact rawEntry_6_12_02_physical
  · exact rawEntry_6_12_03_physical
  · exact rawEntry_6_12_04_physical
  · exact rawEntry_6_12_05_physical
  · exact rawEntry_6_12_06_physical
  · exact rawEntry_6_12_07_physical
  · exact rawEntry_6_12_08_physical
  · exact rawEntry_6_12_09_physical
  · exact rawEntry_6_12_10_physical
  · exact rawEntry_6_12_11_physical
  · exact rawEntry_6_12_12_physical
  · exact rawEntry_6_12_13_physical
  · exact rawEntry_6_12_14_physical
  · exact rawEntry_6_12_15_physical
  · exact rawEntry_6_13_00_physical
  · exact rawEntry_6_13_01_physical
  · exact rawEntry_6_13_02_physical
  · exact rawEntry_6_13_03_physical
  · exact rawEntry_6_13_04_physical
  · exact rawEntry_6_13_05_physical
  · exact rawEntry_6_13_06_physical
  · exact rawEntry_6_13_07_physical
  · exact rawEntry_6_13_08_physical
  · exact rawEntry_6_13_09_physical
  · exact rawEntry_6_13_10_physical
  · exact rawEntry_6_13_11_physical
  · exact rawEntry_6_13_12_physical
  · exact rawEntry_6_13_13_physical
  · exact rawEntry_6_13_14_physical
  · exact rawEntry_6_13_15_physical
  · exact rawEntry_6_14_00_physical
  · exact rawEntry_6_14_01_physical
  · exact rawEntry_6_14_02_physical
  · exact rawEntry_6_14_03_physical
  · exact rawEntry_6_14_04_physical
  · exact rawEntry_6_14_05_physical
  · exact rawEntry_6_14_06_physical
  · exact rawEntry_6_14_07_physical
  · exact rawEntry_6_14_08_physical
  · exact rawEntry_6_14_09_physical
  · exact rawEntry_6_14_10_physical
  · exact rawEntry_6_14_11_physical
  · exact rawEntry_6_14_12_physical
  · exact rawEntry_6_14_13_physical
  · exact rawEntry_6_14_14_physical
  · exact rawEntry_6_14_15_physical
  · exact rawEntry_6_15_00_physical
  · exact rawEntry_6_15_01_physical
  · exact rawEntry_6_15_02_physical
  · exact rawEntry_6_15_03_physical
  · exact rawEntry_6_15_04_physical
  · exact rawEntry_6_15_05_physical
  · exact rawEntry_6_15_06_physical
  · exact rawEntry_6_15_07_physical
  · exact rawEntry_6_15_08_physical
  · exact rawEntry_6_15_09_physical
  · exact rawEntry_6_15_10_physical
  · exact rawEntry_6_15_11_physical
  · exact rawEntry_6_15_12_physical
  · exact rawEntry_6_15_13_physical
  · exact rawEntry_6_15_14_physical
  · exact rawEntry_6_15_15_physical
#print axioms rawBlock6_physical
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries7_00 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_7_00_00 : SparseEntry := [(2,-108),(3,36)]
theorem rawEntry_7_00_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 0=sparseCoefficient rawEntry_7_00_00 r := by decide +kernel
theorem rawEntry_7_00_00_coordinates : sparsePolynomial 81 rawEntry_7_00_00=rawStandardCoordinates 0 0 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_00,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_00_physical : invariantSubst (rawCoordinate 7 0 0)=rawStandardPolynomial 0 0 := by
  rw [rawCoordinate_sparse 7 0 0 rawEntry_7_00_00 rawEntry_7_00_00_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_00)=_
  rw [rawEntry_7_00_00_coordinates]
  exact rawStandard_subst 0 0
def rawEntry_7_00_01 : SparseEntry := [(5,-108),(6,36)]
theorem rawEntry_7_00_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 1=sparseCoefficient rawEntry_7_00_01 r := by decide +kernel
theorem rawEntry_7_00_01_coordinates : sparsePolynomial 81 rawEntry_7_00_01=rawStandardCoordinates 0 1 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_01,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_01_physical : invariantSubst (rawCoordinate 7 0 1)=rawStandardPolynomial 0 1 := by
  rw [rawCoordinate_sparse 7 0 1 rawEntry_7_00_01 rawEntry_7_00_01_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_01)=_
  rw [rawEntry_7_00_01_coordinates]
  exact rawStandard_subst 0 1
theorem rawEntry_7_01_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 0=sparseCoefficient rawEntry_7_00_01 r := by decide +kernel
theorem rawEntry_7_01_00_physical : invariantSubst (rawCoordinate 7 1 0)=rawStandardPolynomial 1 0 := by
  have hh : rawCoordinate 7 1 0=rawCoordinate 7 0 1 := by
    rw [rawCoordinate_sparse 7 1 0 rawEntry_7_00_01 rawEntry_7_01_00_data,rawCoordinate_sparse 7 0 1 rawEntry_7_00_01 rawEntry_7_00_01_data]
  rw [hh,rawEntry_7_00_01_physical]
  exact rawStandardPolynomial_symm 0 1
def rawEntry_7_00_02 : SparseEntry := [(7,-108),(9,36)]
theorem rawEntry_7_00_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 2=sparseCoefficient rawEntry_7_00_02 r := by decide +kernel
theorem rawEntry_7_00_02_coordinates : sparsePolynomial 81 rawEntry_7_00_02=rawStandardCoordinates 0 2 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_02,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_02_physical : invariantSubst (rawCoordinate 7 0 2)=rawStandardPolynomial 0 2 := by
  rw [rawCoordinate_sparse 7 0 2 rawEntry_7_00_02 rawEntry_7_00_02_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_02)=_
  rw [rawEntry_7_00_02_coordinates]
  exact rawStandard_subst 0 2
theorem rawEntry_7_02_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 0=sparseCoefficient rawEntry_7_00_02 r := by decide +kernel
theorem rawEntry_7_02_00_physical : invariantSubst (rawCoordinate 7 2 0)=rawStandardPolynomial 2 0 := by
  have hh : rawCoordinate 7 2 0=rawCoordinate 7 0 2 := by
    rw [rawCoordinate_sparse 7 2 0 rawEntry_7_00_02 rawEntry_7_02_00_data,rawCoordinate_sparse 7 0 2 rawEntry_7_00_02 rawEntry_7_00_02_data]
  rw [hh,rawEntry_7_00_02_physical]
  exact rawStandardPolynomial_symm 0 2
def rawEntry_7_00_03 : SparseEntry := [(9,-108),(10,36)]
theorem rawEntry_7_00_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 3=sparseCoefficient rawEntry_7_00_03 r := by decide +kernel
theorem rawEntry_7_00_03_coordinates : sparsePolynomial 81 rawEntry_7_00_03=rawStandardCoordinates 0 3 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_03,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_03_physical : invariantSubst (rawCoordinate 7 0 3)=rawStandardPolynomial 0 3 := by
  rw [rawCoordinate_sparse 7 0 3 rawEntry_7_00_03 rawEntry_7_00_03_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_03)=_
  rw [rawEntry_7_00_03_coordinates]
  exact rawStandard_subst 0 3
theorem rawEntry_7_03_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 0=sparseCoefficient rawEntry_7_00_03 r := by decide +kernel
theorem rawEntry_7_03_00_physical : invariantSubst (rawCoordinate 7 3 0)=rawStandardPolynomial 3 0 := by
  have hh : rawCoordinate 7 3 0=rawCoordinate 7 0 3 := by
    rw [rawCoordinate_sparse 7 3 0 rawEntry_7_00_03 rawEntry_7_03_00_data,rawCoordinate_sparse 7 0 3 rawEntry_7_00_03 rawEntry_7_00_03_data]
  rw [hh,rawEntry_7_00_03_physical]
  exact rawStandardPolynomial_symm 0 3
def rawEntry_7_00_04 : SparseEntry := [(11,-108),(13,36)]
theorem rawEntry_7_00_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 4=sparseCoefficient rawEntry_7_00_04 r := by decide +kernel
theorem rawEntry_7_00_04_coordinates : sparsePolynomial 81 rawEntry_7_00_04=rawStandardCoordinates 0 4 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_04,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_04_physical : invariantSubst (rawCoordinate 7 0 4)=rawStandardPolynomial 0 4 := by
  rw [rawCoordinate_sparse 7 0 4 rawEntry_7_00_04 rawEntry_7_00_04_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_04)=_
  rw [rawEntry_7_00_04_coordinates]
  exact rawStandard_subst 0 4
theorem rawEntry_7_04_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 0=sparseCoefficient rawEntry_7_00_04 r := by decide +kernel
theorem rawEntry_7_04_00_physical : invariantSubst (rawCoordinate 7 4 0)=rawStandardPolynomial 4 0 := by
  have hh : rawCoordinate 7 4 0=rawCoordinate 7 0 4 := by
    rw [rawCoordinate_sparse 7 4 0 rawEntry_7_00_04 rawEntry_7_04_00_data,rawCoordinate_sparse 7 0 4 rawEntry_7_00_04 rawEntry_7_00_04_data]
  rw [hh,rawEntry_7_00_04_physical]
  exact rawStandardPolynomial_symm 0 4
def rawEntry_7_00_05 : SparseEntry := [(12,-108),(14,36)]
theorem rawEntry_7_00_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 5=sparseCoefficient rawEntry_7_00_05 r := by decide +kernel
theorem rawEntry_7_00_05_coordinates : sparsePolynomial 81 rawEntry_7_00_05=rawStandardCoordinates 0 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_05,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_05_physical : invariantSubst (rawCoordinate 7 0 5)=rawStandardPolynomial 0 5 := by
  rw [rawCoordinate_sparse 7 0 5 rawEntry_7_00_05 rawEntry_7_00_05_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_05)=_
  rw [rawEntry_7_00_05_coordinates]
  exact rawStandard_subst 0 5
theorem rawEntry_7_05_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 0=sparseCoefficient rawEntry_7_00_05 r := by decide +kernel
theorem rawEntry_7_05_00_physical : invariantSubst (rawCoordinate 7 5 0)=rawStandardPolynomial 5 0 := by
  have hh : rawCoordinate 7 5 0=rawCoordinate 7 0 5 := by
    rw [rawCoordinate_sparse 7 5 0 rawEntry_7_00_05 rawEntry_7_05_00_data,rawCoordinate_sparse 7 0 5 rawEntry_7_00_05 rawEntry_7_00_05_data]
  rw [hh,rawEntry_7_00_05_physical]
  exact rawStandardPolynomial_symm 0 5
def rawEntry_7_00_06 : SparseEntry := [(14,-108),(15,36)]
theorem rawEntry_7_00_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 6=sparseCoefficient rawEntry_7_00_06 r := by decide +kernel
theorem rawEntry_7_00_06_coordinates : sparsePolynomial 81 rawEntry_7_00_06=rawStandardCoordinates 0 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_06,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_06_physical : invariantSubst (rawCoordinate 7 0 6)=rawStandardPolynomial 0 6 := by
  rw [rawCoordinate_sparse 7 0 6 rawEntry_7_00_06 rawEntry_7_00_06_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_06)=_
  rw [rawEntry_7_00_06_coordinates]
  exact rawStandard_subst 0 6
theorem rawEntry_7_06_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 0=sparseCoefficient rawEntry_7_00_06 r := by decide +kernel
theorem rawEntry_7_06_00_physical : invariantSubst (rawCoordinate 7 6 0)=rawStandardPolynomial 6 0 := by
  have hh : rawCoordinate 7 6 0=rawCoordinate 7 0 6 := by
    rw [rawCoordinate_sparse 7 6 0 rawEntry_7_00_06 rawEntry_7_06_00_data,rawCoordinate_sparse 7 0 6 rawEntry_7_00_06 rawEntry_7_00_06_data]
  rw [hh,rawEntry_7_00_06_physical]
  exact rawStandardPolynomial_symm 0 6
def rawEntry_7_00_07 : SparseEntry := [(17,-108),(19,36)]
theorem rawEntry_7_00_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 7=sparseCoefficient rawEntry_7_00_07 r := by decide +kernel
theorem rawEntry_7_00_07_coordinates : sparsePolynomial 81 rawEntry_7_00_07=rawStandardCoordinates 0 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_07,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_07_physical : invariantSubst (rawCoordinate 7 0 7)=rawStandardPolynomial 0 7 := by
  rw [rawCoordinate_sparse 7 0 7 rawEntry_7_00_07 rawEntry_7_00_07_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_07)=_
  rw [rawEntry_7_00_07_coordinates]
  exact rawStandard_subst 0 7
theorem rawEntry_7_07_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 0=sparseCoefficient rawEntry_7_00_07 r := by decide +kernel
theorem rawEntry_7_07_00_physical : invariantSubst (rawCoordinate 7 7 0)=rawStandardPolynomial 7 0 := by
  have hh : rawCoordinate 7 7 0=rawCoordinate 7 0 7 := by
    rw [rawCoordinate_sparse 7 7 0 rawEntry_7_00_07 rawEntry_7_07_00_data,rawCoordinate_sparse 7 0 7 rawEntry_7_00_07 rawEntry_7_00_07_data]
  rw [hh,rawEntry_7_00_07_physical]
  exact rawStandardPolynomial_symm 0 7
def rawEntry_7_00_08 : SparseEntry := [(18,-108),(20,36)]
theorem rawEntry_7_00_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 8=sparseCoefficient rawEntry_7_00_08 r := by decide +kernel
theorem rawEntry_7_00_08_coordinates : sparsePolynomial 81 rawEntry_7_00_08=rawStandardCoordinates 0 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_08,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_08_physical : invariantSubst (rawCoordinate 7 0 8)=rawStandardPolynomial 0 8 := by
  rw [rawCoordinate_sparse 7 0 8 rawEntry_7_00_08 rawEntry_7_00_08_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_08)=_
  rw [rawEntry_7_00_08_coordinates]
  exact rawStandard_subst 0 8
theorem rawEntry_7_08_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 0=sparseCoefficient rawEntry_7_00_08 r := by decide +kernel
theorem rawEntry_7_08_00_physical : invariantSubst (rawCoordinate 7 8 0)=rawStandardPolynomial 8 0 := by
  have hh : rawCoordinate 7 8 0=rawCoordinate 7 0 8 := by
    rw [rawCoordinate_sparse 7 8 0 rawEntry_7_00_08 rawEntry_7_08_00_data,rawCoordinate_sparse 7 0 8 rawEntry_7_00_08 rawEntry_7_00_08_data]
  rw [hh,rawEntry_7_00_08_physical]
  exact rawStandardPolynomial_symm 0 8
def rawEntry_7_00_09 : SparseEntry := [(19,-108),(21,36)]
theorem rawEntry_7_00_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 9=sparseCoefficient rawEntry_7_00_09 r := by decide +kernel
theorem rawEntry_7_00_09_coordinates : sparsePolynomial 81 rawEntry_7_00_09=rawStandardCoordinates 0 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_09,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_09_physical : invariantSubst (rawCoordinate 7 0 9)=rawStandardPolynomial 0 9 := by
  rw [rawCoordinate_sparse 7 0 9 rawEntry_7_00_09 rawEntry_7_00_09_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_09)=_
  rw [rawEntry_7_00_09_coordinates]
  exact rawStandard_subst 0 9
theorem rawEntry_7_09_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 0=sparseCoefficient rawEntry_7_00_09 r := by decide +kernel
theorem rawEntry_7_09_00_physical : invariantSubst (rawCoordinate 7 9 0)=rawStandardPolynomial 9 0 := by
  have hh : rawCoordinate 7 9 0=rawCoordinate 7 0 9 := by
    rw [rawCoordinate_sparse 7 9 0 rawEntry_7_00_09 rawEntry_7_09_00_data,rawCoordinate_sparse 7 0 9 rawEntry_7_00_09 rawEntry_7_00_09_data]
  rw [hh,rawEntry_7_00_09_physical]
  exact rawStandardPolynomial_symm 0 9
def rawEntry_7_00_10 : SparseEntry := [(21,-108),(22,36)]
theorem rawEntry_7_00_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 10=sparseCoefficient rawEntry_7_00_10 r := by decide +kernel
theorem rawEntry_7_00_10_coordinates : sparsePolynomial 81 rawEntry_7_00_10=rawStandardCoordinates 0 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_10_physical : invariantSubst (rawCoordinate 7 0 10)=rawStandardPolynomial 0 10 := by
  rw [rawCoordinate_sparse 7 0 10 rawEntry_7_00_10 rawEntry_7_00_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_10)=_
  rw [rawEntry_7_00_10_coordinates]
  exact rawStandard_subst 0 10
theorem rawEntry_7_10_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 0=sparseCoefficient rawEntry_7_00_10 r := by decide +kernel
theorem rawEntry_7_10_00_physical : invariantSubst (rawCoordinate 7 10 0)=rawStandardPolynomial 10 0 := by
  have hh : rawCoordinate 7 10 0=rawCoordinate 7 0 10 := by
    rw [rawCoordinate_sparse 7 10 0 rawEntry_7_00_10 rawEntry_7_10_00_data,rawCoordinate_sparse 7 0 10 rawEntry_7_00_10 rawEntry_7_00_10_data]
  rw [hh,rawEntry_7_00_10_physical]
  exact rawStandardPolynomial_symm 0 10
def rawEntry_7_00_11 : SparseEntry := [(4,162),(5,-54),(6,12)]
theorem rawEntry_7_00_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 11=sparseCoefficient rawEntry_7_00_11 r := by decide +kernel
theorem rawEntry_7_00_11_coordinates : sparsePolynomial 81 rawEntry_7_00_11=rawStandardCoordinates 0 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_11_physical : invariantSubst (rawCoordinate 7 0 11)=rawStandardPolynomial 0 11 := by
  rw [rawCoordinate_sparse 7 0 11 rawEntry_7_00_11 rawEntry_7_00_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_11)=_
  rw [rawEntry_7_00_11_coordinates]
  exact rawStandard_subst 0 11
theorem rawEntry_7_11_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 0=sparseCoefficient rawEntry_7_00_11 r := by decide +kernel
theorem rawEntry_7_11_00_physical : invariantSubst (rawCoordinate 7 11 0)=rawStandardPolynomial 11 0 := by
  have hh : rawCoordinate 7 11 0=rawCoordinate 7 0 11 := by
    rw [rawCoordinate_sparse 7 11 0 rawEntry_7_00_11 rawEntry_7_11_00_data,rawCoordinate_sparse 7 0 11 rawEntry_7_00_11 rawEntry_7_00_11_data]
  rw [hh,rawEntry_7_00_11_physical]
  exact rawStandardPolynomial_symm 0 11
def rawEntry_7_00_12 : SparseEntry := [(8,162),(9,-54),(10,12)]
theorem rawEntry_7_00_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 12=sparseCoefficient rawEntry_7_00_12 r := by decide +kernel
theorem rawEntry_7_00_12_coordinates : sparsePolynomial 81 rawEntry_7_00_12=rawStandardCoordinates 0 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_12_physical : invariantSubst (rawCoordinate 7 0 12)=rawStandardPolynomial 0 12 := by
  rw [rawCoordinate_sparse 7 0 12 rawEntry_7_00_12 rawEntry_7_00_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_12)=_
  rw [rawEntry_7_00_12_coordinates]
  exact rawStandard_subst 0 12
theorem rawEntry_7_12_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 0=sparseCoefficient rawEntry_7_00_12 r := by decide +kernel
theorem rawEntry_7_12_00_physical : invariantSubst (rawCoordinate 7 12 0)=rawStandardPolynomial 12 0 := by
  have hh : rawCoordinate 7 12 0=rawCoordinate 7 0 12 := by
    rw [rawCoordinate_sparse 7 12 0 rawEntry_7_00_12 rawEntry_7_12_00_data,rawCoordinate_sparse 7 0 12 rawEntry_7_00_12 rawEntry_7_00_12_data]
  rw [hh,rawEntry_7_00_12_physical]
  exact rawStandardPolynomial_symm 0 12
def rawEntry_7_00_13 : SparseEntry := [(11,162),(12,-54),(14,12)]
theorem rawEntry_7_00_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 13=sparseCoefficient rawEntry_7_00_13 r := by decide +kernel
theorem rawEntry_7_00_13_coordinates : sparsePolynomial 81 rawEntry_7_00_13=rawStandardCoordinates 0 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_13_physical : invariantSubst (rawCoordinate 7 0 13)=rawStandardPolynomial 0 13 := by
  rw [rawCoordinate_sparse 7 0 13 rawEntry_7_00_13 rawEntry_7_00_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_13)=_
  rw [rawEntry_7_00_13_coordinates]
  exact rawStandard_subst 0 13
theorem rawEntry_7_13_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 0=sparseCoefficient rawEntry_7_00_13 r := by decide +kernel
theorem rawEntry_7_13_00_physical : invariantSubst (rawCoordinate 7 13 0)=rawStandardPolynomial 13 0 := by
  have hh : rawCoordinate 7 13 0=rawCoordinate 7 0 13 := by
    rw [rawCoordinate_sparse 7 13 0 rawEntry_7_00_13 rawEntry_7_13_00_data,rawCoordinate_sparse 7 0 13 rawEntry_7_00_13 rawEntry_7_00_13_data]
  rw [hh,rawEntry_7_00_13_physical]
  exact rawStandardPolynomial_symm 0 13
def rawEntry_7_00_14 : SparseEntry := [(13,162),(14,-54),(15,12)]
theorem rawEntry_7_00_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 14=sparseCoefficient rawEntry_7_00_14 r := by decide +kernel
theorem rawEntry_7_00_14_coordinates : sparsePolynomial 81 rawEntry_7_00_14=rawStandardCoordinates 0 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_14_physical : invariantSubst (rawCoordinate 7 0 14)=rawStandardPolynomial 0 14 := by
  rw [rawCoordinate_sparse 7 0 14 rawEntry_7_00_14 rawEntry_7_00_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_14)=_
  rw [rawEntry_7_00_14_coordinates]
  exact rawStandard_subst 0 14
theorem rawEntry_7_14_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 0=sparseCoefficient rawEntry_7_00_14 r := by decide +kernel
theorem rawEntry_7_14_00_physical : invariantSubst (rawCoordinate 7 14 0)=rawStandardPolynomial 14 0 := by
  have hh : rawCoordinate 7 14 0=rawCoordinate 7 0 14 := by
    rw [rawCoordinate_sparse 7 14 0 rawEntry_7_00_14 rawEntry_7_14_00_data,rawCoordinate_sparse 7 0 14 rawEntry_7_00_14 rawEntry_7_00_14_data]
  rw [hh,rawEntry_7_00_14_physical]
  exact rawStandardPolynomial_symm 0 14
def rawEntry_7_00_15 : SparseEntry := [(16,162),(18,-54),(20,12)]
theorem rawEntry_7_00_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 15=sparseCoefficient rawEntry_7_00_15 r := by decide +kernel
theorem rawEntry_7_00_15_coordinates : sparsePolynomial 81 rawEntry_7_00_15=rawStandardCoordinates 0 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_15_physical : invariantSubst (rawCoordinate 7 0 15)=rawStandardPolynomial 0 15 := by
  rw [rawCoordinate_sparse 7 0 15 rawEntry_7_00_15 rawEntry_7_00_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_15)=_
  rw [rawEntry_7_00_15_coordinates]
  exact rawStandard_subst 0 15
theorem rawEntry_7_15_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 0=sparseCoefficient rawEntry_7_00_15 r := by decide +kernel
theorem rawEntry_7_15_00_physical : invariantSubst (rawCoordinate 7 15 0)=rawStandardPolynomial 15 0 := by
  have hh : rawCoordinate 7 15 0=rawCoordinate 7 0 15 := by
    rw [rawCoordinate_sparse 7 15 0 rawEntry_7_00_15 rawEntry_7_15_00_data,rawCoordinate_sparse 7 0 15 rawEntry_7_00_15 rawEntry_7_00_15_data]
  rw [hh,rawEntry_7_00_15_physical]
  exact rawStandardPolynomial_symm 0 15
def rawEntry_7_00_16 : SparseEntry := [(18,162),(19,-54),(21,12)]
theorem rawEntry_7_00_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 16=sparseCoefficient rawEntry_7_00_16 r := by decide +kernel
theorem rawEntry_7_00_16_coordinates : sparsePolynomial 81 rawEntry_7_00_16=rawStandardCoordinates 0 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_16_physical : invariantSubst (rawCoordinate 7 0 16)=rawStandardPolynomial 0 16 := by
  rw [rawCoordinate_sparse 7 0 16 rawEntry_7_00_16 rawEntry_7_00_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_16)=_
  rw [rawEntry_7_00_16_coordinates]
  exact rawStandard_subst 0 16
theorem rawEntry_7_16_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 0=sparseCoefficient rawEntry_7_00_16 r := by decide +kernel
theorem rawEntry_7_16_00_physical : invariantSubst (rawCoordinate 7 16 0)=rawStandardPolynomial 16 0 := by
  have hh : rawCoordinate 7 16 0=rawCoordinate 7 0 16 := by
    rw [rawCoordinate_sparse 7 16 0 rawEntry_7_00_16 rawEntry_7_16_00_data,rawCoordinate_sparse 7 0 16 rawEntry_7_00_16 rawEntry_7_00_16_data]
  rw [hh,rawEntry_7_00_16_physical]
  exact rawStandardPolynomial_symm 0 16
def rawEntry_7_00_17 : SparseEntry := [(20,162),(21,-54),(22,12)]
theorem rawEntry_7_00_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 0 17=sparseCoefficient rawEntry_7_00_17 r := by decide +kernel
theorem rawEntry_7_00_17_coordinates : sparsePolynomial 81 rawEntry_7_00_17=rawStandardCoordinates 0 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_00_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_00_17_physical : invariantSubst (rawCoordinate 7 0 17)=rawStandardPolynomial 0 17 := by
  rw [rawCoordinate_sparse 7 0 17 rawEntry_7_00_17 rawEntry_7_00_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_00_17)=_
  rw [rawEntry_7_00_17_coordinates]
  exact rawStandard_subst 0 17
theorem rawEntry_7_17_00_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 0=sparseCoefficient rawEntry_7_00_17 r := by decide +kernel
theorem rawEntry_7_17_00_physical : invariantSubst (rawCoordinate 7 17 0)=rawStandardPolynomial 17 0 := by
  have hh : rawCoordinate 7 17 0=rawCoordinate 7 0 17 := by
    rw [rawCoordinate_sparse 7 17 0 rawEntry_7_00_17 rawEntry_7_17_00_data,rawCoordinate_sparse 7 0 17 rawEntry_7_00_17 rawEntry_7_00_17_data]
  rw [hh,rawEntry_7_00_17_physical]
  exact rawStandardPolynomial_symm 0 17
def rawEntry_7_01_01 : SparseEntry := [(9,-108),(10,36)]
theorem rawEntry_7_01_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 1=sparseCoefficient rawEntry_7_01_01 r := by decide +kernel
theorem rawEntry_7_01_01_coordinates : sparsePolynomial 81 rawEntry_7_01_01=rawStandardCoordinates 1 1 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_01,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_01_physical : invariantSubst (rawCoordinate 7 1 1)=rawStandardPolynomial 1 1 := by
  rw [rawCoordinate_sparse 7 1 1 rawEntry_7_01_01 rawEntry_7_01_01_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_01)=_
  rw [rawEntry_7_01_01_coordinates]
  exact rawStandard_subst 1 1
def rawEntry_7_01_02 : SparseEntry := [(12,-108),(14,36)]
theorem rawEntry_7_01_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 2=sparseCoefficient rawEntry_7_01_02 r := by decide +kernel
theorem rawEntry_7_01_02_coordinates : sparsePolynomial 81 rawEntry_7_01_02=rawStandardCoordinates 1 2 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_02,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_02_physical : invariantSubst (rawCoordinate 7 1 2)=rawStandardPolynomial 1 2 := by
  rw [rawCoordinate_sparse 7 1 2 rawEntry_7_01_02 rawEntry_7_01_02_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_02)=_
  rw [rawEntry_7_01_02_coordinates]
  exact rawStandard_subst 1 2
theorem rawEntry_7_02_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 1=sparseCoefficient rawEntry_7_01_02 r := by decide +kernel
theorem rawEntry_7_02_01_physical : invariantSubst (rawCoordinate 7 2 1)=rawStandardPolynomial 2 1 := by
  have hh : rawCoordinate 7 2 1=rawCoordinate 7 1 2 := by
    rw [rawCoordinate_sparse 7 2 1 rawEntry_7_01_02 rawEntry_7_02_01_data,rawCoordinate_sparse 7 1 2 rawEntry_7_01_02 rawEntry_7_01_02_data]
  rw [hh,rawEntry_7_01_02_physical]
  exact rawStandardPolynomial_symm 1 2
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries7_01 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_7_01_03 : SparseEntry := [(14,-108),(15,36)]
theorem rawEntry_7_01_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 3=sparseCoefficient rawEntry_7_01_03 r := by decide +kernel
theorem rawEntry_7_01_03_coordinates : sparsePolynomial 81 rawEntry_7_01_03=rawStandardCoordinates 1 3 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_03,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_03_physical : invariantSubst (rawCoordinate 7 1 3)=rawStandardPolynomial 1 3 := by
  rw [rawCoordinate_sparse 7 1 3 rawEntry_7_01_03 rawEntry_7_01_03_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_03)=_
  rw [rawEntry_7_01_03_coordinates]
  exact rawStandard_subst 1 3
theorem rawEntry_7_03_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 1=sparseCoefficient rawEntry_7_01_03 r := by decide +kernel
theorem rawEntry_7_03_01_physical : invariantSubst (rawCoordinate 7 3 1)=rawStandardPolynomial 3 1 := by
  have hh : rawCoordinate 7 3 1=rawCoordinate 7 1 3 := by
    rw [rawCoordinate_sparse 7 3 1 rawEntry_7_01_03 rawEntry_7_03_01_data,rawCoordinate_sparse 7 1 3 rawEntry_7_01_03 rawEntry_7_01_03_data]
  rw [hh,rawEntry_7_01_03_physical]
  exact rawStandardPolynomial_symm 1 3
def rawEntry_7_01_04 : SparseEntry := [(18,-108),(20,36)]
theorem rawEntry_7_01_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 4=sparseCoefficient rawEntry_7_01_04 r := by decide +kernel
theorem rawEntry_7_01_04_coordinates : sparsePolynomial 81 rawEntry_7_01_04=rawStandardCoordinates 1 4 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_04,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_04_physical : invariantSubst (rawCoordinate 7 1 4)=rawStandardPolynomial 1 4 := by
  rw [rawCoordinate_sparse 7 1 4 rawEntry_7_01_04 rawEntry_7_01_04_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_04)=_
  rw [rawEntry_7_01_04_coordinates]
  exact rawStandard_subst 1 4
theorem rawEntry_7_04_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 1=sparseCoefficient rawEntry_7_01_04 r := by decide +kernel
theorem rawEntry_7_04_01_physical : invariantSubst (rawCoordinate 7 4 1)=rawStandardPolynomial 4 1 := by
  have hh : rawCoordinate 7 4 1=rawCoordinate 7 1 4 := by
    rw [rawCoordinate_sparse 7 4 1 rawEntry_7_01_04 rawEntry_7_04_01_data,rawCoordinate_sparse 7 1 4 rawEntry_7_01_04 rawEntry_7_01_04_data]
  rw [hh,rawEntry_7_01_04_physical]
  exact rawStandardPolynomial_symm 1 4
def rawEntry_7_01_05 : SparseEntry := [(19,-108),(21,36)]
theorem rawEntry_7_01_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 5=sparseCoefficient rawEntry_7_01_05 r := by decide +kernel
theorem rawEntry_7_01_05_coordinates : sparsePolynomial 81 rawEntry_7_01_05=rawStandardCoordinates 1 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_05,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_05_physical : invariantSubst (rawCoordinate 7 1 5)=rawStandardPolynomial 1 5 := by
  rw [rawCoordinate_sparse 7 1 5 rawEntry_7_01_05 rawEntry_7_01_05_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_05)=_
  rw [rawEntry_7_01_05_coordinates]
  exact rawStandard_subst 1 5
theorem rawEntry_7_05_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 1=sparseCoefficient rawEntry_7_01_05 r := by decide +kernel
theorem rawEntry_7_05_01_physical : invariantSubst (rawCoordinate 7 5 1)=rawStandardPolynomial 5 1 := by
  have hh : rawCoordinate 7 5 1=rawCoordinate 7 1 5 := by
    rw [rawCoordinate_sparse 7 5 1 rawEntry_7_01_05 rawEntry_7_05_01_data,rawCoordinate_sparse 7 1 5 rawEntry_7_01_05 rawEntry_7_01_05_data]
  rw [hh,rawEntry_7_01_05_physical]
  exact rawStandardPolynomial_symm 1 5
def rawEntry_7_01_06 : SparseEntry := [(21,-108),(22,36)]
theorem rawEntry_7_01_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 6=sparseCoefficient rawEntry_7_01_06 r := by decide +kernel
theorem rawEntry_7_01_06_coordinates : sparsePolynomial 81 rawEntry_7_01_06=rawStandardCoordinates 1 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_06,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_06_physical : invariantSubst (rawCoordinate 7 1 6)=rawStandardPolynomial 1 6 := by
  rw [rawCoordinate_sparse 7 1 6 rawEntry_7_01_06 rawEntry_7_01_06_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_06)=_
  rw [rawEntry_7_01_06_coordinates]
  exact rawStandard_subst 1 6
theorem rawEntry_7_06_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 1=sparseCoefficient rawEntry_7_01_06 r := by decide +kernel
theorem rawEntry_7_06_01_physical : invariantSubst (rawCoordinate 7 6 1)=rawStandardPolynomial 6 1 := by
  have hh : rawCoordinate 7 6 1=rawCoordinate 7 1 6 := by
    rw [rawCoordinate_sparse 7 6 1 rawEntry_7_01_06 rawEntry_7_06_01_data,rawCoordinate_sparse 7 1 6 rawEntry_7_01_06 rawEntry_7_01_06_data]
  rw [hh,rawEntry_7_01_06_physical]
  exact rawStandardPolynomial_symm 1 6
def rawEntry_7_01_07 : SparseEntry := [(25,-108),(27,36)]
theorem rawEntry_7_01_07_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 7=sparseCoefficient rawEntry_7_01_07 r := by decide +kernel
theorem rawEntry_7_01_07_coordinates : sparsePolynomial 81 rawEntry_7_01_07=rawStandardCoordinates 1 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_07,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_07_physical : invariantSubst (rawCoordinate 7 1 7)=rawStandardPolynomial 1 7 := by
  rw [rawCoordinate_sparse 7 1 7 rawEntry_7_01_07 rawEntry_7_01_07_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_07)=_
  rw [rawEntry_7_01_07_coordinates]
  exact rawStandard_subst 1 7
theorem rawEntry_7_07_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 7 1=sparseCoefficient rawEntry_7_01_07 r := by decide +kernel
theorem rawEntry_7_07_01_physical : invariantSubst (rawCoordinate 7 7 1)=rawStandardPolynomial 7 1 := by
  have hh : rawCoordinate 7 7 1=rawCoordinate 7 1 7 := by
    rw [rawCoordinate_sparse 7 7 1 rawEntry_7_01_07 rawEntry_7_07_01_data,rawCoordinate_sparse 7 1 7 rawEntry_7_01_07 rawEntry_7_01_07_data]
  rw [hh,rawEntry_7_01_07_physical]
  exact rawStandardPolynomial_symm 1 7
def rawEntry_7_01_08 : SparseEntry := [(26,-108),(28,36)]
theorem rawEntry_7_01_08_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 8=sparseCoefficient rawEntry_7_01_08 r := by decide +kernel
theorem rawEntry_7_01_08_coordinates : sparsePolynomial 81 rawEntry_7_01_08=rawStandardCoordinates 1 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_08,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_08_physical : invariantSubst (rawCoordinate 7 1 8)=rawStandardPolynomial 1 8 := by
  rw [rawCoordinate_sparse 7 1 8 rawEntry_7_01_08 rawEntry_7_01_08_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_08)=_
  rw [rawEntry_7_01_08_coordinates]
  exact rawStandard_subst 1 8
theorem rawEntry_7_08_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 8 1=sparseCoefficient rawEntry_7_01_08 r := by decide +kernel
theorem rawEntry_7_08_01_physical : invariantSubst (rawCoordinate 7 8 1)=rawStandardPolynomial 8 1 := by
  have hh : rawCoordinate 7 8 1=rawCoordinate 7 1 8 := by
    rw [rawCoordinate_sparse 7 8 1 rawEntry_7_01_08 rawEntry_7_08_01_data,rawCoordinate_sparse 7 1 8 rawEntry_7_01_08 rawEntry_7_01_08_data]
  rw [hh,rawEntry_7_01_08_physical]
  exact rawStandardPolynomial_symm 1 8
def rawEntry_7_01_09 : SparseEntry := [(27,-108),(29,36)]
theorem rawEntry_7_01_09_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 9=sparseCoefficient rawEntry_7_01_09 r := by decide +kernel
theorem rawEntry_7_01_09_coordinates : sparsePolynomial 81 rawEntry_7_01_09=rawStandardCoordinates 1 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_09,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_09_physical : invariantSubst (rawCoordinate 7 1 9)=rawStandardPolynomial 1 9 := by
  rw [rawCoordinate_sparse 7 1 9 rawEntry_7_01_09 rawEntry_7_01_09_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_09)=_
  rw [rawEntry_7_01_09_coordinates]
  exact rawStandard_subst 1 9
theorem rawEntry_7_09_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 9 1=sparseCoefficient rawEntry_7_01_09 r := by decide +kernel
theorem rawEntry_7_09_01_physical : invariantSubst (rawCoordinate 7 9 1)=rawStandardPolynomial 9 1 := by
  have hh : rawCoordinate 7 9 1=rawCoordinate 7 1 9 := by
    rw [rawCoordinate_sparse 7 9 1 rawEntry_7_01_09 rawEntry_7_09_01_data,rawCoordinate_sparse 7 1 9 rawEntry_7_01_09 rawEntry_7_01_09_data]
  rw [hh,rawEntry_7_01_09_physical]
  exact rawStandardPolynomial_symm 1 9
def rawEntry_7_01_10 : SparseEntry := [(29,-108),(30,36)]
theorem rawEntry_7_01_10_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 10=sparseCoefficient rawEntry_7_01_10 r := by decide +kernel
theorem rawEntry_7_01_10_coordinates : sparsePolynomial 81 rawEntry_7_01_10=rawStandardCoordinates 1 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_10,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_10_physical : invariantSubst (rawCoordinate 7 1 10)=rawStandardPolynomial 1 10 := by
  rw [rawCoordinate_sparse 7 1 10 rawEntry_7_01_10 rawEntry_7_01_10_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_10)=_
  rw [rawEntry_7_01_10_coordinates]
  exact rawStandard_subst 1 10
theorem rawEntry_7_10_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 10 1=sparseCoefficient rawEntry_7_01_10 r := by decide +kernel
theorem rawEntry_7_10_01_physical : invariantSubst (rawCoordinate 7 10 1)=rawStandardPolynomial 10 1 := by
  have hh : rawCoordinate 7 10 1=rawCoordinate 7 1 10 := by
    rw [rawCoordinate_sparse 7 10 1 rawEntry_7_01_10 rawEntry_7_10_01_data,rawCoordinate_sparse 7 1 10 rawEntry_7_01_10 rawEntry_7_01_10_data]
  rw [hh,rawEntry_7_01_10_physical]
  exact rawStandardPolynomial_symm 1 10
def rawEntry_7_01_11 : SparseEntry := [(8,162),(9,-54),(10,12)]
theorem rawEntry_7_01_11_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 11=sparseCoefficient rawEntry_7_01_11 r := by decide +kernel
theorem rawEntry_7_01_11_coordinates : sparsePolynomial 81 rawEntry_7_01_11=rawStandardCoordinates 1 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_11,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_11_physical : invariantSubst (rawCoordinate 7 1 11)=rawStandardPolynomial 1 11 := by
  rw [rawCoordinate_sparse 7 1 11 rawEntry_7_01_11 rawEntry_7_01_11_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_11)=_
  rw [rawEntry_7_01_11_coordinates]
  exact rawStandard_subst 1 11
theorem rawEntry_7_11_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 11 1=sparseCoefficient rawEntry_7_01_11 r := by decide +kernel
theorem rawEntry_7_11_01_physical : invariantSubst (rawCoordinate 7 11 1)=rawStandardPolynomial 11 1 := by
  have hh : rawCoordinate 7 11 1=rawCoordinate 7 1 11 := by
    rw [rawCoordinate_sparse 7 11 1 rawEntry_7_01_11 rawEntry_7_11_01_data,rawCoordinate_sparse 7 1 11 rawEntry_7_01_11 rawEntry_7_01_11_data]
  rw [hh,rawEntry_7_01_11_physical]
  exact rawStandardPolynomial_symm 1 11
def rawEntry_7_01_12 : SparseEntry := [(13,162),(14,-54),(15,12)]
theorem rawEntry_7_01_12_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 12=sparseCoefficient rawEntry_7_01_12 r := by decide +kernel
theorem rawEntry_7_01_12_coordinates : sparsePolynomial 81 rawEntry_7_01_12=rawStandardCoordinates 1 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_12,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_12_physical : invariantSubst (rawCoordinate 7 1 12)=rawStandardPolynomial 1 12 := by
  rw [rawCoordinate_sparse 7 1 12 rawEntry_7_01_12 rawEntry_7_01_12_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_12)=_
  rw [rawEntry_7_01_12_coordinates]
  exact rawStandard_subst 1 12
theorem rawEntry_7_12_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 12 1=sparseCoefficient rawEntry_7_01_12 r := by decide +kernel
theorem rawEntry_7_12_01_physical : invariantSubst (rawCoordinate 7 12 1)=rawStandardPolynomial 12 1 := by
  have hh : rawCoordinate 7 12 1=rawCoordinate 7 1 12 := by
    rw [rawCoordinate_sparse 7 12 1 rawEntry_7_01_12 rawEntry_7_12_01_data,rawCoordinate_sparse 7 1 12 rawEntry_7_01_12 rawEntry_7_01_12_data]
  rw [hh,rawEntry_7_01_12_physical]
  exact rawStandardPolynomial_symm 1 12
def rawEntry_7_01_13 : SparseEntry := [(18,162),(19,-54),(21,12)]
theorem rawEntry_7_01_13_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 13=sparseCoefficient rawEntry_7_01_13 r := by decide +kernel
theorem rawEntry_7_01_13_coordinates : sparsePolynomial 81 rawEntry_7_01_13=rawStandardCoordinates 1 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_13,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_13_physical : invariantSubst (rawCoordinate 7 1 13)=rawStandardPolynomial 1 13 := by
  rw [rawCoordinate_sparse 7 1 13 rawEntry_7_01_13 rawEntry_7_01_13_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_13)=_
  rw [rawEntry_7_01_13_coordinates]
  exact rawStandard_subst 1 13
theorem rawEntry_7_13_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 13 1=sparseCoefficient rawEntry_7_01_13 r := by decide +kernel
theorem rawEntry_7_13_01_physical : invariantSubst (rawCoordinate 7 13 1)=rawStandardPolynomial 13 1 := by
  have hh : rawCoordinate 7 13 1=rawCoordinate 7 1 13 := by
    rw [rawCoordinate_sparse 7 13 1 rawEntry_7_01_13 rawEntry_7_13_01_data,rawCoordinate_sparse 7 1 13 rawEntry_7_01_13 rawEntry_7_01_13_data]
  rw [hh,rawEntry_7_01_13_physical]
  exact rawStandardPolynomial_symm 1 13
def rawEntry_7_01_14 : SparseEntry := [(20,162),(21,-54),(22,12)]
theorem rawEntry_7_01_14_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 14=sparseCoefficient rawEntry_7_01_14 r := by decide +kernel
theorem rawEntry_7_01_14_coordinates : sparsePolynomial 81 rawEntry_7_01_14=rawStandardCoordinates 1 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_14,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_14_physical : invariantSubst (rawCoordinate 7 1 14)=rawStandardPolynomial 1 14 := by
  rw [rawCoordinate_sparse 7 1 14 rawEntry_7_01_14 rawEntry_7_01_14_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_14)=_
  rw [rawEntry_7_01_14_coordinates]
  exact rawStandard_subst 1 14
theorem rawEntry_7_14_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 14 1=sparseCoefficient rawEntry_7_01_14 r := by decide +kernel
theorem rawEntry_7_14_01_physical : invariantSubst (rawCoordinate 7 14 1)=rawStandardPolynomial 14 1 := by
  have hh : rawCoordinate 7 14 1=rawCoordinate 7 1 14 := by
    rw [rawCoordinate_sparse 7 14 1 rawEntry_7_01_14 rawEntry_7_14_01_data,rawCoordinate_sparse 7 1 14 rawEntry_7_01_14 rawEntry_7_01_14_data]
  rw [hh,rawEntry_7_01_14_physical]
  exact rawStandardPolynomial_symm 1 14
def rawEntry_7_01_15 : SparseEntry := [(24,162),(26,-54),(28,12)]
theorem rawEntry_7_01_15_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 15=sparseCoefficient rawEntry_7_01_15 r := by decide +kernel
theorem rawEntry_7_01_15_coordinates : sparsePolynomial 81 rawEntry_7_01_15=rawStandardCoordinates 1 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_15,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_15_physical : invariantSubst (rawCoordinate 7 1 15)=rawStandardPolynomial 1 15 := by
  rw [rawCoordinate_sparse 7 1 15 rawEntry_7_01_15 rawEntry_7_01_15_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_15)=_
  rw [rawEntry_7_01_15_coordinates]
  exact rawStandard_subst 1 15
theorem rawEntry_7_15_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 15 1=sparseCoefficient rawEntry_7_01_15 r := by decide +kernel
theorem rawEntry_7_15_01_physical : invariantSubst (rawCoordinate 7 15 1)=rawStandardPolynomial 15 1 := by
  have hh : rawCoordinate 7 15 1=rawCoordinate 7 1 15 := by
    rw [rawCoordinate_sparse 7 15 1 rawEntry_7_01_15 rawEntry_7_15_01_data,rawCoordinate_sparse 7 1 15 rawEntry_7_01_15 rawEntry_7_01_15_data]
  rw [hh,rawEntry_7_01_15_physical]
  exact rawStandardPolynomial_symm 1 15
def rawEntry_7_01_16 : SparseEntry := [(26,162),(27,-54),(29,12)]
theorem rawEntry_7_01_16_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 16=sparseCoefficient rawEntry_7_01_16 r := by decide +kernel
theorem rawEntry_7_01_16_coordinates : sparsePolynomial 81 rawEntry_7_01_16=rawStandardCoordinates 1 16 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_16,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_16_physical : invariantSubst (rawCoordinate 7 1 16)=rawStandardPolynomial 1 16 := by
  rw [rawCoordinate_sparse 7 1 16 rawEntry_7_01_16 rawEntry_7_01_16_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_16)=_
  rw [rawEntry_7_01_16_coordinates]
  exact rawStandard_subst 1 16
theorem rawEntry_7_16_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 16 1=sparseCoefficient rawEntry_7_01_16 r := by decide +kernel
theorem rawEntry_7_16_01_physical : invariantSubst (rawCoordinate 7 16 1)=rawStandardPolynomial 16 1 := by
  have hh : rawCoordinate 7 16 1=rawCoordinate 7 1 16 := by
    rw [rawCoordinate_sparse 7 16 1 rawEntry_7_01_16 rawEntry_7_16_01_data,rawCoordinate_sparse 7 1 16 rawEntry_7_01_16 rawEntry_7_01_16_data]
  rw [hh,rawEntry_7_01_16_physical]
  exact rawStandardPolynomial_symm 1 16
def rawEntry_7_01_17 : SparseEntry := [(28,162),(29,-54),(30,12)]
theorem rawEntry_7_01_17_data : ∀r : Fin 102, RawData.coefficient 7 r.val 1 17=sparseCoefficient rawEntry_7_01_17 r := by decide +kernel
theorem rawEntry_7_01_17_coordinates : sparsePolynomial 81 rawEntry_7_01_17=rawStandardCoordinates 1 17 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_01_17,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_01_17_physical : invariantSubst (rawCoordinate 7 1 17)=rawStandardPolynomial 1 17 := by
  rw [rawCoordinate_sparse 7 1 17 rawEntry_7_01_17 rawEntry_7_01_17_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_01_17)=_
  rw [rawEntry_7_01_17_coordinates]
  exact rawStandard_subst 1 17
theorem rawEntry_7_17_01_data : ∀r : Fin 102, RawData.coefficient 7 r.val 17 1=sparseCoefficient rawEntry_7_01_17 r := by decide +kernel
theorem rawEntry_7_17_01_physical : invariantSubst (rawCoordinate 7 17 1)=rawStandardPolynomial 17 1 := by
  have hh : rawCoordinate 7 17 1=rawCoordinate 7 1 17 := by
    rw [rawCoordinate_sparse 7 17 1 rawEntry_7_01_17 rawEntry_7_17_01_data,rawCoordinate_sparse 7 1 17 rawEntry_7_01_17 rawEntry_7_01_17_data]
  rw [hh,rawEntry_7_01_17_physical]
  exact rawStandardPolynomial_symm 1 17
def rawEntry_7_02_02 : SparseEntry := [(17,-108),(19,36)]
theorem rawEntry_7_02_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 2=sparseCoefficient rawEntry_7_02_02 r := by decide +kernel
theorem rawEntry_7_02_02_coordinates : sparsePolynomial 81 rawEntry_7_02_02=rawStandardCoordinates 2 2 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_02,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_02_physical : invariantSubst (rawCoordinate 7 2 2)=rawStandardPolynomial 2 2 := by
  rw [rawCoordinate_sparse 7 2 2 rawEntry_7_02_02 rawEntry_7_02_02_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_02)=_
  rw [rawEntry_7_02_02_coordinates]
  exact rawStandard_subst 2 2
def rawEntry_7_02_03 : SparseEntry := [(19,-108),(21,36)]
theorem rawEntry_7_02_03_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 3=sparseCoefficient rawEntry_7_02_03 r := by decide +kernel
theorem rawEntry_7_02_03_coordinates : sparsePolynomial 81 rawEntry_7_02_03=rawStandardCoordinates 2 3 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_03,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_03_physical : invariantSubst (rawCoordinate 7 2 3)=rawStandardPolynomial 2 3 := by
  rw [rawCoordinate_sparse 7 2 3 rawEntry_7_02_03 rawEntry_7_02_03_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_03)=_
  rw [rawEntry_7_02_03_coordinates]
  exact rawStandard_subst 2 3
theorem rawEntry_7_03_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 3 2=sparseCoefficient rawEntry_7_02_03 r := by decide +kernel
theorem rawEntry_7_03_02_physical : invariantSubst (rawCoordinate 7 3 2)=rawStandardPolynomial 3 2 := by
  have hh : rawCoordinate 7 3 2=rawCoordinate 7 2 3 := by
    rw [rawCoordinate_sparse 7 3 2 rawEntry_7_02_03 rawEntry_7_03_02_data,rawCoordinate_sparse 7 2 3 rawEntry_7_02_03 rawEntry_7_02_03_data]
  rw [hh,rawEntry_7_02_03_physical]
  exact rawStandardPolynomial_symm 2 3
def rawEntry_7_02_04 : SparseEntry := [(23,-108),(26,36)]
theorem rawEntry_7_02_04_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 4=sparseCoefficient rawEntry_7_02_04 r := by decide +kernel
theorem rawEntry_7_02_04_coordinates : sparsePolynomial 81 rawEntry_7_02_04=rawStandardCoordinates 2 4 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_04,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_04_physical : invariantSubst (rawCoordinate 7 2 4)=rawStandardPolynomial 2 4 := by
  rw [rawCoordinate_sparse 7 2 4 rawEntry_7_02_04 rawEntry_7_02_04_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_04)=_
  rw [rawEntry_7_02_04_coordinates]
  exact rawStandard_subst 2 4
theorem rawEntry_7_04_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 4 2=sparseCoefficient rawEntry_7_02_04 r := by decide +kernel
theorem rawEntry_7_04_02_physical : invariantSubst (rawCoordinate 7 4 2)=rawStandardPolynomial 4 2 := by
  have hh : rawCoordinate 7 4 2=rawCoordinate 7 2 4 := by
    rw [rawCoordinate_sparse 7 4 2 rawEntry_7_02_04 rawEntry_7_04_02_data,rawCoordinate_sparse 7 2 4 rawEntry_7_02_04 rawEntry_7_02_04_data]
  rw [hh,rawEntry_7_02_04_physical]
  exact rawStandardPolynomial_symm 2 4
def rawEntry_7_02_05 : SparseEntry := [(25,-108),(27,36)]
theorem rawEntry_7_02_05_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 5=sparseCoefficient rawEntry_7_02_05 r := by decide +kernel
theorem rawEntry_7_02_05_coordinates : sparsePolynomial 81 rawEntry_7_02_05=rawStandardCoordinates 2 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_05,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_05_physical : invariantSubst (rawCoordinate 7 2 5)=rawStandardPolynomial 2 5 := by
  rw [rawCoordinate_sparse 7 2 5 rawEntry_7_02_05 rawEntry_7_02_05_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_05)=_
  rw [rawEntry_7_02_05_coordinates]
  exact rawStandard_subst 2 5
theorem rawEntry_7_05_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 5 2=sparseCoefficient rawEntry_7_02_05 r := by decide +kernel
theorem rawEntry_7_05_02_physical : invariantSubst (rawCoordinate 7 5 2)=rawStandardPolynomial 5 2 := by
  have hh : rawCoordinate 7 5 2=rawCoordinate 7 2 5 := by
    rw [rawCoordinate_sparse 7 5 2 rawEntry_7_02_05 rawEntry_7_05_02_data,rawCoordinate_sparse 7 2 5 rawEntry_7_02_05 rawEntry_7_02_05_data]
  rw [hh,rawEntry_7_02_05_physical]
  exact rawStandardPolynomial_symm 2 5
def rawEntry_7_02_06 : SparseEntry := [(27,-108),(29,36)]
theorem rawEntry_7_02_06_data : ∀r : Fin 102, RawData.coefficient 7 r.val 2 6=sparseCoefficient rawEntry_7_02_06 r := by decide +kernel
theorem rawEntry_7_02_06_coordinates : sparsePolynomial 81 rawEntry_7_02_06=rawStandardCoordinates 2 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_7_02_06,coordinateMonomial,rawStandardCoordinates,standardPairCoordinates,addTag,standardTag] <;> ring
theorem rawEntry_7_02_06_physical : invariantSubst (rawCoordinate 7 2 6)=rawStandardPolynomial 2 6 := by
  rw [rawCoordinate_sparse 7 2 6 rawEntry_7_02_06 rawEntry_7_02_06_data]
  change invariantSubst (sparsePolynomial 81 rawEntry_7_02_06)=_
  rw [rawEntry_7_02_06_coordinates]
  exact rawStandard_subst 2 6
theorem rawEntry_7_06_02_data : ∀r : Fin 102, RawData.coefficient 7 r.val 6 2=sparseCoefficient rawEntry_7_02_06 r := by decide +kernel
theorem rawEntry_7_06_02_physical : invariantSubst (rawCoordinate 7 6 2)=rawStandardPolynomial 6 2 := by
  have hh : rawCoordinate 7 6 2=rawCoordinate 7 2 6 := by
    rw [rawCoordinate_sparse 7 6 2 rawEntry_7_02_06 rawEntry_7_06_02_data,rawCoordinate_sparse 7 2 6 rawEntry_7_02_06 rawEntry_7_02_06_data]
  rw [hh,rawEntry_7_02_06_physical]
  exact rawStandardPolynomial_symm 2 6
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawBlock7 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
theorem rawBlock7_physical (i j : Fin 18) : invariantSubst (rawCoordinate 7 i.val j.val)=rawStandardPolynomial i j := by
  fin_cases i <;> fin_cases j
  · exact rawEntry_7_00_00_physical
  · exact rawEntry_7_00_01_physical
  · exact rawEntry_7_00_02_physical
  · exact rawEntry_7_00_03_physical
  · exact rawEntry_7_00_04_physical
  · exact rawEntry_7_00_05_physical
  · exact rawEntry_7_00_06_physical
  · exact rawEntry_7_00_07_physical
  · exact rawEntry_7_00_08_physical
  · exact rawEntry_7_00_09_physical
  · exact rawEntry_7_00_10_physical
  · exact rawEntry_7_00_11_physical
  · exact rawEntry_7_00_12_physical
  · exact rawEntry_7_00_13_physical
  · exact rawEntry_7_00_14_physical
  · exact rawEntry_7_00_15_physical
  · exact rawEntry_7_00_16_physical
  · exact rawEntry_7_00_17_physical
  · exact rawEntry_7_01_00_physical
  · exact rawEntry_7_01_01_physical
  · exact rawEntry_7_01_02_physical
  · exact rawEntry_7_01_03_physical
  · exact rawEntry_7_01_04_physical
  · exact rawEntry_7_01_05_physical
  · exact rawEntry_7_01_06_physical
  · exact rawEntry_7_01_07_physical
  · exact rawEntry_7_01_08_physical
  · exact rawEntry_7_01_09_physical
  · exact rawEntry_7_01_10_physical
  · exact rawEntry_7_01_11_physical
  · exact rawEntry_7_01_12_physical
  · exact rawEntry_7_01_13_physical
  · exact rawEntry_7_01_14_physical
  · exact rawEntry_7_01_15_physical
  · exact rawEntry_7_01_16_physical
  · exact rawEntry_7_01_17_physical
  · exact rawEntry_7_02_00_physical
  · exact rawEntry_7_02_01_physical
  · exact rawEntry_7_02_02_physical
  · exact rawEntry_7_02_03_physical
  · exact rawEntry_7_02_04_physical
  · exact rawEntry_7_02_05_physical
  · exact rawEntry_7_02_06_physical
  · exact rawEntry_7_02_07_physical
  · exact rawEntry_7_02_08_physical
  · exact rawEntry_7_02_09_physical
  · exact rawEntry_7_02_10_physical
  · exact rawEntry_7_02_11_physical
  · exact rawEntry_7_02_12_physical
  · exact rawEntry_7_02_13_physical
  · exact rawEntry_7_02_14_physical
  · exact rawEntry_7_02_15_physical
  · exact rawEntry_7_02_16_physical
  · exact rawEntry_7_02_17_physical
  · exact rawEntry_7_03_00_physical
  · exact rawEntry_7_03_01_physical
  · exact rawEntry_7_03_02_physical
  · exact rawEntry_7_03_03_physical
  · exact rawEntry_7_03_04_physical
  · exact rawEntry_7_03_05_physical
  · exact rawEntry_7_03_06_physical
  · exact rawEntry_7_03_07_physical
  · exact rawEntry_7_03_08_physical
  · exact rawEntry_7_03_09_physical
  · exact rawEntry_7_03_10_physical
  · exact rawEntry_7_03_11_physical
  · exact rawEntry_7_03_12_physical
  · exact rawEntry_7_03_13_physical
  · exact rawEntry_7_03_14_physical
  · exact rawEntry_7_03_15_physical
  · exact rawEntry_7_03_16_physical
  · exact rawEntry_7_03_17_physical
  · exact rawEntry_7_04_00_physical
  · exact rawEntry_7_04_01_physical
  · exact rawEntry_7_04_02_physical
  · exact rawEntry_7_04_03_physical
  · exact rawEntry_7_04_04_physical
  · exact rawEntry_7_04_05_physical
  · exact rawEntry_7_04_06_physical
  · exact rawEntry_7_04_07_physical
  · exact rawEntry_7_04_08_physical
  · exact rawEntry_7_04_09_physical
  · exact rawEntry_7_04_10_physical
  · exact rawEntry_7_04_11_physical
  · exact rawEntry_7_04_12_physical
  · exact rawEntry_7_04_13_physical
  · exact rawEntry_7_04_14_physical
  · exact rawEntry_7_04_15_physical
  · exact rawEntry_7_04_16_physical
  · exact rawEntry_7_04_17_physical
  · exact rawEntry_7_05_00_physical
  · exact rawEntry_7_05_01_physical
  · exact rawEntry_7_05_02_physical
  · exact rawEntry_7_05_03_physical
  · exact rawEntry_7_05_04_physical
  · exact rawEntry_7_05_05_physical
  · exact rawEntry_7_05_06_physical
  · exact rawEntry_7_05_07_physical
  · exact rawEntry_7_05_08_physical
  · exact rawEntry_7_05_09_physical
  · exact rawEntry_7_05_10_physical
  · exact rawEntry_7_05_11_physical
  · exact rawEntry_7_05_12_physical
  · exact rawEntry_7_05_13_physical
  · exact rawEntry_7_05_14_physical
  · exact rawEntry_7_05_15_physical
  · exact rawEntry_7_05_16_physical
  · exact rawEntry_7_05_17_physical
  · exact rawEntry_7_06_00_physical
  · exact rawEntry_7_06_01_physical
  · exact rawEntry_7_06_02_physical
  · exact rawEntry_7_06_03_physical
  · exact rawEntry_7_06_04_physical
  · exact rawEntry_7_06_05_physical
  · exact rawEntry_7_06_06_physical
  · exact rawEntry_7_06_07_physical
  · exact rawEntry_7_06_08_physical
  · exact rawEntry_7_06_09_physical
  · exact rawEntry_7_06_10_physical
  · exact rawEntry_7_06_11_physical
  · exact rawEntry_7_06_12_physical
  · exact rawEntry_7_06_13_physical
  · exact rawEntry_7_06_14_physical
  · exact rawEntry_7_06_15_physical
  · exact rawEntry_7_06_16_physical
  · exact rawEntry_7_06_17_physical
  · exact rawEntry_7_07_00_physical
  · exact rawEntry_7_07_01_physical
  · exact rawEntry_7_07_02_physical
  · exact rawEntry_7_07_03_physical
  · exact rawEntry_7_07_04_physical
  · exact rawEntry_7_07_05_physical
  · exact rawEntry_7_07_06_physical
  · exact rawEntry_7_07_07_physical
  · exact rawEntry_7_07_08_physical
  · exact rawEntry_7_07_09_physical
  · exact rawEntry_7_07_10_physical
  · exact rawEntry_7_07_11_physical
  · exact rawEntry_7_07_12_physical
  · exact rawEntry_7_07_13_physical
  · exact rawEntry_7_07_14_physical
  · exact rawEntry_7_07_15_physical
  · exact rawEntry_7_07_16_physical
  · exact rawEntry_7_07_17_physical
  · exact rawEntry_7_08_00_physical
  · exact rawEntry_7_08_01_physical
  · exact rawEntry_7_08_02_physical
  · exact rawEntry_7_08_03_physical
  · exact rawEntry_7_08_04_physical
  · exact rawEntry_7_08_05_physical
  · exact rawEntry_7_08_06_physical
  · exact rawEntry_7_08_07_physical
  · exact rawEntry_7_08_08_physical
  · exact rawEntry_7_08_09_physical
  · exact rawEntry_7_08_10_physical
  · exact rawEntry_7_08_11_physical
  · exact rawEntry_7_08_12_physical
  · exact rawEntry_7_08_13_physical
  · exact rawEntry_7_08_14_physical
  · exact rawEntry_7_08_15_physical
  · exact rawEntry_7_08_16_physical
  · exact rawEntry_7_08_17_physical
  · exact rawEntry_7_09_00_physical
  · exact rawEntry_7_09_01_physical
  · exact rawEntry_7_09_02_physical
  · exact rawEntry_7_09_03_physical
  · exact rawEntry_7_09_04_physical
  · exact rawEntry_7_09_05_physical
  · exact rawEntry_7_09_06_physical
  · exact rawEntry_7_09_07_physical
  · exact rawEntry_7_09_08_physical
  · exact rawEntry_7_09_09_physical
  · exact rawEntry_7_09_10_physical
  · exact rawEntry_7_09_11_physical
  · exact rawEntry_7_09_12_physical
  · exact rawEntry_7_09_13_physical
  · exact rawEntry_7_09_14_physical
  · exact rawEntry_7_09_15_physical
  · exact rawEntry_7_09_16_physical
  · exact rawEntry_7_09_17_physical
  · exact rawEntry_7_10_00_physical
  · exact rawEntry_7_10_01_physical
  · exact rawEntry_7_10_02_physical
  · exact rawEntry_7_10_03_physical
  · exact rawEntry_7_10_04_physical
  · exact rawEntry_7_10_05_physical
  · exact rawEntry_7_10_06_physical
  · exact rawEntry_7_10_07_physical
  · exact rawEntry_7_10_08_physical
  · exact rawEntry_7_10_09_physical
  · exact rawEntry_7_10_10_physical
  · exact rawEntry_7_10_11_physical
  · exact rawEntry_7_10_12_physical
  · exact rawEntry_7_10_13_physical
  · exact rawEntry_7_10_14_physical
  · exact rawEntry_7_10_15_physical
  · exact rawEntry_7_10_16_physical
  · exact rawEntry_7_10_17_physical
  · exact rawEntry_7_11_00_physical
  · exact rawEntry_7_11_01_physical
  · exact rawEntry_7_11_02_physical
  · exact rawEntry_7_11_03_physical
  · exact rawEntry_7_11_04_physical
  · exact rawEntry_7_11_05_physical
  · exact rawEntry_7_11_06_physical
  · exact rawEntry_7_11_07_physical
  · exact rawEntry_7_11_08_physical
  · exact rawEntry_7_11_09_physical
  · exact rawEntry_7_11_10_physical
  · exact rawEntry_7_11_11_physical
  · exact rawEntry_7_11_12_physical
  · exact rawEntry_7_11_13_physical
  · exact rawEntry_7_11_14_physical
  · exact rawEntry_7_11_15_physical
  · exact rawEntry_7_11_16_physical
  · exact rawEntry_7_11_17_physical
  · exact rawEntry_7_12_00_physical
  · exact rawEntry_7_12_01_physical
  · exact rawEntry_7_12_02_physical
  · exact rawEntry_7_12_03_physical
  · exact rawEntry_7_12_04_physical
  · exact rawEntry_7_12_05_physical
  · exact rawEntry_7_12_06_physical
  · exact rawEntry_7_12_07_physical
  · exact rawEntry_7_12_08_physical
  · exact rawEntry_7_12_09_physical
  · exact rawEntry_7_12_10_physical
  · exact rawEntry_7_12_11_physical
  · exact rawEntry_7_12_12_physical
  · exact rawEntry_7_12_13_physical
  · exact rawEntry_7_12_14_physical
  · exact rawEntry_7_12_15_physical
  · exact rawEntry_7_12_16_physical
  · exact rawEntry_7_12_17_physical
  · exact rawEntry_7_13_00_physical
  · exact rawEntry_7_13_01_physical
  · exact rawEntry_7_13_02_physical
  · exact rawEntry_7_13_03_physical
  · exact rawEntry_7_13_04_physical
  · exact rawEntry_7_13_05_physical
  · exact rawEntry_7_13_06_physical
  · exact rawEntry_7_13_07_physical
  · exact rawEntry_7_13_08_physical
  · exact rawEntry_7_13_09_physical
  · exact rawEntry_7_13_10_physical
  · exact rawEntry_7_13_11_physical
  · exact rawEntry_7_13_12_physical
  · exact rawEntry_7_13_13_physical
  · exact rawEntry_7_13_14_physical
  · exact rawEntry_7_13_15_physical
  · exact rawEntry_7_13_16_physical
  · exact rawEntry_7_13_17_physical
  · exact rawEntry_7_14_00_physical
  · exact rawEntry_7_14_01_physical
  · exact rawEntry_7_14_02_physical
  · exact rawEntry_7_14_03_physical
  · exact rawEntry_7_14_04_physical
  · exact rawEntry_7_14_05_physical
  · exact rawEntry_7_14_06_physical
  · exact rawEntry_7_14_07_physical
  · exact rawEntry_7_14_08_physical
  · exact rawEntry_7_14_09_physical
  · exact rawEntry_7_14_10_physical
  · exact rawEntry_7_14_11_physical
  · exact rawEntry_7_14_12_physical
  · exact rawEntry_7_14_13_physical
  · exact rawEntry_7_14_14_physical
  · exact rawEntry_7_14_15_physical
  · exact rawEntry_7_14_16_physical
  · exact rawEntry_7_14_17_physical
  · exact rawEntry_7_15_00_physical
  · exact rawEntry_7_15_01_physical
  · exact rawEntry_7_15_02_physical
  · exact rawEntry_7_15_03_physical
  · exact rawEntry_7_15_04_physical
  · exact rawEntry_7_15_05_physical
  · exact rawEntry_7_15_06_physical
  · exact rawEntry_7_15_07_physical
  · exact rawEntry_7_15_08_physical
  · exact rawEntry_7_15_09_physical
  · exact rawEntry_7_15_10_physical
  · exact rawEntry_7_15_11_physical
  · exact rawEntry_7_15_12_physical
  · exact rawEntry_7_15_13_physical
  · exact rawEntry_7_15_14_physical
  · exact rawEntry_7_15_15_physical
  · exact rawEntry_7_15_16_physical
  · exact rawEntry_7_15_17_physical
  · exact rawEntry_7_16_00_physical
  · exact rawEntry_7_16_01_physical
  · exact rawEntry_7_16_02_physical
  · exact rawEntry_7_16_03_physical
  · exact rawEntry_7_16_04_physical
  · exact rawEntry_7_16_05_physical
  · exact rawEntry_7_16_06_physical
  · exact rawEntry_7_16_07_physical
  · exact rawEntry_7_16_08_physical
  · exact rawEntry_7_16_09_physical
  · exact rawEntry_7_16_10_physical
  · exact rawEntry_7_16_11_physical
  · exact rawEntry_7_16_12_physical
  · exact rawEntry_7_16_13_physical
  · exact rawEntry_7_16_14_physical
  · exact rawEntry_7_16_15_physical
  · exact rawEntry_7_16_16_physical
  · exact rawEntry_7_16_17_physical
  · exact rawEntry_7_17_00_physical
  · exact rawEntry_7_17_01_physical
  · exact rawEntry_7_17_02_physical
  · exact rawEntry_7_17_03_physical
  · exact rawEntry_7_17_04_physical
  · exact rawEntry_7_17_05_physical
  · exact rawEntry_7_17_06_physical
  · exact rawEntry_7_17_07_physical
  · exact rawEntry_7_17_08_physical
  · exact rawEntry_7_17_09_physical
  · exact rawEntry_7_17_10_physical
  · exact rawEntry_7_17_11_physical
  · exact rawEntry_7_17_12_physical
  · exact rawEntry_7_17_13_physical
  · exact rawEntry_7_17_14_physical
  · exact rawEntry_7_17_15_physical
  · exact rawEntry_7_17_16_physical
  · exact rawEntry_7_17_17_physical
#print axioms rawBlock7_physical
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawCatalogue =====================
section


end
