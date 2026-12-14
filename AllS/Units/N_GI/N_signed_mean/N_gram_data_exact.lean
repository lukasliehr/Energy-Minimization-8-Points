import AllS.Units.N_GI.N_signed_mean.All1
import AllS.Units.N_GI.N_signed_mean.All

set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

/-! The Gram matrix of the uniform tensor is the table `meanUniformGramData`. In the published repository
every entry `i ≤ j` is a module of its own (136 modules, 7 s each); here the kernel decides all of them at once, on
numerators that are natural numbers (`N_radical_nat.lean`). The factor `8/7 - (2/7) √2` of `meanUniformGramFromU` is moved to the
table by its inverse `1 + √2/4`, so that the sum is evaluated once. -/

theorem mulQ_radius_inv_mean (g : Q4) : mulQ (8/7, -2/7, 0, 0) (mulQ (1, 1/4, 0, 0) g) = g := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [mulQ, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- the common denominator of the entries of `meanUniformUDataTab` (695 bits) -/
def meanUniformUDen : ℕ := 91335376352466156571808467072650697384335642883649703313698729714351004598784323630124357958179622863719851075197186581688447367660082128400715284089094756175372597110684039772286322570500224262469015895690681

theorem meanUniformUDen_ne : meanUniformUDen ≠ 0 := by decide +kernel

/-- the denominators of all entries divide `meanUniformUDen` -/
theorem meanUniformU_den : ∀ i j k : Fin 16, okQ meanUniformUDen (lk3 meanUniformUDataTab i.val j.val k.val) = true := by
  decide +kernel

/-- all entries `i ≤ h` at once, on numerators that are natural numbers (`N_radical_nat.lean`; until 2026-12-13
sixteen statements on the coordinates in `ℚ`, 38 s) -/
theorem meanUniformGram_keyN : ∀ i h : Fin 16, i ≤ h →
    n4q (7 * meanUniformUDen * meanUniformUDen) (gramN meanUniformUDataTab meanUniformUDen i.val h.val) =
      mulQ (1, 1/4, 0, 0) (lk2 meanUniformGramDataTab i.val h.val) := by
  decide +kernel

theorem meanUniformGram_key : ∀ i : Fin 16, ∀ h : Fin 16, i ≤ h →
    (∑ j : Fin 16, ∑ k : Fin 16, mulQ (lk3 meanUniformUDataTab (i).val j.val k.val)
      (lk3 meanUniformUDataTab h.val j.val k.val)) =
      mulQ (1, 1/4, 0, 0) (lk2 meanUniformGramDataTab (i).val h.val) := by
  intro i h hih
  rw [gram_of_gramN meanUniformUDataTab meanUniformUDen meanUniformUDen_ne meanUniformU_den i h]
  exact meanUniformGram_keyN i h hih

theorem meanUniformGram_upper (i j : Fin 16) (h : i≤j) :
    meanUniformGramFromU i j=meanUniformGramData i j := by
  simp only [meanUniformGramFromU, meanUniformUData, meanUniformGramData, meanRadiusSquaredData,
    qTab3, qTab2, vec_qv, mul_qv, sum_qv]
  rw [meanUniformGram_key i j h, mulQ_radius_inv_mean]

theorem meanUniformGram_exact (i j : Fin 16) :
    meanUniformGramFromU i j=meanUniformGramData i j := by
  by_cases h : i≤j
  · exact meanUniformGram_upper i j h
  · rw [meanUniformGramFromU_symm,meanUniformGramData_symm i j]
    exact meanUniformGram_upper j i (le_of_not_ge h)
#print axioms meanUniformGram_exact
end Blueprint.Thomson.Tail.Implementation
