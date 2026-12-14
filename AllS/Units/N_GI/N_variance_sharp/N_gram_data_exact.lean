import AllS.Units.N_GI.N_variance_sharp.All1
import AllS.Units.N_GI.N_signed_mean.All

set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

/-! The Gram matrix of the uniform tensor is the table `varianceUniformGramData`. In the published repository
every entry `i ≤ j` is a module of its own (136 modules, 7 s each); here the kernel decides all of them at once, on
numerators that are natural numbers (`N_radical_nat.lean`). The factor `8/7 - (2/7) √2` of `varianceUniformGramFromU` is moved to the
table by its inverse `1 + √2/4`, so that the sum is evaluated once. -/

theorem mulQ_radius_inv (g : Q4) : mulQ (8/7, -2/7, 0, 0) (mulQ (1, 1/4, 0, 0) g) = g := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [mulQ, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- the common denominator of the entries of `varianceUniformUDataTab` (461 bits) -/
def varianceUniformUDen : ℕ := 4969894164737683354684098814874518720027643429335893651013635926732541418983947341567653808263108716079857805935570838717794844249758132649

theorem varianceUniformUDen_ne : varianceUniformUDen ≠ 0 := by decide +kernel

/-- the denominators of all entries divide `varianceUniformUDen` -/
theorem varianceUniformU_den : ∀ i j k : Fin 16, okQ varianceUniformUDen (lk3 varianceUniformUDataTab i.val j.val k.val) = true := by
  decide +kernel

/-- all entries `i ≤ h` at once, on numerators that are natural numbers (`N_radical_nat.lean`; until 2026-12-13
sixteen statements on the coordinates in `ℚ`, 38 s) -/
theorem varianceUniformGram_keyN : ∀ i h : Fin 16, i ≤ h →
    n4q (7 * varianceUniformUDen * varianceUniformUDen) (gramN varianceUniformUDataTab varianceUniformUDen i.val h.val) =
      mulQ (1, 1/4, 0, 0) (lk2 varianceUniformGramDataTab i.val h.val) := by
  decide +kernel

theorem varianceUniformGram_key : ∀ i : Fin 16, ∀ h : Fin 16, i ≤ h →
    (∑ j : Fin 16, ∑ k : Fin 16, mulQ (lk3 varianceUniformUDataTab (i).val j.val k.val)
      (lk3 varianceUniformUDataTab h.val j.val k.val)) =
      mulQ (1, 1/4, 0, 0) (lk2 varianceUniformGramDataTab (i).val h.val) := by
  intro i h hih
  rw [gram_of_gramN varianceUniformUDataTab varianceUniformUDen varianceUniformUDen_ne varianceUniformU_den i h]
  exact varianceUniformGram_keyN i h hih

theorem varianceUniformGram_upper (i j : Fin 16) (h : i≤j) :
    varianceUniformGramFromU i j=varianceUniformGramData i j := by
  simp only [varianceUniformGramFromU, varianceUniformUData, varianceUniformGramData, varianceRadiusSquaredData,
    qTab3, qTab2, vec_qv, mul_qv, sum_qv]
  rw [varianceUniformGram_key i j h, mulQ_radius_inv]

theorem varianceUniformGram_exact (i j : Fin 16) :
    varianceUniformGramFromU i j=varianceUniformGramData i j := by
  by_cases h : i≤j
  · exact varianceUniformGram_upper i j h
  · rw [varianceUniformGramFromU_symm,varianceUniformGramData_symm i j]
    exact varianceUniformGram_upper j i (le_of_not_ge h)
#print axioms varianceUniformGram_exact
end Blueprint.Thomson.Tail.Implementation
