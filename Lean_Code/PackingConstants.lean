import Lean_Code.All


set_option maxHeartbeats 3000000

/-!
Exact constants and the explicit reference packing, independent of the
global packing theorem.
-/

open Real

noncomputable section

namespace SquareAntiprismVerification

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma aInf_quadratic : 7 * aInf ^ 2 + 2 * aInf - 1 = 0 := by
  have hs2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold aInf
  nlinarith

/-- The final scalar implication in the paper's packing proof. -/
lemma scalar_packing_endgame {t : ℝ} (ht : 0 < t)
    (hpoly : 0 ≤ 7 * t ^ 2 + 2 * t - 1) : aInf ≤ t := by
  by_contra h
  have hta : t < aInf := lt_of_not_ge h
  have hmono : 7 * t ^ 2 + 2 * t < 7 * aInf ^ 2 + 2 * aInf := by
    nlinarith [aInf_mem_Ioo.1]
  nlinarith [aInf_quadratic]

lemma P_isConfiguration : IsConfiguration P := by
  unfold P
  exact X_isConfiguration aInf aInf_mem_Ioo


























end SquareAntiprismVerification
