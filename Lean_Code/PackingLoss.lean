import Lean_Code.All
import Lean_Code.All3


open Real Filter
noncomputable section
namespace SquareAntiprismVerification

set_option maxHeartbeats 3000000

lemma P_contact_sq (e : Fin 16) :
    ‖P (contactPair e).1 - P (contactPair e).2‖ ^ 2 = tau := by
  unfold P
  rw [X_eq_Xc]
  have hs2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hra : √(1 - aInf) ^ 2 = 1 - aInf :=
    Real.sq_sqrt (by linarith [aInf_mem_Ioo.2])
  have hha : √aInf ^ 2 = aInf := Real.sq_sqrt (le_of_lt aInf_mem_Ioo.1)
  have hrs2 : (√(1 - aInf) * √2) ^ 2 = 2 * (1 - aInf) := by
    rw [mul_pow, hra, hs2]
    ring
  have hrel : 1 - aInf = 2 * √2 * aInf := by
    unfold aInf
    field_simp
    nlinarith [hs2]
  have hrasqrt : √(1 - aInf) ^ 2 * √2 = (1 - aInf) * √2 := by rw [hra]
  fin_cases e <;>
    simp [contactPair, Xc, norm_vec3_sub, r, h, tau] <;>
    (try rw [Real.sq_sqrt (by positivity)]) <;>
    nlinarith [hs2, hra, hha, hrs2, hrel, hrasqrt]

/-- Squared contact lengths in the actual square-root chart. -/
def chartContactDistance (q : InfinitesimalCoordinates) (e : Fin 16) : ℝ :=
  ‖coordinateChart q (contactPair e).1 - coordinateChart q (contactPair e).2‖ ^ 2

@[simp] lemma chartContactDistance_zero (e : Fin 16) :
    chartContactDistance 0 e = tau := by
  simpa only [chartContactDistance, coordinateChart_zero, ← P_eq_polarP]
    using P_contact_sq e

































































































end SquareAntiprismVerification
