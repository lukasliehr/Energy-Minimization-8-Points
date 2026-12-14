import ThomsonNegative.Certificate.Correction.Inverse.Kernel


namespace ThomsonNegative.Certificate.Correction.Inverse
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem shift_checked_1_1 : allBelow 8 (fun k => shiftCheck shiftDegree (Structure.Factored.HighData.A.numerator 1 (Nat.add 18 k)) (shiftANumerator 1 (Nat.add 18 k)))=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.Inverse
