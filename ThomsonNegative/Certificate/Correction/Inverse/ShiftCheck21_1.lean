import ThomsonNegative.Certificate.Correction.Inverse.Kernel


namespace ThomsonNegative.Certificate.Correction.Inverse
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem shift_checked_21_1 : allBelow 4 (fun k => shiftCheck shiftDegree (Structure.Factored.HighData.A.numerator 21 (Nat.add 64 k)) (shiftANumerator 21 (Nat.add 64 k)))=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.Inverse
