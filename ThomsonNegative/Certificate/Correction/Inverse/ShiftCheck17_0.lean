import ThomsonNegative.Certificate.Correction.Inverse.Kernel


namespace ThomsonNegative.Certificate.Correction.Inverse
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem shift_checked_17_0 : allBelow 17 (fun k => shiftCheck shiftDegree (Structure.Factored.HighData.A.numerator 17 (Nat.add 0 k)) (shiftANumerator 17 (Nat.add 0 k)))=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.Inverse
