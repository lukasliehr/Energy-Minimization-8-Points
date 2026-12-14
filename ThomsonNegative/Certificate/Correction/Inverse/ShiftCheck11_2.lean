import ThomsonNegative.Certificate.Correction.Inverse.Kernel


namespace ThomsonNegative.Certificate.Correction.Inverse
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem shift_checked_11_2 : allBelow 24 (fun k => shiftCheck shiftDegree (Structure.Factored.HighData.A.numerator 11 (Nat.add 35 k)) (shiftANumerator 11 (Nat.add 35 k)))=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.Inverse
