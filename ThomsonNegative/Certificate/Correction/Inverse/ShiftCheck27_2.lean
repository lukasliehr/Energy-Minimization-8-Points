import ThomsonNegative.Certificate.Correction.Inverse.Kernel


namespace ThomsonNegative.Certificate.Correction.Inverse
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem shift_checked_27_2 : allBelow 19 (fun k => shiftCheck shiftDegree (Structure.Factored.HighData.A.numerator 27 (Nat.add 47 k)) (shiftANumerator 27 (Nat.add 47 k)))=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.Inverse
