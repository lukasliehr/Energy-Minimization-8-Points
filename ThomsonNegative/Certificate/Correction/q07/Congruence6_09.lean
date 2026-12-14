import ThomsonNegative.Certificate.Correction.q07.BlockData


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Compact.Packed
open ThomsonNegative.Certificate
open ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem congruence6_9_checked : congruenceGate context 11 ThomsonNegative.Certificate.Cells.q07.inverse6 (centerMatrix6 9)=true := by decide +kernel
theorem bound6_9_checked : allBelowC 11 (fun i => allBelowC 11 (fun j => Nat.beq (rangeX context (entry (congruenceTM context 11 ThomsonNegative.Certificate.Cells.q07.inverse6 (centerMatrix6 9)) i j)) (centerBound6 9 i j)))=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.q07
