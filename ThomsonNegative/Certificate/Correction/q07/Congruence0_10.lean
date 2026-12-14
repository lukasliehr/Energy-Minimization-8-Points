import ThomsonNegative.Certificate.Correction.q07.BlockData


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Compact.Packed
open ThomsonNegative.Certificate
open ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem congruence0_10_checked : congruenceGate context 6 ThomsonNegative.Certificate.Cells.q07.inverse0 (centerMatrix0 10)=true := by decide +kernel
theorem bound0_10_checked : allBelowC 6 (fun i => allBelowC 6 (fun j => Nat.beq (rangeX context (entry (congruenceTM context 6 ThomsonNegative.Certificate.Cells.q07.inverse0 (centerMatrix0 10)) i j)) (centerBound0 10 i j)))=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.q07
