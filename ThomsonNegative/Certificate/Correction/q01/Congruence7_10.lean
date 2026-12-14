import ThomsonNegative.Certificate.Correction.q01.BlockData


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Compact.Packed
open ThomsonNegative.Certificate
open ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem congruence7_10_checked : congruenceGate context 11 ThomsonNegative.Certificate.Cells.q01.inverse7 (centerMatrix7 10)=true := by decide +kernel
theorem bound7_10_checked : allBelowC 11 (fun i => allBelowC 11 (fun j => Nat.beq (rangeX context (entry (congruenceTM context 11 ThomsonNegative.Certificate.Cells.q01.inverse7 (centerMatrix7 10)) i j)) (centerBound7 10 i j)))=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.q01
