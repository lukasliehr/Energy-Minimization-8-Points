import ThomsonNegative.Certificate.Correction.q07.Row23
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 23 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction23_all : allBelowC 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check)=true := by decide +kernel
theorem contraction23_0 : (centerEquation Source.r23n residual (centers23 0) 3255 65 1077 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 0 (by decide)
theorem contraction23_1 : (centerEquation Source.r23n residual (centers23 1) 3255 65 1077 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 1 (by decide)
theorem contraction23_2 : (centerEquation Source.r23n residual (centers23 2) 3255 65 1077 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 2 (by decide)
theorem contraction23_3 : (centerEquation Source.r23n residual (centers23 3) 3255 65 1077 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 3 (by decide)
theorem contraction23_4 : (centerEquation Source.r23n residual (centers23 4) 3255 65 1077 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 4 (by decide)
theorem contraction23_5 : (centerEquation Source.r23n residual (centers23 5) 3255 65 1077 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 5 (by decide)
theorem contraction23_6 : (centerEquation Source.r23n residual (centers23 6) 3255 65 1077 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 6 (by decide)
theorem contraction23_7 : (centerEquation Source.r23n residual (centers23 7) 3255 65 1077 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 7 (by decide)
theorem contraction23_8 : (centerEquation Source.r23n residual (centers23 8) 3255 65 1077 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 8 (by decide)
theorem contraction23_9 : (centerEquation Source.r23n residual (centers23 9) 3255 65 1077 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 9 (by decide)
theorem contraction23_10 : (centerEquation Source.r23n residual (centers23 10) 3255 65 1077 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3255 65 1077 k).check) contraction23_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
