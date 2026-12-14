import ThomsonNegative.Certificate.Correction.q09.Row23
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 23 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction23_all : allBelowC 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check)=true := by decide +kernel
theorem contraction23_0 : (centerEquation Source.r23n residual (centers23 0) 3258 65 1078 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 0 (by decide)
theorem contraction23_1 : (centerEquation Source.r23n residual (centers23 1) 3258 65 1078 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 1 (by decide)
theorem contraction23_2 : (centerEquation Source.r23n residual (centers23 2) 3258 65 1078 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 2 (by decide)
theorem contraction23_3 : (centerEquation Source.r23n residual (centers23 3) 3258 65 1078 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 3 (by decide)
theorem contraction23_4 : (centerEquation Source.r23n residual (centers23 4) 3258 65 1078 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 4 (by decide)
theorem contraction23_5 : (centerEquation Source.r23n residual (centers23 5) 3258 65 1078 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 5 (by decide)
theorem contraction23_6 : (centerEquation Source.r23n residual (centers23 6) 3258 65 1078 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 6 (by decide)
theorem contraction23_7 : (centerEquation Source.r23n residual (centers23 7) 3258 65 1078 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 7 (by decide)
theorem contraction23_8 : (centerEquation Source.r23n residual (centers23 8) 3258 65 1078 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 8 (by decide)
theorem contraction23_9 : (centerEquation Source.r23n residual (centers23 9) 3258 65 1078 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 9 (by decide)
theorem contraction23_10 : (centerEquation Source.r23n residual (centers23 10) 3258 65 1078 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r23n residual (centers23 k) 3258 65 1078 k).check) contraction23_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
