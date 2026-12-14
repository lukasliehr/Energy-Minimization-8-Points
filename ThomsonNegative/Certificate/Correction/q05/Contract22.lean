import ThomsonNegative.Certificate.Correction.q05.Row22
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 22 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction22_all : allBelowC 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check)=true := by decide +kernel
theorem contraction22_0 : (centerEquation Source.r22n residual (centers22 0) 3219 64 1065 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 0 (by decide)
theorem contraction22_1 : (centerEquation Source.r22n residual (centers22 1) 3219 64 1065 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 1 (by decide)
theorem contraction22_2 : (centerEquation Source.r22n residual (centers22 2) 3219 64 1065 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 2 (by decide)
theorem contraction22_3 : (centerEquation Source.r22n residual (centers22 3) 3219 64 1065 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 3 (by decide)
theorem contraction22_4 : (centerEquation Source.r22n residual (centers22 4) 3219 64 1065 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 4 (by decide)
theorem contraction22_5 : (centerEquation Source.r22n residual (centers22 5) 3219 64 1065 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 5 (by decide)
theorem contraction22_6 : (centerEquation Source.r22n residual (centers22 6) 3219 64 1065 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 6 (by decide)
theorem contraction22_7 : (centerEquation Source.r22n residual (centers22 7) 3219 64 1065 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 7 (by decide)
theorem contraction22_8 : (centerEquation Source.r22n residual (centers22 8) 3219 64 1065 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 8 (by decide)
theorem contraction22_9 : (centerEquation Source.r22n residual (centers22 9) 3219 64 1065 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 9 (by decide)
theorem contraction22_10 : (centerEquation Source.r22n residual (centers22 10) 3219 64 1065 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3219 64 1065 k).check) contraction22_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
