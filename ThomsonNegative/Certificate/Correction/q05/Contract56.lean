import ThomsonNegative.Certificate.Correction.q05.Row56
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 56 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction56_all : allBelowC 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction56_0 : (centerEquation Source.r56n residual (centers56 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 0 (by decide)
theorem contraction56_1 : (centerEquation Source.r56n residual (centers56 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 1 (by decide)
theorem contraction56_2 : (centerEquation Source.r56n residual (centers56 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 2 (by decide)
theorem contraction56_3 : (centerEquation Source.r56n residual (centers56 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 3 (by decide)
theorem contraction56_4 : (centerEquation Source.r56n residual (centers56 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 4 (by decide)
theorem contraction56_5 : (centerEquation Source.r56n residual (centers56 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 5 (by decide)
theorem contraction56_6 : (centerEquation Source.r56n residual (centers56 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 6 (by decide)
theorem contraction56_7 : (centerEquation Source.r56n residual (centers56 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 7 (by decide)
theorem contraction56_8 : (centerEquation Source.r56n residual (centers56 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 8 (by decide)
theorem contraction56_9 : (centerEquation Source.r56n residual (centers56 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 9 (by decide)
theorem contraction56_10 : (centerEquation Source.r56n residual (centers56 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r56n residual (centers56 k) 3085 6 1024 k).check) contraction56_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
