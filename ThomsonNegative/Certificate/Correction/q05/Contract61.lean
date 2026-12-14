import ThomsonNegative.Certificate.Correction.q05.Row61
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 61 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction61_all : allBelowC 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction61_0 : (centerEquation Source.r61n residual (centers61 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 0 (by decide)
theorem contraction61_1 : (centerEquation Source.r61n residual (centers61 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 1 (by decide)
theorem contraction61_2 : (centerEquation Source.r61n residual (centers61 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 2 (by decide)
theorem contraction61_3 : (centerEquation Source.r61n residual (centers61 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 3 (by decide)
theorem contraction61_4 : (centerEquation Source.r61n residual (centers61 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 4 (by decide)
theorem contraction61_5 : (centerEquation Source.r61n residual (centers61 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 5 (by decide)
theorem contraction61_6 : (centerEquation Source.r61n residual (centers61 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 6 (by decide)
theorem contraction61_7 : (centerEquation Source.r61n residual (centers61 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 7 (by decide)
theorem contraction61_8 : (centerEquation Source.r61n residual (centers61 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 8 (by decide)
theorem contraction61_9 : (centerEquation Source.r61n residual (centers61 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 9 (by decide)
theorem contraction61_10 : (centerEquation Source.r61n residual (centers61 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r61n residual (centers61 k) 3085 6 1024 k).check) contraction61_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
