import ThomsonNegative.Certificate.Correction.q09.Row38
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 38 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction38_all : allBelowC 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check)=true := by decide +kernel
theorem contraction38_0 : (centerEquation Source.r38n residual (centers38 0) 3249 65 1075 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 0 (by decide)
theorem contraction38_1 : (centerEquation Source.r38n residual (centers38 1) 3249 65 1075 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 1 (by decide)
theorem contraction38_2 : (centerEquation Source.r38n residual (centers38 2) 3249 65 1075 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 2 (by decide)
theorem contraction38_3 : (centerEquation Source.r38n residual (centers38 3) 3249 65 1075 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 3 (by decide)
theorem contraction38_4 : (centerEquation Source.r38n residual (centers38 4) 3249 65 1075 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 4 (by decide)
theorem contraction38_5 : (centerEquation Source.r38n residual (centers38 5) 3249 65 1075 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 5 (by decide)
theorem contraction38_6 : (centerEquation Source.r38n residual (centers38 6) 3249 65 1075 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 6 (by decide)
theorem contraction38_7 : (centerEquation Source.r38n residual (centers38 7) 3249 65 1075 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 7 (by decide)
theorem contraction38_8 : (centerEquation Source.r38n residual (centers38 8) 3249 65 1075 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 8 (by decide)
theorem contraction38_9 : (centerEquation Source.r38n residual (centers38 9) 3249 65 1075 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 9 (by decide)
theorem contraction38_10 : (centerEquation Source.r38n residual (centers38 10) 3249 65 1075 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r38n residual (centers38 k) 3249 65 1075 k).check) contraction38_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
