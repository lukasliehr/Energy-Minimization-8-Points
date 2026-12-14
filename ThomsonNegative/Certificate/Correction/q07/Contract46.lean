import ThomsonNegative.Certificate.Correction.q07.Row46
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 46 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction46_all : allBelowC 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check)=true := by decide +kernel
theorem contraction46_0 : (centerEquation Source.r46n residual (centers46 0) 3094 49 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 0 (by decide)
theorem contraction46_1 : (centerEquation Source.r46n residual (centers46 1) 3094 49 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 1 (by decide)
theorem contraction46_2 : (centerEquation Source.r46n residual (centers46 2) 3094 49 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 2 (by decide)
theorem contraction46_3 : (centerEquation Source.r46n residual (centers46 3) 3094 49 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 3 (by decide)
theorem contraction46_4 : (centerEquation Source.r46n residual (centers46 4) 3094 49 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 4 (by decide)
theorem contraction46_5 : (centerEquation Source.r46n residual (centers46 5) 3094 49 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 5 (by decide)
theorem contraction46_6 : (centerEquation Source.r46n residual (centers46 6) 3094 49 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 6 (by decide)
theorem contraction46_7 : (centerEquation Source.r46n residual (centers46 7) 3094 49 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 7 (by decide)
theorem contraction46_8 : (centerEquation Source.r46n residual (centers46 8) 3094 49 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 8 (by decide)
theorem contraction46_9 : (centerEquation Source.r46n residual (centers46 9) 3094 49 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 9 (by decide)
theorem contraction46_10 : (centerEquation Source.r46n residual (centers46 10) 3094 49 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r46n residual (centers46 k) 3094 49 1024 k).check) contraction46_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
