import ThomsonNegative.Certificate.Correction.q07.Row09
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 9 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction9_all : allBelowC 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check)=true := by decide +kernel
theorem contraction9_0 : (centerEquation Source.r9n residual (centers9 0) 3094 42 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 0 (by decide)
theorem contraction9_1 : (centerEquation Source.r9n residual (centers9 1) 3094 42 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 1 (by decide)
theorem contraction9_2 : (centerEquation Source.r9n residual (centers9 2) 3094 42 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 2 (by decide)
theorem contraction9_3 : (centerEquation Source.r9n residual (centers9 3) 3094 42 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 3 (by decide)
theorem contraction9_4 : (centerEquation Source.r9n residual (centers9 4) 3094 42 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 4 (by decide)
theorem contraction9_5 : (centerEquation Source.r9n residual (centers9 5) 3094 42 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 5 (by decide)
theorem contraction9_6 : (centerEquation Source.r9n residual (centers9 6) 3094 42 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 6 (by decide)
theorem contraction9_7 : (centerEquation Source.r9n residual (centers9 7) 3094 42 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 7 (by decide)
theorem contraction9_8 : (centerEquation Source.r9n residual (centers9 8) 3094 42 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 8 (by decide)
theorem contraction9_9 : (centerEquation Source.r9n residual (centers9 9) 3094 42 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 9 (by decide)
theorem contraction9_10 : (centerEquation Source.r9n residual (centers9 10) 3094 42 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r9n residual (centers9 k) 3094 42 1024 k).check) contraction9_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
