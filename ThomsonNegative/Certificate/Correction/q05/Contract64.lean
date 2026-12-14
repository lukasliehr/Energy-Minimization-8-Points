import ThomsonNegative.Certificate.Correction.q05.Row64
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 64 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction64_all : allBelowC 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check)=true := by decide +kernel
theorem contraction64_0 : (centerEquation Source.r64n residual (centers64 0) 3094 49 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 0 (by decide)
theorem contraction64_1 : (centerEquation Source.r64n residual (centers64 1) 3094 49 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 1 (by decide)
theorem contraction64_2 : (centerEquation Source.r64n residual (centers64 2) 3094 49 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 2 (by decide)
theorem contraction64_3 : (centerEquation Source.r64n residual (centers64 3) 3094 49 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 3 (by decide)
theorem contraction64_4 : (centerEquation Source.r64n residual (centers64 4) 3094 49 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 4 (by decide)
theorem contraction64_5 : (centerEquation Source.r64n residual (centers64 5) 3094 49 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 5 (by decide)
theorem contraction64_6 : (centerEquation Source.r64n residual (centers64 6) 3094 49 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 6 (by decide)
theorem contraction64_7 : (centerEquation Source.r64n residual (centers64 7) 3094 49 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 7 (by decide)
theorem contraction64_8 : (centerEquation Source.r64n residual (centers64 8) 3094 49 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 8 (by decide)
theorem contraction64_9 : (centerEquation Source.r64n residual (centers64 9) 3094 49 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 9 (by decide)
theorem contraction64_10 : (centerEquation Source.r64n residual (centers64 10) 3094 49 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r64n residual (centers64 k) 3094 49 1024 k).check) contraction64_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
