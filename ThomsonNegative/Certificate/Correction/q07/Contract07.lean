import ThomsonNegative.Certificate.Correction.q07.Row07
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 7 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction7_all : allBelowC 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check)=true := by decide +kernel
theorem contraction7_0 : (centerEquation Source.r7n residual (centers7 0) 3094 44 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 0 (by decide)
theorem contraction7_1 : (centerEquation Source.r7n residual (centers7 1) 3094 44 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 1 (by decide)
theorem contraction7_2 : (centerEquation Source.r7n residual (centers7 2) 3094 44 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 2 (by decide)
theorem contraction7_3 : (centerEquation Source.r7n residual (centers7 3) 3094 44 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 3 (by decide)
theorem contraction7_4 : (centerEquation Source.r7n residual (centers7 4) 3094 44 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 4 (by decide)
theorem contraction7_5 : (centerEquation Source.r7n residual (centers7 5) 3094 44 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 5 (by decide)
theorem contraction7_6 : (centerEquation Source.r7n residual (centers7 6) 3094 44 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 6 (by decide)
theorem contraction7_7 : (centerEquation Source.r7n residual (centers7 7) 3094 44 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 7 (by decide)
theorem contraction7_8 : (centerEquation Source.r7n residual (centers7 8) 3094 44 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 8 (by decide)
theorem contraction7_9 : (centerEquation Source.r7n residual (centers7 9) 3094 44 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 9 (by decide)
theorem contraction7_10 : (centerEquation Source.r7n residual (centers7 10) 3094 44 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r7n residual (centers7 k) 3094 44 1024 k).check) contraction7_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
