import ThomsonNegative.Certificate.Correction.q09.Row14
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 14 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction14_all : allBelowC 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check)=true := by decide +kernel
theorem contraction14_0 : (centerEquation Source.r14n residual (centers14 0) 3091 24 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 0 (by decide)
theorem contraction14_1 : (centerEquation Source.r14n residual (centers14 1) 3091 24 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 1 (by decide)
theorem contraction14_2 : (centerEquation Source.r14n residual (centers14 2) 3091 24 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 2 (by decide)
theorem contraction14_3 : (centerEquation Source.r14n residual (centers14 3) 3091 24 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 3 (by decide)
theorem contraction14_4 : (centerEquation Source.r14n residual (centers14 4) 3091 24 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 4 (by decide)
theorem contraction14_5 : (centerEquation Source.r14n residual (centers14 5) 3091 24 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 5 (by decide)
theorem contraction14_6 : (centerEquation Source.r14n residual (centers14 6) 3091 24 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 6 (by decide)
theorem contraction14_7 : (centerEquation Source.r14n residual (centers14 7) 3091 24 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 7 (by decide)
theorem contraction14_8 : (centerEquation Source.r14n residual (centers14 8) 3091 24 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 8 (by decide)
theorem contraction14_9 : (centerEquation Source.r14n residual (centers14 9) 3091 24 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 9 (by decide)
theorem contraction14_10 : (centerEquation Source.r14n residual (centers14 10) 3091 24 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r14n residual (centers14 k) 3091 24 1024 k).check) contraction14_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
