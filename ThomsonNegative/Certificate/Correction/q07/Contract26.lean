import ThomsonNegative.Certificate.Correction.q07.Row26
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 26 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction26_all : allBelowC 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check)=true := by decide +kernel
theorem contraction26_0 : (centerEquation Source.r26n residual (centers26 0) 3095 59 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 0 (by decide)
theorem contraction26_1 : (centerEquation Source.r26n residual (centers26 1) 3095 59 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 1 (by decide)
theorem contraction26_2 : (centerEquation Source.r26n residual (centers26 2) 3095 59 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 2 (by decide)
theorem contraction26_3 : (centerEquation Source.r26n residual (centers26 3) 3095 59 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 3 (by decide)
theorem contraction26_4 : (centerEquation Source.r26n residual (centers26 4) 3095 59 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 4 (by decide)
theorem contraction26_5 : (centerEquation Source.r26n residual (centers26 5) 3095 59 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 5 (by decide)
theorem contraction26_6 : (centerEquation Source.r26n residual (centers26 6) 3095 59 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 6 (by decide)
theorem contraction26_7 : (centerEquation Source.r26n residual (centers26 7) 3095 59 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 7 (by decide)
theorem contraction26_8 : (centerEquation Source.r26n residual (centers26 8) 3095 59 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 8 (by decide)
theorem contraction26_9 : (centerEquation Source.r26n residual (centers26 9) 3095 59 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 9 (by decide)
theorem contraction26_10 : (centerEquation Source.r26n residual (centers26 10) 3095 59 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r26n residual (centers26 k) 3095 59 1024 k).check) contraction26_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
