import ThomsonNegative.Certificate.Correction.q05.Row24
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 24 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction24_all : allBelowC 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check)=true := by decide +kernel
theorem contraction24_0 : (centerEquation Source.r24n residual (centers24 0) 3095 55 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 0 (by decide)
theorem contraction24_1 : (centerEquation Source.r24n residual (centers24 1) 3095 55 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 1 (by decide)
theorem contraction24_2 : (centerEquation Source.r24n residual (centers24 2) 3095 55 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 2 (by decide)
theorem contraction24_3 : (centerEquation Source.r24n residual (centers24 3) 3095 55 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 3 (by decide)
theorem contraction24_4 : (centerEquation Source.r24n residual (centers24 4) 3095 55 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 4 (by decide)
theorem contraction24_5 : (centerEquation Source.r24n residual (centers24 5) 3095 55 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 5 (by decide)
theorem contraction24_6 : (centerEquation Source.r24n residual (centers24 6) 3095 55 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 6 (by decide)
theorem contraction24_7 : (centerEquation Source.r24n residual (centers24 7) 3095 55 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 7 (by decide)
theorem contraction24_8 : (centerEquation Source.r24n residual (centers24 8) 3095 55 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 8 (by decide)
theorem contraction24_9 : (centerEquation Source.r24n residual (centers24 9) 3095 55 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 9 (by decide)
theorem contraction24_10 : (centerEquation Source.r24n residual (centers24 10) 3095 55 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r24n residual (centers24 k) 3095 55 1024 k).check) contraction24_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
