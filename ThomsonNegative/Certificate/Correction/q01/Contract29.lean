import ThomsonNegative.Certificate.Correction.q01.Row29
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 29 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction29_all : allBelowC 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check)=true := by decide +kernel
theorem contraction29_0 : (centerEquation Source.r29n residual (centers29 0) 3095 55 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 0 (by decide)
theorem contraction29_1 : (centerEquation Source.r29n residual (centers29 1) 3095 55 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 1 (by decide)
theorem contraction29_2 : (centerEquation Source.r29n residual (centers29 2) 3095 55 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 2 (by decide)
theorem contraction29_3 : (centerEquation Source.r29n residual (centers29 3) 3095 55 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 3 (by decide)
theorem contraction29_4 : (centerEquation Source.r29n residual (centers29 4) 3095 55 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 4 (by decide)
theorem contraction29_5 : (centerEquation Source.r29n residual (centers29 5) 3095 55 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 5 (by decide)
theorem contraction29_6 : (centerEquation Source.r29n residual (centers29 6) 3095 55 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 6 (by decide)
theorem contraction29_7 : (centerEquation Source.r29n residual (centers29 7) 3095 55 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 7 (by decide)
theorem contraction29_8 : (centerEquation Source.r29n residual (centers29 8) 3095 55 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 8 (by decide)
theorem contraction29_9 : (centerEquation Source.r29n residual (centers29 9) 3095 55 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 9 (by decide)
theorem contraction29_10 : (centerEquation Source.r29n residual (centers29 10) 3095 55 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r29n residual (centers29 k) 3095 55 1024 k).check) contraction29_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
