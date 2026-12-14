import ThomsonNegative.Certificate.Correction.q05.Row15
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 15 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction15_all : allBelowC 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check)=true := by decide +kernel
theorem contraction15_0 : (centerEquation Source.r15n residual (centers15 0) 3092 25 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 0 (by decide)
theorem contraction15_1 : (centerEquation Source.r15n residual (centers15 1) 3092 25 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 1 (by decide)
theorem contraction15_2 : (centerEquation Source.r15n residual (centers15 2) 3092 25 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 2 (by decide)
theorem contraction15_3 : (centerEquation Source.r15n residual (centers15 3) 3092 25 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 3 (by decide)
theorem contraction15_4 : (centerEquation Source.r15n residual (centers15 4) 3092 25 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 4 (by decide)
theorem contraction15_5 : (centerEquation Source.r15n residual (centers15 5) 3092 25 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 5 (by decide)
theorem contraction15_6 : (centerEquation Source.r15n residual (centers15 6) 3092 25 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 6 (by decide)
theorem contraction15_7 : (centerEquation Source.r15n residual (centers15 7) 3092 25 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 7 (by decide)
theorem contraction15_8 : (centerEquation Source.r15n residual (centers15 8) 3092 25 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 8 (by decide)
theorem contraction15_9 : (centerEquation Source.r15n residual (centers15 9) 3092 25 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 9 (by decide)
theorem contraction15_10 : (centerEquation Source.r15n residual (centers15 10) 3092 25 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r15n residual (centers15 k) 3092 25 1024 k).check) contraction15_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
