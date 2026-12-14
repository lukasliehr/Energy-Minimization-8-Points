import ThomsonNegative.Certificate.Correction.q01.Row21
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 21 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction21_all : allBelowC 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check)=true := by decide +kernel
theorem contraction21_0 : (centerEquation Source.r21n residual (centers21 0) 3095 60 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 0 (by decide)
theorem contraction21_1 : (centerEquation Source.r21n residual (centers21 1) 3095 60 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 1 (by decide)
theorem contraction21_2 : (centerEquation Source.r21n residual (centers21 2) 3095 60 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 2 (by decide)
theorem contraction21_3 : (centerEquation Source.r21n residual (centers21 3) 3095 60 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 3 (by decide)
theorem contraction21_4 : (centerEquation Source.r21n residual (centers21 4) 3095 60 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 4 (by decide)
theorem contraction21_5 : (centerEquation Source.r21n residual (centers21 5) 3095 60 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 5 (by decide)
theorem contraction21_6 : (centerEquation Source.r21n residual (centers21 6) 3095 60 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 6 (by decide)
theorem contraction21_7 : (centerEquation Source.r21n residual (centers21 7) 3095 60 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 7 (by decide)
theorem contraction21_8 : (centerEquation Source.r21n residual (centers21 8) 3095 60 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 8 (by decide)
theorem contraction21_9 : (centerEquation Source.r21n residual (centers21 9) 3095 60 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 9 (by decide)
theorem contraction21_10 : (centerEquation Source.r21n residual (centers21 10) 3095 60 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r21n residual (centers21 k) 3095 60 1024 k).check) contraction21_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
