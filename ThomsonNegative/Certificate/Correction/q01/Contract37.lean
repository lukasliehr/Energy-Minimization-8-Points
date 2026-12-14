import ThomsonNegative.Certificate.Correction.q01.Row37
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 37 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction37_all : allBelowC 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check)=true := by decide +kernel
theorem contraction37_0 : (centerEquation Source.r37n residual (centers37 0) 3095 55 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 0 (by decide)
theorem contraction37_1 : (centerEquation Source.r37n residual (centers37 1) 3095 55 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 1 (by decide)
theorem contraction37_2 : (centerEquation Source.r37n residual (centers37 2) 3095 55 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 2 (by decide)
theorem contraction37_3 : (centerEquation Source.r37n residual (centers37 3) 3095 55 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 3 (by decide)
theorem contraction37_4 : (centerEquation Source.r37n residual (centers37 4) 3095 55 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 4 (by decide)
theorem contraction37_5 : (centerEquation Source.r37n residual (centers37 5) 3095 55 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 5 (by decide)
theorem contraction37_6 : (centerEquation Source.r37n residual (centers37 6) 3095 55 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 6 (by decide)
theorem contraction37_7 : (centerEquation Source.r37n residual (centers37 7) 3095 55 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 7 (by decide)
theorem contraction37_8 : (centerEquation Source.r37n residual (centers37 8) 3095 55 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 8 (by decide)
theorem contraction37_9 : (centerEquation Source.r37n residual (centers37 9) 3095 55 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 9 (by decide)
theorem contraction37_10 : (centerEquation Source.r37n residual (centers37 10) 3095 55 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r37n residual (centers37 k) 3095 55 1024 k).check) contraction37_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
