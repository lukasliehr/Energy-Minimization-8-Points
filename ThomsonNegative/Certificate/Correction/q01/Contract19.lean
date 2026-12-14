import ThomsonNegative.Certificate.Correction.q01.Row19
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 19 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction19_all : allBelowC 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check)=true := by decide +kernel
theorem contraction19_0 : (centerEquation Source.r19n residual (centers19 0) 3095 58 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 0 (by decide)
theorem contraction19_1 : (centerEquation Source.r19n residual (centers19 1) 3095 58 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 1 (by decide)
theorem contraction19_2 : (centerEquation Source.r19n residual (centers19 2) 3095 58 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 2 (by decide)
theorem contraction19_3 : (centerEquation Source.r19n residual (centers19 3) 3095 58 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 3 (by decide)
theorem contraction19_4 : (centerEquation Source.r19n residual (centers19 4) 3095 58 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 4 (by decide)
theorem contraction19_5 : (centerEquation Source.r19n residual (centers19 5) 3095 58 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 5 (by decide)
theorem contraction19_6 : (centerEquation Source.r19n residual (centers19 6) 3095 58 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 6 (by decide)
theorem contraction19_7 : (centerEquation Source.r19n residual (centers19 7) 3095 58 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 7 (by decide)
theorem contraction19_8 : (centerEquation Source.r19n residual (centers19 8) 3095 58 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 8 (by decide)
theorem contraction19_9 : (centerEquation Source.r19n residual (centers19 9) 3095 58 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 9 (by decide)
theorem contraction19_10 : (centerEquation Source.r19n residual (centers19 10) 3095 58 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r19n residual (centers19 k) 3095 58 1024 k).check) contraction19_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
