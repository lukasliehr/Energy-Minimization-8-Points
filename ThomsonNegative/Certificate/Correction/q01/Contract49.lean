import ThomsonNegative.Certificate.Correction.q01.Row49
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 49 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction49_all : allBelowC 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check)=true := by decide +kernel
theorem contraction49_0 : (centerEquation Source.r49n residual (centers49 0) 3095 51 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 0 (by decide)
theorem contraction49_1 : (centerEquation Source.r49n residual (centers49 1) 3095 51 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 1 (by decide)
theorem contraction49_2 : (centerEquation Source.r49n residual (centers49 2) 3095 51 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 2 (by decide)
theorem contraction49_3 : (centerEquation Source.r49n residual (centers49 3) 3095 51 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 3 (by decide)
theorem contraction49_4 : (centerEquation Source.r49n residual (centers49 4) 3095 51 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 4 (by decide)
theorem contraction49_5 : (centerEquation Source.r49n residual (centers49 5) 3095 51 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 5 (by decide)
theorem contraction49_6 : (centerEquation Source.r49n residual (centers49 6) 3095 51 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 6 (by decide)
theorem contraction49_7 : (centerEquation Source.r49n residual (centers49 7) 3095 51 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 7 (by decide)
theorem contraction49_8 : (centerEquation Source.r49n residual (centers49 8) 3095 51 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 8 (by decide)
theorem contraction49_9 : (centerEquation Source.r49n residual (centers49 9) 3095 51 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 9 (by decide)
theorem contraction49_10 : (centerEquation Source.r49n residual (centers49 10) 3095 51 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r49n residual (centers49 k) 3095 51 1024 k).check) contraction49_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
