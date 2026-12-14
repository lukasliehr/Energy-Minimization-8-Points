import ThomsonNegative.Certificate.Correction.q05.Row33
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 33 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction33_all : allBelowC 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check)=true := by decide +kernel
theorem contraction33_0 : (centerEquation Source.r33n residual (centers33 0) 3095 60 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 0 (by decide)
theorem contraction33_1 : (centerEquation Source.r33n residual (centers33 1) 3095 60 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 1 (by decide)
theorem contraction33_2 : (centerEquation Source.r33n residual (centers33 2) 3095 60 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 2 (by decide)
theorem contraction33_3 : (centerEquation Source.r33n residual (centers33 3) 3095 60 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 3 (by decide)
theorem contraction33_4 : (centerEquation Source.r33n residual (centers33 4) 3095 60 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 4 (by decide)
theorem contraction33_5 : (centerEquation Source.r33n residual (centers33 5) 3095 60 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 5 (by decide)
theorem contraction33_6 : (centerEquation Source.r33n residual (centers33 6) 3095 60 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 6 (by decide)
theorem contraction33_7 : (centerEquation Source.r33n residual (centers33 7) 3095 60 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 7 (by decide)
theorem contraction33_8 : (centerEquation Source.r33n residual (centers33 8) 3095 60 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 8 (by decide)
theorem contraction33_9 : (centerEquation Source.r33n residual (centers33 9) 3095 60 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 9 (by decide)
theorem contraction33_10 : (centerEquation Source.r33n residual (centers33 10) 3095 60 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r33n residual (centers33 k) 3095 60 1024 k).check) contraction33_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
