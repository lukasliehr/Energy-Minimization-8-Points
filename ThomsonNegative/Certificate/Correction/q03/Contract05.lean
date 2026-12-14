import ThomsonNegative.Certificate.Correction.q03.Row05
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 5 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction5_all : allBelowC 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check)=true := by decide +kernel
theorem contraction5_0 : (centerEquation Source.r5n residual (centers5 0) 3094 42 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 0 (by decide)
theorem contraction5_1 : (centerEquation Source.r5n residual (centers5 1) 3094 42 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 1 (by decide)
theorem contraction5_2 : (centerEquation Source.r5n residual (centers5 2) 3094 42 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 2 (by decide)
theorem contraction5_3 : (centerEquation Source.r5n residual (centers5 3) 3094 42 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 3 (by decide)
theorem contraction5_4 : (centerEquation Source.r5n residual (centers5 4) 3094 42 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 4 (by decide)
theorem contraction5_5 : (centerEquation Source.r5n residual (centers5 5) 3094 42 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 5 (by decide)
theorem contraction5_6 : (centerEquation Source.r5n residual (centers5 6) 3094 42 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 6 (by decide)
theorem contraction5_7 : (centerEquation Source.r5n residual (centers5 7) 3094 42 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 7 (by decide)
theorem contraction5_8 : (centerEquation Source.r5n residual (centers5 8) 3094 42 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 8 (by decide)
theorem contraction5_9 : (centerEquation Source.r5n residual (centers5 9) 3094 42 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 9 (by decide)
theorem contraction5_10 : (centerEquation Source.r5n residual (centers5 10) 3094 42 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r5n residual (centers5 k) 3094 42 1024 k).check) contraction5_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
