import ThomsonNegative.Certificate.Correction.q01.Row03
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 3 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction3_all : allBelowC 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check)=true := by decide +kernel
theorem contraction3_0 : (centerEquation Source.r3n residual (centers3 0) 3094 44 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 0 (by decide)
theorem contraction3_1 : (centerEquation Source.r3n residual (centers3 1) 3094 44 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 1 (by decide)
theorem contraction3_2 : (centerEquation Source.r3n residual (centers3 2) 3094 44 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 2 (by decide)
theorem contraction3_3 : (centerEquation Source.r3n residual (centers3 3) 3094 44 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 3 (by decide)
theorem contraction3_4 : (centerEquation Source.r3n residual (centers3 4) 3094 44 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 4 (by decide)
theorem contraction3_5 : (centerEquation Source.r3n residual (centers3 5) 3094 44 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 5 (by decide)
theorem contraction3_6 : (centerEquation Source.r3n residual (centers3 6) 3094 44 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 6 (by decide)
theorem contraction3_7 : (centerEquation Source.r3n residual (centers3 7) 3094 44 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 7 (by decide)
theorem contraction3_8 : (centerEquation Source.r3n residual (centers3 8) 3094 44 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 8 (by decide)
theorem contraction3_9 : (centerEquation Source.r3n residual (centers3 9) 3094 44 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 9 (by decide)
theorem contraction3_10 : (centerEquation Source.r3n residual (centers3 10) 3094 44 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r3n residual (centers3 k) 3094 44 1024 k).check) contraction3_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
