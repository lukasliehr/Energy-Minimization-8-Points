import ThomsonNegative.Certificate.Correction.q03.Row01
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 1 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction1_all : allBelowC 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check)=true := by decide +kernel
theorem contraction1_0 : (centerEquation Source.r1n residual (centers1 0) 3094 46 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 0 (by decide)
theorem contraction1_1 : (centerEquation Source.r1n residual (centers1 1) 3094 46 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 1 (by decide)
theorem contraction1_2 : (centerEquation Source.r1n residual (centers1 2) 3094 46 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 2 (by decide)
theorem contraction1_3 : (centerEquation Source.r1n residual (centers1 3) 3094 46 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 3 (by decide)
theorem contraction1_4 : (centerEquation Source.r1n residual (centers1 4) 3094 46 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 4 (by decide)
theorem contraction1_5 : (centerEquation Source.r1n residual (centers1 5) 3094 46 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 5 (by decide)
theorem contraction1_6 : (centerEquation Source.r1n residual (centers1 6) 3094 46 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 6 (by decide)
theorem contraction1_7 : (centerEquation Source.r1n residual (centers1 7) 3094 46 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 7 (by decide)
theorem contraction1_8 : (centerEquation Source.r1n residual (centers1 8) 3094 46 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 8 (by decide)
theorem contraction1_9 : (centerEquation Source.r1n residual (centers1 9) 3094 46 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 9 (by decide)
theorem contraction1_10 : (centerEquation Source.r1n residual (centers1 10) 3094 46 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r1n residual (centers1 k) 3094 46 1024 k).check) contraction1_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
