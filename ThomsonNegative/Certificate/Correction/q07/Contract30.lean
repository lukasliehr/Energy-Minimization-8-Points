import ThomsonNegative.Certificate.Correction.q07.Row30
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 30 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction30_all : allBelowC 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check)=true := by decide +kernel
theorem contraction30_0 : (centerEquation Source.r30n residual (centers30 0) 3261 65 1079 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 0 (by decide)
theorem contraction30_1 : (centerEquation Source.r30n residual (centers30 1) 3261 65 1079 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 1 (by decide)
theorem contraction30_2 : (centerEquation Source.r30n residual (centers30 2) 3261 65 1079 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 2 (by decide)
theorem contraction30_3 : (centerEquation Source.r30n residual (centers30 3) 3261 65 1079 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 3 (by decide)
theorem contraction30_4 : (centerEquation Source.r30n residual (centers30 4) 3261 65 1079 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 4 (by decide)
theorem contraction30_5 : (centerEquation Source.r30n residual (centers30 5) 3261 65 1079 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 5 (by decide)
theorem contraction30_6 : (centerEquation Source.r30n residual (centers30 6) 3261 65 1079 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 6 (by decide)
theorem contraction30_7 : (centerEquation Source.r30n residual (centers30 7) 3261 65 1079 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 7 (by decide)
theorem contraction30_8 : (centerEquation Source.r30n residual (centers30 8) 3261 65 1079 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 8 (by decide)
theorem contraction30_9 : (centerEquation Source.r30n residual (centers30 9) 3261 65 1079 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 9 (by decide)
theorem contraction30_10 : (centerEquation Source.r30n residual (centers30 10) 3261 65 1079 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3261 65 1079 k).check) contraction30_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
