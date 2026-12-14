import ThomsonNegative.Certificate.Correction.q03.Row30
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 30 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction30_all : allBelowC 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check)=true := by decide +kernel
theorem contraction30_0 : (centerEquation Source.r30n residual (centers30 0) 3255 65 1077 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 0 (by decide)
theorem contraction30_1 : (centerEquation Source.r30n residual (centers30 1) 3255 65 1077 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 1 (by decide)
theorem contraction30_2 : (centerEquation Source.r30n residual (centers30 2) 3255 65 1077 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 2 (by decide)
theorem contraction30_3 : (centerEquation Source.r30n residual (centers30 3) 3255 65 1077 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 3 (by decide)
theorem contraction30_4 : (centerEquation Source.r30n residual (centers30 4) 3255 65 1077 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 4 (by decide)
theorem contraction30_5 : (centerEquation Source.r30n residual (centers30 5) 3255 65 1077 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 5 (by decide)
theorem contraction30_6 : (centerEquation Source.r30n residual (centers30 6) 3255 65 1077 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 6 (by decide)
theorem contraction30_7 : (centerEquation Source.r30n residual (centers30 7) 3255 65 1077 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 7 (by decide)
theorem contraction30_8 : (centerEquation Source.r30n residual (centers30 8) 3255 65 1077 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 8 (by decide)
theorem contraction30_9 : (centerEquation Source.r30n residual (centers30 9) 3255 65 1077 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 9 (by decide)
theorem contraction30_10 : (centerEquation Source.r30n residual (centers30 10) 3255 65 1077 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r30n residual (centers30 k) 3255 65 1077 k).check) contraction30_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
