import ThomsonNegative.Certificate.Correction.q03.Row31
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 31 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction31_all : allBelowC 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check)=true := by decide +kernel
theorem contraction31_0 : (centerEquation Source.r31n residual (centers31 0) 3095 56 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 0 (by decide)
theorem contraction31_1 : (centerEquation Source.r31n residual (centers31 1) 3095 56 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 1 (by decide)
theorem contraction31_2 : (centerEquation Source.r31n residual (centers31 2) 3095 56 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 2 (by decide)
theorem contraction31_3 : (centerEquation Source.r31n residual (centers31 3) 3095 56 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 3 (by decide)
theorem contraction31_4 : (centerEquation Source.r31n residual (centers31 4) 3095 56 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 4 (by decide)
theorem contraction31_5 : (centerEquation Source.r31n residual (centers31 5) 3095 56 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 5 (by decide)
theorem contraction31_6 : (centerEquation Source.r31n residual (centers31 6) 3095 56 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 6 (by decide)
theorem contraction31_7 : (centerEquation Source.r31n residual (centers31 7) 3095 56 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 7 (by decide)
theorem contraction31_8 : (centerEquation Source.r31n residual (centers31 8) 3095 56 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 8 (by decide)
theorem contraction31_9 : (centerEquation Source.r31n residual (centers31 9) 3095 56 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 9 (by decide)
theorem contraction31_10 : (centerEquation Source.r31n residual (centers31 10) 3095 56 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r31n residual (centers31 k) 3095 56 1024 k).check) contraction31_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
