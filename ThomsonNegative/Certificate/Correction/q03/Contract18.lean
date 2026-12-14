import ThomsonNegative.Certificate.Correction.q03.Row18
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 18 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction18_all : allBelowC 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check)=true := by decide +kernel
theorem contraction18_0 : (centerEquation Source.r18n residual (centers18 0) 3116 62 1031 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 0 (by decide)
theorem contraction18_1 : (centerEquation Source.r18n residual (centers18 1) 3116 62 1031 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 1 (by decide)
theorem contraction18_2 : (centerEquation Source.r18n residual (centers18 2) 3116 62 1031 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 2 (by decide)
theorem contraction18_3 : (centerEquation Source.r18n residual (centers18 3) 3116 62 1031 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 3 (by decide)
theorem contraction18_4 : (centerEquation Source.r18n residual (centers18 4) 3116 62 1031 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 4 (by decide)
theorem contraction18_5 : (centerEquation Source.r18n residual (centers18 5) 3116 62 1031 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 5 (by decide)
theorem contraction18_6 : (centerEquation Source.r18n residual (centers18 6) 3116 62 1031 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 6 (by decide)
theorem contraction18_7 : (centerEquation Source.r18n residual (centers18 7) 3116 62 1031 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 7 (by decide)
theorem contraction18_8 : (centerEquation Source.r18n residual (centers18 8) 3116 62 1031 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 8 (by decide)
theorem contraction18_9 : (centerEquation Source.r18n residual (centers18 9) 3116 62 1031 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 9 (by decide)
theorem contraction18_10 : (centerEquation Source.r18n residual (centers18 10) 3116 62 1031 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r18n residual (centers18 k) 3116 62 1031 k).check) contraction18_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
