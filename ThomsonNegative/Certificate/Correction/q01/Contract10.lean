import ThomsonNegative.Certificate.Correction.q01.Row10
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 10 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction10_all : allBelowC 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check)=true := by decide +kernel
theorem contraction10_0 : (centerEquation Source.r10n residual (centers10 0) 3094 41 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 0 (by decide)
theorem contraction10_1 : (centerEquation Source.r10n residual (centers10 1) 3094 41 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 1 (by decide)
theorem contraction10_2 : (centerEquation Source.r10n residual (centers10 2) 3094 41 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 2 (by decide)
theorem contraction10_3 : (centerEquation Source.r10n residual (centers10 3) 3094 41 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 3 (by decide)
theorem contraction10_4 : (centerEquation Source.r10n residual (centers10 4) 3094 41 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 4 (by decide)
theorem contraction10_5 : (centerEquation Source.r10n residual (centers10 5) 3094 41 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 5 (by decide)
theorem contraction10_6 : (centerEquation Source.r10n residual (centers10 6) 3094 41 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 6 (by decide)
theorem contraction10_7 : (centerEquation Source.r10n residual (centers10 7) 3094 41 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 7 (by decide)
theorem contraction10_8 : (centerEquation Source.r10n residual (centers10 8) 3094 41 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 8 (by decide)
theorem contraction10_9 : (centerEquation Source.r10n residual (centers10 9) 3094 41 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 9 (by decide)
theorem contraction10_10 : (centerEquation Source.r10n residual (centers10 10) 3094 41 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r10n residual (centers10 k) 3094 41 1024 k).check) contraction10_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
