import ThomsonNegative.Certificate.Correction.q09.Row00
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 0 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction0_all : allBelowC 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check)=true := by decide +kernel
theorem contraction0_0 : (centerEquation Source.r0n residual (centers0 0) 3094 47 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 0 (by decide)
theorem contraction0_1 : (centerEquation Source.r0n residual (centers0 1) 3094 47 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 1 (by decide)
theorem contraction0_2 : (centerEquation Source.r0n residual (centers0 2) 3094 47 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 2 (by decide)
theorem contraction0_3 : (centerEquation Source.r0n residual (centers0 3) 3094 47 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 3 (by decide)
theorem contraction0_4 : (centerEquation Source.r0n residual (centers0 4) 3094 47 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 4 (by decide)
theorem contraction0_5 : (centerEquation Source.r0n residual (centers0 5) 3094 47 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 5 (by decide)
theorem contraction0_6 : (centerEquation Source.r0n residual (centers0 6) 3094 47 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 6 (by decide)
theorem contraction0_7 : (centerEquation Source.r0n residual (centers0 7) 3094 47 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 7 (by decide)
theorem contraction0_8 : (centerEquation Source.r0n residual (centers0 8) 3094 47 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 8 (by decide)
theorem contraction0_9 : (centerEquation Source.r0n residual (centers0 9) 3094 47 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 9 (by decide)
theorem contraction0_10 : (centerEquation Source.r0n residual (centers0 10) 3094 47 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r0n residual (centers0 k) 3094 47 1024 k).check) contraction0_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
