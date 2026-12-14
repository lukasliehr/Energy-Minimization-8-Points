import ThomsonNegative.Certificate.Correction.q03.Row08
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 8 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction8_all : allBelowC 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check)=true := by decide +kernel
theorem contraction8_0 : (centerEquation Source.r8n residual (centers8 0) 3094 43 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 0 (by decide)
theorem contraction8_1 : (centerEquation Source.r8n residual (centers8 1) 3094 43 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 1 (by decide)
theorem contraction8_2 : (centerEquation Source.r8n residual (centers8 2) 3094 43 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 2 (by decide)
theorem contraction8_3 : (centerEquation Source.r8n residual (centers8 3) 3094 43 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 3 (by decide)
theorem contraction8_4 : (centerEquation Source.r8n residual (centers8 4) 3094 43 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 4 (by decide)
theorem contraction8_5 : (centerEquation Source.r8n residual (centers8 5) 3094 43 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 5 (by decide)
theorem contraction8_6 : (centerEquation Source.r8n residual (centers8 6) 3094 43 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 6 (by decide)
theorem contraction8_7 : (centerEquation Source.r8n residual (centers8 7) 3094 43 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 7 (by decide)
theorem contraction8_8 : (centerEquation Source.r8n residual (centers8 8) 3094 43 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 8 (by decide)
theorem contraction8_9 : (centerEquation Source.r8n residual (centers8 9) 3094 43 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 9 (by decide)
theorem contraction8_10 : (centerEquation Source.r8n residual (centers8 10) 3094 43 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r8n residual (centers8 k) 3094 43 1024 k).check) contraction8_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
