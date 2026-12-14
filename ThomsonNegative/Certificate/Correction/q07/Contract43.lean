import ThomsonNegative.Certificate.Correction.q07.Row43
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 43 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction43_all : allBelowC 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check)=true := by decide +kernel
theorem contraction43_0 : (centerEquation Source.r43n residual (centers43 0) 3094 41 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 0 (by decide)
theorem contraction43_1 : (centerEquation Source.r43n residual (centers43 1) 3094 41 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 1 (by decide)
theorem contraction43_2 : (centerEquation Source.r43n residual (centers43 2) 3094 41 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 2 (by decide)
theorem contraction43_3 : (centerEquation Source.r43n residual (centers43 3) 3094 41 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 3 (by decide)
theorem contraction43_4 : (centerEquation Source.r43n residual (centers43 4) 3094 41 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 4 (by decide)
theorem contraction43_5 : (centerEquation Source.r43n residual (centers43 5) 3094 41 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 5 (by decide)
theorem contraction43_6 : (centerEquation Source.r43n residual (centers43 6) 3094 41 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 6 (by decide)
theorem contraction43_7 : (centerEquation Source.r43n residual (centers43 7) 3094 41 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 7 (by decide)
theorem contraction43_8 : (centerEquation Source.r43n residual (centers43 8) 3094 41 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 8 (by decide)
theorem contraction43_9 : (centerEquation Source.r43n residual (centers43 9) 3094 41 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 9 (by decide)
theorem contraction43_10 : (centerEquation Source.r43n residual (centers43 10) 3094 41 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r43n residual (centers43 k) 3094 41 1024 k).check) contraction43_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
