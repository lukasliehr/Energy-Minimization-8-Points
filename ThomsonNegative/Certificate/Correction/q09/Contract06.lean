import ThomsonNegative.Certificate.Correction.q09.Row06
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 6 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction6_all : allBelowC 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check)=true := by decide +kernel
theorem contraction6_0 : (centerEquation Source.r6n residual (centers6 0) 3094 45 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 0 (by decide)
theorem contraction6_1 : (centerEquation Source.r6n residual (centers6 1) 3094 45 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 1 (by decide)
theorem contraction6_2 : (centerEquation Source.r6n residual (centers6 2) 3094 45 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 2 (by decide)
theorem contraction6_3 : (centerEquation Source.r6n residual (centers6 3) 3094 45 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 3 (by decide)
theorem contraction6_4 : (centerEquation Source.r6n residual (centers6 4) 3094 45 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 4 (by decide)
theorem contraction6_5 : (centerEquation Source.r6n residual (centers6 5) 3094 45 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 5 (by decide)
theorem contraction6_6 : (centerEquation Source.r6n residual (centers6 6) 3094 45 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 6 (by decide)
theorem contraction6_7 : (centerEquation Source.r6n residual (centers6 7) 3094 45 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 7 (by decide)
theorem contraction6_8 : (centerEquation Source.r6n residual (centers6 8) 3094 45 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 8 (by decide)
theorem contraction6_9 : (centerEquation Source.r6n residual (centers6 9) 3094 45 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 9 (by decide)
theorem contraction6_10 : (centerEquation Source.r6n residual (centers6 10) 3094 45 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r6n residual (centers6 k) 3094 45 1024 k).check) contraction6_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
