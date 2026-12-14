import ThomsonNegative.Certificate.Correction.q07.Row22
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 22 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction22_all : allBelowC 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check)=true := by decide +kernel
theorem contraction22_0 : (centerEquation Source.r22n residual (centers22 0) 3216 64 1064 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 0 (by decide)
theorem contraction22_1 : (centerEquation Source.r22n residual (centers22 1) 3216 64 1064 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 1 (by decide)
theorem contraction22_2 : (centerEquation Source.r22n residual (centers22 2) 3216 64 1064 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 2 (by decide)
theorem contraction22_3 : (centerEquation Source.r22n residual (centers22 3) 3216 64 1064 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 3 (by decide)
theorem contraction22_4 : (centerEquation Source.r22n residual (centers22 4) 3216 64 1064 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 4 (by decide)
theorem contraction22_5 : (centerEquation Source.r22n residual (centers22 5) 3216 64 1064 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 5 (by decide)
theorem contraction22_6 : (centerEquation Source.r22n residual (centers22 6) 3216 64 1064 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 6 (by decide)
theorem contraction22_7 : (centerEquation Source.r22n residual (centers22 7) 3216 64 1064 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 7 (by decide)
theorem contraction22_8 : (centerEquation Source.r22n residual (centers22 8) 3216 64 1064 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 8 (by decide)
theorem contraction22_9 : (centerEquation Source.r22n residual (centers22 9) 3216 64 1064 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 9 (by decide)
theorem contraction22_10 : (centerEquation Source.r22n residual (centers22 10) 3216 64 1064 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r22n residual (centers22 k) 3216 64 1064 k).check) contraction22_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
