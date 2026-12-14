import ThomsonNegative.Certificate.Correction.q07.Row04
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 4 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction4_all : allBelowC 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check)=true := by decide +kernel
theorem contraction4_0 : (centerEquation Source.r4n residual (centers4 0) 3094 43 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 0 (by decide)
theorem contraction4_1 : (centerEquation Source.r4n residual (centers4 1) 3094 43 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 1 (by decide)
theorem contraction4_2 : (centerEquation Source.r4n residual (centers4 2) 3094 43 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 2 (by decide)
theorem contraction4_3 : (centerEquation Source.r4n residual (centers4 3) 3094 43 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 3 (by decide)
theorem contraction4_4 : (centerEquation Source.r4n residual (centers4 4) 3094 43 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 4 (by decide)
theorem contraction4_5 : (centerEquation Source.r4n residual (centers4 5) 3094 43 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 5 (by decide)
theorem contraction4_6 : (centerEquation Source.r4n residual (centers4 6) 3094 43 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 6 (by decide)
theorem contraction4_7 : (centerEquation Source.r4n residual (centers4 7) 3094 43 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 7 (by decide)
theorem contraction4_8 : (centerEquation Source.r4n residual (centers4 8) 3094 43 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 8 (by decide)
theorem contraction4_9 : (centerEquation Source.r4n residual (centers4 9) 3094 43 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 9 (by decide)
theorem contraction4_10 : (centerEquation Source.r4n residual (centers4 10) 3094 43 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r4n residual (centers4 k) 3094 43 1024 k).check) contraction4_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
