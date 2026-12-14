import ThomsonNegative.Certificate.Correction.q09.Row36
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 36 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction36_all : allBelowC 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check)=true := by decide +kernel
theorem contraction36_0 : (centerEquation Source.r36n residual (centers36 0) 3095 54 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 0 (by decide)
theorem contraction36_1 : (centerEquation Source.r36n residual (centers36 1) 3095 54 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 1 (by decide)
theorem contraction36_2 : (centerEquation Source.r36n residual (centers36 2) 3095 54 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 2 (by decide)
theorem contraction36_3 : (centerEquation Source.r36n residual (centers36 3) 3095 54 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 3 (by decide)
theorem contraction36_4 : (centerEquation Source.r36n residual (centers36 4) 3095 54 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 4 (by decide)
theorem contraction36_5 : (centerEquation Source.r36n residual (centers36 5) 3095 54 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 5 (by decide)
theorem contraction36_6 : (centerEquation Source.r36n residual (centers36 6) 3095 54 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 6 (by decide)
theorem contraction36_7 : (centerEquation Source.r36n residual (centers36 7) 3095 54 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 7 (by decide)
theorem contraction36_8 : (centerEquation Source.r36n residual (centers36 8) 3095 54 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 8 (by decide)
theorem contraction36_9 : (centerEquation Source.r36n residual (centers36 9) 3095 54 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 9 (by decide)
theorem contraction36_10 : (centerEquation Source.r36n residual (centers36 10) 3095 54 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r36n residual (centers36 k) 3095 54 1024 k).check) contraction36_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
