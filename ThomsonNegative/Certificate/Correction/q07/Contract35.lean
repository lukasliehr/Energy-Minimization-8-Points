import ThomsonNegative.Certificate.Correction.q07.Row35
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 35 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction35_all : allBelowC 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check)=true := by decide +kernel
theorem contraction35_0 : (centerEquation Source.r35n residual (centers35 0) 3095 55 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 0 (by decide)
theorem contraction35_1 : (centerEquation Source.r35n residual (centers35 1) 3095 55 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 1 (by decide)
theorem contraction35_2 : (centerEquation Source.r35n residual (centers35 2) 3095 55 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 2 (by decide)
theorem contraction35_3 : (centerEquation Source.r35n residual (centers35 3) 3095 55 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 3 (by decide)
theorem contraction35_4 : (centerEquation Source.r35n residual (centers35 4) 3095 55 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 4 (by decide)
theorem contraction35_5 : (centerEquation Source.r35n residual (centers35 5) 3095 55 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 5 (by decide)
theorem contraction35_6 : (centerEquation Source.r35n residual (centers35 6) 3095 55 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 6 (by decide)
theorem contraction35_7 : (centerEquation Source.r35n residual (centers35 7) 3095 55 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 7 (by decide)
theorem contraction35_8 : (centerEquation Source.r35n residual (centers35 8) 3095 55 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 8 (by decide)
theorem contraction35_9 : (centerEquation Source.r35n residual (centers35 9) 3095 55 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 9 (by decide)
theorem contraction35_10 : (centerEquation Source.r35n residual (centers35 10) 3095 55 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r35n residual (centers35 k) 3095 55 1024 k).check) contraction35_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
