import ThomsonNegative.Certificate.Correction.q01.Row41
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 41 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction41_all : allBelowC 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check)=true := by decide +kernel
theorem contraction41_0 : (centerEquation Source.r41n residual (centers41 0) 3095 54 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 0 (by decide)
theorem contraction41_1 : (centerEquation Source.r41n residual (centers41 1) 3095 54 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 1 (by decide)
theorem contraction41_2 : (centerEquation Source.r41n residual (centers41 2) 3095 54 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 2 (by decide)
theorem contraction41_3 : (centerEquation Source.r41n residual (centers41 3) 3095 54 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 3 (by decide)
theorem contraction41_4 : (centerEquation Source.r41n residual (centers41 4) 3095 54 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 4 (by decide)
theorem contraction41_5 : (centerEquation Source.r41n residual (centers41 5) 3095 54 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 5 (by decide)
theorem contraction41_6 : (centerEquation Source.r41n residual (centers41 6) 3095 54 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 6 (by decide)
theorem contraction41_7 : (centerEquation Source.r41n residual (centers41 7) 3095 54 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 7 (by decide)
theorem contraction41_8 : (centerEquation Source.r41n residual (centers41 8) 3095 54 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 8 (by decide)
theorem contraction41_9 : (centerEquation Source.r41n residual (centers41 9) 3095 54 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 9 (by decide)
theorem contraction41_10 : (centerEquation Source.r41n residual (centers41 10) 3095 54 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r41n residual (centers41 k) 3095 54 1024 k).check) contraction41_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
