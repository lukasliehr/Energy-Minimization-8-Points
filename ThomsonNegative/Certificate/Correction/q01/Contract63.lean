import ThomsonNegative.Certificate.Correction.q01.Row63
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 63 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction63_all : allBelowC 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check)=true := by decide +kernel
theorem contraction63_0 : (centerEquation Source.r63n residual (centers63 0) 3095 51 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 0 (by decide)
theorem contraction63_1 : (centerEquation Source.r63n residual (centers63 1) 3095 51 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 1 (by decide)
theorem contraction63_2 : (centerEquation Source.r63n residual (centers63 2) 3095 51 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 2 (by decide)
theorem contraction63_3 : (centerEquation Source.r63n residual (centers63 3) 3095 51 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 3 (by decide)
theorem contraction63_4 : (centerEquation Source.r63n residual (centers63 4) 3095 51 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 4 (by decide)
theorem contraction63_5 : (centerEquation Source.r63n residual (centers63 5) 3095 51 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 5 (by decide)
theorem contraction63_6 : (centerEquation Source.r63n residual (centers63 6) 3095 51 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 6 (by decide)
theorem contraction63_7 : (centerEquation Source.r63n residual (centers63 7) 3095 51 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 7 (by decide)
theorem contraction63_8 : (centerEquation Source.r63n residual (centers63 8) 3095 51 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 8 (by decide)
theorem contraction63_9 : (centerEquation Source.r63n residual (centers63 9) 3095 51 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 9 (by decide)
theorem contraction63_10 : (centerEquation Source.r63n residual (centers63 10) 3095 51 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r63n residual (centers63 k) 3095 51 1024 k).check) contraction63_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
