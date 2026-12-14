import ThomsonNegative.Certificate.Correction.q03.Row13
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 13 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction13_all : allBelowC 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check)=true := by decide +kernel
theorem contraction13_0 : (centerEquation Source.r13n residual (centers13 0) 3092 28 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 0 (by decide)
theorem contraction13_1 : (centerEquation Source.r13n residual (centers13 1) 3092 28 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 1 (by decide)
theorem contraction13_2 : (centerEquation Source.r13n residual (centers13 2) 3092 28 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 2 (by decide)
theorem contraction13_3 : (centerEquation Source.r13n residual (centers13 3) 3092 28 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 3 (by decide)
theorem contraction13_4 : (centerEquation Source.r13n residual (centers13 4) 3092 28 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 4 (by decide)
theorem contraction13_5 : (centerEquation Source.r13n residual (centers13 5) 3092 28 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 5 (by decide)
theorem contraction13_6 : (centerEquation Source.r13n residual (centers13 6) 3092 28 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 6 (by decide)
theorem contraction13_7 : (centerEquation Source.r13n residual (centers13 7) 3092 28 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 7 (by decide)
theorem contraction13_8 : (centerEquation Source.r13n residual (centers13 8) 3092 28 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 8 (by decide)
theorem contraction13_9 : (centerEquation Source.r13n residual (centers13 9) 3092 28 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 9 (by decide)
theorem contraction13_10 : (centerEquation Source.r13n residual (centers13 10) 3092 28 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r13n residual (centers13 k) 3092 28 1024 k).check) contraction13_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
