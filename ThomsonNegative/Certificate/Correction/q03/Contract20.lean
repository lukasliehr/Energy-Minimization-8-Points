import ThomsonNegative.Certificate.Correction.q03.Row20
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 20 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction20_all : allBelowC 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check)=true := by decide +kernel
theorem contraction20_0 : (centerEquation Source.r20n residual (centers20 0) 3122 62 1033 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 0 (by decide)
theorem contraction20_1 : (centerEquation Source.r20n residual (centers20 1) 3122 62 1033 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 1 (by decide)
theorem contraction20_2 : (centerEquation Source.r20n residual (centers20 2) 3122 62 1033 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 2 (by decide)
theorem contraction20_3 : (centerEquation Source.r20n residual (centers20 3) 3122 62 1033 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 3 (by decide)
theorem contraction20_4 : (centerEquation Source.r20n residual (centers20 4) 3122 62 1033 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 4 (by decide)
theorem contraction20_5 : (centerEquation Source.r20n residual (centers20 5) 3122 62 1033 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 5 (by decide)
theorem contraction20_6 : (centerEquation Source.r20n residual (centers20 6) 3122 62 1033 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 6 (by decide)
theorem contraction20_7 : (centerEquation Source.r20n residual (centers20 7) 3122 62 1033 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 7 (by decide)
theorem contraction20_8 : (centerEquation Source.r20n residual (centers20 8) 3122 62 1033 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 8 (by decide)
theorem contraction20_9 : (centerEquation Source.r20n residual (centers20 9) 3122 62 1033 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 9 (by decide)
theorem contraction20_10 : (centerEquation Source.r20n residual (centers20 10) 3122 62 1033 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r20n residual (centers20 k) 3122 62 1033 k).check) contraction20_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
