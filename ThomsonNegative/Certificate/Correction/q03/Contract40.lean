import ThomsonNegative.Certificate.Correction.q03.Row40
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 40 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction40_all : allBelowC 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check)=true := by decide +kernel
theorem contraction40_0 : (centerEquation Source.r40n residual (centers40 0) 3095 58 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 0 (by decide)
theorem contraction40_1 : (centerEquation Source.r40n residual (centers40 1) 3095 58 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 1 (by decide)
theorem contraction40_2 : (centerEquation Source.r40n residual (centers40 2) 3095 58 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 2 (by decide)
theorem contraction40_3 : (centerEquation Source.r40n residual (centers40 3) 3095 58 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 3 (by decide)
theorem contraction40_4 : (centerEquation Source.r40n residual (centers40 4) 3095 58 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 4 (by decide)
theorem contraction40_5 : (centerEquation Source.r40n residual (centers40 5) 3095 58 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 5 (by decide)
theorem contraction40_6 : (centerEquation Source.r40n residual (centers40 6) 3095 58 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 6 (by decide)
theorem contraction40_7 : (centerEquation Source.r40n residual (centers40 7) 3095 58 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 7 (by decide)
theorem contraction40_8 : (centerEquation Source.r40n residual (centers40 8) 3095 58 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 8 (by decide)
theorem contraction40_9 : (centerEquation Source.r40n residual (centers40 9) 3095 58 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 9 (by decide)
theorem contraction40_10 : (centerEquation Source.r40n residual (centers40 10) 3095 58 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r40n residual (centers40 k) 3095 58 1024 k).check) contraction40_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
