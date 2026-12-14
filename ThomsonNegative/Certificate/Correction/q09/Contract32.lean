import ThomsonNegative.Certificate.Correction.q09.Row32
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 32 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction32_all : allBelowC 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check)=true := by decide +kernel
theorem contraction32_0 : (centerEquation Source.r32n residual (centers32 0) 3095 54 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 0 (by decide)
theorem contraction32_1 : (centerEquation Source.r32n residual (centers32 1) 3095 54 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 1 (by decide)
theorem contraction32_2 : (centerEquation Source.r32n residual (centers32 2) 3095 54 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 2 (by decide)
theorem contraction32_3 : (centerEquation Source.r32n residual (centers32 3) 3095 54 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 3 (by decide)
theorem contraction32_4 : (centerEquation Source.r32n residual (centers32 4) 3095 54 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 4 (by decide)
theorem contraction32_5 : (centerEquation Source.r32n residual (centers32 5) 3095 54 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 5 (by decide)
theorem contraction32_6 : (centerEquation Source.r32n residual (centers32 6) 3095 54 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 6 (by decide)
theorem contraction32_7 : (centerEquation Source.r32n residual (centers32 7) 3095 54 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 7 (by decide)
theorem contraction32_8 : (centerEquation Source.r32n residual (centers32 8) 3095 54 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 8 (by decide)
theorem contraction32_9 : (centerEquation Source.r32n residual (centers32 9) 3095 54 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 9 (by decide)
theorem contraction32_10 : (centerEquation Source.r32n residual (centers32 10) 3095 54 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r32n residual (centers32 k) 3095 54 1024 k).check) contraction32_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
