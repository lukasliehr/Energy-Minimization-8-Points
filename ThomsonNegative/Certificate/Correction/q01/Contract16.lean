import ThomsonNegative.Certificate.Correction.q01.Row16
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 16 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction16_all : allBelowC 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check)=true := by decide +kernel
theorem contraction16_0 : (centerEquation Source.r16n residual (centers16 0) 3091 23 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 0 (by decide)
theorem contraction16_1 : (centerEquation Source.r16n residual (centers16 1) 3091 23 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 1 (by decide)
theorem contraction16_2 : (centerEquation Source.r16n residual (centers16 2) 3091 23 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 2 (by decide)
theorem contraction16_3 : (centerEquation Source.r16n residual (centers16 3) 3091 23 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 3 (by decide)
theorem contraction16_4 : (centerEquation Source.r16n residual (centers16 4) 3091 23 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 4 (by decide)
theorem contraction16_5 : (centerEquation Source.r16n residual (centers16 5) 3091 23 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 5 (by decide)
theorem contraction16_6 : (centerEquation Source.r16n residual (centers16 6) 3091 23 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 6 (by decide)
theorem contraction16_7 : (centerEquation Source.r16n residual (centers16 7) 3091 23 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 7 (by decide)
theorem contraction16_8 : (centerEquation Source.r16n residual (centers16 8) 3091 23 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 8 (by decide)
theorem contraction16_9 : (centerEquation Source.r16n residual (centers16 9) 3091 23 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 9 (by decide)
theorem contraction16_10 : (centerEquation Source.r16n residual (centers16 10) 3091 23 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r16n residual (centers16 k) 3091 23 1024 k).check) contraction16_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
