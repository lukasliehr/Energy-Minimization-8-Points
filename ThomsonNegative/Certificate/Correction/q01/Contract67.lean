import ThomsonNegative.Certificate.Correction.q01.Row67
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 67 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction67_all : allBelowC 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction67_0 : (centerEquation Source.r67n residual (centers67 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 0 (by decide)
theorem contraction67_1 : (centerEquation Source.r67n residual (centers67 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 1 (by decide)
theorem contraction67_2 : (centerEquation Source.r67n residual (centers67 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 2 (by decide)
theorem contraction67_3 : (centerEquation Source.r67n residual (centers67 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 3 (by decide)
theorem contraction67_4 : (centerEquation Source.r67n residual (centers67 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 4 (by decide)
theorem contraction67_5 : (centerEquation Source.r67n residual (centers67 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 5 (by decide)
theorem contraction67_6 : (centerEquation Source.r67n residual (centers67 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 6 (by decide)
theorem contraction67_7 : (centerEquation Source.r67n residual (centers67 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 7 (by decide)
theorem contraction67_8 : (centerEquation Source.r67n residual (centers67 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 8 (by decide)
theorem contraction67_9 : (centerEquation Source.r67n residual (centers67 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 9 (by decide)
theorem contraction67_10 : (centerEquation Source.r67n residual (centers67 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r67n residual (centers67 k) 3085 6 1024 k).check) contraction67_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
