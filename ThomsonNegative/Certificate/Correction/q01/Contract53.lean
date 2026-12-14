import ThomsonNegative.Certificate.Correction.q01.Row53
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 53 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction53_all : allBelowC 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction53_0 : (centerEquation Source.r53n residual (centers53 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 0 (by decide)
theorem contraction53_1 : (centerEquation Source.r53n residual (centers53 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 1 (by decide)
theorem contraction53_2 : (centerEquation Source.r53n residual (centers53 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 2 (by decide)
theorem contraction53_3 : (centerEquation Source.r53n residual (centers53 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 3 (by decide)
theorem contraction53_4 : (centerEquation Source.r53n residual (centers53 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 4 (by decide)
theorem contraction53_5 : (centerEquation Source.r53n residual (centers53 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 5 (by decide)
theorem contraction53_6 : (centerEquation Source.r53n residual (centers53 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 6 (by decide)
theorem contraction53_7 : (centerEquation Source.r53n residual (centers53 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 7 (by decide)
theorem contraction53_8 : (centerEquation Source.r53n residual (centers53 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 8 (by decide)
theorem contraction53_9 : (centerEquation Source.r53n residual (centers53 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 9 (by decide)
theorem contraction53_10 : (centerEquation Source.r53n residual (centers53 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r53n residual (centers53 k) 3085 6 1024 k).check) contraction53_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
