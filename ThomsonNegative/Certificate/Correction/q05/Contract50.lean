import ThomsonNegative.Certificate.Correction.q05.Row50
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 50 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction50_all : allBelowC 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction50_0 : (centerEquation Source.r50n residual (centers50 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 0 (by decide)
theorem contraction50_1 : (centerEquation Source.r50n residual (centers50 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 1 (by decide)
theorem contraction50_2 : (centerEquation Source.r50n residual (centers50 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 2 (by decide)
theorem contraction50_3 : (centerEquation Source.r50n residual (centers50 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 3 (by decide)
theorem contraction50_4 : (centerEquation Source.r50n residual (centers50 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 4 (by decide)
theorem contraction50_5 : (centerEquation Source.r50n residual (centers50 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 5 (by decide)
theorem contraction50_6 : (centerEquation Source.r50n residual (centers50 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 6 (by decide)
theorem contraction50_7 : (centerEquation Source.r50n residual (centers50 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 7 (by decide)
theorem contraction50_8 : (centerEquation Source.r50n residual (centers50 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 8 (by decide)
theorem contraction50_9 : (centerEquation Source.r50n residual (centers50 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 9 (by decide)
theorem contraction50_10 : (centerEquation Source.r50n residual (centers50 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r50n residual (centers50 k) 3085 6 1024 k).check) contraction50_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
