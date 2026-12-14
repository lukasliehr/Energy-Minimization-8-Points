import ThomsonNegative.Certificate.Correction.q05.Row34
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 34 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction34_all : allBelowC 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check)=true := by decide +kernel
theorem contraction34_0 : (centerEquation Source.r34n residual (centers34 0) 3095 51 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 0 (by decide)
theorem contraction34_1 : (centerEquation Source.r34n residual (centers34 1) 3095 51 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 1 (by decide)
theorem contraction34_2 : (centerEquation Source.r34n residual (centers34 2) 3095 51 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 2 (by decide)
theorem contraction34_3 : (centerEquation Source.r34n residual (centers34 3) 3095 51 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 3 (by decide)
theorem contraction34_4 : (centerEquation Source.r34n residual (centers34 4) 3095 51 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 4 (by decide)
theorem contraction34_5 : (centerEquation Source.r34n residual (centers34 5) 3095 51 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 5 (by decide)
theorem contraction34_6 : (centerEquation Source.r34n residual (centers34 6) 3095 51 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 6 (by decide)
theorem contraction34_7 : (centerEquation Source.r34n residual (centers34 7) 3095 51 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 7 (by decide)
theorem contraction34_8 : (centerEquation Source.r34n residual (centers34 8) 3095 51 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 8 (by decide)
theorem contraction34_9 : (centerEquation Source.r34n residual (centers34 9) 3095 51 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 9 (by decide)
theorem contraction34_10 : (centerEquation Source.r34n residual (centers34 10) 3095 51 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r34n residual (centers34 k) 3095 51 1024 k).check) contraction34_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
