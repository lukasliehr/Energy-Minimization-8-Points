import ThomsonNegative.Certificate.Correction.q05.Row65
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 65 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction65_all : allBelowC 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction65_0 : (centerEquation Source.r65n residual (centers65 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 0 (by decide)
theorem contraction65_1 : (centerEquation Source.r65n residual (centers65 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 1 (by decide)
theorem contraction65_2 : (centerEquation Source.r65n residual (centers65 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 2 (by decide)
theorem contraction65_3 : (centerEquation Source.r65n residual (centers65 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 3 (by decide)
theorem contraction65_4 : (centerEquation Source.r65n residual (centers65 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 4 (by decide)
theorem contraction65_5 : (centerEquation Source.r65n residual (centers65 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 5 (by decide)
theorem contraction65_6 : (centerEquation Source.r65n residual (centers65 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 6 (by decide)
theorem contraction65_7 : (centerEquation Source.r65n residual (centers65 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 7 (by decide)
theorem contraction65_8 : (centerEquation Source.r65n residual (centers65 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 8 (by decide)
theorem contraction65_9 : (centerEquation Source.r65n residual (centers65 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 9 (by decide)
theorem contraction65_10 : (centerEquation Source.r65n residual (centers65 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r65n residual (centers65 k) 3085 6 1024 k).check) contraction65_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
