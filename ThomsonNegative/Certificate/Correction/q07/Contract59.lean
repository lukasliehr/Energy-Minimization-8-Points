import ThomsonNegative.Certificate.Correction.q07.Row59
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 59 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction59_all : allBelowC 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction59_0 : (centerEquation Source.r59n residual (centers59 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 0 (by decide)
theorem contraction59_1 : (centerEquation Source.r59n residual (centers59 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 1 (by decide)
theorem contraction59_2 : (centerEquation Source.r59n residual (centers59 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 2 (by decide)
theorem contraction59_3 : (centerEquation Source.r59n residual (centers59 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 3 (by decide)
theorem contraction59_4 : (centerEquation Source.r59n residual (centers59 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 4 (by decide)
theorem contraction59_5 : (centerEquation Source.r59n residual (centers59 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 5 (by decide)
theorem contraction59_6 : (centerEquation Source.r59n residual (centers59 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 6 (by decide)
theorem contraction59_7 : (centerEquation Source.r59n residual (centers59 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 7 (by decide)
theorem contraction59_8 : (centerEquation Source.r59n residual (centers59 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 8 (by decide)
theorem contraction59_9 : (centerEquation Source.r59n residual (centers59 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 9 (by decide)
theorem contraction59_10 : (centerEquation Source.r59n residual (centers59 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r59n residual (centers59 k) 3085 6 1024 k).check) contraction59_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
