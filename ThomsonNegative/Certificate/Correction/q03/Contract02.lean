import ThomsonNegative.Certificate.Correction.q03.Row02
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 2 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction2_all : allBelowC 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check)=true := by decide +kernel
theorem contraction2_0 : (centerEquation Source.r2n residual (centers2 0) 3094 45 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 0 (by decide)
theorem contraction2_1 : (centerEquation Source.r2n residual (centers2 1) 3094 45 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 1 (by decide)
theorem contraction2_2 : (centerEquation Source.r2n residual (centers2 2) 3094 45 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 2 (by decide)
theorem contraction2_3 : (centerEquation Source.r2n residual (centers2 3) 3094 45 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 3 (by decide)
theorem contraction2_4 : (centerEquation Source.r2n residual (centers2 4) 3094 45 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 4 (by decide)
theorem contraction2_5 : (centerEquation Source.r2n residual (centers2 5) 3094 45 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 5 (by decide)
theorem contraction2_6 : (centerEquation Source.r2n residual (centers2 6) 3094 45 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 6 (by decide)
theorem contraction2_7 : (centerEquation Source.r2n residual (centers2 7) 3094 45 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 7 (by decide)
theorem contraction2_8 : (centerEquation Source.r2n residual (centers2 8) 3094 45 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 8 (by decide)
theorem contraction2_9 : (centerEquation Source.r2n residual (centers2 9) 3094 45 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 9 (by decide)
theorem contraction2_10 : (centerEquation Source.r2n residual (centers2 10) 3094 45 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r2n residual (centers2 k) 3094 45 1024 k).check) contraction2_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
