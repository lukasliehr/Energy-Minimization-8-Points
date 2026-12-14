import ThomsonNegative.Certificate.Correction.q03.Row17
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 17 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction17_all : allBelowC 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check)=true := by decide +kernel
theorem contraction17_0 : (centerEquation Source.r17n residual (centers17 0) 3078 1 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 0 (by decide)
theorem contraction17_1 : (centerEquation Source.r17n residual (centers17 1) 3078 1 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 1 (by decide)
theorem contraction17_2 : (centerEquation Source.r17n residual (centers17 2) 3078 1 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 2 (by decide)
theorem contraction17_3 : (centerEquation Source.r17n residual (centers17 3) 3078 1 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 3 (by decide)
theorem contraction17_4 : (centerEquation Source.r17n residual (centers17 4) 3078 1 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 4 (by decide)
theorem contraction17_5 : (centerEquation Source.r17n residual (centers17 5) 3078 1 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 5 (by decide)
theorem contraction17_6 : (centerEquation Source.r17n residual (centers17 6) 3078 1 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 6 (by decide)
theorem contraction17_7 : (centerEquation Source.r17n residual (centers17 7) 3078 1 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 7 (by decide)
theorem contraction17_8 : (centerEquation Source.r17n residual (centers17 8) 3078 1 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 8 (by decide)
theorem contraction17_9 : (centerEquation Source.r17n residual (centers17 9) 3078 1 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 9 (by decide)
theorem contraction17_10 : (centerEquation Source.r17n residual (centers17 10) 3078 1 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r17n residual (centers17 k) 3078 1 1024 k).check) contraction17_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
