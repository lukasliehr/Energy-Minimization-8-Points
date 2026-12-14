import ThomsonNegative.Certificate.Correction.q09.Row54
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 54 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction54_all : allBelowC 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction54_0 : (centerEquation Source.r54n residual (centers54 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 0 (by decide)
theorem contraction54_1 : (centerEquation Source.r54n residual (centers54 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 1 (by decide)
theorem contraction54_2 : (centerEquation Source.r54n residual (centers54 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 2 (by decide)
theorem contraction54_3 : (centerEquation Source.r54n residual (centers54 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 3 (by decide)
theorem contraction54_4 : (centerEquation Source.r54n residual (centers54 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 4 (by decide)
theorem contraction54_5 : (centerEquation Source.r54n residual (centers54 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 5 (by decide)
theorem contraction54_6 : (centerEquation Source.r54n residual (centers54 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 6 (by decide)
theorem contraction54_7 : (centerEquation Source.r54n residual (centers54 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 7 (by decide)
theorem contraction54_8 : (centerEquation Source.r54n residual (centers54 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 8 (by decide)
theorem contraction54_9 : (centerEquation Source.r54n residual (centers54 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 9 (by decide)
theorem contraction54_10 : (centerEquation Source.r54n residual (centers54 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r54n residual (centers54 k) 3085 6 1024 k).check) contraction54_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
