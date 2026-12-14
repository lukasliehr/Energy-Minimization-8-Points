import ThomsonNegative.Certificate.Correction.q05.Row48
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 48 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction48_all : allBelowC 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction48_0 : (centerEquation Source.r48n residual (centers48 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 0 (by decide)
theorem contraction48_1 : (centerEquation Source.r48n residual (centers48 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 1 (by decide)
theorem contraction48_2 : (centerEquation Source.r48n residual (centers48 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 2 (by decide)
theorem contraction48_3 : (centerEquation Source.r48n residual (centers48 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 3 (by decide)
theorem contraction48_4 : (centerEquation Source.r48n residual (centers48 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 4 (by decide)
theorem contraction48_5 : (centerEquation Source.r48n residual (centers48 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 5 (by decide)
theorem contraction48_6 : (centerEquation Source.r48n residual (centers48 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 6 (by decide)
theorem contraction48_7 : (centerEquation Source.r48n residual (centers48 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 7 (by decide)
theorem contraction48_8 : (centerEquation Source.r48n residual (centers48 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 8 (by decide)
theorem contraction48_9 : (centerEquation Source.r48n residual (centers48 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 9 (by decide)
theorem contraction48_10 : (centerEquation Source.r48n residual (centers48 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r48n residual (centers48 k) 3085 6 1024 k).check) contraction48_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
