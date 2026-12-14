import ThomsonNegative.Certificate.Correction.q09.Row44
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 44 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction44_all : allBelowC 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction44_0 : (centerEquation Source.r44n residual (centers44 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 0 (by decide)
theorem contraction44_1 : (centerEquation Source.r44n residual (centers44 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 1 (by decide)
theorem contraction44_2 : (centerEquation Source.r44n residual (centers44 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 2 (by decide)
theorem contraction44_3 : (centerEquation Source.r44n residual (centers44 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 3 (by decide)
theorem contraction44_4 : (centerEquation Source.r44n residual (centers44 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 4 (by decide)
theorem contraction44_5 : (centerEquation Source.r44n residual (centers44 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 5 (by decide)
theorem contraction44_6 : (centerEquation Source.r44n residual (centers44 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 6 (by decide)
theorem contraction44_7 : (centerEquation Source.r44n residual (centers44 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 7 (by decide)
theorem contraction44_8 : (centerEquation Source.r44n residual (centers44 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 8 (by decide)
theorem contraction44_9 : (centerEquation Source.r44n residual (centers44 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 9 (by decide)
theorem contraction44_10 : (centerEquation Source.r44n residual (centers44 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r44n residual (centers44 k) 3085 6 1024 k).check) contraction44_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
