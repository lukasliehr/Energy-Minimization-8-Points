import ThomsonNegative.Certificate.Correction.q03.Row12
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 12 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction12_all : allBelowC 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check)=true := by decide +kernel
theorem contraction12_0 : (centerEquation Source.r12n residual (centers12 0) 3078 1 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 0 (by decide)
theorem contraction12_1 : (centerEquation Source.r12n residual (centers12 1) 3078 1 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 1 (by decide)
theorem contraction12_2 : (centerEquation Source.r12n residual (centers12 2) 3078 1 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 2 (by decide)
theorem contraction12_3 : (centerEquation Source.r12n residual (centers12 3) 3078 1 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 3 (by decide)
theorem contraction12_4 : (centerEquation Source.r12n residual (centers12 4) 3078 1 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 4 (by decide)
theorem contraction12_5 : (centerEquation Source.r12n residual (centers12 5) 3078 1 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 5 (by decide)
theorem contraction12_6 : (centerEquation Source.r12n residual (centers12 6) 3078 1 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 6 (by decide)
theorem contraction12_7 : (centerEquation Source.r12n residual (centers12 7) 3078 1 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 7 (by decide)
theorem contraction12_8 : (centerEquation Source.r12n residual (centers12 8) 3078 1 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 8 (by decide)
theorem contraction12_9 : (centerEquation Source.r12n residual (centers12 9) 3078 1 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 9 (by decide)
theorem contraction12_10 : (centerEquation Source.r12n residual (centers12 10) 3078 1 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r12n residual (centers12 k) 3078 1 1024 k).check) contraction12_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
