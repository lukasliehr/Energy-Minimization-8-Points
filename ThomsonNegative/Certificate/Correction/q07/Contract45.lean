import ThomsonNegative.Certificate.Correction.q07.Row45
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 45 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction45_all : allBelowC 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check)=true := by decide +kernel
theorem contraction45_0 : (centerEquation Source.r45n residual (centers45 0) 3078 1 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 0 (by decide)
theorem contraction45_1 : (centerEquation Source.r45n residual (centers45 1) 3078 1 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 1 (by decide)
theorem contraction45_2 : (centerEquation Source.r45n residual (centers45 2) 3078 1 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 2 (by decide)
theorem contraction45_3 : (centerEquation Source.r45n residual (centers45 3) 3078 1 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 3 (by decide)
theorem contraction45_4 : (centerEquation Source.r45n residual (centers45 4) 3078 1 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 4 (by decide)
theorem contraction45_5 : (centerEquation Source.r45n residual (centers45 5) 3078 1 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 5 (by decide)
theorem contraction45_6 : (centerEquation Source.r45n residual (centers45 6) 3078 1 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 6 (by decide)
theorem contraction45_7 : (centerEquation Source.r45n residual (centers45 7) 3078 1 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 7 (by decide)
theorem contraction45_8 : (centerEquation Source.r45n residual (centers45 8) 3078 1 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 8 (by decide)
theorem contraction45_9 : (centerEquation Source.r45n residual (centers45 9) 3078 1 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 9 (by decide)
theorem contraction45_10 : (centerEquation Source.r45n residual (centers45 10) 3078 1 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r45n residual (centers45 k) 3078 1 1024 k).check) contraction45_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
