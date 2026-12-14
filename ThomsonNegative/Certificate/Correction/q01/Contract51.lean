import ThomsonNegative.Certificate.Correction.q01.Row51
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 51 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction51_all : allBelowC 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction51_0 : (centerEquation Source.r51n residual (centers51 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 0 (by decide)
theorem contraction51_1 : (centerEquation Source.r51n residual (centers51 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 1 (by decide)
theorem contraction51_2 : (centerEquation Source.r51n residual (centers51 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 2 (by decide)
theorem contraction51_3 : (centerEquation Source.r51n residual (centers51 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 3 (by decide)
theorem contraction51_4 : (centerEquation Source.r51n residual (centers51 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 4 (by decide)
theorem contraction51_5 : (centerEquation Source.r51n residual (centers51 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 5 (by decide)
theorem contraction51_6 : (centerEquation Source.r51n residual (centers51 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 6 (by decide)
theorem contraction51_7 : (centerEquation Source.r51n residual (centers51 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 7 (by decide)
theorem contraction51_8 : (centerEquation Source.r51n residual (centers51 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 8 (by decide)
theorem contraction51_9 : (centerEquation Source.r51n residual (centers51 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 9 (by decide)
theorem contraction51_10 : (centerEquation Source.r51n residual (centers51 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r51n residual (centers51 k) 3085 6 1024 k).check) contraction51_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
