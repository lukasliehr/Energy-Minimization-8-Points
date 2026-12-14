import ThomsonNegative.Certificate.Correction.q01.Row60
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 60 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction60_all : allBelowC 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction60_0 : (centerEquation Source.r60n residual (centers60 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 0 (by decide)
theorem contraction60_1 : (centerEquation Source.r60n residual (centers60 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 1 (by decide)
theorem contraction60_2 : (centerEquation Source.r60n residual (centers60 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 2 (by decide)
theorem contraction60_3 : (centerEquation Source.r60n residual (centers60 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 3 (by decide)
theorem contraction60_4 : (centerEquation Source.r60n residual (centers60 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 4 (by decide)
theorem contraction60_5 : (centerEquation Source.r60n residual (centers60 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 5 (by decide)
theorem contraction60_6 : (centerEquation Source.r60n residual (centers60 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 6 (by decide)
theorem contraction60_7 : (centerEquation Source.r60n residual (centers60 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 7 (by decide)
theorem contraction60_8 : (centerEquation Source.r60n residual (centers60 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 8 (by decide)
theorem contraction60_9 : (centerEquation Source.r60n residual (centers60 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 9 (by decide)
theorem contraction60_10 : (centerEquation Source.r60n residual (centers60 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r60n residual (centers60 k) 3085 6 1024 k).check) contraction60_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
