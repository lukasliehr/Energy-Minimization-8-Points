import ThomsonNegative.Certificate.Correction.q05.Row28
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q05
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 28 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction28_all : allBelowC 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check)=true := by decide +kernel
theorem contraction28_0 : (centerEquation Source.r28n residual (centers28 0) 3089 13 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 0 (by decide)
theorem contraction28_1 : (centerEquation Source.r28n residual (centers28 1) 3089 13 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 1 (by decide)
theorem contraction28_2 : (centerEquation Source.r28n residual (centers28 2) 3089 13 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 2 (by decide)
theorem contraction28_3 : (centerEquation Source.r28n residual (centers28 3) 3089 13 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 3 (by decide)
theorem contraction28_4 : (centerEquation Source.r28n residual (centers28 4) 3089 13 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 4 (by decide)
theorem contraction28_5 : (centerEquation Source.r28n residual (centers28 5) 3089 13 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 5 (by decide)
theorem contraction28_6 : (centerEquation Source.r28n residual (centers28 6) 3089 13 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 6 (by decide)
theorem contraction28_7 : (centerEquation Source.r28n residual (centers28 7) 3089 13 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 7 (by decide)
theorem contraction28_8 : (centerEquation Source.r28n residual (centers28 8) 3089 13 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 8 (by decide)
theorem contraction28_9 : (centerEquation Source.r28n residual (centers28 9) 3089 13 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 9 (by decide)
theorem contraction28_10 : (centerEquation Source.r28n residual (centers28 10) 3089 13 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r28n residual (centers28 k) 3089 13 1024 k).check) contraction28_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q05
