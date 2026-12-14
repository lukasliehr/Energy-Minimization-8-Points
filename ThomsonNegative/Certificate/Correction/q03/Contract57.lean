import ThomsonNegative.Certificate.Correction.q03.Row57
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 57 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction57_all : allBelowC 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction57_0 : (centerEquation Source.r57n residual (centers57 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 0 (by decide)
theorem contraction57_1 : (centerEquation Source.r57n residual (centers57 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 1 (by decide)
theorem contraction57_2 : (centerEquation Source.r57n residual (centers57 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 2 (by decide)
theorem contraction57_3 : (centerEquation Source.r57n residual (centers57 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 3 (by decide)
theorem contraction57_4 : (centerEquation Source.r57n residual (centers57 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 4 (by decide)
theorem contraction57_5 : (centerEquation Source.r57n residual (centers57 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 5 (by decide)
theorem contraction57_6 : (centerEquation Source.r57n residual (centers57 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 6 (by decide)
theorem contraction57_7 : (centerEquation Source.r57n residual (centers57 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 7 (by decide)
theorem contraction57_8 : (centerEquation Source.r57n residual (centers57 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 8 (by decide)
theorem contraction57_9 : (centerEquation Source.r57n residual (centers57 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 9 (by decide)
theorem contraction57_10 : (centerEquation Source.r57n residual (centers57 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r57n residual (centers57 k) 3085 6 1024 k).check) contraction57_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
