import ThomsonNegative.Certificate.Correction.q09.Row55
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 55 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction55_all : allBelowC 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction55_0 : (centerEquation Source.r55n residual (centers55 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 0 (by decide)
theorem contraction55_1 : (centerEquation Source.r55n residual (centers55 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 1 (by decide)
theorem contraction55_2 : (centerEquation Source.r55n residual (centers55 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 2 (by decide)
theorem contraction55_3 : (centerEquation Source.r55n residual (centers55 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 3 (by decide)
theorem contraction55_4 : (centerEquation Source.r55n residual (centers55 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 4 (by decide)
theorem contraction55_5 : (centerEquation Source.r55n residual (centers55 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 5 (by decide)
theorem contraction55_6 : (centerEquation Source.r55n residual (centers55 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 6 (by decide)
theorem contraction55_7 : (centerEquation Source.r55n residual (centers55 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 7 (by decide)
theorem contraction55_8 : (centerEquation Source.r55n residual (centers55 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 8 (by decide)
theorem contraction55_9 : (centerEquation Source.r55n residual (centers55 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 9 (by decide)
theorem contraction55_10 : (centerEquation Source.r55n residual (centers55 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r55n residual (centers55 k) 3085 6 1024 k).check) contraction55_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
