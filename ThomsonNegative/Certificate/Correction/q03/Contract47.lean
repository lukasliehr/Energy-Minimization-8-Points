import ThomsonNegative.Certificate.Correction.q03.Row47
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 47 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction47_all : allBelowC 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check)=true := by decide +kernel
theorem contraction47_0 : (centerEquation Source.r47n residual (centers47 0) 3088 12 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 0 (by decide)
theorem contraction47_1 : (centerEquation Source.r47n residual (centers47 1) 3088 12 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 1 (by decide)
theorem contraction47_2 : (centerEquation Source.r47n residual (centers47 2) 3088 12 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 2 (by decide)
theorem contraction47_3 : (centerEquation Source.r47n residual (centers47 3) 3088 12 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 3 (by decide)
theorem contraction47_4 : (centerEquation Source.r47n residual (centers47 4) 3088 12 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 4 (by decide)
theorem contraction47_5 : (centerEquation Source.r47n residual (centers47 5) 3088 12 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 5 (by decide)
theorem contraction47_6 : (centerEquation Source.r47n residual (centers47 6) 3088 12 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 6 (by decide)
theorem contraction47_7 : (centerEquation Source.r47n residual (centers47 7) 3088 12 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 7 (by decide)
theorem contraction47_8 : (centerEquation Source.r47n residual (centers47 8) 3088 12 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 8 (by decide)
theorem contraction47_9 : (centerEquation Source.r47n residual (centers47 9) 3088 12 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 9 (by decide)
theorem contraction47_10 : (centerEquation Source.r47n residual (centers47 10) 3088 12 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r47n residual (centers47 k) 3088 12 1024 k).check) contraction47_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q03
