import ThomsonNegative.Certificate.Correction.q09.Row66
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q09
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 66 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction66_all : allBelowC 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check)=true := by decide +kernel
theorem contraction66_0 : (centerEquation Source.r66n residual (centers66 0) 3085 6 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 0 (by decide)
theorem contraction66_1 : (centerEquation Source.r66n residual (centers66 1) 3085 6 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 1 (by decide)
theorem contraction66_2 : (centerEquation Source.r66n residual (centers66 2) 3085 6 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 2 (by decide)
theorem contraction66_3 : (centerEquation Source.r66n residual (centers66 3) 3085 6 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 3 (by decide)
theorem contraction66_4 : (centerEquation Source.r66n residual (centers66 4) 3085 6 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 4 (by decide)
theorem contraction66_5 : (centerEquation Source.r66n residual (centers66 5) 3085 6 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 5 (by decide)
theorem contraction66_6 : (centerEquation Source.r66n residual (centers66 6) 3085 6 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 6 (by decide)
theorem contraction66_7 : (centerEquation Source.r66n residual (centers66 7) 3085 6 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 7 (by decide)
theorem contraction66_8 : (centerEquation Source.r66n residual (centers66 8) 3085 6 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 8 (by decide)
theorem contraction66_9 : (centerEquation Source.r66n residual (centers66 9) 3085 6 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 9 (by decide)
theorem contraction66_10 : (centerEquation Source.r66n residual (centers66 10) 3085 6 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r66n residual (centers66 k) 3085 6 1024 k).check) contraction66_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q09
