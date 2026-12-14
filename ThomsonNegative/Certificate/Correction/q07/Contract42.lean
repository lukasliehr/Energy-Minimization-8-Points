import ThomsonNegative.Certificate.Correction.q07.Row42
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 42 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction42_all : allBelowC 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check)=true := by decide +kernel
theorem contraction42_0 : (centerEquation Source.r42n residual (centers42 0) 3095 51 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 0 (by decide)
theorem contraction42_1 : (centerEquation Source.r42n residual (centers42 1) 3095 51 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 1 (by decide)
theorem contraction42_2 : (centerEquation Source.r42n residual (centers42 2) 3095 51 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 2 (by decide)
theorem contraction42_3 : (centerEquation Source.r42n residual (centers42 3) 3095 51 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 3 (by decide)
theorem contraction42_4 : (centerEquation Source.r42n residual (centers42 4) 3095 51 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 4 (by decide)
theorem contraction42_5 : (centerEquation Source.r42n residual (centers42 5) 3095 51 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 5 (by decide)
theorem contraction42_6 : (centerEquation Source.r42n residual (centers42 6) 3095 51 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 6 (by decide)
theorem contraction42_7 : (centerEquation Source.r42n residual (centers42 7) 3095 51 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 7 (by decide)
theorem contraction42_8 : (centerEquation Source.r42n residual (centers42 8) 3095 51 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 8 (by decide)
theorem contraction42_9 : (centerEquation Source.r42n residual (centers42 9) 3095 51 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 9 (by decide)
theorem contraction42_10 : (centerEquation Source.r42n residual (centers42 10) 3095 51 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r42n residual (centers42 k) 3095 51 1024 k).check) contraction42_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
