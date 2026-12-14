import ThomsonNegative.Certificate.Correction.q07.Row39
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 39 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction39_all : allBelowC 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check)=true := by decide +kernel
theorem contraction39_0 : (centerEquation Source.r39n residual (centers39 0) 3095 60 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 0 (by decide)
theorem contraction39_1 : (centerEquation Source.r39n residual (centers39 1) 3095 60 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 1 (by decide)
theorem contraction39_2 : (centerEquation Source.r39n residual (centers39 2) 3095 60 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 2 (by decide)
theorem contraction39_3 : (centerEquation Source.r39n residual (centers39 3) 3095 60 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 3 (by decide)
theorem contraction39_4 : (centerEquation Source.r39n residual (centers39 4) 3095 60 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 4 (by decide)
theorem contraction39_5 : (centerEquation Source.r39n residual (centers39 5) 3095 60 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 5 (by decide)
theorem contraction39_6 : (centerEquation Source.r39n residual (centers39 6) 3095 60 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 6 (by decide)
theorem contraction39_7 : (centerEquation Source.r39n residual (centers39 7) 3095 60 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 7 (by decide)
theorem contraction39_8 : (centerEquation Source.r39n residual (centers39 8) 3095 60 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 8 (by decide)
theorem contraction39_9 : (centerEquation Source.r39n residual (centers39 9) 3095 60 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 9 (by decide)
theorem contraction39_10 : (centerEquation Source.r39n residual (centers39 10) 3095 60 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r39n residual (centers39 k) 3095 60 1024 k).check) contraction39_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
