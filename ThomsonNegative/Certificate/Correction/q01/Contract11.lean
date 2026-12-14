import ThomsonNegative.Certificate.Correction.q01.Row11
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q01
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 11 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction11_all : allBelowC 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check)=true := by decide +kernel
theorem contraction11_0 : (centerEquation Source.r11n residual (centers11 0) 3078 1 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 0 (by decide)
theorem contraction11_1 : (centerEquation Source.r11n residual (centers11 1) 3078 1 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 1 (by decide)
theorem contraction11_2 : (centerEquation Source.r11n residual (centers11 2) 3078 1 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 2 (by decide)
theorem contraction11_3 : (centerEquation Source.r11n residual (centers11 3) 3078 1 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 3 (by decide)
theorem contraction11_4 : (centerEquation Source.r11n residual (centers11 4) 3078 1 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 4 (by decide)
theorem contraction11_5 : (centerEquation Source.r11n residual (centers11 5) 3078 1 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 5 (by decide)
theorem contraction11_6 : (centerEquation Source.r11n residual (centers11 6) 3078 1 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 6 (by decide)
theorem contraction11_7 : (centerEquation Source.r11n residual (centers11 7) 3078 1 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 7 (by decide)
theorem contraction11_8 : (centerEquation Source.r11n residual (centers11 8) 3078 1 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 8 (by decide)
theorem contraction11_9 : (centerEquation Source.r11n residual (centers11 9) 3078 1 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 9 (by decide)
theorem contraction11_10 : (centerEquation Source.r11n residual (centers11 10) 3078 1 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r11n residual (centers11 k) 3078 1 1024 k).check) contraction11_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q01
