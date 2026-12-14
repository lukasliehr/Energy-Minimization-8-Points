import ThomsonNegative.Certificate.Correction.q07.Row62
import ThomsonNegative.Structure.Packed.AllBelowAt


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
open ThomsonNegative.Structure.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- all 11 contraction checks of witness 62 in one declaration (`tools/pilot/negcontract.py`) -/
theorem contraction62_all : allBelowC 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check)=true := by decide +kernel
theorem contraction62_0 : (centerEquation Source.r62n residual (centers62 0) 3094 49 1024 0).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 0 (by decide)
theorem contraction62_1 : (centerEquation Source.r62n residual (centers62 1) 3094 49 1024 1).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 1 (by decide)
theorem contraction62_2 : (centerEquation Source.r62n residual (centers62 2) 3094 49 1024 2).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 2 (by decide)
theorem contraction62_3 : (centerEquation Source.r62n residual (centers62 3) 3094 49 1024 3).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 3 (by decide)
theorem contraction62_4 : (centerEquation Source.r62n residual (centers62 4) 3094 49 1024 4).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 4 (by decide)
theorem contraction62_5 : (centerEquation Source.r62n residual (centers62 5) 3094 49 1024 5).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 5 (by decide)
theorem contraction62_6 : (centerEquation Source.r62n residual (centers62 6) 3094 49 1024 6).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 6 (by decide)
theorem contraction62_7 : (centerEquation Source.r62n residual (centers62 7) 3094 49 1024 7).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 7 (by decide)
theorem contraction62_8 : (centerEquation Source.r62n residual (centers62 8) 3094 49 1024 8).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 8 (by decide)
theorem contraction62_9 : (centerEquation Source.r62n residual (centers62 9) 3094 49 1024 9).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 9 (by decide)
theorem contraction62_10 : (centerEquation Source.r62n residual (centers62 10) 3094 49 1024 10).check=true :=
  allBelow_at 11 (fun k => (centerEquation Source.r62n residual (centers62 k) 3094 49 1024 k).check) contraction62_all 10 (by decide)
end ThomsonNegative.Certificate.Correction.q07
