import Direct8.Cells.base_B_04_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 99 of the cell `base_B_04`, by kernel evaluation. -/
theorem Direct8.Cells.base_B_04_p0of1.leafB0 :
    checkB Inputs.baseB04.C Cells.base_B_04_p0of1.c2 0 (false, 0)
      ((targetCoeffsU Inputs.baseB04.C Inputs.baseB04.P Inputs.baseB04.M Inputs.baseB04.sT Inputs.baseB04.A).drop 1) Inputs.baseB04.A Cells.base_B_04_p0of1.cert 0 100 Cells.base_B_04_p0of1.rows0 = true := by
  decide +kernel
