import Direct8.Cells.base_B_15_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 99 of the cell `base_B_15`, by kernel evaluation. -/
theorem Direct8.Cells.base_B_15_p0of1.leafB0 :
    checkB Inputs.baseB15.C Cells.base_B_15_p0of1.c2 0 (false, 0)
      ((targetCoeffsU Inputs.baseB15.C Inputs.baseB15.P Inputs.baseB15.M Inputs.baseB15.sT Inputs.baseB15.A).drop 1) Inputs.baseB15.A Cells.base_B_15_p0of1.cert 0 100 Cells.base_B_15_p0of1.rows0 = true := by
  decide +kernel
