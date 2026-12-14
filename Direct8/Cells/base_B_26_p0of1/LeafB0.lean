import Direct8.Cells.base_B_26_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 99 of the cell `base_B_26`, by kernel evaluation. -/
theorem Direct8.Cells.base_B_26_p0of1.leafB0 :
    checkB Inputs.baseB26.C Cells.base_B_26_p0of1.c2 0 (false, 0)
      ((targetCoeffsU Inputs.baseB26.C Inputs.baseB26.P Inputs.baseB26.M Inputs.baseB26.sT Inputs.baseB26.A).drop 1) Inputs.baseB26.A Cells.base_B_26_p0of1.cert 0 100 Cells.base_B_26_p0of1.rows0 = true := by
  decide +kernel
