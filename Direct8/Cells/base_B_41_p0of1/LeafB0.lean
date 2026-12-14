import Direct8.Cells.base_B_41_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 99 of the cell `base_B_41`, by kernel evaluation. -/
theorem Direct8.Cells.base_B_41_p0of1.leafB0 :
    checkB Inputs.baseB41.C Cells.base_B_41_p0of1.c2 0 (false, 0)
      ((targetCoeffsU Inputs.baseB41.C Inputs.baseB41.P Inputs.baseB41.M Inputs.baseB41.sT Inputs.baseB41.A).drop 1) Inputs.baseB41.A Cells.base_B_41_p0of1.cert 0 100 Cells.base_B_41_p0of1.rows0 = true := by
  decide +kernel
