import Direct8.Cells.base_B_38_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 99 of the cell `base_B_38`, by kernel evaluation. -/
theorem Direct8.Cells.base_B_38_p0of1.leafB0 :
    checkB Inputs.baseB38.C Cells.base_B_38_p0of1.c2 0 (false, 0)
      ((targetCoeffsU Inputs.baseB38.C Inputs.baseB38.P Inputs.baseB38.M Inputs.baseB38.sT Inputs.baseB38.A).drop 1) Inputs.baseB38.A Cells.base_B_38_p0of1.cert 0 100 Cells.base_B_38_p0of1.rows0 = true := by
  decide +kernel
