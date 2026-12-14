import Direct8.Cells.base_B_00_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 99 of the cell `base_B_00`, by kernel evaluation. -/
theorem Direct8.Cells.base_B_00_p0of1.leafB0 :
    checkB Inputs.baseB00.C Cells.base_B_00_p0of1.c2 0 (false, 0)
      ((targetCoeffsU Inputs.baseB00.C Inputs.baseB00.P Inputs.baseB00.M Inputs.baseB00.sT Inputs.baseB00.A).drop 1) Inputs.baseB00.A Cells.base_B_00_p0of1.cert 0 100 Cells.base_B_00_p0of1.rows0 = true := by
  decide +kernel
