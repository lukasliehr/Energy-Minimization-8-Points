import Direct8.Cells.base_C_07_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 99 of the cell `base_C_07`, by kernel evaluation. -/
theorem Direct8.Cells.base_C_07_p0of1.leafB0 :
    checkB Inputs.baseC07.C Cells.base_C_07_p0of1.c2 0 (false, 0)
      ((targetCoeffsU Inputs.baseC07.C Inputs.baseC07.P Inputs.baseC07.M Inputs.baseC07.sT Inputs.baseC07.A).drop 1) Inputs.baseC07.A Cells.base_C_07_p0of1.cert 0 100 Cells.base_C_07_p0of1.rows0 = true := by
  decide +kernel
