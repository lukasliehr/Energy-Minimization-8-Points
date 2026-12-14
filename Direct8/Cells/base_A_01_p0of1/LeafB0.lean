import Direct8.Cells.base_A_01_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 99 of the cell `base_A_01`, by kernel evaluation. -/
theorem Direct8.Cells.base_A_01_p0of1.leafB0 :
    checkB Inputs.baseA01.C Cells.base_A_01_p0of1.c2 0 (false, 0)
      ((targetCoeffsU Inputs.baseA01.C Inputs.baseA01.P Inputs.baseA01.M Inputs.baseA01.sT Inputs.baseA01.A).drop 1) Inputs.baseA01.A Cells.base_A_01_p0of1.cert 0 100 Cells.base_A_01_p0of1.rows0 = true := by
  decide +kernel
