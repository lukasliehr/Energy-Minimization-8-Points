import Direct8.Cells.base_A_05_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 99 of the cell `base_A_05`, by kernel evaluation. -/
theorem Direct8.Cells.base_A_05_p0of1.leafB0 :
    checkB Inputs.baseA05.C Cells.base_A_05_p0of1.c2 0 (false, 0)
      ((targetCoeffsU Inputs.baseA05.C Inputs.baseA05.P Inputs.baseA05.M Inputs.baseA05.sT Inputs.baseA05.A).drop 1) Inputs.baseA05.A Cells.base_A_05_p0of1.cert 0 100 Cells.base_A_05_p0of1.rows0 = true := by
  decide +kernel
