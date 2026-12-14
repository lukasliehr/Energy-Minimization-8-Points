import Direct8.Cells.base_C_07_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows 0, …, 84 of the test of the cell `base_C_07`, by kernel evaluation. -/
theorem Direct8.Cells.base_C_07_p0of1.leafC0 :
    checkC Cells.base_C_07_p0of1.c2 Cells.base_C_07_p0of1.cert Cells.base_C_07_p0of1.rows 0 85 = true := by
  decide +kernel
