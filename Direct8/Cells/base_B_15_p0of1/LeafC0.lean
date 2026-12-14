import Direct8.Cells.base_B_15_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows 0, …, 99 of the test of the cell `base_B_15`, by kernel evaluation. -/
theorem Direct8.Cells.base_B_15_p0of1.leafC0 :
    checkC Cells.base_B_15_p0of1.c2 Cells.base_B_15_p0of1.cert Cells.base_B_15_p0of1.rows 0 100 = true := by
  decide +kernel
