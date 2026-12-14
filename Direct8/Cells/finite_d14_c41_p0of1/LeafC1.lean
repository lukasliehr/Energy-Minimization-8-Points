import Direct8.Cells.finite_d14_c41_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows 48, …, 95 of the test of the cell `finite_d14_c41`, by kernel evaluation. -/
theorem Direct8.Cells.finite_d14_c41_p0of1.leafC1 :
    checkC Cells.finite_d14_c41_p0of1.c2 Cells.finite_d14_c41_p0of1.cert Cells.finite_d14_c41_p0of1.rows 48 48 = true := by
  decide +kernel
