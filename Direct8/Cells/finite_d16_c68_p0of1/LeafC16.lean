import Direct8.Cells.finite_d16_c68_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows 176, …, 186 of the test of the cell `finite_d16_c68`, by kernel evaluation. -/
theorem Direct8.Cells.finite_d16_c68_p0of1.leafC16 :
    checkC Cells.finite_d16_c68_p0of1.c2 Cells.finite_d16_c68_p0of1.cert Cells.finite_d16_c68_p0of1.rows 176 11 = true := by
  decide +kernel
