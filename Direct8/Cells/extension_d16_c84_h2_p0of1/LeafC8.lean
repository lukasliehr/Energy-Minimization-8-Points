import Direct8.Cells.extension_d16_c84_h2_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows 176, …, 197 of the test of the cell `extension_d16_c84_h2`, by kernel evaluation. -/
theorem Direct8.Cells.extension_d16_c84_h2_p0of1.leafC8 :
    checkC Cells.extension_d16_c84_h2_p0of1.c2 Cells.extension_d16_c84_h2_p0of1.cert Cells.extension_d16_c84_h2_p0of1.rows 176 22 = true := by
  decide +kernel
