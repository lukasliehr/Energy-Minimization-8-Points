import Direct8.Cells.extension_d18_c92_h2_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows 182, …, 195 of the test of the cell `extension_d18_c92_h2`, by kernel evaluation. -/
theorem Direct8.Cells.extension_d18_c92_h2_p0of1.leafC13 :
    checkC Cells.extension_d18_c92_h2_p0of1.c2 Cells.extension_d18_c92_h2_p0of1.cert Cells.extension_d18_c92_h2_p0of1.rows 182 14 = true := by
  decide +kernel
