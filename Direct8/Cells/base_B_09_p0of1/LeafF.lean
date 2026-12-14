import Direct8.Cells.base_B_09_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The conditions of the check of the cell `base_B_09` that do not depend on the rows. -/
theorem Direct8.Cells.base_B_09_p0of1.leafF :
    checkF Cells.base_B_09_p0of1.c2 Cells.base_B_09_p0of1.cert Cells.base_B_09_p0of1.rows.length = true := by
  decide +kernel
