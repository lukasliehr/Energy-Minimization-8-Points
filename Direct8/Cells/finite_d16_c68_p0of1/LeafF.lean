import Direct8.Cells.finite_d16_c68_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The conditions of the check of the cell `finite_d16_c68` that do not depend on the rows. -/
theorem Direct8.Cells.finite_d16_c68_p0of1.leafF :
    checkF Cells.finite_d16_c68_p0of1.c2 Cells.finite_d16_c68_p0of1.cert Cells.finite_d16_c68_p0of1.rows.length = true := by
  decide +kernel
