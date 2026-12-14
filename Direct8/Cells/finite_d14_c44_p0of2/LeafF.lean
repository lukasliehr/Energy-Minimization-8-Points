import Direct8.Cells.finite_d14_c44_p0of2.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The conditions of the check of the part 0 of 2 of the cell `finite_d14_c44` that do not depend on the rows. -/
theorem Direct8.Cells.finite_d14_c44_p0of2.leafF :
    checkF Cells.finite_d14_c44_p0of2.c2 Cells.finite_d14_c44_p0of2.cert Cells.finite_d14_c44_p0of2.rows.length = true := by
  decide +kernel
