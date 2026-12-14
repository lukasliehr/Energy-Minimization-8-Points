import Direct8.Cells.finite_d14_c29_p0of1.Prep
import Direct8.Cells.finite_d14_c29_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 94 of the cell `finite_d14_c29`, by kernel evaluation from the prepared data. -/
theorem Direct8.Cells.finite_d14_c29_p0of1.leafB0 :
    checkBP Cells.finite_d14_c29_p0of1.prepLit Cells.finite_d14_c29_p0of1.cert 0 95 Cells.finite_d14_c29_p0of1.rows0 = true := by
  decide +kernel
