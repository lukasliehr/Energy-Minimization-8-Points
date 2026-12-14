import Direct8.Cells.finite_d16_c68_p0of1.Prep
import Direct8.Cells.finite_d16_c68_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 75, …, 99 of the cell `finite_d16_c68`, by kernel evaluation from the prepared data. -/
theorem Direct8.Cells.finite_d16_c68_p0of1.leafB3 :
    checkBP Cells.finite_d16_c68_p0of1.prepLit Cells.finite_d16_c68_p0of1.cert 75 25 Cells.finite_d16_c68_p0of1.rows3 = true := by
  decide +kernel
