import Direct8.Cells.finite_d14_c41_p0of1.Prep
import Direct8.Cells.finite_d14_c41_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 112, …, 144 of the cell `finite_d14_c41`, by kernel evaluation from the prepared data. -/
theorem Direct8.Cells.finite_d14_c41_p0of1.leafB1 :
    checkBP Cells.finite_d14_c41_p0of1.prepLit Cells.finite_d14_c41_p0of1.cert 112 33 Cells.finite_d14_c41_p0of1.rows1 = true := by
  decide +kernel
