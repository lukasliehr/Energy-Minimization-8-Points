import Direct8.Cells.finite_d16_c56_p1of2.Prep
import Direct8.Cells.finite_d16_c56_p1of2.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 160, …, 199 of the part 1 of 2 of the cell `finite_d16_c56`, by kernel evaluation from the prepared data. -/
theorem Direct8.Cells.finite_d16_c56_p1of2.leafB4 :
    checkBP Cells.finite_d16_c56_p1of2.prepLit Cells.finite_d16_c56_p1of2.cert 160 40 Cells.finite_d16_c56_p1of2.rows4 = true := by
  decide +kernel
