import Direct8.Cells.finite_d14_c44_p0of2.Prep
import Direct8.Cells.finite_d14_c44_p0of2.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 112, …, 144 of the part 0 of 2 of the cell `finite_d14_c44`, by kernel evaluation from the prepared data. -/
theorem Direct8.Cells.finite_d14_c44_p0of2.leafB1 :
    checkBP Cells.finite_d14_c44_p0of2.prepLit Cells.finite_d14_c44_p0of2.cert 112 33 Cells.finite_d14_c44_p0of2.rows1 = true := by
  decide +kernel
