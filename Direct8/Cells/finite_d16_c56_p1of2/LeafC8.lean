import Direct8.Cells.finite_d16_c56_p1of2.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows 176, …, 197 of the test of the part 1 of 2 of the cell `finite_d16_c56`, by kernel evaluation. -/
theorem Direct8.Cells.finite_d16_c56_p1of2.leafC8 :
    checkC Cells.finite_d16_c56_p1of2.c2 Cells.finite_d16_c56_p1of2.cert Cells.finite_d16_c56_p1of2.rows 176 22 = true := by
  decide +kernel
