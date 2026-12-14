import Direct8.Cells.base_C_00_p1of2.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The conditions of the check of the part 1 of 2 of the cell `base_C_00` that do not depend on the rows. -/
theorem Direct8.Cells.base_C_00_p1of2.leafF :
    checkF Cells.base_C_00_p1of2.c2 Cells.base_C_00_p1of2.cert Cells.base_C_00_p1of2.rows.length = true := by
  decide +kernel
