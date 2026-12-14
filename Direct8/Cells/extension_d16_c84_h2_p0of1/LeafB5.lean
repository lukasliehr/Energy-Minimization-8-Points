import Direct8.Cells.extension_d16_c84_h2_p0of1.Prep
import Direct8.Cells.extension_d16_c84_h2_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 200, …, 201 of the cell `extension_d16_c84_h2`, by kernel evaluation from the prepared data. -/
theorem Direct8.Cells.extension_d16_c84_h2_p0of1.leafB5 :
    checkBP Cells.extension_d16_c84_h2_p0of1.prepLit Cells.extension_d16_c84_h2_p0of1.cert 200 2 Cells.extension_d16_c84_h2_p0of1.rows5 = true := by
  decide +kernel
