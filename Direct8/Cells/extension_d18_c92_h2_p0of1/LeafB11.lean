import Direct8.Cells.extension_d18_c92_h2_p0of1.Prep
import Direct8.Cells.extension_d18_c92_h2_p0of1.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 220, …, 239 of the cell `extension_d18_c92_h2`, by kernel evaluation from the prepared data. -/
theorem Direct8.Cells.extension_d18_c92_h2_p0of1.leafB11 :
    checkBP Cells.extension_d18_c92_h2_p0of1.prepLit Cells.extension_d18_c92_h2_p0of1.cert 220 20 Cells.extension_d18_c92_h2_p0of1.rows11 = true := by
  decide +kernel
