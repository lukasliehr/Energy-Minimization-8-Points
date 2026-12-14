import Direct8.Cells.base_C_00_p1of2.Rows


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The rows of the points 0, …, 99 of the part 1 of 2 of the cell `base_C_00`, by kernel evaluation. -/
theorem Direct8.Cells.base_C_00_p1of2.leafB0 :
    checkB Inputs.baseC00.C Cells.base_C_00_p1of2.c2 1 (false, 1)
      ((targetCoeffsU Inputs.baseC00.C Inputs.baseC00.P Inputs.baseC00.M Inputs.baseC00.sT Inputs.baseC00.A).drop 1) Inputs.baseC00.A Cells.base_C_00_p1of2.cert 0 100 Cells.base_C_00_p1of2.rows0 = true := by
  decide +kernel
