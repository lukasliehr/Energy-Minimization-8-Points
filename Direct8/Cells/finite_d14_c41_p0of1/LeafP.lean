import Direct8.Cells.finite_d14_c41_p0of1.Prep


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The prepared data of the cell `finite_d14_c41`, by kernel evaluation. -/
theorem Direct8.Cells.finite_d14_c41_p0of1.leafP :
    prepCell Inputs.finited14c41.C Cells.finite_d14_c41_p0of1.c2 0 (false, 0)
      ((targetCoeffsU Inputs.finited14c41.C Inputs.finited14c41.P Inputs.finited14c41.M Inputs.finited14c41.sT Inputs.finited14c41.A).drop 1) Inputs.finited14c41.A Cells.finite_d14_c41_p0of1.cert =
      Cells.finite_d14_c41_p0of1.prepLit := by
  decide +kernel
