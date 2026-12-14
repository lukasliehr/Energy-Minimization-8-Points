import Direct8.Cells.finite_d16_c68_p0of1.Prep


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The prepared data of the cell `finite_d16_c68`, by kernel evaluation. -/
theorem Direct8.Cells.finite_d16_c68_p0of1.leafP :
    prepCell Inputs.finited16c68.C Cells.finite_d16_c68_p0of1.c2 0 (false, 0)
      ((targetCoeffs Inputs.finited16c68.C Inputs.finited16c68.P Inputs.finited16c68.M Inputs.finited16c68.sT Inputs.finited16c68.A).drop 1) Inputs.finited16c68.A Cells.finite_d16_c68_p0of1.cert =
      Cells.finite_d16_c68_p0of1.prepLit := by
  decide +kernel
