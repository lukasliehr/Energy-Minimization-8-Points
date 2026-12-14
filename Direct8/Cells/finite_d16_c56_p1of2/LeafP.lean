import Direct8.Cells.finite_d16_c56_p1of2.Prep


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The prepared data of the part 1 of 2 of the cell `finite_d16_c56`, by kernel evaluation. -/
theorem Direct8.Cells.finite_d16_c56_p1of2.leafP :
    prepCell Inputs.finited16c56.C Cells.finite_d16_c56_p1of2.c2 1 (false, 1)
      ((targetCoeffs Inputs.finited16c56.C Inputs.finited16c56.P Inputs.finited16c56.M Inputs.finited16c56.sT Inputs.finited16c56.A).drop 1) Inputs.finited16c56.A Cells.finite_d16_c56_p1of2.cert =
      Cells.finite_d16_c56_p1of2.prepLit := by
  decide +kernel
