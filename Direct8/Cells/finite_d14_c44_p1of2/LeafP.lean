import Direct8.Cells.finite_d14_c44_p1of2.Prep


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The prepared data of the part 1 of 2 of the cell `finite_d14_c44`, by kernel evaluation. -/
theorem Direct8.Cells.finite_d14_c44_p1of2.leafP :
    prepCell Inputs.finited14c44.C Cells.finite_d14_c44_p1of2.c2 1 (false, 1)
      ((targetCoeffsU Inputs.finited14c44.C Inputs.finited14c44.P Inputs.finited14c44.M Inputs.finited14c44.sT Inputs.finited14c44.A).drop 1) Inputs.finited14c44.A Cells.finite_d14_c44_p1of2.cert =
      Cells.finite_d14_c44_p1of2.prepLit := by
  decide +kernel
