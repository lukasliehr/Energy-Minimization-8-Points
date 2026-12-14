import Direct8.Cells.extension_d16_c84_h2_p0of1.Prep


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The prepared data of the cell `extension_d16_c84_h2`, by kernel evaluation. -/
theorem Direct8.Cells.extension_d16_c84_h2_p0of1.leafP :
    prepCell Inputs.extensiond16c84h2.C Cells.extension_d16_c84_h2_p0of1.c2 0 (false, 0)
      ((targetCoeffs Inputs.extensiond16c84h2.C Inputs.extensiond16c84h2.P Inputs.extensiond16c84h2.M Inputs.extensiond16c84h2.sT Inputs.extensiond16c84h2.A).drop 1) Inputs.extensiond16c84h2.A Cells.extension_d16_c84_h2_p0of1.cert =
      Cells.extension_d16_c84_h2_p0of1.prepLit := by
  decide +kernel
