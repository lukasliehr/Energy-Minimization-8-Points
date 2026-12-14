import Direct8.Cells.extension_d18_c92_h2_p0of1.Prep


set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Direct8 Direct8.V2 ThomsonCompact.Target in
/-- The prepared data of the cell `extension_d18_c92_h2`, by kernel evaluation. -/
theorem Direct8.Cells.extension_d18_c92_h2_p0of1.leafP :
    prepCell Inputs.extensiond18c92h2.C Cells.extension_d18_c92_h2_p0of1.c2 0 (false, 0)
      ((targetCoeffs Inputs.extensiond18c92h2.C Inputs.extensiond18c92h2.P Inputs.extensiond18c92h2.M Inputs.extensiond18c92h2.sT Inputs.extensiond18c92h2.A).drop 1) Inputs.extensiond18c92h2.A Cells.extension_d18_c92_h2_p0of1.cert =
      Cells.extension_d18_c92_h2_p0of1.prepLit := by
  decide +kernel
