import Direct8.Cells.base_C_07_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.baseC07


/-! The rows of the points of the cell `base_C_07`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.base_C_07_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def rows0 : List Nat :=
  rows% (rowsEval Inputs.baseC07.C c2 0 (false, 0) ((targetCoeffsU Inputs.baseC07.C Inputs.baseC07.P Inputs.baseC07.M Inputs.baseC07.sT Inputs.baseC07.A).drop 1) Inputs.baseC07.A cert 0 100)

noncomputable def rows : List Nat := rows0

end Direct8.Cells.base_C_07_p0of1
