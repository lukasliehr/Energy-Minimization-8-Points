import Direct8.Cells.base_B_11_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.baseB11


/-! The rows of the points of the cell `base_B_11`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.base_B_11_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def rows0 : List Nat :=
  rows% (rowsEval Inputs.baseB11.C c2 0 (false, 0) ((targetCoeffsU Inputs.baseB11.C Inputs.baseB11.P Inputs.baseB11.M Inputs.baseB11.sT Inputs.baseB11.A).drop 1) Inputs.baseB11.A cert 0 100)

noncomputable def rows : List Nat := rows0

end Direct8.Cells.base_B_11_p0of1
