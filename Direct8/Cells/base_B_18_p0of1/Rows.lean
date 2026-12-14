import Direct8.Cells.base_B_18_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.baseB18


/-! The rows of the points of the cell `base_B_18`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.base_B_18_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def rows0 : List Nat :=
  rows% (rowsEval Inputs.baseB18.C c2 0 (false, 0) ((targetCoeffsU Inputs.baseB18.C Inputs.baseB18.P Inputs.baseB18.M Inputs.baseB18.sT Inputs.baseB18.A).drop 1) Inputs.baseB18.A cert 0 100)

noncomputable def rows : List Nat := rows0

end Direct8.Cells.base_B_18_p0of1
