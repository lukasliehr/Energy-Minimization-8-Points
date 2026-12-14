import Direct8.Cells.base_B_30_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.baseB30


/-! The rows of the points of the cell `base_B_30`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.base_B_30_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def rows0 : List Nat :=
  rows% (rowsEval Inputs.baseB30.C c2 0 (false, 0) ((targetCoeffsU Inputs.baseB30.C Inputs.baseB30.P Inputs.baseB30.M Inputs.baseB30.sT Inputs.baseB30.A).drop 1) Inputs.baseB30.A cert 0 100)

noncomputable def rows : List Nat := rows0

end Direct8.Cells.base_B_30_p0of1
