import Direct8.Cells.base_B_24_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.baseB24


/-! The rows of the points of the cell `base_B_24`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.base_B_24_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def rows0 : List Nat :=
  rows% (rowsEval Inputs.baseB24.C c2 0 (false, 0) ((targetCoeffsU Inputs.baseB24.C Inputs.baseB24.P Inputs.baseB24.M Inputs.baseB24.sT Inputs.baseB24.A).drop 1) Inputs.baseB24.A cert 0 100)

noncomputable def rows : List Nat := rows0

end Direct8.Cells.base_B_24_p0of1
