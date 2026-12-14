import Direct8.Cells.base_B_04_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.baseB04


/-! The rows of the points of the cell `base_B_04`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.base_B_04_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def rows0 : List Nat :=
  rows% (rowsEval Inputs.baseB04.C c2 0 (false, 0) ((targetCoeffsU Inputs.baseB04.C Inputs.baseB04.P Inputs.baseB04.M Inputs.baseB04.sT Inputs.baseB04.A).drop 1) Inputs.baseB04.A cert 0 100)

noncomputable def rows : List Nat := rows0

end Direct8.Cells.base_B_04_p0of1
