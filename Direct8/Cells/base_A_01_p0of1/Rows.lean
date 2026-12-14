import Direct8.Cells.base_A_01_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.baseA01


/-! The rows of the points of the cell `base_A_01`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.base_A_01_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def rows0 : List Nat :=
  rows% (rowsEval Inputs.baseA01.C c2 0 (false, 0) ((targetCoeffsU Inputs.baseA01.C Inputs.baseA01.P Inputs.baseA01.M Inputs.baseA01.sT Inputs.baseA01.A).drop 1) Inputs.baseA01.A cert 0 100)

noncomputable def rows : List Nat := rows0

end Direct8.Cells.base_A_01_p0of1
