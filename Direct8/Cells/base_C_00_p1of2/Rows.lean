import Direct8.Cells.base_C_00_p1of2.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.baseC00


/-! The rows of the points of the part 1 of 2 of the cell `base_C_00`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.base_C_00_p1of2
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def rows0 : List Nat :=
  rows% (rowsEval Inputs.baseC00.C c2 1 (false, 1) ((targetCoeffsU Inputs.baseC00.C Inputs.baseC00.P Inputs.baseC00.M Inputs.baseC00.sT Inputs.baseC00.A).drop 1) Inputs.baseC00.A cert 0 100)

noncomputable def rows : List Nat := rows0

end Direct8.Cells.base_C_00_p1of2
