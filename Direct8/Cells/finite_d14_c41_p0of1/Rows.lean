import Direct8.Cells.finite_d14_c41_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.finited14c41


/-! The rows of the points of the cell `finite_d14_c41`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.finite_d14_c41_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

/-- the rows of all points -/
noncomputable def rowsAll : List Nat :=
  rows% (rowsEval Inputs.finited14c41.C c2 0 (false, 0) ((targetCoeffsU Inputs.finited14c41.C Inputs.finited14c41.P Inputs.finited14c41.M Inputs.finited14c41.sT Inputs.finited14c41.A).drop 1) Inputs.finited14c41.A cert 0 145)

noncomputable def rows0 : List Nat := (rowsAll.drop 0).take 112

noncomputable def rows1 : List Nat := (rowsAll.drop 112).take 33

noncomputable def rows : List Nat := rows0 ++ rows1

end Direct8.Cells.finite_d14_c41_p0of1
