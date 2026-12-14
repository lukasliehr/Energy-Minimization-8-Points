import Direct8.Cells.finite_d14_c23_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.finited14c23


/-! The rows of the points of the cell `finite_d14_c23`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.finite_d14_c23_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

/-- the rows of all points -/
noncomputable def rowsAll : List Nat :=
  rows% (rowsEval Inputs.finited14c23.C c2 0 (false, 0) ((targetCoeffsU Inputs.finited14c23.C Inputs.finited14c23.P Inputs.finited14c23.M Inputs.finited14c23.sT Inputs.finited14c23.A).drop 1) Inputs.finited14c23.A cert 0 145)

noncomputable def rows0 : List Nat := (rowsAll.drop 0).take 95

noncomputable def rows1 : List Nat := (rowsAll.drop 95).take 50

noncomputable def rows : List Nat := rows0 ++ rows1

end Direct8.Cells.finite_d14_c23_p0of1
