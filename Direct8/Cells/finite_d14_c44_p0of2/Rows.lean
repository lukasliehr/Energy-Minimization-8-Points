import Direct8.Cells.finite_d14_c44_p0of2.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.finited14c44


/-! The rows of the points of the part 0 of 2 of the cell `finite_d14_c44`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.finite_d14_c44_p0of2
open Direct8 Direct8.V2 ThomsonCompact.Target

/-- the rows of all points -/
noncomputable def rowsAll : List Nat :=
  rows% (rowsEval Inputs.finited14c44.C c2 1 (true, 1) ((targetCoeffsU Inputs.finited14c44.C Inputs.finited14c44.P Inputs.finited14c44.M Inputs.finited14c44.sT Inputs.finited14c44.A).drop 1) Inputs.finited14c44.A cert 0 145)

noncomputable def rows0 : List Nat := (rowsAll.drop 0).take 112

noncomputable def rows1 : List Nat := (rowsAll.drop 112).take 33

noncomputable def rows : List Nat := rows0 ++ rows1

end Direct8.Cells.finite_d14_c44_p0of2
