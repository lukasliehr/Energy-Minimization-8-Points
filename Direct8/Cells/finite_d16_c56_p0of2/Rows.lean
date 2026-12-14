import Direct8.Cells.finite_d16_c56_p0of2.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.finited16c56


/-! The rows of the points of the part 0 of 2 of the cell `finite_d16_c56`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.finite_d16_c56_p0of2
open Direct8 Direct8.V2 ThomsonCompact.Target

/-- the rows of all points -/
noncomputable def rowsAll : List Nat :=
  rows% (rowsEval Inputs.finited16c56.C c2 1 (true, 1) ((targetCoeffs Inputs.finited16c56.C Inputs.finited16c56.P Inputs.finited16c56.M Inputs.finited16c56.sT Inputs.finited16c56.A).drop 1) Inputs.finited16c56.A cert 0 202)

noncomputable def rows0 : List Nat := (rowsAll.drop 0).take 37

noncomputable def rows1 : List Nat := (rowsAll.drop 37).take 37

noncomputable def rows2 : List Nat := (rowsAll.drop 74).take 37

noncomputable def rows3 : List Nat := (rowsAll.drop 111).take 37

noncomputable def rows4 : List Nat := (rowsAll.drop 148).take 37

noncomputable def rows5 : List Nat := (rowsAll.drop 185).take 17

noncomputable def rows : List Nat := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5

end Direct8.Cells.finite_d16_c56_p0of2
