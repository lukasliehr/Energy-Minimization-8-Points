import Direct8.Cells.finite_d16_c68_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.finited16c68


/-! The rows of the points of the cell `finite_d16_c68`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.finite_d16_c68_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

/-- the rows of all points -/
noncomputable def rowsAll : List Nat :=
  rows% (rowsEval Inputs.finited16c68.C c2 0 (false, 0) ((targetCoeffs Inputs.finited16c68.C Inputs.finited16c68.P Inputs.finited16c68.M Inputs.finited16c68.sT Inputs.finited16c68.A).drop 1) Inputs.finited16c68.A cert 0 202)

noncomputable def rows0 : List Nat := (rowsAll.drop 0).take 25

noncomputable def rows1 : List Nat := (rowsAll.drop 25).take 25

noncomputable def rows2 : List Nat := (rowsAll.drop 50).take 25

noncomputable def rows3 : List Nat := (rowsAll.drop 75).take 25

noncomputable def rows4 : List Nat := (rowsAll.drop 100).take 25

noncomputable def rows5 : List Nat := (rowsAll.drop 125).take 25

noncomputable def rows6 : List Nat := (rowsAll.drop 150).take 25

noncomputable def rows7 : List Nat := (rowsAll.drop 175).take 25

noncomputable def rows8 : List Nat := (rowsAll.drop 200).take 2

noncomputable def rows : List Nat := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8

end Direct8.Cells.finite_d16_c68_p0of1
