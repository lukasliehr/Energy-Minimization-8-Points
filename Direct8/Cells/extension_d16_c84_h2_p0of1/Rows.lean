import Direct8.Cells.extension_d16_c84_h2_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.extensiond16c84h2


/-! The rows of the points of the cell `extension_d16_c84_h2`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.extension_d16_c84_h2_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

/-- the rows of all points -/
noncomputable def rowsAll : List Nat :=
  rows% (rowsEval Inputs.extensiond16c84h2.C c2 0 (false, 0) ((targetCoeffs Inputs.extensiond16c84h2.C Inputs.extensiond16c84h2.P Inputs.extensiond16c84h2.M Inputs.extensiond16c84h2.sT Inputs.extensiond16c84h2.A).drop 1) Inputs.extensiond16c84h2.A cert 0 202)

noncomputable def rows0 : List Nat := (rowsAll.drop 0).take 40

noncomputable def rows1 : List Nat := (rowsAll.drop 40).take 40

noncomputable def rows2 : List Nat := (rowsAll.drop 80).take 40

noncomputable def rows3 : List Nat := (rowsAll.drop 120).take 40

noncomputable def rows4 : List Nat := (rowsAll.drop 160).take 40

noncomputable def rows5 : List Nat := (rowsAll.drop 200).take 2

noncomputable def rows : List Nat := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5

end Direct8.Cells.extension_d16_c84_h2_p0of1
