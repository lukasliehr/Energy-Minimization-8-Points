import Direct8.Cells.extension_d18_c92_h2_p0of1.Cert
import Direct8.V2.RowsLit
import Direct8.Cells.Inputs.extensiond18c92h2


/-! The rows of the points of the cell `extension_d18_c92_h2`, computed at elaboration; the kernel compares them with the rows that it
computes (`LeafB*.lean`). -/

set_option maxRecDepth 100000
namespace Direct8.Cells.extension_d18_c92_h2_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

/-- the rows of all points -/
noncomputable def rowsAll : List Nat :=
  rows% (rowsEval Inputs.extensiond18c92h2.C c2 0 (false, 0) ((targetCoeffs Inputs.extensiond18c92h2.C Inputs.extensiond18c92h2.P Inputs.extensiond18c92h2.M Inputs.extensiond18c92h2.sT Inputs.extensiond18c92h2.A).drop 1) Inputs.extensiond18c92h2.A cert 0 272)

noncomputable def rows0 : List Nat := (rowsAll.drop 0).take 20

noncomputable def rows1 : List Nat := (rowsAll.drop 20).take 20

noncomputable def rows2 : List Nat := (rowsAll.drop 40).take 20

noncomputable def rows3 : List Nat := (rowsAll.drop 60).take 20

noncomputable def rows4 : List Nat := (rowsAll.drop 80).take 20

noncomputable def rows5 : List Nat := (rowsAll.drop 100).take 20

noncomputable def rows6 : List Nat := (rowsAll.drop 120).take 20

noncomputable def rows7 : List Nat := (rowsAll.drop 140).take 20

noncomputable def rows8 : List Nat := (rowsAll.drop 160).take 20

noncomputable def rows9 : List Nat := (rowsAll.drop 180).take 20

noncomputable def rows10 : List Nat := (rowsAll.drop 200).take 20

noncomputable def rows11 : List Nat := (rowsAll.drop 220).take 20

noncomputable def rows12 : List Nat := (rowsAll.drop 240).take 20

noncomputable def rows13 : List Nat := (rowsAll.drop 260).take 12

noncomputable def rows : List Nat := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13

end Direct8.Cells.extension_d18_c92_h2_p0of1
