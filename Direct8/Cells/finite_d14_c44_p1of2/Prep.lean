import Direct8.Cells.finite_d14_c44_p1of2.Cert
import Direct8.V2.PrepLit
import Direct8.Cells.Inputs.finited14c44


/-! The prepared data of the part 1 of 2 of the cell `finite_d14_c44` (stage A, the tables of the moment blocks), computed at elaboration; the
kernel compares it with the data that it computes (`LeafP.lean`). -/

set_option maxRecDepth 1000000
namespace Direct8.Cells.finite_d14_c44_p1of2
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def prepLit : Prep :=
  prep% (prepCell Inputs.finited14c44.C c2 1 (false, 1) ((targetCoeffsU Inputs.finited14c44.C Inputs.finited14c44.P Inputs.finited14c44.M Inputs.finited14c44.sT Inputs.finited14c44.A).drop 1) Inputs.finited14c44.A cert)

end Direct8.Cells.finite_d14_c44_p1of2
