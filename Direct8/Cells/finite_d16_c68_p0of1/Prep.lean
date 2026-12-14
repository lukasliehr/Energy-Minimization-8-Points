import Direct8.Cells.finite_d16_c68_p0of1.Cert
import Direct8.V2.PrepLit
import Direct8.Cells.Inputs.finited16c68


/-! The prepared data of the cell `finite_d16_c68` (stage A, the tables of the moment blocks), computed at elaboration; the
kernel compares it with the data that it computes (`LeafP.lean`). -/

set_option maxRecDepth 1000000
namespace Direct8.Cells.finite_d16_c68_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def prepLit : Prep :=
  prep% (prepCell Inputs.finited16c68.C c2 0 (false, 0) ((targetCoeffs Inputs.finited16c68.C Inputs.finited16c68.P Inputs.finited16c68.M Inputs.finited16c68.sT Inputs.finited16c68.A).drop 1) Inputs.finited16c68.A cert)

end Direct8.Cells.finite_d16_c68_p0of1
