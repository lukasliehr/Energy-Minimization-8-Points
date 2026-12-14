import Direct8.Cells.finite_d14_c23_p0of1.Cert
import Direct8.V2.PrepLit
import Direct8.Cells.Inputs.finited14c23


/-! The prepared data of the cell `finite_d14_c23` (stage A, the tables of the moment blocks), computed at elaboration; the
kernel compares it with the data that it computes (`LeafP.lean`). -/

set_option maxRecDepth 1000000
namespace Direct8.Cells.finite_d14_c23_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def prepLit : Prep :=
  prep% (prepCell Inputs.finited14c23.C c2 0 (false, 0) ((targetCoeffsU Inputs.finited14c23.C Inputs.finited14c23.P Inputs.finited14c23.M Inputs.finited14c23.sT Inputs.finited14c23.A).drop 1) Inputs.finited14c23.A cert)

end Direct8.Cells.finite_d14_c23_p0of1
