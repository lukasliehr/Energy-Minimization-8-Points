import Direct8.Cells.finite_d14_c29_p0of1.Cert
import Direct8.V2.PrepLit
import Direct8.Cells.Inputs.finited14c29


/-! The prepared data of the cell `finite_d14_c29` (stage A, the tables of the moment blocks), computed at elaboration; the
kernel compares it with the data that it computes (`LeafP.lean`). -/

set_option maxRecDepth 1000000
namespace Direct8.Cells.finite_d14_c29_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def prepLit : Prep :=
  prep% (prepCell Inputs.finited14c29.C c2 0 (false, 0) ((targetCoeffsU Inputs.finited14c29.C Inputs.finited14c29.P Inputs.finited14c29.M Inputs.finited14c29.sT Inputs.finited14c29.A).drop 1) Inputs.finited14c29.A cert)

end Direct8.Cells.finite_d14_c29_p0of1
