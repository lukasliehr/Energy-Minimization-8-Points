import Direct8.Cells.extension_d16_c84_h2_p0of1.Cert
import Direct8.V2.PrepLit
import Direct8.Cells.Inputs.extensiond16c84h2


/-! The prepared data of the cell `extension_d16_c84_h2` (stage A, the tables of the moment blocks), computed at elaboration; the
kernel compares it with the data that it computes (`LeafP.lean`). -/

set_option maxRecDepth 1000000
namespace Direct8.Cells.extension_d16_c84_h2_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def prepLit : Prep :=
  prep% (prepCell Inputs.extensiond16c84h2.C c2 0 (false, 0) ((targetCoeffs Inputs.extensiond16c84h2.C Inputs.extensiond16c84h2.P Inputs.extensiond16c84h2.M Inputs.extensiond16c84h2.sT Inputs.extensiond16c84h2.A).drop 1) Inputs.extensiond16c84h2.A cert)

end Direct8.Cells.extension_d16_c84_h2_p0of1
