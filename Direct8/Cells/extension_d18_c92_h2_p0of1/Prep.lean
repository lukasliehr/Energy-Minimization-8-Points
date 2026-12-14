import Direct8.Cells.extension_d18_c92_h2_p0of1.Cert
import Direct8.V2.PrepLit
import Direct8.Cells.Inputs.extensiond18c92h2


/-! The prepared data of the cell `extension_d18_c92_h2` (stage A, the tables of the moment blocks), computed at elaboration; the
kernel compares it with the data that it computes (`LeafP.lean`). -/

set_option maxRecDepth 1000000
namespace Direct8.Cells.extension_d18_c92_h2_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def prepLit : Prep :=
  prep% (prepCell Inputs.extensiond18c92h2.C c2 0 (false, 0) ((targetCoeffs Inputs.extensiond18c92h2.C Inputs.extensiond18c92h2.P Inputs.extensiond18c92h2.M Inputs.extensiond18c92h2.sT Inputs.extensiond18c92h2.A).drop 1) Inputs.extensiond18c92h2.A cert)

end Direct8.Cells.extension_d18_c92_h2_p0of1
