import Direct8.Cells.finite_d16_c56_p1of2.Cert
import Direct8.V2.PrepLit
import Direct8.Cells.Inputs.finited16c56


/-! The prepared data of the part 1 of 2 of the cell `finite_d16_c56` (stage A, the tables of the moment blocks), computed at elaboration; the
kernel compares it with the data that it computes (`LeafP.lean`). -/

set_option maxRecDepth 1000000
namespace Direct8.Cells.finite_d16_c56_p1of2
open Direct8 Direct8.V2 ThomsonCompact.Target

noncomputable def prepLit : Prep :=
  prep% (prepCell Inputs.finited16c56.C c2 1 (false, 1) ((targetCoeffs Inputs.finited16c56.C Inputs.finited16c56.P Inputs.finited16c56.M Inputs.finited16c56.sT Inputs.finited16c56.A).drop 1) Inputs.finited16c56.A cert)

end Direct8.Cells.finite_d16_c56_p1of2
