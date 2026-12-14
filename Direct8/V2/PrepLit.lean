import Lean.Elab.SyntheticMVars
import Lean.Meta.Eval
import Direct8.V2.PrepEq
import Direct8.V2.NatLit


/-!
# The prepared data of a cell from a computation

`prep% t` is the literal of the value of the closed term `t : Prep`, computed by the compiled code at elaboration
time (the numbers are raw literals). The elaborator only builds an ordinary term; the statement that it is the
prepared data of the cell is checked by the kernel, which evaluates `prepCell` and compares.
-/

namespace Direct8.V2
open Lean Elab Term Meta

/-- natural numbers as raw literals -/
local instance : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩

deriving instance ToExpr for Shp
deriving instance ToExpr for PairE
deriving instance ToExpr for SB
deriving instance ToExpr for Prep

unsafe def evalPrepUnsafe (e : Expr) : TermElabM Prep :=
  evalExpr Prep (mkConst ``Direct8.V2.Prep) e

@[implemented_by evalPrepUnsafe]
opaque evalPrep (e : Expr) : TermElabM Prep

syntax (name := prepStx) "prep% " term : term

@[term_elab prepStx] def elabPrep : TermElab := fun stx _ => do
  let e ← elabTermEnsuringType stx[1] (some (mkConst ``Direct8.V2.Prep))
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  return toExpr (← evalPrep e)

end Direct8.V2
