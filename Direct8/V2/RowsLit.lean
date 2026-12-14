import Lean.Elab.SyntheticMVars
import Lean.Meta.Eval
import Direct8.V2.NatLit


/-!
# Lists of natural numbers from a computation

`rows% t` is the list of the raw literals of the value of the closed term `t : List Nat`, computed by the compiled
code at elaboration time. The elaborator only builds an ordinary term; a statement about it is checked by the
kernel as any other statement (the checker compares the rows that it computes with these literals).
-/

namespace Direct8.V2
open Lean Elab Term Meta

unsafe def evalNatListUnsafe (e : Expr) : TermElabM (List Nat) :=
  evalExpr (List Nat) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) e

@[implemented_by evalNatListUnsafe]
opaque evalNatList (e : Expr) : TermElabM (List Nat)

syntax (name := rowsStx) "rows% " term : term

@[term_elab rowsStx] def elabRows : TermElab := fun stx _ => do
  let ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let e ← elabTermEnsuringType stx[1] (some ty)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  natListExpr (← evalNatList e)

end Direct8.V2
