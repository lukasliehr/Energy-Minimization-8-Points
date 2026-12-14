import Lean.Elab.Term


/-!
# Lists of natural numbers from a string

`nats% "5 1,2"` is the list `[5, 2^64 + 2]`: numbers are separated by blanks and given by their limbs of 64
bits in decimal, most significant first, separated by commas. `natss% "…;…"` is a list of such lists. The terms
are lists of raw literals.

The elaborator of numerals costs about a microsecond for every hexadecimal digit, which is several seconds for
the data of one cell; here the limbs are read by `String.toNat?`. The elaborators only build ordinary terms; the
kernel checks the definitions that contain them as it checks any other definition.
-/

namespace Direct8.V2
open Lean Elab Term Meta

def limbsToNat (s : String) : Nat := (s.splitOn ",").foldl (fun acc l => (acc <<< 64) ||| (l.toNat?.getD 0)) 0

def parseNats (s : String) : List Nat := if s.isEmpty then [] else (s.splitOn " ").map limbsToNat

def natListExpr (ns : List Nat) : MetaM Expr := mkListLit (mkConst ``Nat) (ns.map mkRawNatLit)

syntax (name := natsStx) "nats% " str : term
syntax (name := natssStx) "natss% " str : term

@[term_elab natsStx] def elabNats : TermElab := fun stx _ => do
  match stx[1].isStrLit? with
  | some s => natListExpr (parseNats s)
  | none => throwUnsupportedSyntax

@[term_elab natssStx] def elabNatss : TermElab := fun stx _ => do
  match stx[1].isStrLit? with
  | some s =>
    let rows ← (if s.isEmpty then [] else s.splitOn ";").mapM (fun r => natListExpr (parseNats r))
    mkListLit (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) rows
  | none => throwUnsupportedSyntax

def parseNatss (s : String) : List (List Nat) := if s.isEmpty then [] else (s.splitOn ";").map parseNats

/-- `natss_def name "…"` is the definition `name : List (List Nat) := natss% "…"`. The kernel sees the list of
literals. The code generator would need seconds for such a list (most of the time of the data file of a cell);
it gets `parseNatss "…"` instead (`implemented_by`), which is evaluated only where an elaborator evaluates the data
(`rows%`, `prep%`), and what these elaborators produce is checked by the kernel against the list of literals. -/
syntax (name := natssDef) "natss_def " ident str : command

macro_rules
  | `(natss_def $n:ident $s:str) => do
    let impl := mkIdent (n.getId.appendAfter "Impl")
    `(def $impl : List (List Nat) := Direct8.V2.parseNatss $s
      @[implemented_by $impl] def $n : List (List Nat) := natss% $s)

end Direct8.V2
