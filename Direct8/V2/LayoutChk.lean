import Direct8.V2.LayoutTab


/-!
# Version 2: the check of the layout of the scalar blocks (kernel code)

The scalar blocks of the certificate are the scalar blocks of the Lean proof with positive dimension, in their
order. `layoutOk` checks, for each of them: its kind (weight, components, parity, family), that the tags of its
free rows are the free features of the block (`freeTab`), that the pivot features of its family (`famTab`) are
rows of the block, and that the free rows and these pivot rows are all rows, each once.
-/

set_option autoImplicit false

namespace Direct8.V2
open Direct8

/-- (weight kind, two components, parity, family) of the scalar block with the index `bi` -/
def blockKind : Nat → Nat × Bool × Bool × Nat
  | 0 => (0, false, false, 0)
  | 1 => (0, false, false, 1)
  | 2 => (0, true, false, 2)
  | 3 => (1, false, true, 3)
  | 4 => (1, false, true, 4)
  | 5 => (2, false, false, 0)
  | 6 => (2, false, false, 1)
  | _ => (2, true, false, 2)

def beqB (a b : Bool) : Bool := cond a b (cond b false true)

/-- the index of a feature in a list (the length of the list if it is not there) -/
def ftIdx : List Ft → Ft → Nat
  | [], _ => 0
  | t :: ts, f => cond (ftEq t f) 0 (Nat.succ (ftIdx ts f))

def ftListEq : List Ft → List Ft → Bool
  | [], [] => true
  | a :: as, b :: bs => ftEq a b && ftListEq as bs
  | _, _ => false

/-- all `i < n` are in the list -/
def coversRange (l : List Nat) : Nat → Bool
  | 0 => true
  | n + 1 => natMem n l && coversRange l n

/-- the rows of the pivot features of a family among the rows of a block -/
def pivRowsOf (S : SSpec) (F : Fam2) : List Nat := (groupTags F.groups).map (ftIdx (groupTags S.groups))

/-- the tags of a list of rows of a block -/
def tagsAt (S : SSpec) (rows : List Nat) : List Ft := rows.map (fun m => (groupTags S.groups).getD m ⟨0, 0, 0, 0⟩)

/-- the layout of the scalar block with the index `bi` and the free features `free` -/
def layOne (bi : Nat) (free : List Ft) (S : SSpec) (F : Fam2) : Bool :=
  Nat.beq S.wk (blockKind bi).1 && beqB S.third (blockKind bi).2.1 && beqB S.par (blockKind bi).2.2.1 &&
    Nat.beq S.fam (blockKind bi).2.2.2 &&
    ftListEq (tagsAt S S.free) free && ftListEq (tagsAt S (pivRowsOf S F)) (famTab S.fam) &&
    ftListEq (groupTags F.groups) (famTab S.fam) &&
    Nat.beq (Nat.add S.free.length (pivRowsOf S F).length) (groupTags S.groups).length &&
    coversRange (S.free ++ pivRowsOf S F) (groupTags S.groups).length

/-- the scalar blocks `bi, bi + 1, …` (at most `n` of them) with positive dimension are the given blocks -/
def layGo (d : Nat) (fams : List Fam2) : Nat → Nat → List SSpec → Bool
  | 0, _, ss => ss.isEmpty
  | n + 1, bi, ss =>
    match freeTab d bi with
    | [] => layGo d fams n (bi + 1) ss
    | f :: fr =>
      match ss with
      | [] => false
      | S :: rest => layOne bi (f :: fr) S (fams.getD S.fam ⟨false, [], [], []⟩) && layGo d fams n (bi + 1) rest

def layoutOk (cert : Cert2) : Bool := layGo cert.d cert.fams 8 0 cert.ss

end Direct8.V2
