import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr


/-!
# Polynomials as coefficient lists (generic semiring)

`addL`, `scaleL`, `convL` follow `LeanSupport/Pilot/BalancedProof.lean` (`add`, `scale`, `conv`), generalized
from `ℤ` to any semiring; `horner t L = Σ Lᵢ tⁱ`. The Kronecker identity `horner_convL` covers both the packed
integer encoding (`t = 2^W`) and real evaluation (`t ∈ [-1,1]`). `Dom a α` is coefficientwise domination
`|aₖ| ≤ αₖ`.
-/

namespace ThomsonNegative.Structure.Packed

universe u
variable {R : Type u}

def addL [Add R] : List R → List R → List R
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

def scaleL [Mul R] (a : R) : List R → List R
  | [] => []
  | x :: xs => (a * x) :: scaleL a xs

def convL [Semiring R] : List R → List R → List R
  | [], _ => []
  | x :: xs, ys => addL (scaleL x ys) (0 :: convL xs ys)

/-- `horner t L = Σ Lᵢ tⁱ` -/
def horner [Semiring R] (t : R) : List R → R
  | [] => 0
  | c :: cs => c + t * horner t cs

section Semiring
variable [Semiring R]

@[simp] theorem horner_nil (t : R) : horner t ([] : List R) = 0 := rfl
@[simp] theorem horner_cons (t c : R) (cs : List R) : horner t (c :: cs) = c + t * horner t cs := rfl



































end Semiring

section CommSemiring
variable [CommSemiring R]

theorem horner_addL (t : R) : ∀ a b : List R, horner t (addL a b) = horner t a + horner t b
  | [], b => by simp [addL]
  | x :: xs, [] => by simp [addL]
  | x :: xs, y :: ys => by simp only [addL, horner_cons, horner_addL t xs ys]; ring

theorem horner_scaleL (t x : R) : ∀ a : List R, horner t (scaleL x a) = x * horner t a
  | [] => by simp [scaleL]
  | y :: ys => by simp only [scaleL, horner_cons, horner_scaleL t x ys]; ring

/-- Kronecker identity (generalizes `BalancedProof.encode_conv`). -/
theorem horner_convL (t : R) : ∀ a b : List R, horner t (convL a b) = horner t a * horner t b
  | [], b => by simp [convL]
  | x :: xs, b => by
    simp only [convL, horner_addL, horner_scaleL, horner_cons, horner_convL t xs b]; ring
















end CommSemiring

section Map
variable {S : Type*} [Semiring R] [Semiring S] (f : R →+* S)

theorem map_addL : ∀ a b : List R, (addL a b).map f = addL (a.map f) (b.map f)
  | [], b => by simp [addL]
  | x :: xs, [] => by simp [addL]
  | x :: xs, y :: ys => by simp [addL, map_addL xs ys]

theorem map_scaleL (x : R) : ∀ a : List R, (scaleL x a).map f = scaleL (f x) (a.map f)
  | [] => by simp [scaleL]
  | y :: ys => by simp [scaleL, map_scaleL x ys]

theorem map_convL : ∀ a b : List R, (convL a b).map f = convL (a.map f) (b.map f)
  | [], b => by simp [convL]
  | x :: xs, b => by simp [convL, map_addL, map_scaleL, map_convL xs b]





end Map

/-! ## Coefficientwise domination -/

/-- `|aₖ| ≤ αₖ` for every index `k` (missing entries count as `0`). -/
def Dom (a : List ℤ) (α : List ℕ) : Prop := ∀ k, |a.getD k 0| ≤ ((α.getD k 0 : ℕ) : ℤ)






























































/-- Real evaluation of an integer coefficient list. -/
noncomputable def evalZ (cs : List ℤ) (t : ℝ) : ℝ := horner t (cs.map (Int.cast : ℤ → ℝ))

theorem evalZ_convL (a b : List ℤ) (t : ℝ) : evalZ (convL a b) t = evalZ a t * evalZ b t := by
  have h := map_convL (Int.castRingHom ℝ) a b
  simp only [evalZ]
  rw [show (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ : ℤ → ℝ) from rfl, h, horner_convL]



























end ThomsonNegative.Structure.Packed
