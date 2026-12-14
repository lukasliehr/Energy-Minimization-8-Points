import ThomsonNegative.Structure.Packed.ListPoly
import Mathlib.Data.Nat.Digits.Lemmas


/-!
# Digit sums in base `2^W`

Facts about `Nat.ofDigits (2^W) L` used by the packed checker: splitting by `take`/`drop` (masks and shifts),
digit-wise `&&&` (via `testBit`), slot-wise floor rounding by one mask and one shift, digit sums by casting out
`2^W - 1`, and the `ones` pattern.
-/

namespace ThomsonNegative.Structure.Packed

def ones (W n : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)
open Nat

theorem ofDigits_eq_horner (b : ℕ) : ∀ L : List ℕ, Nat.ofDigits b L = horner b L
  | [] => rfl
  | d :: L => by simp [Nat.ofDigits_cons, ofDigits_eq_horner b L]














theorem two_pow_gt_one {W : ℕ} (hW : 0 < W) : 1 < 2 ^ W := by
  simpa using Nat.pow_lt_pow_right (by norm_num : 1 < 2) hW




























/-! ## Digit-wise `&&&` -/






























































/-! ## Digit sums by casting out `2^W - 1` -/

















/-! ## The `ones` pattern -/

theorem ofDigits_replicate_one_mul {W : ℕ} :
    ∀ n : ℕ, (2 ^ W - 1) * Nat.ofDigits (2 ^ W) (List.replicate n 1) = 2 ^ (W * n) - 1
  | 0 => by simp
  | n + 1 => by
    have ih := ofDigits_replicate_one_mul (W := W) n
    rw [List.replicate_succ, Nat.ofDigits_cons, Nat.mul_add, mul_one]
    have h1 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
    have e : (2 ^ W - 1) * (2 ^ W * Nat.ofDigits (2 ^ W) (List.replicate n 1)) =
        2 ^ W * (2 ^ (W * n) - 1) := by rw [← ih]; ring
    rw [e, Nat.mul_sub, mul_one, ← pow_add, show W + W * n = W * (n + 1) by ring]
    have h3 : 2 ^ W ≤ 2 ^ (W * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega

theorem ones_eq {W : ℕ} (hW : 0 < W) (n : ℕ) : ones W n = Nat.ofDigits (2 ^ W) (List.replicate n 1) := by
  have hpos : 0 < 2 ^ W - 1 := by have := two_pow_gt_one hW; omega
  show (2 ^ (W * n) - 1) / (2 ^ W - 1) = _
  rw [← ofDigits_replicate_one_mul n, Nat.mul_div_cancel_left _ hpos]








/-! ## Fixed-length digit extraction -/

/-- the first `n` base-`2^W` digits of `x` -/
def digitsN (W n x : ℕ) : List ℕ := (List.range n).map (fun k => x / 2 ^ (W * k) % 2 ^ W)

theorem digitsN_succ (W n x : ℕ) : digitsN W (n + 1) x = x % 2 ^ W :: digitsN W n (x / 2 ^ W) := by
  simp only [digitsN, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, Nat.div_div_eq_div_mul, ← pow_add]
    rw [show W * k.succ = W + W * k by rw [Nat.succ_eq_add_one]; ring]

theorem digitsN_lt (W n x : ℕ) : ∀ d ∈ digitsN W n x, d < 2 ^ W := by
  intro d hd
  simp only [digitsN, List.mem_map] at hd
  obtain ⟨k, _, rfl⟩ := hd
  exact Nat.mod_lt _ (Nat.two_pow_pos W)

theorem length_digitsN (W n x : ℕ) : (digitsN W n x).length = n := by simp [digitsN]



































end ThomsonNegative.Structure.Packed
