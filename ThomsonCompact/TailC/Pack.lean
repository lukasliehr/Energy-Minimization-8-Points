import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise


/-!
# TailC.Pack: sums of products of polynomials with four coefficients, for the kernel

The tables of the tail proof are numbers of the field `ℚ(√2, z)` (`z = packingZHeight`), which has degree 4. The
kernel is slow on such numbers when they are tuples of rationals or of integers: a product is about 500 steps of
the kernel. Here a number is a polynomial with four coefficients (in the generator `G = 7 z`, see
`N_radical_pack.lean`), and the polynomial is one natural number: its value at `T = 2^128`. A product of two
polynomials is then one multiplication of natural numbers, which the kernel does with GMP. A sum of products is
accumulated without reduction (seven coefficients), and the coefficients are read off once, at the end.

* an entry is a pair `(p, n)` of natural numbers: the polynomial with the coefficients `dig p i - dig n i`, `i < 4`;
* `okN`: the four digits of a number are below `B = 2^36` and there is no other digit (one `land`);
* `dot3F f n`: `Σ_(i < n) (f i).1 * (f i).2.1 * (f i).2.2` (products of three entries; a product of two has the
  entry `1` as its third factor), positive and negative parts apart, with the flag that all entries are in range;
* `dot3F_digits`: if the flag is set and `n ≤ 4096`, the digits of the result are the coefficients of the sum of
  the products of the polynomials (no carry: `4096 · 48 · B³ < T`).
-/

namespace ThomsonCompact.TailC.PK
open Finset

/-- the base, `2^128` -/
def T : ℕ := 340282366920938463463374607431768211456
/-- the bound of the digits of an entry, `2^36` -/
def B : ℕ := 68719476736
/-- the mask of four digits below `B` -/
def M4 : ℕ := 2707685248125456255110650622489951139044959139399056929104704818550943389956307545259579043008365661565959780335588800374767615

theorem T_eq : T = 2 ^ 128 := by norm_num [T]
theorem B_eq : B = 2 ^ 36 := by norm_num [B]
theorem M4_eq : M4 = (B - 1) + T * ((B - 1) + T * ((B - 1) + T * (B - 1))) := by norm_num [M4, B, T]
theorem B_lt_T : B < T := by norm_num [B, T]
theorem T_pos : 0 < T := by norm_num [T]

/-- an entry: positive and negative part -/
abbrev PN := ℕ × ℕ

/-- the four digits of the number are below `B`, and it has no other digit -/
def okN (n : ℕ) : Bool := Nat.beq (Nat.land n M4) n

/-- the digit `m` in base `T` -/
def dig (N m : ℕ) : ℕ := Nat.mod (Nat.div N (Nat.pow T m)) T

theorem dig_def (N m : ℕ) : dig N m = N / T ^ m % T := rfl

/-- one more product of three entries -/
def step3 (p : PN × PN × PN) (r : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  match p, r with
  | ((xp, xn), (yp, yn), (zp, zn)), (P, N, ok) =>
    (Nat.add (Nat.add P (Nat.mul (Nat.add (Nat.mul xp yp) (Nat.mul xn yn)) zp))
        (Nat.mul (Nat.add (Nat.mul xp yn) (Nat.mul xn yp)) zn),
     Nat.add (Nat.add N (Nat.mul (Nat.add (Nat.mul xp yp) (Nat.mul xn yn)) zn))
        (Nat.mul (Nat.add (Nat.mul xp yn) (Nat.mul xn yp)) zp),
     and (and (and (and (and (and ok (okN xp)) (okN xn)) (okN yp)) (okN yn)) (okN zp)) (okN zn))

/-- `Σ_(i < n) (f i).1 * (f i).2.1 * (f i).2.2`: the positive part, the negative part, and the flag that all entries
are in range -/
noncomputable def dot3F (f : ℕ → PN × PN × PN) : ℕ → ℕ × ℕ × Bool :=
  @Nat.rec (fun _ => ℕ × ℕ × Bool) (0, 0, true) (fun i ih => step3 (f i) ih)

theorem dot3F_zero (f : ℕ → PN × PN × PN) : dot3F f 0 = (0, 0, true) := rfl
theorem dot3F_succ (f : ℕ → PN × PN × PN) (n : ℕ) : dot3F f (n + 1) = step3 (f n) (dot3F f n) := rfl

/-! ## Digits -/

theorem dig_zero {a : ℕ} (r : ℕ) (ha : a < T) : dig (a + T * r) 0 = a := by
  rw [dig_def, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem dig_succ {a : ℕ} (r k : ℕ) (ha : a < T) : dig (a + T * r) (k + 1) = dig r k := by
  rw [dig_def, dig_def, pow_succ, Nat.mul_comm (T ^ k) T, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ T_pos, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem dig_lt {a : ℕ} (ha : a < T) : dig a 0 = a := by
  have := dig_zero 0 ha
  simpa using this

theorem land_split {s : ℕ} (a c x y : ℕ) (ha : a < 2 ^ s) (hc : c < 2 ^ s) :
    (a + 2 ^ s * x) &&& (c + 2 ^ s * y) = (a &&& c) + 2 ^ s * (x &&& y) := by
  have hac : a &&& c < 2 ^ s := lt_of_le_of_lt Nat.and_le_left ha
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.add_comm a, Nat.add_comm c, Nat.add_comm (a &&& c),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ hac]
  split_ifs
  · rw [Nat.testBit_and]
  · rw [Nat.testBit_and]

/-- one digit of a number under the mask (base `2^s`, digits below `2^w`) -/
theorem peel' (s w : ℕ) (hw : w ≤ s) (n M : ℕ) (h : n &&& ((2 ^ w - 1) + 2 ^ s * M) = n) :
    n % 2 ^ s < 2 ^ w ∧ (n / 2 ^ s) &&& M = n / 2 ^ s := by
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  have hB : 2 ^ w - 1 < 2 ^ s :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos) (Nat.pow_le_pow_right (by norm_num) hw)
  have hd : n % 2 ^ s < 2 ^ s := Nat.mod_lt _ hp
  have e : n % 2 ^ s + 2 ^ s * (n / 2 ^ s) = n := Nat.mod_add_div n (2 ^ s)
  have h1 := land_split (n % 2 ^ s) (2 ^ w - 1) (n / 2 ^ s) M hd hB
  rw [e, h] at h1
  have h3 : n % 2 ^ s &&& (2 ^ w - 1) < 2 ^ s := lt_of_le_of_lt Nat.and_le_left hd
  have h4 : n % 2 ^ s &&& (2 ^ w - 1) = n % 2 ^ s := by
    have := congrArg (· % 2 ^ s) h1
    simp only [Nat.add_mul_mod_self_left] at this
    rw [Nat.mod_eq_of_lt h3] at this
    exact this.symm
  have h5 : n / 2 ^ s &&& M = n / 2 ^ s := by
    have h2 : n % 2 ^ s + 2 ^ s * (n / 2 ^ s) = n % 2 ^ s + 2 ^ s * (n / 2 ^ s &&& M) := by
      rw [e]; rw [h4] at h1; exact h1
    exact (Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h2)).symm
  refine ⟨?_, h5⟩
  rw [Nat.and_two_pow_sub_one_eq_mod] at h4
  rw [← h4]
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

theorem peel (n M : ℕ) (h : n &&& ((B - 1) + T * M) = n) : n % T < B ∧ (n / T) &&& M = n / T := by
  rw [T_eq, B_eq] at h ⊢
  exact peel' 128 36 (by norm_num) n M h

/-- **The digits of a number in range.** -/
theorem okN_digits {n : ℕ} (h : okN n = true) :
    (∀ i, i < 4 → dig n i < B) ∧ n = dig n 0 + T * (dig n 1 + T * (dig n 2 + T * dig n 3)) := by
  have h0 : n &&& M4 = n := Nat.eq_of_beq_eq_true h
  rw [M4_eq] at h0
  obtain ⟨d0, h1⟩ := peel n _ h0
  obtain ⟨d1, h2⟩ := peel (n / T) _ h1
  obtain ⟨d2, h3⟩ := peel (n / T / T) _ h2
  have h3' : (n / T / T / T) &&& ((B - 1) + T * 0) = n / T / T / T := by simpa using h3
  obtain ⟨d3, h4⟩ := peel (n / T / T / T) 0 h3'
  have z : n / T / T / T / T = 0 := by simpa using h4.symm
  have e0 := (Nat.mod_add_div n T).symm
  have e1 := (Nat.mod_add_div (n / T) T).symm
  have e2 := (Nat.mod_add_div (n / T / T) T).symm
  have e3 := (Nat.mod_add_div (n / T / T / T) T).symm
  rw [z, Nat.mul_zero, Nat.add_zero] at e3
  have en : n = n % T + T * (n / T % T + T * (n / T / T % T + T * (n / T / T / T % T))) := by
    rw [← e3, ← e2, ← e1, ← e0]
  have lt0 := lt_trans d0 B_lt_T
  have lt1 := lt_trans d1 B_lt_T
  have lt2 := lt_trans d2 B_lt_T
  have lt3 := lt_trans d3 B_lt_T
  have g0 : dig n 0 = n % T := by simp [dig_def]
  have g1 : dig n 1 = n / T % T := by simp [dig_def]
  have g2 : dig n 2 = n / T / T % T := by rw [dig_def, Nat.div_div_eq_div_mul, pow_two]
  have g3 : dig n 3 = n / T / T / T % T := by
    rw [dig_def, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show T ^ 3 = T * (T * T) from by ring]
  refine ⟨fun i hi => ?_, ?_⟩
  · interval_cases i
    · rw [g0]; exact d0
    · rw [g1]; exact d1
    · rw [g2]; exact d2
    · rw [g3]; exact d3
  · rw [g0, g1, g2, g3]; exact en

/-! ## Products of three -/

/-- the coefficients of the product of three polynomials with four coefficients -/
def conv3N (a b c : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0 * b 0 * c 0
  | 1 => a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0
  | 2 => a 0 * b 0 * c 2 + a 0 * b 1 * c 1 + a 0 * b 2 * c 0 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0 + a 2 * b 0 * c 0
  | 3 => a 0 * b 0 * c 3 + a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 0 * b 3 * c 0 + a 1 * b 0 * c 2 + a 1 * b 1 * c 1 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 + a 2 * b 1 * c 0 + a 3 * b 0 * c 0
  | 4 => a 0 * b 1 * c 3 + a 0 * b 2 * c 2 + a 0 * b 3 * c 1 + a 1 * b 0 * c 3 + a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 1 * b 3 * c 0 + a 2 * b 0 * c 2 + a 2 * b 1 * c 1 + a 2 * b 2 * c 0 + a 3 * b 0 * c 1 + a 3 * b 1 * c 0
  | 5 => a 0 * b 2 * c 3 + a 0 * b 3 * c 2 + a 1 * b 1 * c 3 + a 1 * b 2 * c 2 + a 1 * b 3 * c 1 + a 2 * b 0 * c 3 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1 + a 2 * b 3 * c 0 + a 3 * b 0 * c 2 + a 3 * b 1 * c 1 + a 3 * b 2 * c 0
  | 6 => a 0 * b 3 * c 3 + a 1 * b 2 * c 3 + a 1 * b 3 * c 2 + a 2 * b 1 * c 3 + a 2 * b 2 * c 2 + a 2 * b 3 * c 1 + a 3 * b 0 * c 3 + a 3 * b 1 * c 2 + a 3 * b 2 * c 1 + a 3 * b 3 * c 0
  | 7 => a 1 * b 3 * c 3 + a 2 * b 2 * c 3 + a 2 * b 3 * c 2 + a 3 * b 1 * c 3 + a 3 * b 2 * c 2 + a 3 * b 3 * c 1
  | 8 => a 2 * b 3 * c 3 + a 3 * b 2 * c 3 + a 3 * b 3 * c 2
  | 9 => a 3 * b 3 * c 3
  | _ => 0

/-- the number with ten digits -/
def h10 (c : ℕ → ℕ) : ℕ := c 0 + T * (c 1 + T * (c 2 + T * (c 3 + T * (c 4 + T * (c 5 + T * (c 6 + T * (c 7 + T * (c 8 + T * c 9))))))))

theorem mul3_ok {x y z : ℕ} (hx : okN x = true) (hy : okN y = true) (hz : okN z = true) :
    x * y * z = h10 (conv3N (dig x) (dig y) (dig z)) := by
  have ex := (okN_digits hx).2
  have ey := (okN_digits hy).2
  have ez := (okN_digits hz).2
  conv_lhs => rw [ex, ey, ez]
  simp only [h10, conv3N]
  ring

theorem conv3N_le {x y z : ℕ} (hx : okN x = true) (hy : okN y = true) (hz : okN z = true) (m : ℕ) :
    conv3N (dig x) (dig y) (dig z) m ≤ 12 * (B * B * B) := by
  have bx := (okN_digits hx).1
  have by' := (okN_digits hy).1
  have bz := (okN_digits hz).1
  have h : ∀ i j k, i < 4 → j < 4 → k < 4 → dig x i * dig y j * dig z k ≤ B * B * B :=
    fun i j k hi hj hk => Nat.mul_le_mul (Nat.mul_le_mul (le_of_lt (bx i hi)) (le_of_lt (by' j hj))) (le_of_lt (bz k hk))
  have h000 := h 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h001 := h 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h002 := h 0 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h003 := h 0 0 3 (by norm_num) (by norm_num) (by norm_num)
  have h010 := h 0 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h011 := h 0 1 1 (by norm_num) (by norm_num) (by norm_num)
  have h012 := h 0 1 2 (by norm_num) (by norm_num) (by norm_num)
  have h013 := h 0 1 3 (by norm_num) (by norm_num) (by norm_num)
  have h020 := h 0 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h021 := h 0 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h022 := h 0 2 2 (by norm_num) (by norm_num) (by norm_num)
  have h023 := h 0 2 3 (by norm_num) (by norm_num) (by norm_num)
  have h030 := h 0 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h031 := h 0 3 1 (by norm_num) (by norm_num) (by norm_num)
  have h032 := h 0 3 2 (by norm_num) (by norm_num) (by norm_num)
  have h033 := h 0 3 3 (by norm_num) (by norm_num) (by norm_num)
  have h100 := h 1 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h101 := h 1 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h102 := h 1 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h103 := h 1 0 3 (by norm_num) (by norm_num) (by norm_num)
  have h110 := h 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h111 := h 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  have h112 := h 1 1 2 (by norm_num) (by norm_num) (by norm_num)
  have h113 := h 1 1 3 (by norm_num) (by norm_num) (by norm_num)
  have h120 := h 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h121 := h 1 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h122 := h 1 2 2 (by norm_num) (by norm_num) (by norm_num)
  have h123 := h 1 2 3 (by norm_num) (by norm_num) (by norm_num)
  have h130 := h 1 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h131 := h 1 3 1 (by norm_num) (by norm_num) (by norm_num)
  have h132 := h 1 3 2 (by norm_num) (by norm_num) (by norm_num)
  have h133 := h 1 3 3 (by norm_num) (by norm_num) (by norm_num)
  have h200 := h 2 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h201 := h 2 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h202 := h 2 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h203 := h 2 0 3 (by norm_num) (by norm_num) (by norm_num)
  have h210 := h 2 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h211 := h 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  have h212 := h 2 1 2 (by norm_num) (by norm_num) (by norm_num)
  have h213 := h 2 1 3 (by norm_num) (by norm_num) (by norm_num)
  have h220 := h 2 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h221 := h 2 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h222 := h 2 2 2 (by norm_num) (by norm_num) (by norm_num)
  have h223 := h 2 2 3 (by norm_num) (by norm_num) (by norm_num)
  have h230 := h 2 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h231 := h 2 3 1 (by norm_num) (by norm_num) (by norm_num)
  have h232 := h 2 3 2 (by norm_num) (by norm_num) (by norm_num)
  have h233 := h 2 3 3 (by norm_num) (by norm_num) (by norm_num)
  have h300 := h 3 0 0 (by norm_num) (by norm_num) (by norm_num)
  have h301 := h 3 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h302 := h 3 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h303 := h 3 0 3 (by norm_num) (by norm_num) (by norm_num)
  have h310 := h 3 1 0 (by norm_num) (by norm_num) (by norm_num)
  have h311 := h 3 1 1 (by norm_num) (by norm_num) (by norm_num)
  have h312 := h 3 1 2 (by norm_num) (by norm_num) (by norm_num)
  have h313 := h 3 1 3 (by norm_num) (by norm_num) (by norm_num)
  have h320 := h 3 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h321 := h 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h322 := h 3 2 2 (by norm_num) (by norm_num) (by norm_num)
  have h323 := h 3 2 3 (by norm_num) (by norm_num) (by norm_num)
  have h330 := h 3 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h331 := h 3 3 1 (by norm_num) (by norm_num) (by norm_num)
  have h332 := h 3 3 2 (by norm_num) (by norm_num) (by norm_num)
  have h333 := h 3 3 3 (by norm_num) (by norm_num) (by norm_num)
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;> simp only [conv3N] <;> omega




/-- the coefficients of the positive part and of the negative part of the sum of the products -/
def CP (f : ℕ → PN × PN × PN) (n m : ℕ) : ℕ :=
  ∑ i ∈ range n, (conv3N (dig (f i).1.1) (dig (f i).2.1.1) (dig (f i).2.2.1) m +
    conv3N (dig (f i).1.2) (dig (f i).2.1.2) (dig (f i).2.2.1) m +
    conv3N (dig (f i).1.1) (dig (f i).2.1.2) (dig (f i).2.2.2) m +
    conv3N (dig (f i).1.2) (dig (f i).2.1.1) (dig (f i).2.2.2) m)
def CN (f : ℕ → PN × PN × PN) (n m : ℕ) : ℕ :=
  ∑ i ∈ range n, (conv3N (dig (f i).1.1) (dig (f i).2.1.1) (dig (f i).2.2.2) m +
    conv3N (dig (f i).1.2) (dig (f i).2.1.2) (dig (f i).2.2.2) m +
    conv3N (dig (f i).1.1) (dig (f i).2.1.2) (dig (f i).2.2.1) m +
    conv3N (dig (f i).1.2) (dig (f i).2.1.1) (dig (f i).2.2.1) m)

/-- all entries of the triples `i < n` are in range -/
def AllOk (f : ℕ → PN × PN × PN) (n : ℕ) : Prop :=
  ∀ i, i < n → okN (f i).1.1 = true ∧ okN (f i).1.2 = true ∧ okN (f i).2.1.1 = true ∧ okN (f i).2.1.2 = true ∧
    okN (f i).2.2.1 = true ∧ okN (f i).2.2.2 = true

theorem dot3F_spec (f : ℕ → PN × PN × PN) : ∀ n, (dot3F f n).2.2 = true →
    (dot3F f n).1 = h10 (CP f n) ∧ (dot3F f n).2.1 = h10 (CN f n) ∧ AllOk f n
  | 0, _ => by
    refine ⟨?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · simp [dot3F_zero, CP, h10]
    · simp [dot3F_zero, CN, h10]
  | n + 1, h => by
    rcases hfn : f n with ⟨⟨xp, xn⟩, ⟨yp, yn⟩, ⟨zp, zn⟩⟩
    rcases hr : dot3F f n with ⟨P, N, ok⟩
    rw [dot3F_succ, hfn, hr] at h
    simp only [step3, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hok, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have ih := dot3F_spec f n (by rw [hr]; exact hok)
    rw [hr] at ih
    obtain ⟨ihP, ihN, ihA⟩ := ih
    simp only at ihP ihN
    refine ⟨?_, ?_, ?_⟩
    · rw [dot3F_succ, hfn, hr]
      show P + (xp * yp + xn * yn) * zp + (xp * yn + xn * yp) * zn = _
      have e : P + (xp * yp + xn * yn) * zp + (xp * yn + xn * yp) * zn =
          P + xp * yp * zp + xn * yn * zp + xp * yn * zn + xn * yp * zn := by ring
      rw [e, ihP, mul3_ok h1 h3 h5, mul3_ok h2 h4 h5, mul3_ok h1 h4 h6, mul3_ok h2 h3 h6]
      simp only [h10, CP, Finset.sum_range_succ, hfn]
      ring
    · rw [dot3F_succ, hfn, hr]
      show N + (xp * yp + xn * yn) * zn + (xp * yn + xn * yp) * zp = _
      have e : N + (xp * yp + xn * yn) * zn + (xp * yn + xn * yp) * zp =
          N + xp * yp * zn + xn * yn * zn + xp * yn * zp + xn * yp * zp := by ring
      rw [e, ihN, mul3_ok h1 h3 h6, mul3_ok h2 h4 h6, mul3_ok h1 h4 h5, mul3_ok h2 h3 h5]
      simp only [h10, CN, Finset.sum_range_succ, hfn]
      ring
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ihA i hlt
      · rw [hfn]; exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem CP_le {f : ℕ → PN × PN × PN} {n : ℕ} (h : AllOk f n) (m : ℕ) : CP f n m ≤ n * (48 * (B * B * B)) := by
  unfold CP
  calc _ ≤ ∑ _i ∈ range n, 48 * (B * B * B) := Finset.sum_le_sum (fun i hi => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h i (Finset.mem_range.mp hi)
        have := conv3N_le a1 a3 a5 m
        have := conv3N_le a2 a4 a5 m
        have := conv3N_le a1 a4 a6 m
        have := conv3N_le a2 a3 a6 m
        omega)
    _ = n * (48 * (B * B * B)) := by simp [Finset.sum_const, Finset.card_range]

theorem CN_le {f : ℕ → PN × PN × PN} {n : ℕ} (h : AllOk f n) (m : ℕ) : CN f n m ≤ n * (48 * (B * B * B)) := by
  unfold CN
  calc _ ≤ ∑ _i ∈ range n, 48 * (B * B * B) := Finset.sum_le_sum (fun i hi => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h i (Finset.mem_range.mp hi)
        have := conv3N_le a1 a3 a6 m
        have := conv3N_le a2 a4 a6 m
        have := conv3N_le a1 a4 a5 m
        have := conv3N_le a2 a3 a5 m
        omega)
    _ = n * (48 * (B * B * B)) := by simp [Finset.sum_const, Finset.card_range]

theorem bound_lt : 4096 * (48 * (B * B * B)) < T := by norm_num [B, T]

/-- the digits of a number with ten digits -/
theorem dig_h10 (c : ℕ → ℕ) (hc : ∀ m, c m < T) (m : ℕ) (hm : m < 10) : dig (h10 c) m = c m := by
  unfold h10
  interval_cases m
  · rw [dig_zero _ (hc 0)]
  · rw [dig_succ _ _ (hc 0), dig_zero _ (hc 1)]
  · rw [dig_succ _ _ (hc 0), dig_succ _ _ (hc 1), dig_zero _ (hc 2)]
  · rw [dig_succ _ _ (hc 0), dig_succ _ _ (hc 1), dig_succ _ _ (hc 2), dig_zero _ (hc 3)]
  · rw [dig_succ _ _ (hc 0), dig_succ _ _ (hc 1), dig_succ _ _ (hc 2), dig_succ _ _ (hc 3), dig_zero _ (hc 4)]
  · rw [dig_succ _ _ (hc 0), dig_succ _ _ (hc 1), dig_succ _ _ (hc 2), dig_succ _ _ (hc 3), dig_succ _ _ (hc 4), dig_zero _ (hc 5)]
  · rw [dig_succ _ _ (hc 0), dig_succ _ _ (hc 1), dig_succ _ _ (hc 2), dig_succ _ _ (hc 3), dig_succ _ _ (hc 4), dig_succ _ _ (hc 5), dig_zero _ (hc 6)]
  · rw [dig_succ _ _ (hc 0), dig_succ _ _ (hc 1), dig_succ _ _ (hc 2), dig_succ _ _ (hc 3), dig_succ _ _ (hc 4), dig_succ _ _ (hc 5), dig_succ _ _ (hc 6), dig_zero _ (hc 7)]
  · rw [dig_succ _ _ (hc 0), dig_succ _ _ (hc 1), dig_succ _ _ (hc 2), dig_succ _ _ (hc 3), dig_succ _ _ (hc 4), dig_succ _ _ (hc 5), dig_succ _ _ (hc 6), dig_succ _ _ (hc 7), dig_zero _ (hc 8)]
  · rw [dig_succ _ _ (hc 0), dig_succ _ _ (hc 1), dig_succ _ _ (hc 2), dig_succ _ _ (hc 3), dig_succ _ _ (hc 4), dig_succ _ _ (hc 5), dig_succ _ _ (hc 6), dig_succ _ _ (hc 7), dig_succ _ _ (hc 8), dig_lt (hc 9)]

/-- a number in range has four digits -/
theorem dig_high {n : ℕ} (h : okN n = true) (m : ℕ) (hm : 4 ≤ m) : dig n m = 0 := by
  obtain ⟨b, e⟩ := okN_digits h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have l0 := lt_trans (b 0 (by norm_num)) B_lt_T
  have l1 := lt_trans (b 1 (by norm_num)) B_lt_T
  have l2 := lt_trans (b 2 (by norm_num)) B_lt_T
  have l3 := lt_trans (b 3 (by norm_num)) B_lt_T
  have e3 : dig n 3 = dig n 3 + T * 0 := by simp
  rw [e, show 4 + k = k + 1 + 1 + 1 + 1 from by ring, dig_succ _ _ l0, dig_succ _ _ l1, dig_succ _ _ l2, e3,
    dig_succ _ _ l3]
  simp [dig_def]

/-! ## The coefficients of the sum -/

/-- the coefficients of an entry -/
def cs (x : PN) (i : ℕ) : ℤ := (dig x.1 i : ℤ) - (dig x.2 i : ℤ)

/-- the coefficients of the product of three polynomials with four integer coefficients -/
def conv3Z (a b c : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 0 * b 0 * c 0
  | 1 => a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0
  | 2 => a 0 * b 0 * c 2 + a 0 * b 1 * c 1 + a 0 * b 2 * c 0 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0 + a 2 * b 0 * c 0
  | 3 => a 0 * b 0 * c 3 + a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 0 * b 3 * c 0 + a 1 * b 0 * c 2 + a 1 * b 1 * c 1 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 + a 2 * b 1 * c 0 + a 3 * b 0 * c 0
  | 4 => a 0 * b 1 * c 3 + a 0 * b 2 * c 2 + a 0 * b 3 * c 1 + a 1 * b 0 * c 3 + a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 1 * b 3 * c 0 + a 2 * b 0 * c 2 + a 2 * b 1 * c 1 + a 2 * b 2 * c 0 + a 3 * b 0 * c 1 + a 3 * b 1 * c 0
  | 5 => a 0 * b 2 * c 3 + a 0 * b 3 * c 2 + a 1 * b 1 * c 3 + a 1 * b 2 * c 2 + a 1 * b 3 * c 1 + a 2 * b 0 * c 3 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1 + a 2 * b 3 * c 0 + a 3 * b 0 * c 2 + a 3 * b 1 * c 1 + a 3 * b 2 * c 0
  | 6 => a 0 * b 3 * c 3 + a 1 * b 2 * c 3 + a 1 * b 3 * c 2 + a 2 * b 1 * c 3 + a 2 * b 2 * c 2 + a 2 * b 3 * c 1 + a 3 * b 0 * c 3 + a 3 * b 1 * c 2 + a 3 * b 2 * c 1 + a 3 * b 3 * c 0
  | 7 => a 1 * b 3 * c 3 + a 2 * b 2 * c 3 + a 2 * b 3 * c 2 + a 3 * b 1 * c 3 + a 3 * b 2 * c 2 + a 3 * b 3 * c 1
  | 8 => a 2 * b 3 * c 3 + a 3 * b 2 * c 3 + a 3 * b 3 * c 2
  | 9 => a 3 * b 3 * c 3
  | _ => 0

theorem conv3_cast (x y z : PN) (m : ℕ) :
    ((conv3N (dig x.1) (dig y.1) (dig z.1) m + conv3N (dig x.2) (dig y.2) (dig z.1) m +
        conv3N (dig x.1) (dig y.2) (dig z.2) m + conv3N (dig x.2) (dig y.1) (dig z.2) m : ℕ) : ℤ) -
      ((conv3N (dig x.1) (dig y.1) (dig z.2) m + conv3N (dig x.2) (dig y.2) (dig z.2) m +
        conv3N (dig x.1) (dig y.2) (dig z.1) m + conv3N (dig x.2) (dig y.1) (dig z.1) m : ℕ) : ℤ) =
      conv3Z (cs x) (cs y) (cs z) m := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;> simp only [conv3N, conv3Z, cs] <;> push_cast <;> ring

/-- **The digits of the sum of the products are the coefficients of the sum of the products of the polynomials.** -/
theorem dot3F_digits (f : ℕ → PN × PN × PN) (n : ℕ) (hn : n ≤ 4096) (hok : (dot3F f n).2.2 = true) (m : ℕ)
    (hm : m < 10) :
    (dig (dot3F f n).1 m : ℤ) - (dig (dot3F f n).2.1 m : ℤ) =
      ∑ i ∈ range n, conv3Z (cs (f i).1) (cs (f i).2.1) (cs (f i).2.2) m := by
  obtain ⟨hP, hN, hA⟩ := dot3F_spec f n hok
  have bP : ∀ m, CP f n m < T := fun m =>
    lt_of_le_of_lt (le_trans (CP_le hA m) (Nat.mul_le_mul_right _ hn)) bound_lt
  have bN : ∀ m, CN f n m < T := fun m =>
    lt_of_le_of_lt (le_trans (CN_le hA m) (Nat.mul_le_mul_right _ hn)) bound_lt
  rw [hP, hN, dig_h10 _ bP m hm, dig_h10 _ bN m hm]
  unfold CP CN
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have := conv3_cast (f i).1 (f i).2.1 (f i).2.2 m
  push_cast at this
  exact this

end ThomsonCompact.TailC.PK
