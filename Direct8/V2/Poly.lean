import Direct8.V2.Digits
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff


/-!
# Version 2: polynomials with integer coefficients as the meaning of rows

A block of a row is a polynomial `P ∈ ℤ[x]` in the variable of the cell; the slot `t` holds its coefficient of
`x^t`. A row with the blocks `P 0, …, P (n-1)` of `g` slots is the polynomial `flat g n P = ∑ₖ Pₖ X^(g k)` at
`X = 2^W`. `Deg m P` (no coefficients from `m` on), `nrm m P` (sum of the absolute values of the coefficients),
`rnd r P` (coefficients divided by `2^r`, rounded down), `evR P x` (the real value).
-/

namespace Direct8.V2
open ThomsonCompact.Packed Polynomial

/-- no coefficients from `m` on -/
def Deg (m : ℕ) (P : Polynomial ℤ) : Prop := ∀ i, m ≤ i → P.coeff i = 0

theorem Deg.mono {m m' : ℕ} {P : Polynomial ℤ} (h : Deg m P) (hm : m ≤ m') : Deg m' P :=
  fun i hi => h i (le_trans hm hi)

theorem Deg.zero (m : ℕ) : Deg m 0 := fun i _ => by simp

theorem Deg.add {m : ℕ} {P Q : Polynomial ℤ} (hP : Deg m P) (hQ : Deg m Q) : Deg m (P + Q) :=
  fun i hi => by rw [coeff_add, hP i hi, hQ i hi, add_zero]

theorem Deg.neg {m : ℕ} {P : Polynomial ℤ} (hP : Deg m P) : Deg m (-P) :=
  fun i hi => by rw [coeff_neg, hP i hi, neg_zero]

theorem Deg.sub {m : ℕ} {P Q : Polynomial ℤ} (hP : Deg m P) (hQ : Deg m Q) : Deg m (P - Q) :=
  fun i hi => by rw [coeff_sub, hP i hi, hQ i hi, sub_zero]

theorem Deg.C_mul {m : ℕ} {P : Polynomial ℤ} (hP : Deg m P) (c : ℤ) : Deg m (C c * P) :=
  fun i hi => by rw [coeff_C_mul, hP i hi, mul_zero]

theorem Deg.sum {ι : Type} {m : ℕ} (s : Finset ι) (P : ι → Polynomial ℤ) (hP : ∀ j ∈ s, Deg m (P j)) :
    Deg m (∑ j ∈ s, P j) :=
  fun i hi => by rw [finsetSum_coeff]; exact Finset.sum_eq_zero (fun j hj => hP j hj i hi)

theorem Deg.listSum {m : ℕ} : ∀ (L : List (Polynomial ℤ)), (∀ P ∈ L, Deg m P) → Deg m L.sum
  | [], _ => by simpa using Deg.zero m
  | P :: L, h => by
    rw [List.sum_cons]
    exact (h P (by simp)).add (Deg.listSum L (fun Q hQ => h Q (by simp [hQ])))

/-- the degree of a product -/
theorem Deg.mul {a b : ℕ} {P Q : Polynomial ℤ} (hP : Deg a P) (hQ : Deg b Q) : Deg (a + b - 1) (P * Q) := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  have hx' := Finset.mem_antidiagonal.mp hx
  by_cases h1 : a ≤ x.1
  · rw [hP x.1 h1, zero_mul]
  · rw [hQ x.2 (by omega), mul_zero]

theorem Deg.natDegree_lt {m : ℕ} {P : Polynomial ℤ} (h : Deg m P) (hm : 0 < m) : P.natDegree < m := by
  have : P.natDegree ≤ m - 1 := natDegree_le_iff_coeff_eq_zero.mpr (fun N hN => h N (by omega))
  omega

theorem Deg.eval {m : ℕ} {P : Polynomial ℤ} (h : Deg m P) (t : ℤ) :
    ∑ i ∈ Finset.range m, P.coeff i * t ^ i = P.eval t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hP : P = 0 := by ext i; rw [h i (Nat.zero_le i)]; simp
    simp [hP]
  · exact (eval_eq_sum_range' (h.natDegree_lt hm) t).symm

/-! ## Norms -/

/-- the sum of the absolute values of the coefficients `i < m` -/
def nrm (m : ℕ) (P : Polynomial ℤ) : ℕ := ∑ i ∈ Finset.range m, (P.coeff i).natAbs

theorem natAbs_coeff_le_nrm {m : ℕ} (P : Polynomial ℤ) {i : ℕ} (hi : i < m) : (P.coeff i).natAbs ≤ nrm m P :=
  Finset.single_le_sum (f := fun i => (P.coeff i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)

theorem nrm_add_le (m : ℕ) (P Q : Polynomial ℤ) : nrm m (P + Q) ≤ nrm m P + nrm m Q := by
  unfold nrm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [coeff_add]
  exact Int.natAbs_add_le _ _

theorem nrm_C_mul (m : ℕ) (c : ℤ) (P : Polynomial ℤ) : nrm m (C c * P) = c.natAbs * nrm m P := by
  unfold nrm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_C_mul, Int.natAbs_mul]

theorem nrm_neg (m : ℕ) (P : Polynomial ℤ) : nrm m (-P) = nrm m P := by
  unfold nrm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_neg, Int.natAbs_neg]

theorem nrm_sum_le {ι : Type} (m : ℕ) (s : Finset ι) (P : ι → Polynomial ℤ) :
    nrm m (∑ j ∈ s, P j) ≤ ∑ j ∈ s, nrm m (P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact le_trans (nrm_add_le m _ _) (Nat.add_le_add_left ih _)

/-- a coefficient of a product: sum of the coefficients of one factor times a bound of the other -/
theorem natAbs_coeff_mul_le {a : ℕ} {P Q : Polynomial ℤ} (hP : Deg a P) (B : ℕ)
    (hQ : ∀ i, (Q.coeff i).natAbs ≤ B) (n : ℕ) : ((P * Q).coeff n).natAbs ≤ nrm a P * B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc (∑ k ∈ Finset.range n.succ, P.coeff k * Q.coeff (n - k)).natAbs
      ≤ ∑ k ∈ Finset.range n.succ, (P.coeff k * Q.coeff (n - k)).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n.succ, (P.coeff k).natAbs * B := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_left _ (hQ _)
    _ = (∑ k ∈ Finset.range n.succ, (P.coeff k).natAbs) * B := by rw [Finset.sum_mul]
    _ ≤ nrm a P * B := by
        refine Nat.mul_le_mul_right _ ?_
        unfold nrm
        by_cases h : n.succ ≤ a
        · exact Finset.sum_le_sum_of_subset (fun k hk => Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hk) h))
        · have hsub : Finset.range a ⊆ Finset.range n.succ :=
            fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
          rw [← Finset.sum_subset hsub (fun k _ hk => by
            have : a ≤ k := by
              by_contra hlt
              exact hk (Finset.mem_range.mpr (by omega))
            rw [hP k this]; rfl)]

/-! ## Real values -/

/-- the value of the polynomial at a real number -/
noncomputable def evR (P : Polynomial ℤ) (x : ℝ) : ℝ := aeval x P

theorem evR_eq_sum {m : ℕ} {P : Polynomial ℤ} (h : Deg m P) (x : ℝ) :
    evR P x = ∑ i ∈ Finset.range m, (P.coeff i : ℝ) * x ^ i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hP : P = 0 := by ext i; rw [h i (Nat.zero_le i)]; simp
    simp [hP, evR]
  · unfold evR
    rw [aeval_eq_sum_range' (h.natDegree_lt hm)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Algebra.smul_def]

@[simp] theorem evR_add (P Q : Polynomial ℤ) (x : ℝ) : evR (P + Q) x = evR P x + evR Q x := by simp [evR]
@[simp] theorem evR_sub (P Q : Polynomial ℤ) (x : ℝ) : evR (P - Q) x = evR P x - evR Q x := by simp [evR]
@[simp] theorem evR_neg (P : Polynomial ℤ) (x : ℝ) : evR (-P) x = -evR P x := by simp [evR]
@[simp] theorem evR_mul (P Q : Polynomial ℤ) (x : ℝ) : evR (P * Q) x = evR P x * evR Q x := by simp [evR]
@[simp] theorem evR_C (c : ℤ) (x : ℝ) : evR (C c) x = c := by simp [evR]
@[simp] theorem evR_zero (x : ℝ) : evR 0 x = 0 := by simp [evR]
theorem evR_sum {ι : Type} (s : Finset ι) (P : ι → Polynomial ℤ) (x : ℝ) :
    evR (∑ j ∈ s, P j) x = ∑ j ∈ s, evR (P j) x := by simp [evR]

theorem abs_evR_le {m : ℕ} {P : Polynomial ℤ} (h : Deg m P) {x : ℝ} (hx : |x| ≤ 1) : |evR P x| ≤ (nrm m P : ℝ) := by
  rw [evR_eq_sum h]
  calc |∑ i ∈ Finset.range m, (P.coeff i : ℝ) * x ^ i| ≤ ∑ i ∈ Finset.range m, |(P.coeff i : ℝ) * x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range m, ((P.coeff i).natAbs : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [abs_mul, abs_pow]
        have h1 : |(P.coeff i : ℝ)| = ((P.coeff i).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [h1]
        calc ((P.coeff i).natAbs : ℝ) * |x| ^ i ≤ ((P.coeff i).natAbs : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx) (Nat.cast_nonneg _)
          _ = _ := mul_one _
    _ = (nrm m P : ℝ) := by unfold nrm; push_cast; rfl

/-! ## Rounding -/

/-- coefficients divided by `2^r`, rounded down -/
noncomputable def rnd (r : ℕ) (P : Polynomial ℤ) : Polynomial ℤ := ∑ i ∈ P.support, C (P.coeff i / 2 ^ r) * X ^ i

theorem coeff_rnd (r : ℕ) (P : Polynomial ℤ) (i : ℕ) : (rnd r P).coeff i = P.coeff i / 2 ^ r := by
  unfold rnd
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq P.support i]
  by_cases h : i ∈ P.support
  · rw [if_pos h]
  · rw [if_neg h, notMem_support_iff.mp h, Int.zero_ediv]

theorem Deg.rnd {m : ℕ} {P : Polynomial ℤ} (h : Deg m P) (r : ℕ) : Deg m (rnd r P) :=
  fun i hi => by rw [coeff_rnd, h i hi, Int.zero_ediv]

/-- the error of the rounding -/
theorem abs_evR_rnd {m : ℕ} {P : Polynomial ℤ} (h : Deg m P) (r : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |evR P x - 2 ^ r * evR (rnd r P) x| ≤ m * 2 ^ r := by
  rw [evR_eq_sum h, evR_eq_sum (h.rnd r), Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ Finset.range m, ((P.coeff i : ℝ) * x ^ i - 2 ^ r * (((rnd r P).coeff i : ℝ) * x ^ i))|
      ≤ ∑ i ∈ Finset.range m, |(P.coeff i : ℝ) * x ^ i - 2 ^ r * (((rnd r P).coeff i : ℝ) * x ^ i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range m, (2 : ℝ) ^ r := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [coeff_rnd]
        have hsplit : (P.coeff i : ℝ) - 2 ^ r * ((P.coeff i / 2 ^ r : ℤ) : ℝ) = ((P.coeff i % 2 ^ r : ℤ) : ℝ) := by
          have := Int.emod_add_mul_ediv (P.coeff i) (2 ^ r)
          have h2 : (P.coeff i : ℝ) = ((P.coeff i % 2 ^ r : ℤ) : ℝ) + 2 ^ r * ((P.coeff i / 2 ^ r : ℤ) : ℝ) := by
            exact_mod_cast this.symm
          linarith
        have h3 : (P.coeff i : ℝ) * x ^ i - 2 ^ r * (((P.coeff i / 2 ^ r : ℤ) : ℝ) * x ^ i) =
            ((P.coeff i % 2 ^ r : ℤ) : ℝ) * x ^ i := by rw [← hsplit]; ring
        rw [h3, abs_mul, abs_pow]
        have h4 : (0 : ℤ) ≤ P.coeff i % 2 ^ r := Int.emod_nonneg _ (by positivity)
        have h5 : P.coeff i % 2 ^ r < 2 ^ r := Int.emod_lt_of_pos _ (by positivity)
        have h6 : |((P.coeff i % 2 ^ r : ℤ) : ℝ)| ≤ 2 ^ r := by
          rw [abs_of_nonneg (by exact_mod_cast h4)]
          have : ((P.coeff i % 2 ^ r : ℤ) : ℝ) < ((2 ^ r : ℤ) : ℝ) := by exact_mod_cast h5
          push_cast at this
          exact this.le
        calc |((P.coeff i % 2 ^ r : ℤ) : ℝ)| * |x| ^ i ≤ 2 ^ r * 1 :=
              mul_le_mul h6 (pow_le_one₀ (abs_nonneg x) hx) (by positivity) (by positivity)
          _ = 2 ^ r := mul_one _
    _ = m * 2 ^ r := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## Rows -/

/-- the row with the blocks `P k`, `k < n`, of `g` slots -/
noncomputable def flat (g n : ℕ) (P : ℕ → Polynomial ℤ) : Polynomial ℤ := ∑ k ∈ Finset.range n, P k * X ^ (g * k)

theorem coeff_flat {g n : ℕ} {P : ℕ → Polynomial ℤ} (hP : ∀ k, k < n → Deg g (P k)) (k t : ℕ) (ht : t < g) :
    (flat g n P).coeff (g * k + t) = if k < n then (P k).coeff t else 0 := by
  unfold flat
  rw [finsetSum_coeff]
  simp only [coeff_mul_X_pow']
  by_cases hk : k < n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · intro j hj hjk
      have hj' := Finset.mem_range.mp hj
      split_ifs with h
      · refine hP j hj' _ ?_
        have hlt : j < k := by
          by_contra hge
          have hgt : k < j := by omega
          have : g * (k + 1) ≤ g * j := Nat.mul_le_mul_left g hgt
          rw [Nat.mul_succ] at this
          omega
        have : g * (j + 1) ≤ g * k := Nat.mul_le_mul_left g hlt
        rw [Nat.mul_succ] at this
        omega
      · rfl
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [if_neg hk]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    split_ifs with h
    · refine hP j hj' _ ?_
      have hlt : j < k := by omega
      have : g * (j + 1) ≤ g * k := Nat.mul_le_mul_left g hlt
      rw [Nat.mul_succ] at this
      omega
    · rfl

theorem Deg.flat {g n : ℕ} {P : ℕ → Polynomial ℤ} (hP : ∀ k, k < n → Deg g (P k)) : Deg (g * n) (flat g n P) := by
  intro i hi
  unfold Direct8.V2.flat
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  rw [coeff_mul_X_pow']
  split_ifs with h
  · refine hP j hj' _ ?_
    have : g * (j + 1) ≤ g * n := Nat.mul_le_mul_left g hj'
    rw [Nat.mul_succ] at this
    omega
  · rfl

theorem eval_flat (W g n : ℕ) (P : ℕ → Polynomial ℤ) :
    (flat g n P).eval ((2 : ℤ) ^ W) = ∑ k ∈ Finset.range n, (P k).eval ((2 : ℤ) ^ W) * (2 ^ (W * g)) ^ k := by
  unfold flat
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [eval_mul, eval_pow, eval_X, ← pow_mul, ← pow_mul, Nat.mul_assoc]

theorem enc_congr {W : ℕ} {h : ℤ} {m : ℕ} {c c' : ℕ → ℤ} (hc : ∀ i, i < m → c i = c' i) :
    enc W h m c = enc W h m c' := by
  unfold enc
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [hc i (List.mem_range.mp hi)]

end Direct8.V2
