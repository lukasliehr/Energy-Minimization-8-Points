import Direct8.V2.Sound0


/-!
# Version 2: digits

`enc W h m c` is the natural number whose slot `i < m` (of `W` bits) holds `c i + h`: the coefficients `c` of a
row with the bias `h`. All readings of digits in the checker are statements about `enc`:

* `enc_cast`: its value, `∑ cᵢ 2^(W i) + h ∑ 2^(W i)`;
* `enc_of_modEq`, `biased_eq_enc`: a residue (or a difference of naturals) with this value is `enc`;
* `enc_shift`, `enc_mod`: shifting and cutting move and cut the slots;
* `enc_round`: the mask and the shift of the rounding divide every coefficient (floor);
* `enc_pabs`, `ofDigits_sum_mod`: packed magnitudes and their sum.
-/

namespace Direct8.V2
open ThomsonCompact.Packed

/-- the number with the digits `c i + h` in the slots `i < m` -/
def enc (W : ℕ) (h : ℤ) (m : ℕ) (c : ℕ → ℤ) : ℕ :=
  Nat.ofDigits (2 ^ W) ((List.range m).map (fun i => (c i + h).toNat))

/-- the digits `c i + h`, `i < m`, are digits of `W` bits -/
def InR (W : ℕ) (h : ℤ) (m : ℕ) (c : ℕ → ℤ) : Prop := ∀ i, i < m → 0 ≤ c i + h ∧ c i + h < 2 ^ W

theorem horner_range (t : ℤ) : ∀ (m : ℕ) (c : ℕ → ℤ),
    horner t ((List.range m).map c) = ∑ i ∈ Finset.range m, c i * t ^ i
  | 0, c => by simp
  | m + 1, c => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, horner_cons, horner_range t m (c ∘ Nat.succ),
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [Function.comp_apply, pow_zero, mul_one, Nat.succ_eq_add_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem ofDigits_range (b : ℕ) : ∀ (m : ℕ) (f : ℕ → ℕ),
    Nat.ofDigits b ((List.range m).map f) = ∑ i ∈ Finset.range m, f i * b ^ i
  | 0, f => by simp
  | m + 1, f => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits_cons, ofDigits_range b m (f ∘ Nat.succ),
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [Function.comp_apply, pow_zero, mul_one, Nat.succ_eq_add_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem enc_digits_lt {W : ℕ} {h : ℤ} {m : ℕ} {c : ℕ → ℤ} (hr : InR W h m c) :
    ∀ d ∈ (List.range m).map (fun i => (c i + h).toNat), d < 2 ^ W := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
  have h1 := hr i (List.mem_range.mp hi)
  have h2 : (((c i + h).toNat : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg h1.1]; push_cast; exact h1.2
  exact_mod_cast h2

theorem enc_cast {W : ℕ} (hW : 0 < W) (h : ℤ) (m : ℕ) (c : ℕ → ℤ) (hr : ∀ i, i < m → 0 ≤ c i + h) :
    ((enc W h m c : ℕ) : ℤ) = (∑ i ∈ Finset.range m, c i * (2 ^ W) ^ i) + h * (ones W m : ℤ) := by
  have h1 := cast_ofDigits_offset hW h ((List.range m).map c) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hr i (List.mem_range.mp hi))
  rw [List.map_map, List.length_map, List.length_range, horner_range] at h1
  exact h1

theorem enc_lt {W : ℕ} (hW : 0 < W) {h : ℤ} {m : ℕ} {c : ℕ → ℤ} (hr : InR W h m c) : enc W h m c < 2 ^ (W * m) := by
  have h1 := ofDigits_lt_pow hW _ (enc_digits_lt hr)
  rw [List.length_map, List.length_range] at h1
  exact h1

/-- a natural number with the value of `enc` is `enc` -/
theorem eq_enc {W : ℕ} (hW : 0 < W) (h : ℤ) (m : ℕ) (c : ℕ → ℤ) (hr : ∀ i, i < m → 0 ≤ c i + h) (N : ℕ)
    (hN : (N : ℤ) = (∑ i ∈ Finset.range m, c i * (2 ^ W) ^ i) + h * (ones W m : ℤ)) : N = enc W h m c := by
  apply Int.ofNat_inj.mp
  rw [hN, enc_cast hW h m c hr]

/-- a residue modulo `2^K` with the value of `enc` is `enc` -/
theorem enc_of_modEq {W K m : ℕ} (hW : 0 < W) (hK : W * m ≤ K) (h : ℤ) (c : ℕ → ℤ) (hr : InR W h m c) (V : ℕ)
    (hV : (V : ℤ) ≡ (∑ i ∈ Finset.range m, c i * (2 ^ W) ^ i) + h * (ones W m : ℤ) [ZMOD 2 ^ K]) :
    V % 2 ^ K = enc W h m c := by
  have hlt : enc W h m c < 2 ^ K := lt_of_lt_of_le (enc_lt hW hr) (Nat.pow_le_pow_right (by norm_num) hK)
  rw [← enc_cast hW h m c (fun i hi => (hr i hi).1)] at hV
  have h2 : V ≡ enc W h m c [MOD 2 ^ K] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact hV
  have h3 := h2
  unfold Nat.ModEq at h3
  rw [h3, Nat.mod_eq_of_lt hlt]

/-- the biased number of a signed number with the coefficients `c` -/
theorem biased_eq_enc {W : ℕ} (hW : 0 < W) (m : ℕ) (c : ℕ → ℤ) (hr : ∀ i, i < m → 0 ≤ c i + 2 ^ (W - 1)) (a : PN)
    (ha : a.val = ∑ i ∈ Finset.range m, c i * (2 ^ W) ^ i) :
    biased (biasOf W m) a = enc W (2 ^ (W - 1)) m c := by
  have he := enc_cast hW (2 ^ (W - 1)) m c hr
  have hb : ((biasOf W m : ℕ) : ℤ) = 2 ^ (W - 1) * (ones W m : ℤ) := by
    show ((Nat.mul (Nat.pow 2 (Nat.sub W 1)) (ones W m) : ℕ) : ℤ) = _
    simp only [Nat.mul_eq, Nat.pow_eq, Nat.sub_eq]
    push_cast; ring
  have hv : a.val = (a.p : ℤ) - a.n := rfl
  have hle : a.n ≤ biasOf W m + a.p := by
    have h0 : (0 : ℤ) ≤ ((enc W (2 ^ (W - 1)) m c : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [he, ← ha, hv, ← hb] at h0
    have : ((a.n : ℕ) : ℤ) ≤ ((biasOf W m + a.p : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  apply eq_enc hW _ m c hr
  show ((Nat.sub (Nat.add (biasOf W m) a.p) a.n : ℕ) : ℤ) = _
  simp only [Nat.sub_eq, Nat.add_eq]
  rw [Nat.cast_sub hle, ← ha, hv, ← hb]
  push_cast; ring

theorem drop_range_map {α : Type} (f : ℕ → α) (m a : ℕ) :
    ((List.range m).map f).drop a = (List.range (m - a)).map (fun i => f (a + i)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem take_range_map {α : Type} (f : ℕ → α) (m b : ℕ) :
    ((List.range m).map f).take b = (List.range (min b m)).map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem enc_shift {W : ℕ} (hW : 0 < W) {h : ℤ} {m : ℕ} {c : ℕ → ℤ} (hr : InR W h m c) (a : ℕ) :
    enc W h m c / 2 ^ (W * a) = enc W h (m - a) (fun i => c (a + i)) := by
  have h1 := (ofDigits_take_drop hW _ (enc_digits_lt hr) a).2
  rw [drop_range_map] at h1
  exact h1

theorem enc_mod {W : ℕ} (hW : 0 < W) {h : ℤ} {m : ℕ} {c : ℕ → ℤ} (hr : InR W h m c) (b : ℕ) :
    enc W h m c % 2 ^ (W * b) = enc W h (min b m) c := by
  have h1 := (ofDigits_take_drop hW _ (enc_digits_lt hr) b).1
  rw [take_range_map] at h1
  exact h1

theorem InR.shift {W : ℕ} {h : ℤ} {m : ℕ} {c : ℕ → ℤ} (hr : InR W h m c) (a : ℕ) :
    InR W h (m - a) (fun i => c (a + i)) := fun i hi => hr (a + i) (by omega)

theorem InR.mono {W : ℕ} {h : ℤ} {m m' : ℕ} {c : ℕ → ℤ} (hr : InR W h m c) (hm : m' ≤ m) : InR W h m' c :=
  fun i hi => hr i (by omega)

/-- the slots `a, …, a + b - 1` -/
theorem enc_block {W : ℕ} (hW : 0 < W) {h : ℤ} {m : ℕ} {c : ℕ → ℤ} (hr : InR W h m c) (a b : ℕ) (hab : a + b ≤ m) :
    (enc W h m c / 2 ^ (W * a)) % 2 ^ (W * b) = enc W h b (fun i => c (a + i)) := by
  rw [enc_shift hW hr a, enc_mod hW (hr.shift a) b, Nat.min_eq_left (by omega)]

/-- rounding: the mask of the bits `r … W-1` of the slots `i < n` and the shift by `r` -/
theorem enc_round {W S : ℕ} (hSW : S + 1 ≤ W) {m n : ℕ} (hn : n ≤ m) {c : ℕ → ℤ} (hr : InR W (2 ^ (W - 1)) m c) :
    (enc W (2 ^ (W - 1)) m c &&& ((2 ^ W - 2 ^ S) * ones W n)) >>> S =
      enc W (2 ^ (W - 1 - S)) n (fun i => c i / 2 ^ S) := by
  have hW : 0 < W := by omega
  have h1 := ofDigits_round (W := W) (S := S) (by omega) _ (enc_digits_lt hr) n
  rw [ofDigits_replicate hW, take_range_map, Nat.min_eq_left hn, List.map_map] at h1
  unfold enc
  rw [h1]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply]
  exact toNat_div_offset hSW (c i) (hr i (lt_of_lt_of_le (List.mem_range.mp hi) hn)).1

/-- packed magnitudes -/
theorem enc_pabs {W m : ℕ} (hW : 1 ≤ W) {c : ℕ → ℤ} (hr : InR W (2 ^ (W - 1)) m c) :
    pabsB W (2 ^ (W - 1) * ones W m) (2 ^ (W * m) - 1) (enc W (2 ^ (W - 1)) m c) =
      Nat.ofDigits (2 ^ W) ((List.range m).map (fun i => (c i).natAbs)) := by
  have h1 := pabs_ofDigits hW m _ (by rw [List.length_map, List.length_range]) (enc_digits_lt hr)
  rw [List.map_map] at h1
  have h2 : pabsB W (2 ^ (W - 1) * ones W m) (2 ^ (W * m) - 1) (enc W (2 ^ (W - 1)) m c) =
      Nat.ofDigits (2 ^ W) ((List.range m).map
        ((fun d => (d - 2 ^ (W - 1)) + (2 ^ (W - 1) - d)) ∘ fun i => (c i + 2 ^ (W - 1)).toNat)) := h1
  rw [h2]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply]
  have h3 := absDigit_offset (c i) (2 ^ (W - 1)) (by
    have := (hr i (List.mem_range.mp hi)).1
    push_cast; exact this)
  push_cast at h3
  exact h3

/-- the sum of digits by casting out `2^W - 1` -/
theorem ofDigits_sum_mod {W : ℕ} (hW : 2 ≤ W) (m : ℕ) (f : ℕ → ℕ) (hs : ∑ i ∈ Finset.range m, f i < 2 ^ W - 1) :
    Nat.ofDigits (2 ^ W) ((List.range m).map f) % (2 ^ W - 1) = ∑ i ∈ Finset.range m, f i := by
  have hsum : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
    have := ofDigits_range 1 m f
    simp only [one_pow, mul_one] at this
    rw [← this]
    exact (Nat.ofDigits_one _).symm
  rw [ofDigits_mod_pred hW _ (by rw [hsum]; exact hs), hsum]

end Direct8.V2
