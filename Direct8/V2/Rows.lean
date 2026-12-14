import Direct8.V2.Poly
import Direct8.V2.Basic
import Mathlib.Data.List.GetD


/-!
# Version 2: reading rows

* `litPoly_spec`: a literal that passes the test of its digits is the value at `2^W` of a polynomial of bounded
  degree and coefficients;
* `takeR_row`: the block `k` of the biased number of a row, rounded;
* `normOf_row`: the norm of a row is the sum of the absolute values of the coefficients of its blocks.
-/

namespace Direct8.V2
open ThomsonCompact.Packed Polynomial

/-! ## Sums over the slots of a row -/

theorem sum_range_mul {M : Type} [AddCommMonoid M] (g : ℕ) (f : ℕ → M) : ∀ n : ℕ,
    ∑ i ∈ Finset.range (g * n), f i = ∑ k ∈ Finset.range n, ∑ t ∈ Finset.range g, f (g * k + t)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_mul g f n, Finset.sum_range_succ]

/-! ## Literals -/

theorem digits_lt_of_land {W B n P : ℕ} (hW : 0 < W) (hBW : B ≤ W) (hP : P < 2 ^ (W * n))
    (hhi : P &&& (2 ^ W - 2 ^ B) * ones W n = 0) : ∀ d ∈ digitsN W n P, d < 2 ^ B := by
  have hpat : ∀ d ∈ List.replicate n (2 ^ W - 2 ^ B), d < 2 ^ W := by
    intro d hd; rw [List.eq_of_mem_replicate hd]; have := Nat.two_pow_pos B; have := Nat.two_pow_pos W; omega
  rw [← ofDigits_replicate hW, ← ofDigits_digitsN n P hP, ofDigits_land _ _ (digitsN_lt W n P) hpat,
    zipWith_replicate_right', List.take_of_length_le (by rw [length_digitsN])] at hhi
  have hz := eq_zero_of_ofDigits_eq_zero (Nat.two_pow_pos W) _ hhi
  intro d hd
  exact lt_of_land_hi hBW (digitsN_lt W n P d hd) (hz _ (List.mem_map_of_mem hd))

/-- the biased number of a literal `2 m + sign` -/
def litY (W n cb b : ℕ) : ℕ :=
  cond (Nat.beq (Nat.land b 1) 1) (Nat.sub (Nat.mul (Nat.pow 2 cb) (ones W n)) (Nat.shiftRight b 1))
    (Nat.add (Nat.mul (Nat.pow 2 cb) (ones W n)) (Nat.shiftRight b 1))

/-- the coefficients of a literal -/
def litC (W n cb b : ℕ) (t : ℕ) : ℤ := (((digitsN W n (litY W n cb b)).getD t 0 : ℕ) : ℤ) - 2 ^ cb

/-- the polynomial of a literal -/
noncomputable def litPoly (W n cb b : ℕ) : Polynomial ℤ := ∑ t ∈ Finset.range n, C (litC W n cb b t) * X ^ t

theorem coeff_litPoly (W n cb b t : ℕ) :
    (litPoly W n cb b).coeff t = if t < n then litC W n cb b t else 0 := by
  unfold litPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range n) t]
  simp only [Finset.mem_range]

theorem ones_lt {W n : ℕ} (hW : 0 < W) : (2 ^ W - 1) * ones W n = 2 ^ (W * n) - 1 := by
  rw [ones_eq hW]; exact ofDigits_replicate_one_mul n

theorem litPoly_spec {W n cb b : ℕ} (hcb : cb + 2 ≤ W) (hok : digitsOk (mkDigC W n cb) b = true) :
    Deg n (litPoly W n cb b) ∧ (∀ t, ((litPoly W n cb b).coeff t).natAbs ≤ 2 ^ cb) ∧
      (litPoly W n cb b).eval (2 ^ W) = litVal b := by
  have hW : 0 < W := by omega
  -- the two tests
  have hok' : Nat.ble (Nat.shiftRight b 1) (Nat.mul (Nat.pow 2 cb) (ones W n)) = true ∧
      Nat.beq (Nat.land (litY W n cb b)
        (Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 (Nat.add cb 1))) (ones W n))) 0 = true := by
    have h := hok
    unfold digitsOk mkDigC at h
    unfold litY
    simpa only [Bool.and_eq_true] using h
  obtain ⟨h1, h2⟩ := hok'
  have hsh : Nat.shiftRight b 1 = b / 2 := by
    show b >>> 1 = b / 2
    rw [Nat.shiftRight_eq_div_pow, pow_one]
  rw [hsh] at h1
  have hm : b / 2 ≤ 2 ^ cb * ones W n := (ble_true_iff _ _).mp h1
  have hland : litY W n cb b &&& (2 ^ W - 2 ^ (cb + 1)) * ones W n = 0 := by
    have := Nat.eq_of_beq_eq_true h2
    simpa using this
  -- the number
  have hpar : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hY : (litY W n cb b : ℤ) = 2 ^ cb * (ones W n : ℤ) + litVal b := by
    unfold litY litVal
    rcases hpar with hp | hp
    · have hb : Nat.beq (Nat.land b 1) 1 = false := by
        have : Nat.land b 1 = 0 := by show b &&& 1 = 0; rw [Nat.and_one_is_mod]; exact hp
        rw [this]; rfl
      rw [hb, hsh, if_neg (by omega)]
      simp only [cond_false, Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
      push_cast; ring
    · have hb : Nat.beq (Nat.land b 1) 1 = true := by
        have : Nat.land b 1 = 1 := by show b &&& 1 = 1; rw [Nat.and_one_is_mod]; exact hp
        rw [this]; rfl
      rw [hb, hsh, if_pos hp]
      simp only [cond_true, Nat.sub_eq, Nat.mul_eq, Nat.pow_eq]
      rw [Nat.cast_sub hm]
      push_cast; ring
  have hYle : litY W n cb b ≤ 2 ^ (cb + 1) * ones W n := by
    have hlv : litVal b ≤ ((b / 2 : ℕ) : ℤ) := by
      unfold litVal; split_ifs <;> omega
    have : (litY W n cb b : ℤ) ≤ ((2 ^ (cb + 1) * ones W n : ℕ) : ℤ) := by
      rw [hY]; push_cast
      have : ((b / 2 : ℕ) : ℤ) ≤ 2 ^ cb * (ones W n : ℤ) := by exact_mod_cast hm
      rw [pow_succ]; linarith
    exact_mod_cast this
  have hYlt : litY W n cb b < 2 ^ (W * n) := by
    have h3 : 2 ^ (cb + 1) ≤ 2 ^ W - 1 := by
      have : 2 ^ (cb + 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have h4 : 2 ^ (cb + 1) * ones W n ≤ 2 ^ (W * n) - 1 := by
      rw [← ones_lt hW]; exact Nat.mul_le_mul_right _ h3
    have := Nat.two_pow_pos (W * n)
    omega
  have hdig := digits_lt_of_land hW (show cb + 1 ≤ W by omega) hYlt hland
  -- the digits as an encoding
  have hget : ∀ t, t < n → (digitsN W n (litY W n cb b)).getD t 0 < 2 ^ (cb + 1) := by
    intro t ht
    have hl : t < (digitsN W n (litY W n cb b)).length := by rw [length_digitsN]; exact ht
    rw [List.getD_eq_getElem _ _ hl]
    exact hdig _ (List.getElem_mem hl)
  have henc : litY W n cb b = enc W (2 ^ cb) n (litC W n cb b) := by
    unfold enc
    have hl : (List.range n).map (fun i => (litC W n cb b i + 2 ^ cb).toNat) = digitsN W n (litY W n cb b) := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_range, length_digitsN]
      · intro i h1 h2
        rw [List.getElem_map, List.getElem_range]
        unfold litC
        rw [sub_add_cancel, Int.toNat_natCast, List.getD_eq_getElem _ _ h2]
    rw [hl, ofDigits_digitsN n _ hYlt]
  have hcast := enc_cast hW (2 ^ cb) n (litC W n cb b) (fun i _ => by unfold litC; simp)
  rw [← henc, hY] at hcast
  have hval : ∑ i ∈ Finset.range n, litC W n cb b i * (2 ^ W) ^ i = litVal b := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [coeff_litPoly, if_neg (by omega)]
  · intro t
    rw [coeff_litPoly]
    split_ifs with ht
    · have h5 := hget t ht
      unfold litC
      have h6 : (((digitsN W n (litY W n cb b)).getD t 0 : ℕ) : ℤ) < 2 ^ (cb + 1) := by exact_mod_cast h5
      have h7 : (0 : ℤ) ≤ (((digitsN W n (litY W n cb b)).getD t 0 : ℕ) : ℤ) := Int.natCast_nonneg _
      have h8 : |(((digitsN W n (litY W n cb b)).getD t 0 : ℕ) : ℤ) - 2 ^ cb| ≤ 2 ^ cb := by
        rw [abs_le]; rw [pow_succ] at h6; constructor <;> linarith
      have h9 : (((((digitsN W n (litY W n cb b)).getD t 0 : ℕ) : ℤ) - 2 ^ cb).natAbs : ℤ) ≤ ((2 ^ cb : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; push_cast; exact h8
      exact_mod_cast h9
    · simp
  · rw [← hval]
    unfold litPoly
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp

/-! ## Fields of the shape -/

@[simp] theorem mkShp_W (W g r : ℕ) : (mkShp W g r).W = W := rfl
@[simp] theorem mkShp_g (W g r : ℕ) : (mkShp W g r).g = g := rfl
@[simp] theorem mkShp_r (W g r : ℕ) : (mkShp W g r).r = r := rfl
@[simp] theorem mkShp_G (W g r : ℕ) : (mkShp W g r).G = W * g := rfl
@[simp] theorem mkShp_maskG (W g r : ℕ) : (mkShp W g r).maskG = 2 ^ (W * g) - 1 := rfl
@[simp] theorem mkShp_modW (W g r : ℕ) : (mkShp W g r).modW = 2 ^ W - 1 := rfl
@[simp] theorem mkShp_rmG (W g r : ℕ) : (mkShp W g r).rmG = (2 ^ W - 2 ^ r) * ones W g := rfl
@[simp] theorem mkShp_hbG (W g r : ℕ) : (mkShp W g r).hbG = 2 ^ (W - 1) * ones W g := rfl
@[simp] theorem mkShp_hbR (W g r : ℕ) : (mkShp W g r).hbR = (2 ^ (W - 1) * ones W g) >>> r := rfl

theorem hbR_eq {W g r : ℕ} (hr : r + 1 ≤ W) : (2 ^ (W - 1) * ones W g) >>> r = 2 ^ (W - 1 - r) * ones W g := by
  rw [Nat.shiftRight_eq_div_pow]
  have : 2 ^ (W - 1) = 2 ^ r * 2 ^ (W - 1 - r) := by rw [← pow_add]; congr 1; omega
  rw [this, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]

/-! ## The coefficients of a row -/

/-- the blocks of a row: degrees and a bound of the coefficients -/
structure Bnd (g n : ℕ) (P : ℕ → Polynomial ℤ) (B : ℕ) : Prop where
  deg : ∀ k, k < n → Deg g (P k)
  coef : ∀ k, k < n → ∀ t, ((P k).coeff t).natAbs ≤ B

theorem Bnd.mono {g n : ℕ} {P : ℕ → Polynomial ℤ} {B B' : ℕ} (h : Bnd g n P B) (hB : B ≤ B') : Bnd g n P B' :=
  ⟨h.deg, fun k hk t => le_trans (h.coef k hk t) hB⟩

theorem coeff_flat_div {g n : ℕ} {P : ℕ → Polynomial ℤ} (hP : ∀ k, k < n → Deg g (P k)) (i : ℕ) (hi : i < g * n) :
    (flat g n P).coeff i = (P (i / g)).coeff (i % g) := by
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · simp at hi
    · exact h
  have hk : i / g < n := (Nat.div_lt_iff_lt_mul hg).mpr (by rw [Nat.mul_comm]; exact hi)
  have h1 := coeff_flat hP (i / g) (i % g) (Nat.mod_lt i hg)
  rw [Nat.div_add_mod, if_pos hk] at h1
  exact h1

theorem Bnd.flat_natAbs {g n : ℕ} {P : ℕ → Polynomial ℤ} {B : ℕ} (h : Bnd g n P B) (i : ℕ) (hi : i < g * n) :
    ((flat g n P).coeff i).natAbs ≤ B := by
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · simp at hi
    · exact h
  rw [coeff_flat_div h.deg i hi]
  exact h.coef _ ((Nat.div_lt_iff_lt_mul hg).mpr (by rw [Nat.mul_comm]; exact hi)) _

theorem inR_of_natAbs {W m : ℕ} (hW : 1 ≤ W) {c : ℕ → ℤ} {B : ℕ} (hc : ∀ i, i < m → (c i).natAbs ≤ B)
    (hB : B < 2 ^ (W - 1)) : InR W (2 ^ (W - 1)) m c := by
  intro i hi
  have h1 : ((c i).natAbs : ℤ) < 2 ^ (W - 1) := by
    have := lt_of_le_of_lt (hc i hi) hB
    exact_mod_cast this
  rw [Int.natCast_natAbs] at h1
  have h2 := abs_lt.mp h1
  have h3 : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega]
    exact pow_succ' 2 (W - 1)
  constructor <;> [linarith; (rw [h3]; linarith)]

theorem Bnd.inR {W g n : ℕ} (hW : 1 ≤ W) {P : ℕ → Polynomial ℤ} {B : ℕ} (h : Bnd g n P B) (hB : B < 2 ^ (W - 1)) :
    InR W (2 ^ (W - 1)) (g * n) (flat g n P).coeff :=
  inR_of_natAbs hW (fun i hi => h.flat_natAbs i hi) hB

/-- the biased number of a row -/
theorem biased_row {W g n : ℕ} (hW : 1 ≤ W) {P : ℕ → Polynomial ℤ} {B : ℕ} (h : Bnd g n P B) (hB : B < 2 ^ (W - 1))
    (a : PN) (ha : a.val = (flat g n P).eval (2 ^ W)) :
    biased (biasOf W (g * n)) a = enc W (2 ^ (W - 1)) (g * n) (flat g n P).coeff := by
  refine biased_eq_enc (by omega) (g * n) _ (fun i hi => ((h.inR hW hB) i hi).1) a ?_
  rw [ha, (Deg.flat h.deg).eval]

/-! ## Blocks -/

/-- **The block `k` of a row, rounded.** -/
theorem takeR_row {W g r n : ℕ} (hr : r + 1 ≤ W) {P : ℕ → Polynomial ℤ} {B : ℕ} (h : Bnd g n P B)
    (hB : B < 2 ^ (W - 1)) (a : PN) (ha : a.val = (flat g n P).eval (2 ^ W)) (k : ℕ) (hk : k < n) :
    takeR (mkShp W g r) (biased (biasOf W (g * n)) a) (W * g * k) =
      enc W (2 ^ (W - 1 - r)) g (fun t => (P k).coeff t / 2 ^ r) := by
  have hW : 1 ≤ W := by omega
  have hin := h.inR hW hB
  rw [biased_row hW h hB a ha]
  show Nat.shiftRight (Nat.land (Nat.land (Nat.shiftRight (enc W (2 ^ (W - 1)) (g * n) (flat g n P).coeff)
    (W * g * k)) (2 ^ (W * g) - 1)) ((2 ^ W - 2 ^ r) * ones W g)) r = _
  have h1 : Nat.land (Nat.shiftRight (enc W (2 ^ (W - 1)) (g * n) (flat g n P).coeff) (W * g * k)) (2 ^ (W * g) - 1) =
      enc W (2 ^ (W - 1)) g (fun t => (P k).coeff t) := by
    show (enc W (2 ^ (W - 1)) (g * n) (flat g n P).coeff >>> (W * g * k)) &&& (2 ^ (W * g) - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mul_assoc,
      enc_block (by omega) hin (g * k) g (by
        have : g * (k + 1) ≤ g * n := Nat.mul_le_mul_left g hk
        rw [Nat.mul_succ] at this; exact this)]
    apply enc_congr
    intro t ht
    rw [coeff_flat h.deg k t ht, if_pos hk]
  rw [h1]
  have hin2 : InR W (2 ^ (W - 1)) g (fun t => (P k).coeff t) :=
    inR_of_natAbs hW (fun t _ => h.coef k hk t) hB
  exact enc_round hr (le_refl g) hin2

/-- the value of a rounded block -/
theorem cast_rounded {W g r : ℕ} (hr : r + 1 ≤ W) {Q : Polynomial ℤ} {B : ℕ} (hQ : Deg g Q)
    (hc : ∀ t, (Q.coeff t).natAbs ≤ B) (hB : B < 2 ^ (W - 1)) :
    ((enc W (2 ^ (W - 1 - r)) g (fun t => Q.coeff t / 2 ^ r) : ℕ) : ℤ) =
      (rnd r Q).eval (2 ^ W) + (((2 ^ (W - 1) * ones W g) >>> r : ℕ) : ℤ) := by
  have hW : 1 ≤ W := by omega
  have hin := inR_of_natAbs hW (m := g) (fun t _ => hc t) hB
  rw [enc_cast (by omega) _ g _ (fun i hi => by
    have h1 := (hin i hi).1
    have h2 : (2 : ℤ) ^ (W - 1) = 2 ^ r * 2 ^ (W - 1 - r) := by rw [← pow_add]; congr 1; omega
    have h3 : (Q.coeff i + 2 ^ (W - 1)) / 2 ^ r = Q.coeff i / 2 ^ r + 2 ^ (W - 1 - r) := by
      rw [h2, Int.add_mul_ediv_left _ _ (by positivity)]
    rw [← h3]
    exact Int.ediv_nonneg h1 (by positivity)), hbR_eq hr]
  have h4 : ∑ i ∈ Finset.range g, Q.coeff i / 2 ^ r * ((2 : ℤ) ^ W) ^ i = (rnd r Q).eval (2 ^ W) := by
    rw [← (hQ.rnd r).eval]
    exact Finset.sum_congr rfl (fun i _ => by rw [coeff_rnd])
  rw [h4]
  push_cast
  ring

/-! ## Norms -/

/-- **The norm of a row.** -/
theorem normOf_row {W g n : ℕ} (hW : 2 ≤ W) {P : ℕ → Polynomial ℤ} {B : ℕ} (h : Bnd g n P B) (hB : B < 2 ^ (W - 1))
    (hs : ∑ k ∈ Finset.range n, nrm g (P k) < 2 ^ W - 1) (a : PN) (ha : a.val = (flat g n P).eval (2 ^ W)) :
    normOf W (g * n) a = ∑ k ∈ Finset.range n, nrm g (P k) := by
  have hW1 : 1 ≤ W := by omega
  have hsum : ∑ i ∈ Finset.range (g * n), ((flat g n P).coeff i).natAbs = ∑ k ∈ Finset.range n, nrm g (P k) := by
    rw [sum_range_mul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    unfold nrm
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [coeff_flat h.deg k t (Finset.mem_range.mp ht), if_pos (Finset.mem_range.mp hk)]
  show Nat.mod (pabsB W (biasOf W (g * n)) (Nat.sub (Nat.pow 2 (Nat.mul W (g * n))) 1)
    (biased (biasOf W (g * n)) a)) (Nat.sub (Nat.pow 2 W) 1) = _
  rw [biased_row hW1 h hB a ha]
  have hp := enc_pabs hW1 (h.inR hW1 hB)
  have hp' : pabsB W (biasOf W (g * n)) (Nat.sub (Nat.pow 2 (Nat.mul W (g * n))) 1)
      (enc W (2 ^ (W - 1)) (g * n) (flat g n P).coeff) =
      Nat.ofDigits (2 ^ W) ((List.range (g * n)).map (fun i => ((flat g n P).coeff i).natAbs)) := hp
  rw [hp']
  show Nat.ofDigits (2 ^ W) ((List.range (g * n)).map (fun i => ((flat g n P).coeff i).natAbs)) % (2 ^ W - 1) = _
  rw [ofDigits_sum_mod hW _ _ (by rw [hsum]; exact hs), hsum]

end Direct8.V2
