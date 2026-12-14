import Direct8.V2.Rows
import Direct8.V2.Stage1
import ThomsonCompact.Packed.Comp


/-!
# Version 2: algebra of rows

* `polyL`, `tm_poly`: the signed integer of a Taylor model (`tmSN`) is the value at `2^W` of the polynomial of
  its coefficients; its real value and its norm.
* `nrm_mul_le`: the norm of a product.
* `lin_rows`: a linear combination of rows whose scalars are values of polynomials is the row of the
  combinations of the blocks.
* `packGo_row`: the row of a list of literals.
-/

namespace Direct8.V2
open ThomsonCompact.Packed Polynomial

/-! ## Lists and sums -/

theorem horner_rangeR {R : Type} [CommSemiring R] (t : R) : ∀ (m : ℕ) (c : ℕ → R),
    horner t ((List.range m).map c) = ∑ i ∈ Finset.range m, c i * t ^ i
  | 0, c => by simp
  | m + 1, c => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, horner_cons, horner_rangeR t m (c ∘ Nat.succ),
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [Function.comp_apply, pow_zero, mul_one, Nat.succ_eq_add_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem list_eq_range_getD {α : Type} (l : List α) (d : α) : l = (List.range l.length).map (fun i => l.getD i d) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]

theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ m : ℕ,
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f m, Finset.sum_range_succ]
    simp

theorem zipWith_sum {α β : Type} (f : α → β → ℤ) (d1 : α) (d2 : β) : ∀ (l1 : List α) (l2 : List β),
    l1.length = l2.length →
    (List.zipWith f l1 l2).sum = ∑ m ∈ Finset.range l1.length, f (l1.getD m d1) (l2.getD m d2)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    have ih := zipWith_sum f d1 d2 l1 l2 (by simpa using h)
    rw [List.zipWith_cons_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-! ## The polynomial of a list of coefficients -/

/-- the polynomial with the coefficients `cs` -/
noncomputable def polyL (cs : List ℤ) : Polynomial ℤ := ∑ i ∈ Finset.range cs.length, C (cs.getD i 0) * X ^ i

theorem coeff_polyL (cs : List ℤ) (i : ℕ) : (polyL cs).coeff i = cs.getD i 0 := by
  unfold polyL
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range cs.length) i]
  by_cases h : i < cs.length
  · rw [if_pos (Finset.mem_range.mpr h)]
  · rw [if_neg (by simpa using h), List.getD_eq_default _ _ (by omega)]

theorem Deg_polyL (cs : List ℤ) : Deg cs.length (polyL cs) :=
  fun i hi => by rw [coeff_polyL, List.getD_eq_default _ _ hi]

theorem eval_polyL (cs : List ℤ) (t : ℤ) : (polyL cs).eval t = horner t cs := by
  rw [← (Deg_polyL cs).eval]
  conv_rhs => rw [list_eq_range_getD cs 0, horner_rangeR]
  exact Finset.sum_congr rfl (fun i _ => by rw [coeff_polyL])

theorem evR_polyL (cs : List ℤ) (t : ℝ) : evR (polyL cs) t = evalZ cs t := by
  rw [evR_eq_sum (Deg_polyL cs)]
  unfold evalZ
  conv_rhs => rw [list_eq_range_getD cs 0, List.map_map, horner_rangeR]
  exact Finset.sum_congr rfl (fun i _ => by rw [coeff_polyL]; rfl)

theorem nrm_polyL (cs : List ℤ) : nrm cs.length (polyL cs) = (cs.map Int.natAbs).sum := by
  unfold nrm
  conv_rhs => rw [list_eq_range_getD cs 0, List.map_map, list_sum_range]
  exact Finset.sum_congr rfl (fun i _ => by rw [coeff_polyL]; rfl)

/-! ## The signed integer of a Taylor model -/

theorem ones_mul_half_lt {W m : ℕ} (hW : 1 ≤ W) : 2 ^ (W - 1) * ones W m < 2 ^ (W * m) := by
  have h1 : (2 ^ W - 1) * ones W m = 2 ^ (W * m) - 1 := ones_lt (by omega)
  have h2 : 2 ^ (W - 1) ≤ 2 ^ W - 1 := by
    have : 2 ^ W = 2 * 2 ^ (W - 1) := by
      conv_lhs => rw [show W = (W - 1) + 1 by omega]
      exact pow_succ' 2 (W - 1)
    have := Nat.two_pow_pos (W - 1)
    omega
  have h3 := Nat.mul_le_mul_right (ones W m) h2
  have := Nat.two_pow_pos (W * m)
  omega

/-- the absolute value of a number with bounded digits -/
theorem abs_sum_lt {W m : ℕ} (hW : 1 ≤ W) {c : ℕ → ℤ} (hr : InR W (2 ^ (W - 1)) m c) :
    |∑ i ∈ Finset.range m, c i * (2 ^ W) ^ i| < 2 ^ (W * m) := by
  have hW0 : 0 < W := by omega
  have h1 := enc_cast hW0 (2 ^ (W - 1)) m c (fun i hi => (hr i hi).1)
  have h2 : ((enc W (2 ^ (W - 1)) m c : ℕ) : ℤ) < 2 ^ (W * m) := by exact_mod_cast enc_lt hW0 hr
  have h3 : (0 : ℤ) ≤ ((enc W (2 ^ (W - 1)) m c : ℕ) : ℤ) := Int.natCast_nonneg _
  have h4 : ((2 : ℤ) ^ (W - 1)) * (ones W m : ℤ) < 2 ^ (W * m) := by exact_mod_cast ones_mul_half_lt (m := m) hW
  have h5 : (0 : ℤ) ≤ ((2 : ℤ) ^ (W - 1)) * (ones W m : ℤ) := by positivity
  rw [abs_lt]
  constructor <;> linarith

variable {N S B W : ℕ}

theorem tmSN_val (hg : Good N S B W) (hN : 1 ≤ N) {T : TM} {cs : List ℤ} {al : List ℕ}
    (hR : Rep (mkCtx N S B W) T cs al) : (tmSN (mkCtx N S B W) T).val = horner (2 ^ W) cs := by
  have hW : 1 ≤ W := by have := hg.BW; omega
  have hlen : cs.length = N + 1 := hR.lcs
  -- the bound of the value
  have hin : InR W (2 ^ (W - 1)) (N + 1) (fun i => cs.getD i 0) := by
    refine inR_of_natAbs hW (B := 2 ^ B - 1) (fun i hi => ?_) ?_
    · have hmem : cs.getD i 0 ∈ cs := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have h1 := hR.coeff_lt _ hmem
      have h2 : ((cs.getD i 0).natAbs : ℤ) < ((2 ^ B : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; push_cast; exact h1
      have h3 : (cs.getD i 0).natAbs < 2 ^ B := by exact_mod_cast h2
      omega
    · have h1 : 2 ^ B ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by have := hg.BW; omega)
      have := Nat.two_pow_pos B
      omega
  have hv : horner (2 ^ W : ℤ) cs = ∑ i ∈ Finset.range (N + 1), cs.getD i 0 * (2 ^ W) ^ i := by
    conv_lhs => rw [list_eq_range_getD cs 0, horner_rangeR, hlen]
  have habs := abs_sum_lt hW hin
  rw [← hv] at habs
  have hK : (2 : ℤ) ^ (W * (N + 1)) ≤ 2 ^ (W * (2 * N + 1) - 1) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : W * (N + 1) + W * N = W * (2 * N + 1) := by ring
    have : 1 ≤ W * N := Nat.mul_pos hW hN
    omega
  have hK2 : (2 : ℤ) ^ (W * (2 * N + 1)) = 2 * 2 ^ (W * (2 * N + 1) - 1) := by
    have h1 : 1 ≤ W * (2 * N + 1) := Nat.mul_pos hW (by omega)
    conv_lhs => rw [show W * (2 * N + 1) = (W * (2 * N + 1) - 1) + 1 by omega]
    exact pow_succ' 2 _
  have hlo := (abs_lt.mp habs).1
  have hhi := (abs_lt.mp habs).2
  have hTv : (T.v : ℤ) = horner (2 ^ W : ℤ) cs % 2 ^ (W * (2 * N + 1)) := hR.hv
  have hTlt : (T.v : ℤ) < 2 ^ (W * (2 * N + 1)) := by
    rw [hTv]; exact Int.emod_lt_of_pos _ (by positivity)
  have hpos : (0 : ℤ) < 2 ^ (W * (2 * N + 1) - 1) := by positivity
  show (cond (Nat.blt T.v (Nat.pow 2 (Nat.sub (W * (2 * N + 1)) 1))) (⟨false, T.v⟩ : SN)
    ⟨true, Nat.sub (2 ^ (W * (2 * N + 1))) T.v⟩).val = _
  by_cases hneg : 0 ≤ horner (2 ^ W : ℤ) cs
  · have e : (T.v : ℤ) = horner (2 ^ W : ℤ) cs := by
      rw [hTv, Int.emod_eq_of_lt hneg (by linarith)]
    have hlt : T.v < 2 ^ (W * (2 * N + 1) - 1) := by
      have : (T.v : ℤ) < ((2 ^ (W * (2 * N + 1) - 1) : ℕ) : ℤ) := by push_cast; rw [e]; linarith
      exact_mod_cast this
    have hb : Nat.blt T.v (Nat.pow 2 (Nat.sub (W * (2 * N + 1)) 1)) = true := (blt_true_iff _ _).mpr hlt
    rw [hb]
    simp only [cond_true, SN.val, Bool.false_eq_true, if_false]
    exact e
  · have hneg' : horner (2 ^ W : ℤ) cs < 0 := by omega
    have e : (T.v : ℤ) = horner (2 ^ W : ℤ) cs + 2 ^ (W * (2 * N + 1)) := by
      rw [hTv, ← Int.add_mul_emod_self_left (horner (2 ^ W : ℤ) cs) (2 ^ (W * (2 * N + 1))) 1, mul_one,
        Int.emod_eq_of_lt (by linarith) (by linarith)]
    have hge : 2 ^ (W * (2 * N + 1) - 1) ≤ T.v := by
      have : ((2 ^ (W * (2 * N + 1) - 1) : ℕ) : ℤ) ≤ (T.v : ℤ) := by push_cast; rw [e]; linarith
      exact_mod_cast this
    have hTle : T.v ≤ 2 ^ (W * (2 * N + 1)) := by
      have : (T.v : ℤ) ≤ ((2 ^ (W * (2 * N + 1)) : ℕ) : ℤ) := by push_cast; exact hTlt.le
      exact_mod_cast this
    have hb : Nat.blt T.v (Nat.pow 2 (Nat.sub (W * (2 * N + 1)) 1)) = false := (blt_false_iff _ _).mpr hge
    rw [hb]
    simp only [cond_false, SN.val, if_true]
    show -(((2 ^ (W * (2 * N + 1)) - T.v : ℕ)) : ℤ) = _
    rw [Nat.cast_sub hTle]
    push_cast
    linarith

/-- **The polynomial of an enclosure.** -/
theorem tm_poly (hg : Good N S B W) (hN : 1 ≤ N) {T : TM} {f : ℝ → ℝ} (h : Encl (mkCtx N S B W) T f) :
    ∃ F : Polynomial ℤ, Deg (N + 1) F ∧ (tmSN (mkCtx N S B W) T).val = F.eval (2 ^ W) ∧ nrm (N + 1) F ≤ T.s ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t - evR F t / 2 ^ S| ≤ (T.e : ℝ) / 2 ^ S := by
  obtain ⟨cs, al, hR, hf⟩ := h
  have hlen : cs.length = N + 1 := hR.lcs
  refine ⟨polyL cs, ?_, ?_, ?_, ?_⟩
  · rw [← hlen]; exact Deg_polyL cs
  · rw [tmSN_val hg hN hR, eval_polyL]
  · rw [← hlen, nrm_polyL]; exact hR.sum_natAbs_le
  · intro t ht
    rw [evR_polyL]
    exact hf t ht

/-! ## The norm of a product -/

/-- the polynomial of the absolute values of the coefficients `i < a` -/
noncomputable def absP (a : ℕ) (P : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range a, C ((P.coeff i).natAbs : ℤ) * X ^ i

theorem coeff_absP (a : ℕ) (P : Polynomial ℤ) (i : ℕ) :
    (absP a P).coeff i = if i < a then ((P.coeff i).natAbs : ℤ) else 0 := by
  unfold absP
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range a) i]
  simp only [Finset.mem_range]

theorem Deg_absP (a : ℕ) (P : Polynomial ℤ) : Deg a (absP a P) :=
  fun i hi => by rw [coeff_absP, if_neg (by omega)]

theorem eval_one_absP (a : ℕ) (P : Polynomial ℤ) : (absP a P).eval 1 = (nrm a P : ℤ) := by
  rw [← (Deg_absP a P).eval]
  unfold nrm
  push_cast
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [coeff_absP, if_pos (Finset.mem_range.mp hi)]
  simp

theorem natAbs_coeff_mul_le_abs {a b : ℕ} {P Q : Polynomial ℤ} (hP : Deg a P) (hQ : Deg b Q) (n : ℕ) :
    (((P * Q).coeff n).natAbs : ℤ) ≤ (absP a P * absP b Q).coeff n := by
  rw [coeff_mul, coeff_mul]
  calc (((∑ x ∈ Finset.antidiagonal n, P.coeff x.1 * Q.coeff x.2).natAbs : ℕ) : ℤ)
      ≤ ((∑ x ∈ Finset.antidiagonal n, (P.coeff x.1 * Q.coeff x.2).natAbs : ℕ) : ℤ) := by
        exact_mod_cast Int.natAbs_sum_le _ _
    _ = ∑ x ∈ Finset.antidiagonal n, (absP a P).coeff x.1 * (absP b Q).coeff x.2 := by
        push_cast
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [coeff_absP, coeff_absP]
        by_cases h1 : x.1 < a
        · by_cases h2 : x.2 < b
          · rw [if_pos h1, if_pos h2, Int.natCast_natAbs, Int.natCast_natAbs, abs_mul]
          · rw [if_neg h2, hQ x.2 (by omega)]; simp
        · rw [if_neg h1, hP x.1 (by omega)]; simp

/-- **The norm of a product.** -/
theorem nrm_mul_le {a b : ℕ} {P Q : Polynomial ℤ} (hP : Deg a P) (hQ : Deg b Q) :
    nrm (a + b - 1) (P * Q) ≤ nrm a P * nrm b Q := by
  have hdeg : Deg (a + b - 1) (absP a P * absP b Q) := (Deg_absP a P).mul (Deg_absP b Q)
  have h1 : ((nrm (a + b - 1) (P * Q) : ℕ) : ℤ) ≤ ∑ i ∈ Finset.range (a + b - 1), (absP a P * absP b Q).coeff i := by
    unfold nrm
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => natAbs_coeff_mul_le_abs hP hQ i)
  have h2 : ∑ i ∈ Finset.range (a + b - 1), (absP a P * absP b Q).coeff i = (nrm a P : ℤ) * (nrm b Q : ℤ) := by
    have := hdeg.eval 1
    simp only [one_pow, mul_one] at this
    rw [this, eval_mul, eval_one_absP, eval_one_absP]
  rw [h2] at h1
  exact_mod_cast h1

theorem nrm_mono {m m' : ℕ} (P : Polynomial ℤ) (h : m ≤ m') : nrm m P ≤ nrm m' P := by
  unfold nrm
  exact Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) h))

theorem nrm_eq_of_deg {m m' : ℕ} {P : Polynomial ℤ} (hP : Deg m P) (h : m ≤ m') : nrm m' P = nrm m P := by
  unfold nrm
  symm
  refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) h))
    (fun i _ hi => ?_)
  have : m ≤ i := by
    by_contra hlt
    exact hi (Finset.mem_range.mpr (by omega))
  rw [hP i this]; rfl

/-! ## Linear combinations of rows -/

theorem flat_sum_mul {g n M : ℕ} (Q : ℕ → Polynomial ℤ) (P : ℕ → ℕ → Polynomial ℤ) :
    ∑ m ∈ Finset.range M, Q m * flat g n (P m) = flat g n (fun k => ∑ m ∈ Finset.range M, Q m * P m k) := by
  unfold flat
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun m _ => by ring))

/-- **A linear combination of rows with polynomial scalars.** -/
theorem lin_rows {W g n : ℕ} (qs : List Sc) (rows : List SN) (hl : qs.length = rows.length)
    (Q : ℕ → Polynomial ℤ) (P : ℕ → ℕ → Polynomial ℤ)
    (hq : ∀ m, m < qs.length → scVal (qs.getD m (false, 0)) = (Q m).eval (2 ^ W))
    (hr : ∀ m, m < qs.length → (rows.getD m ⟨false, 0⟩).val = (flat g n (P m)).eval (2 ^ W)) :
    (linGoR qs rows 0 0).val =
      (flat g n (fun k => ∑ m ∈ Finset.range qs.length, Q m * P m k)).eval (2 ^ W) := by
  have h1 := lin_val qs rows
  have h1' : (linGoR qs rows 0 0).val = (List.zipWith (fun s r => scVal s * r.val) qs rows).sum := h1
  rw [h1', zipWith_sum _ (false, 0) ⟨false, 0⟩ qs rows hl, ← flat_sum_mul, eval_finsetSum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [eval_mul, hq m (Finset.mem_range.mp hm), hr m (Finset.mem_range.mp hm)]

/-! ## Rows of literals -/

theorem packSum_up (G : ℕ) : ∀ (bs : List ℕ) (off : ℕ),
    packSum G false bs off = ∑ k ∈ Finset.range bs.length, litVal (bs.getD k 0) * 2 ^ (off + G * k)
  | [], _ => by simp [packSum]
  | b :: bs, off => by
    show litVal b * 2 ^ off + packSum G false bs (off + G) = _
    rw [packSum_up G bs (off + G), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 2
    ring

/-- the blocks of a row of literals -/
noncomputable def rowP (W hs cb : ℕ) (bs : List ℕ) (k : ℕ) : Polynomial ℤ :=
  if k < bs.length then litPoly W hs cb (bs.getD k 0) else 0

/-- **The row of a list of literals.** -/
theorem packGo_row {W g hs cb n : ℕ} (hcb : cb + 2 ≤ W) (bs : List ℕ) (hlen : bs.length ≤ n)
    (hok : ∀ b ∈ bs, digitsOk (mkDigC W hs cb) b = true) :
    (packGo (W * g) false bs 0 0 0).val = (flat g n (rowP W hs cb bs)).eval (2 ^ W) := by
  rw [packGo_val, packSum_up, eval_flat]
  simp only [Nat.cast_zero, sub_zero, zero_add]
  have hsub : Finset.range bs.length ⊆ Finset.range n :=
    fun k hk => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hlen)
  rw [← Finset.sum_subset hsub (fun k _ hk => by
    have : ¬ k < bs.length := fun h => hk (Finset.mem_range.mpr h)
    simp [rowP, this])]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  have hmem : bs.getD k 0 ∈ bs := by rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
  rw [rowP, if_pos hk', (litPoly_spec hcb (hok _ hmem)).2.2, ← pow_mul, Nat.mul_assoc]

theorem rowP_bnd {W g hs cb n : ℕ} (hcb : cb + 2 ≤ W) (hg : hs ≤ g) (bs : List ℕ)
    (hok : ∀ b ∈ bs, digitsOk (mkDigC W hs cb) b = true) : Bnd g n (rowP W hs cb bs) (2 ^ cb) := by
  constructor
  · intro k _
    unfold rowP
    split_ifs with h
    · have hmem : bs.getD k 0 ∈ bs := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
      exact ((litPoly_spec hcb (hok _ hmem)).1).mono hg
    · exact Deg.zero g
  · intro k _ t
    unfold rowP
    split_ifs with h
    · have hmem : bs.getD k 0 ∈ bs := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
      exact (litPoly_spec hcb (hok _ hmem)).2.1 t
    · simp

theorem rowP_deg {W hs cb : ℕ} (hcb : cb + 2 ≤ W) (bs : List ℕ)
    (hok : ∀ b ∈ bs, digitsOk (mkDigC W hs cb) b = true) (k : ℕ) : Deg hs (rowP W hs cb bs k) := by
  unfold rowP
  split_ifs with h
  · have hmem : bs.getD k 0 ∈ bs := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
    exact (litPoly_spec hcb (hok _ hmem)).1
  · exact Deg.zero hs

end Direct8.V2
