import Direct8.V2.All1
import Direct8.V2.All

/-! Amalgamation (`tools/pilot/merge.py`) of 33 modules, in this order:
  Direct8.V2.MomG
  Direct8.V2.MomH
  Direct8.V2.MomI
  Direct8.V2.Tile
  Direct8.V2.RowA
  Direct8.V2.RowB
  Direct8.V2.RowC
  Direct8.V2.RowD
  Direct8.V2.RowE
  Direct8.V2.RowG
  Direct8.V2.RowH
  Direct8.V2.RowI
  Direct8.V2.RowJ
  Direct8.V2.RowK
  Direct8.V2.RowL
  Direct8.V2.RowM
  Direct8.V2.RowN
  Direct8.V2.LayG
  Direct8.V2.Bits
  Direct8.V2.ChebB
  Direct8.V2.TestA
  Direct8.V2.TestB
  Direct8.V2.TestC
  Direct8.V2.TestD
  Direct8.V2.TestE
  Direct8.V2.TestF
  Direct8.V2.ConvA
  Direct8.V2.ConvB
  Direct8.V2.CompA
  Direct8.V2.CompB
  Direct8.V2.CompC
  Direct8.V2.CompD
  Direct8.V2.Glue
-/

-- ===================== Direct8.V2.MomG =====================
section


/-!
# Version 2, stage B of the moment blocks: the rounded rows

* `sub_round`: the residue of `X - Y` plus the bias, masked and rounded (the rows of the moment blocks of a point
  and the rows of one coordinate);
* `momRow_spec`: the row of the three pairs of a point;
* `eP`, `tgtP`, `eF`: the polynomials of the row of one coordinate (the diagonal pair, the pair with `1` for
  `k = 0`, and the target in the block `0`); `eRow_spec`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-- **The residue of `X - Y` plus the bias, masked and rounded.** -/
theorem sub_round {g r n : ℕ} (hr : r + 1 ≤ W) {F : ℕ → Polynomial ℤ} {Bd : ℕ} (hF : Bnd g n F Bd)
    (hB : Bd < 2 ^ (W - 1)) (X Y : ℕ)
    (h : (X : ℤ) - (Y : ℤ) ≡ (flat g n F).eval (2 ^ W) [ZMOD 2 ^ (W * (n * g + 1))]) :
    Nat.shiftRight (Nat.land (Nat.land (Nat.add X (Nat.sub
        (Nat.add (biasOf W (Nat.mul n g)) (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul n g) 1))))
        (Nat.land Y (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul n g) 1))) 1))))
      (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul n g) 1))) 1))
      (Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 r)) (ones W (Nat.mul n g)))) r =
    enc W (2 ^ (W - 1 - r)) (g * n) (fun t => (flat g n F).coeff t / 2 ^ r) := by
  have hng : Nat.mul n g = g * n := Nat.mul_comm n g
  rw [hng]
  set K := W * (g * n + 1) with hKdef
  have hK' : W * (n * g + 1) = K := by rw [hKdef, Nat.mul_comm n g]
  rw [hK'] at h
  have hL := land_mask_lt K Y
  have hLm := land_mask_modEq K Y
  set L := Y &&& (2 ^ K - 1) with hLdef
  have hV : ((X + (biasOf W (g * n) + 2 ^ K - L) : ℕ) : ℤ) ≡
      (flat g n F).eval (2 ^ W) + ((biasOf W (g * n) : ℕ) : ℤ) [ZMOD 2 ^ K] := by
    have e : ((X + (biasOf W (g * n) + 2 ^ K - L) : ℕ) : ℤ) =
        ((X : ℤ) + ((biasOf W (g * n) : ℕ) : ℤ)) + 2 ^ K - (L : ℤ) := by
      have : L ≤ biasOf W (g * n) + 2 ^ K := by omega
      push_cast [Nat.cast_sub this]
      ring
    rw [e]
    have h2K : (2 : ℤ) ^ K ≡ 0 [ZMOD 2 ^ K] := Int.emod_self
    have h1 := ((Int.ModEq.refl ((X : ℤ) + ((biasOf W (g * n) : ℕ) : ℤ))).add h2K).sub hLm
    refine h1.trans ?_
    have e2 : (X : ℤ) + ((biasOf W (g * n) : ℕ) : ℤ) + 0 - (Y : ℤ) =
        ((X : ℤ) - (Y : ℤ)) + ((biasOf W (g * n) : ℕ) : ℤ) := by ring
    rw [e2]
    exact h.add_right _
  exact round_core hr (Nat.mul_le_mul_left _ (Nat.le_succ _)) hF hB _ hV

/-! ## The row of the three pairs of a point -/

/-- **The row of the moment blocks of a point (the three pairs), rounded.** -/
theorem momRow_spec {g r : ℕ} (hr : r + 1 ≤ W) (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g + 1)
    {IR2 A : TM} {cts : List TM} (hS : MSet N S B W g r cert IR2 A cts) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube)
    (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) (tab : List (List PairE))
    (htab : tab = pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0)
    {Bd : ℕ} (hF : Bnd g (nMom cert.ms) (momF W (N + 1) cert.cb cert.ms i0 i1 i2) Bd) (hB : Bd < 2 ^ (W - 1)) :
    Nat.shiftRight (Nat.land (Nat.land (Nat.add
        (momPair tab i1 i2 i0 (momPair tab i0 i2 i1 (momPair tab i0 i1 i2 ⟨0, 0⟩))).acc (Nat.sub
        (Nat.add (biasOf W (Nat.mul (nMom cert.ms) g)) (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))))
        (Nat.land (Nat.mul half128 (momPair tab i1 i2 i0 (momPair tab i0 i2 i1 (momPair tab i0 i1 i2 ⟨0, 0⟩))).cs)
          (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))) 1))))
      (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))) 1))
      (Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 r)) (ones W (Nat.mul (nMom cert.ms) g)))) r =
    enc W (2 ^ (W - 1 - r)) (g * nMom cert.ms)
      (fun t => (flat g (nMom cert.ms) (momF W (N + 1) cert.cb cert.ms i0 i1 i2)).coeff t / 2 ^ r) := by
  have hc := mom_congr cert hcb hgs hS i0 i1 i2 h0 h1 h2 tab htab
  refine sub_round hr hF hB _ _ ?_
  have e : ((Nat.mul half128 (momPair tab i1 i2 i0 (momPair tab i0 i2 i1 (momPair tab i0 i1 i2 ⟨0, 0⟩))).cs : ℕ) : ℤ) =
      170141183460469231731687303715884105728 *
        ((momPair tab i1 i2 i0 (momPair tab i0 i2 i1 (momPair tab i0 i1 i2 ⟨0, 0⟩))).cs : ℤ) := by
    show ((170141183460469231731687303715884105728 * _ : ℕ) : ℤ) = _
    push_cast
    rfl
  rw [e]
  exact hc

/-! ## Dot products of naturals -/

theorem dotGo_sum : ∀ (ls rs : List ℕ) (acc : ℕ), ls.length = rs.length →
    dotGo ls rs acc = acc + ∑ k ∈ Finset.range ls.length, rs.getD k 0 * ls.getD k 0
  | [], [], acc, _ => by simp [dotGo]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | l :: ls, r :: rs, acc, h => by
    show dotGo ls rs (acc + r * l) = _
    rw [dotGo_sum ls rs _ (by simpa using h), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem dotGo_single (a : ℕ) : ∀ (rows : List ℕ) (acc : ℕ), dotGo [a] rows acc = acc + rows.getD 0 0 * a
  | [], acc => by simp [dotGo]
  | r :: rs, acc => by
    show dotGo [] rs (acc + r * a) = _
    cases rs <;> simp [dotGo]

theorem powList_spec (x : ℕ) : ∀ (n cur : ℕ), (powList x n cur).length = n ∧
    ∀ i, i < n → (powList x n cur).getD i 0 = cur * x ^ i
  | 0, _ => ⟨rfl, fun i hi => by omega⟩
  | n + 1, cur => by
    obtain ⟨h1, h2⟩ := powList_spec x n (Nat.mul cur x)
    have hdef : powList x (n + 1) cur = cur :: powList x n (Nat.mul cur x) := rfl
    rw [hdef]
    refine ⟨by rw [List.length_cons, h1], fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ, h2 i (by omega)]
      show cur * x * x ^ i = _
      rw [pow_succ]; ring

/-! ## The pairs of one coordinate -/

/-- the blocks of the pairs of one coordinate `U`: the diagonal pair with the weights `512 (64 - U²)^k` and, for
`k = 0`, the pair with `8` with the weight `1024` -/
def eP (W hs cb : ℕ) (ms : List MSpec) (U : ℤ) (b : ℕ) : Polynomial ℤ :=
  (∑ k ∈ Finset.range ms.length, C (512 * (64 - U * U) ^ k) *
    pairF W hs cb (ms.getD k mspec0) (1 + mOff ms k) U U b) +
  C 1024 * pairF W hs cb (ms.getD 0 mspec0) (1 + mOff ms 0) U 8 b

/-- the rows with alternating signs, as residues modulo `M = tk` -/
theorem negAlt_spec (tk : ℕ) (M : ℤ) (hM : (tk : ℤ) = M) : ∀ (rows : List ℕ) (odd : Bool),
    (∀ k, k < rows.length → rows.getD k 0 ≤ tk) →
    (negAlt tk rows odd).length = rows.length ∧
    ∀ k, ((negAlt tk rows odd).getD k 0 : ℤ) ≡ (if odd then -1 else 1) * (-1) ^ k * (rows.getD k 0 : ℤ) [ZMOD M]
  | [], odd, _ => ⟨rfl, fun k => by
      have e1 : (negAlt tk [] odd).getD k 0 = 0 := by simp [negAlt]
      have e2 : ([] : List ℕ).getD k 0 = 0 := by simp
      rw [e1, e2, Nat.cast_zero, mul_zero]⟩
  | r :: rs, odd, h => by
    have hdef : negAlt tk (r :: rs) odd = cond odd (Nat.sub tk r) r :: negAlt tk rs (!odd) := rfl
    obtain ⟨l1, l2⟩ := negAlt_spec tk M hM rs (!odd) (fun k hk => by
      have := h (k + 1) (by rw [List.length_cons]; omega)
      rwa [List.getD_cons_succ] at this)
    rw [hdef]
    refine ⟨by rw [List.length_cons, l1, List.length_cons], fun k => ?_⟩
    cases k with
    | zero =>
      rw [List.getD_cons_zero, List.getD_cons_zero]
      have hr : r ≤ tk := by
        have := h 0 (by rw [List.length_cons]; omega)
        rwa [List.getD_cons_zero] at this
      cases odd
      · show ((r : ℕ) : ℤ) ≡ _ [ZMOD M]
        simp
      · show (((tk - r : ℕ)) : ℤ) ≡ _ [ZMOD M]
        rw [Nat.cast_sub hr, hM]
        have e : M - (r : ℤ) = (if true = true then -1 else 1) * (-1) ^ 0 * (r : ℤ) + M := by simp; ring
        rw [e]
        exact Int.add_modEq_right
    | succ k =>
      rw [List.getD_cons_succ, List.getD_cons_succ]
      refine (l2 k).trans ?_
      have e : (if (!odd) = true then (-1 : ℤ) else 1) * (-1) ^ k * (rs.getD k 0 : ℤ) =
          (if odd = true then (-1 : ℤ) else 1) * (-1) ^ (k + 1) * (rs.getD k 0 : ℤ) := by
        cases odd <;> simp [pow_succ]
      rw [e]

/-- the weighted sum of the rows of the pairs of one coordinate, as in `eRow` (`tk`: the modulus of the rows) -/
def eSum (dh : ℕ) (tab : List (List PairE)) (tk iu : ℕ) : ℕ :=
  dotGoR [1024] ((tab.getD (cond (Nat.ble iu 16) iu 16) []).getD
      (cond (Nat.ble iu 16) (Nat.sub 16 iu) (Nat.sub iu 16)) ⟨[], 0⟩).rows
    (dotGoR ((powList (Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8))) dh 1).map (fun x => Nat.mul 512 x))
      (cond (Nat.ble iu 16) ((tab.getD iu []).getD 0 ⟨[], 0⟩).rows
        (negAlt tk ((tab.getD iu []).getD 0 ⟨[], 0⟩).rows false)) 0)

theorem eP_congr {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g + 1)
    {IR2 A : TM} {cts : List TM} (hS : MSet N S B W g r cert IR2 A cts) (hpos : 0 < cert.ms.length)
    (iu : ℕ) (hiu : iu ≤ 8 + cert.cube) (dh : ℕ) (hdh : dh = cert.ms.length) (tab : List (List PairE))
    (htab : tab = pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0) :
    ((eSum dh tab (2 ^ KMof W g cert) iu : ℕ) : ℤ) ≡
      (flat g (nMom cert.ms) (eP W (N + 1) cert.cb cert.ms ((iu : ℤ) - 8))).eval (2 ^ W) [ZMOD 2 ^ KMof W g cert] := by
  subst htab
  have h8 := hS.c8
  have h10 := hS.c10
  have h18 : iu ≤ 18 := by omega
  have h16 : 16 ≤ 8 + cert.cube := by omega
  set Ms := mMs N S B W g r cert IR2 A cts with hMs
  have hrl : ∀ lo hi, (pairRows (mkShp W g r) (2 ^ KMof W g cert) lo hi Ms).length = cert.ms.length := by
    intro lo hi
    rw [pairRows_eq, List.length_map, hMs, length_mMs]
  -- the weights
  set dU := Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8)) with hdU
  obtain ⟨p1, p2⟩ := powList_spec dU dh 1
  have hwl : ((powList dU dh 1).map (fun x => Nat.mul 512 x)).length = cert.ms.length := by
    rw [List.length_map, p1, hdh]
  have hws : ∀ k, k < cert.ms.length → ((powList dU dh 1).map (fun x => Nat.mul 512 x)).getD k 0 = 512 * dU ^ k := by
    intro k hk
    rw [getD_map' _ _ k 0 0 (by rw [p1, hdh]; exact hk), p2 k (by rw [hdh]; exact hk)]
    show 512 * (1 * dU ^ k) = _
    rw [Nat.one_mul]
  -- the diagonal pair
  have e1 : ((pairTab (mkShp W g r) (2 ^ KMof W g cert) Ms 19 0).getD iu []).getD 0 ⟨[], 0⟩ =
      ⟨pairRows (mkShp W g r) (2 ^ KMof W g cert) iu iu Ms, sumN (pairRows (mkShp W g r) (2 ^ KMof W g cert) iu iu Ms)⟩ := by
    have := tab_getD (mkShp W g r) (2 ^ KMof W g cert) Ms iu iu (le_refl _) h18
    rw [Nat.sub_self] at this
    exact this
  have hXk := fun k (hk : k < cert.ms.length) => pairRow_k cert hcb hgs hS k hk iu iu hiu hiu
  have hdiag : ∃ rows' : List ℕ, rows'.length = cert.ms.length ∧
      cond (Nat.ble iu 16) (pairRows (mkShp W g r) (2 ^ KMof W g cert) iu iu Ms)
        (negAlt (2 ^ KMof W g cert) (pairRows (mkShp W g r) (2 ^ KMof W g cert) iu iu Ms) false) = rows' ∧
      ∀ k, k < cert.ms.length → (rows'.getD k 0 : ℤ) * ((512 * dU ^ k : ℕ) : ℤ) ≡
        512 * (64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8)) ^ k *
          (flat g (nMom cert.ms) (pairF W (N + 1) cert.cb (cert.ms.getD k mspec0) (1 + mOff cert.ms k)
            ((iu : ℤ) - 8) ((iu : ℤ) - 8))).eval (2 ^ W) [ZMOD 2 ^ KMof W g cert] := by
    have a1 : (0 : ℤ) ≤ (iu : ℤ) := Int.natCast_nonneg _
    have ecast : ∀ k, ((512 * dU ^ k : ℕ) : ℤ) = 512 * (dU : ℤ) ^ k := fun k => by push_cast; ring
    rcases Nat.lt_or_ge 16 iu with h | h
    · -- outside of the cube: `64 - U²` is negative
      have a2 : (17 : ℤ) ≤ (iu : ℤ) := by exact_mod_cast h
      have hneg : 64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8) ≤ 0 := by nlinarith [mul_self_nonneg ((iu : ℤ) - 17)]
      have hdUz : (dU : ℤ) = -(64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8)) := by
        show ((Int.natAbs (64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8)) : ℕ) : ℤ) = _
        exact Int.ofNat_natAbs_of_nonpos hneg
      obtain ⟨l1, l2⟩ := negAlt_spec (2 ^ KMof W g cert) (2 ^ KMof W g cert) (by simp)
        (pairRows (mkShp W g r) (2 ^ KMof W g cert) iu iu Ms) false
        (fun k hk => le_of_lt (hXk k (by rw [hrl] at hk; exact hk)).1)
      refine ⟨_, by rw [l1, hrl], by rw [(ble_false_iff _ _).mpr h]; rfl, fun k hk => ?_⟩
      have h3 : ((negAlt (2 ^ KMof W g cert) (pairRows (mkShp W g r) (2 ^ KMof W g cert) iu iu Ms) false).getD k 0 : ℤ) ≡
          (-1) ^ k * (flat g (nMom cert.ms) (pairF W (N + 1) cert.cb (cert.ms.getD k mspec0) (1 + mOff cert.ms k)
            ((iu : ℤ) - 8) ((iu : ℤ) - 8))).eval (2 ^ W) [ZMOD 2 ^ KMof W g cert] := by
        have := (l2 k).trans (Int.ModEq.mul_left _ (hXk k hk).2)
        simpa using this
      rw [ecast, hdUz]
      refine (Int.ModEq.mul_right _ h3).trans ?_
      have e2 : ∀ (D X : ℤ), (-1) ^ k * X * (512 * (-D) ^ k) = 512 * D ^ k * X := by
        intro D X
        have : (-D) ^ k * (-1) ^ k = D ^ k := by rw [← mul_pow, neg_mul_neg, mul_one]
        calc (-1) ^ k * X * (512 * (-D) ^ k) = 512 * ((-D) ^ k * (-1) ^ k) * X := by ring
          _ = 512 * D ^ k * X := by rw [this]
      rw [e2]
    · have a2 : (iu : ℤ) ≤ 16 := by exact_mod_cast h
      have hnn : (0 : ℤ) ≤ 64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8) := by nlinarith [mul_nonneg a1 (sub_nonneg.mpr a2)]
      have hdUz : (dU : ℤ) = 64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8) := by
        show ((Int.natAbs (64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8)) : ℕ) : ℤ) = _
        exact Int.natAbs_of_nonneg hnn
      refine ⟨_, hrl iu iu, by rw [(ble_true_iff _ _).mpr h]; rfl, fun k hk => ?_⟩
      rw [ecast, hdUz, mul_comm]
      exact Int.ModEq.mul_left _ (hXk k hk).2
  obtain ⟨rows', hl', hrows', hterm⟩ := hdiag
  -- the pair with `8`
  have hpair8 : ∃ rows8 : List ℕ,
      ((pairTab (mkShp W g r) (2 ^ KMof W g cert) Ms 19 0).getD (cond (Nat.ble iu 16) iu 16) []).getD
        (cond (Nat.ble iu 16) (Nat.sub 16 iu) (Nat.sub iu 16)) ⟨[], 0⟩ = ⟨rows8, sumN rows8⟩ ∧
      ((rows8.getD 0 0 : ℕ) : ℤ) ≡ (flat g (nMom cert.ms) (pairF W (N + 1) cert.cb (cert.ms.getD 0 mspec0)
          (1 + mOff cert.ms 0) ((iu : ℤ) - 8) 8)).eval (2 ^ W) [ZMOD 2 ^ KMof W g cert] := by
    have e16 : ((16 : ℕ) : ℤ) - 8 = 8 := by norm_num
    rcases Nat.lt_or_ge 16 iu with h | h
    · refine ⟨pairRows (mkShp W g r) (2 ^ KMof W g cert) 16 iu Ms, ?_, ?_⟩
      · rw [(ble_false_iff _ _).mpr h]
        exact tab_getD (mkShp W g r) (2 ^ KMof W g cert) Ms 16 iu (le_of_lt h) h18
      · have h' := (pairRow_k cert hcb hgs hS 0 hpos 16 iu h16 hiu).2
        rw [e16] at h'
        have e : pairF W (N + 1) cert.cb (cert.ms.getD 0 mspec0) (1 + mOff cert.ms 0) 8 ((iu : ℤ) - 8) =
            pairF W (N + 1) cert.cb (cert.ms.getD 0 mspec0) (1 + mOff cert.ms 0) ((iu : ℤ) - 8) 8 :=
          funext (fun b => pairF_comm _ _ _ _ _ _ _ b)
        rw [e] at h'
        exact h'
    · refine ⟨pairRows (mkShp W g r) (2 ^ KMof W g cert) iu 16 Ms, ?_, ?_⟩
      · rw [(ble_true_iff _ _).mpr h]
        exact tab_getD (mkShp W g r) (2 ^ KMof W g cert) Ms iu 16 h (by norm_num)
      · have h' := (pairRow_k cert hcb hgs hS 0 hpos iu 16 hiu h16).2
        rw [e16] at h'
        exact h'
  obtain ⟨rows8, hent8, hterm8⟩ := hpair8
  show ((dotGoR [1024] (((pairTab (mkShp W g r) (2 ^ KMof W g cert) Ms 19 0).getD (cond (Nat.ble iu 16) iu 16) []).getD
        (cond (Nat.ble iu 16) (Nat.sub 16 iu) (Nat.sub iu 16)) ⟨[], 0⟩).rows
      (dotGoR ((powList dU dh 1).map (fun x => Nat.mul 512 x))
        (cond (Nat.ble iu 16) (((pairTab (mkShp W g r) (2 ^ KMof W g cert) Ms 19 0).getD iu []).getD 0 ⟨[], 0⟩).rows
          (negAlt (2 ^ KMof W g cert)
            (((pairTab (mkShp W g r) (2 ^ KMof W g cert) Ms 19 0).getD iu []).getD 0 ⟨[], 0⟩).rows false)) 0) : ℕ) : ℤ) ≡ _ [ZMOD _]
  rw [hent8, e1]
  show ((dotGoR [1024] rows8 (dotGoR ((powList dU dh 1).map (fun x => Nat.mul 512 x))
      (cond (Nat.ble iu 16) (pairRows (mkShp W g r) (2 ^ KMof W g cert) iu iu Ms)
        (negAlt (2 ^ KMof W g cert) (pairRows (mkShp W g r) (2 ^ KMof W g cert) iu iu Ms) false)) 0) : ℕ) : ℤ) ≡ _ [ZMOD _]
  rw [hrows', dotGoR_eq, dotGoR_eq, dotGo_single, dotGo_sum _ _ _ (by rw [hwl, hl']), hwl, Nat.zero_add]
  unfold eP
  rw [flat_add, eval_add]
  push_cast
  refine Int.ModEq.add ?_ ?_
  · rw [← flat_sum_mul (fun k => C (512 * (64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8)) ^ k))
      (fun k => pairF W (N + 1) cert.cb (cert.ms.getD k mspec0) (1 + mOff cert.ms k) ((iu : ℤ) - 8) ((iu : ℤ) - 8)),
      eval_finsetSum]
    refine Int.ModEq.sum (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [hws k hk', eval_mul, eval_C]
    exact hterm k hk'
  · have e3 : (flat g (nMom cert.ms) (fun b => C 1024 * pairF W (N + 1) cert.cb (cert.ms.getD 0 mspec0)
        (1 + mOff cert.ms 0) ((iu : ℤ) - 8) 8 b)).eval (2 ^ W) =
        1024 * (flat g (nMom cert.ms) (pairF W (N + 1) cert.cb (cert.ms.getD 0 mspec0)
          (1 + mOff cert.ms 0) ((iu : ℤ) - 8) 8)).eval (2 ^ W) := by
      have := flat_sum_mul (g := g) (n := nMom cert.ms) (M := 1) (fun _ => (C 1024 : Polynomial ℤ))
        (fun _ => pairF W (N + 1) cert.cb (cert.ms.getD 0 mspec0) (1 + mOff cert.ms 0) ((iu : ℤ) - 8) 8)
      simp only [Finset.sum_range_one] at this
      rw [← this, eval_mul, eval_C]
    rw [e3, mul_comm]
    exact Int.ModEq.mul_left _ hterm8

/-! ## The target of one coordinate -/

theorem scVal_scale (s : Sc) (c : ℕ) : scVal (s.1, Nat.mul s.2 c) = scVal s * (c : ℤ) := by
  obtain ⟨sn, sm⟩ := s
  cases sn <;> simp [scVal]

theorem targetSc_spec (U : ℤ) (sT D : ℕ) : ∀ (n j : ℕ) (cur : Sc),
    (targetSc U sT D n j cur).length = n ∧ ∀ i, i < n →
      scVal ((targetSc U sT D n j cur).getD i (false, 0)) =
        scVal cur * U ^ i * ((1024 * 8 ^ (D - (j + i)) * 2 ^ sT : ℕ) : ℤ)
  | 0, _, _ => ⟨rfl, fun i hi => by omega⟩
  | n + 1, j, cur => by
    obtain ⟨h1, h2⟩ := targetSc_spec U sT D n (j + 1) (scMul cur (scI U))
    have hdef : targetSc U sT D (n + 1) j cur =
        (cur.1, Nat.mul cur.2 (Nat.mul (Nat.mul 1024 (Nat.pow 8 (D - j))) (Nat.pow 2 sT))) ::
          targetSc U sT D n (j + 1) (scMul cur (scI U)) := rfl
    rw [hdef]
    refine ⟨by rw [List.length_cons, h1], fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [List.getD_cons_zero, scVal_scale]
      simp only [pow_zero, mul_one, Nat.add_zero]
      rfl
    | succ i =>
      rw [List.getD_cons_succ, h2 i (by omega), scMul_val, scI_val, pow_succ]
      rw [show j + 1 + i = j + (i + 1) by ring]
      ring

/-- the target polynomial of one coordinate (in the block `0`): `1024 ∑ⱼ 8^(D-j) 2^sT U^j h_j`, `j = 1, …, D` -/
def tgtP (U : ℤ) (sT D : ℕ) (Fq : ℕ → Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range D, C (U * U ^ j * ((1024 * 8 ^ (D - (1 + j)) * 2 ^ sT : ℕ) : ℤ)) * Fq j

/-- the linear combination of the models of the coefficients of the target -/
theorem target_lin {g : ℕ} (c : Ctx) (U : ℤ) (sT D : ℕ) (hs : List TM) (hlen : hs.length = D) (Fq : ℕ → Polynomial ℤ)
    (hFq : ∀ j, j < D → (tmSN c (hs.getD j zeroTM)).val = (Fq j).eval (2 ^ W)) :
    (linGoR (targetSc U sT D D 1 (scI U)) (hs.map (tmSN c)) 0 0).val = (tgtP U sT D Fq).eval (2 ^ W) := by
  obtain ⟨t1, t2⟩ := targetSc_spec U sT D D 1 (scI U)
  have h := lin_rows (W := W) (g := g) (n := 1) (targetSc U sT D D 1 (scI U)) (hs.map (tmSN c))
    (by rw [t1, List.length_map, hlen])
    (fun j => C (U * U ^ j * ((1024 * 8 ^ (D - (1 + j)) * 2 ^ sT : ℕ) : ℤ))) (fun j _ => Fq j)
    (by
      intro j hj
      rw [t1] at hj
      rw [t2 j hj, scI_val, eval_C])
    (by
      intro j hj
      rw [t1] at hj
      rw [getD_map' _ _ j zeroTM _ (by rw [hlen]; exact hj), flat_one]
      exact hFq j hj)
  rw [t1] at h
  rw [h, flat_one]
  rfl

/-! ## The row of one coordinate -/

/-- the polynomials of the blocks of the row of one coordinate -/
def eF (W hs cb : ℕ) (ms : List MSpec) (U : ℤ) (T : Polynomial ℤ) (b : ℕ) : Polynomial ℤ :=
  eP W hs cb ms U b + (if b = 0 then T else 0)

theorem flat_block0 (g n : ℕ) (hn : 0 < n) (T : Polynomial ℤ) :
    (flat g n (fun b => if b = 0 then T else 0)).eval (2 ^ W) = T.eval (2 ^ W) := by
  rw [eval_flat]
  have : ∀ k ∈ Finset.range n, ((if k = 0 then T else 0 : Polynomial ℤ)).eval ((2 : ℤ) ^ W) * (2 ^ (W * g)) ^ k =
      if k = 0 then T.eval (2 ^ W) else 0 := by
    intro k _
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range n) 0, if_pos (Finset.mem_range.mpr hn)]

/-- **The row of one coordinate, rounded.** -/
theorem eRow_spec {g r : ℕ} (hr : r + 1 ≤ W) (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g + 1)
    {IR2 A : TM} {cts : List TM} (hS : MSet N S B W g r cert IR2 A cts) (hpos : 0 < cert.ms.length)
    (iu : ℕ) (hiu : iu ≤ 8 + cert.cube) (dh : ℕ) (hdh : dh = cert.ms.length) (tab : List (List PairE))
    (htab : tab = pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0)
    (S1 : ℕ) (hs : List TM) (hlen : hs.length = 2 * dh) (Fq : ℕ → Polynomial ℤ)
    (hFq : ∀ j, j < 2 * dh → (tmSN (mkCtx N S B W) (hs.getD j zeroTM)).val = (Fq j).eval (2 ^ W))
    (peM sM : List ℕ) (eDiv : ℕ) {Bd : ℕ}
    (hF : Bnd g (nMom cert.ms) (eF W (N + 1) cert.cb cert.ms ((iu : ℤ) - 8)
      (tgtP ((iu : ℤ) - 8) (2 * S1 - (S + 6 * dh)) (2 * dh) Fq)) Bd) (hB : Bd < 2 ^ (W - 1)) :
    (eRow (mkCtx N S B W) (mkShp W g r) S1 dh tab hs peM sM
        (Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 r)) (ones W (Nat.mul (nMom cert.ms) g)))
        (Nat.add (biasOf W (Nat.mul (nMom cert.ms) g)) (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))))
        (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))) 1) eDiv iu).1 =
      enc W (2 ^ (W - 1 - r)) (g * nMom cert.ms)
        (fun t => (flat g (nMom cert.ms) (eF W (N + 1) cert.cb cert.ms ((iu : ℤ) - 8)
          (tgtP ((iu : ℤ) - 8) (2 * S1 - (S + 6 * dh)) (2 * dh) Fq))).coeff t / 2 ^ r) := by
  have hU : (Int.ofNat iu - 8 : ℤ) = (iu : ℤ) - 8 := rfl
  have hnm : 0 < nMom cert.ms := by rw [nMom_eq]; omega
  have htk : Nat.add (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))) 1) 1 = 2 ^ KMof W g cert := by
    show 2 ^ (W * (nMom cert.ms * g + 1)) - 1 + 1 = 2 ^ (W * (nMom cert.ms * g + 1))
    exact Nat.sub_add_cancel Nat.one_le_two_pow
  have hd2 := eP_congr cert hcb hgs hS hpos iu hiu dh hdh tab htab
  rw [← htk] at hd2
  have hm := target_lin (W := W) (g := g) (mkCtx N S B W) ((iu : ℤ) - 8) (2 * S1 - (S + 6 * dh)) (2 * dh) hs hlen Fq hFq
  show Nat.shiftRight (Nat.land (Nat.land (Nat.add (Nat.add
      (eSum dh tab (Nat.add (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))) 1) 1) iu)
      (linGoR (targetSc (Int.ofNat iu - 8) (2 * S1 - (S + 6 * dh)) (2 * dh) (2 * dh) 1 (scI (Int.ofNat iu - 8)))
        (hs.map (tmSN (mkCtx N S B W))) 0 0).p)
      (Nat.sub (Nat.add (biasOf W (Nat.mul (nMom cert.ms) g)) (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))))
        (Nat.land (linGoR (targetSc (Int.ofNat iu - 8) (2 * S1 - (S + 6 * dh)) (2 * dh) (2 * dh) 1 (scI (Int.ofNat iu - 8)))
          (hs.map (tmSN (mkCtx N S B W))) 0 0).n
          (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))) 1))))
      (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))) 1))
      (Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 r)) (ones W (Nat.mul (nMom cert.ms) g)))) r = _
  refine sub_round hr hF hB _ _ ?_
  set m := linGoR (targetSc (Int.ofNat iu - 8) (2 * S1 - (S + 6 * dh)) (2 * dh) (2 * dh) 1 (scI (Int.ofNat iu - 8)))
    (hs.map (tmSN (mkCtx N S B W))) 0 0 with hmdef
  have hmv : (m.p : ℤ) - (m.n : ℤ) = (tgtP ((iu : ℤ) - 8) (2 * S1 - (S + 6 * dh)) (2 * dh) Fq).eval (2 ^ W) := by
    rw [← hm, hmdef]
    rfl
  have e : (flat g (nMom cert.ms) (eF W (N + 1) cert.cb cert.ms ((iu : ℤ) - 8)
      (tgtP ((iu : ℤ) - 8) (2 * S1 - (S + 6 * dh)) (2 * dh) Fq))).eval (2 ^ W) =
      (flat g (nMom cert.ms) (eP W (N + 1) cert.cb cert.ms ((iu : ℤ) - 8))).eval (2 ^ W) +
        (tgtP ((iu : ℤ) - 8) (2 * S1 - (S + 6 * dh)) (2 * dh) Fq).eval (2 ^ W) := by
    unfold eF
    rw [flat_add, eval_add, flat_block0 g _ hnm]
  rw [e, ← hmv]
  have e2 : ((Nat.add (eSum dh tab (Nat.add (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))) 1) 1) iu) m.p : ℕ) : ℤ) - (m.n : ℤ) =
      ((eSum dh tab (Nat.add (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) g) 1))) 1) 1) iu : ℕ) : ℤ) + ((m.p : ℤ) - (m.n : ℤ)) := by
    show ((_ + m.p : ℕ) : ℤ) - _ = _
    push_cast
    ring
  rw [e2]
  have hKM : W * (nMom cert.ms * g + 1) = KMof W g cert := rfl
  rw [hKM]
  exact hd2.add_right _

end Direct8.V2
end
end

-- ===================== Direct8.V2.MomH =====================
section


/-!
# Version 2, stage B of the moment blocks: real numbers

* `dirM`: the unit direction `E_ik + E_ki` of the entry `s = i + n k` of a moment block; the product polynomial
  of a pair is its quadratic form (`evR_ppol`), the trace is the form of `2 I` (`evR_trace`);
* `quad_error_sum`: the error of a quadratic form from the sums of the errors of the two vectors;
* `mom_feature_error`: the transformed features of the certificate at the values of the grid approximate those of
  the true matrix `ν = N L` (divided by `8^k`), `mom_feature_sum`: the sum of their absolute values.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-! ## The unit directions -/

/-- the direction of the entry `s = i + n k` of a moment block: `E_ik + E_ki` -/
def dirM (n s : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun a b =>
  (if a.val = s % n ∧ b.val = s / n then 1 else 0) + (if b.val = s % n ∧ a.val = s / n then 1 else 0)

theorem dirM_symm (n s : ℕ) : (dirM n s).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, dirM]
  ring

theorem dirM_entry (n s : ℕ) (a b : Fin n) : |dirM n s a b| ≤ 2 := by
  unfold dirM
  split_ifs <;> norm_num

theorem dirM_nonneg (n s : ℕ) (a b : Fin n) : 0 ≤ dirM n s a b := by
  unfold dirM
  split_ifs <;> norm_num

/-- the rows of a unit direction have sums at most `2` -/
theorem dirM_rows (n s : ℕ) (a : Fin n) : ∑ b, |dirM n s a b| ≤ 2 := by
  have h1 : ∀ b : Fin n, |dirM n s a b| =
      (if a.val = s % n ∧ b.val = s / n then (1 : ℝ) else 0) + (if b.val = s % n ∧ a.val = s / n then 1 else 0) :=
    fun b => abs_of_nonneg (dirM_nonneg n s a b)
  rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_add_distrib]
  have h2 : ∀ (p : Prop) [Decidable p] (q : ℕ), ∑ b : Fin n, (if p ∧ b.val = q then (1 : ℝ) else 0) ≤ 1 := by
    intro p _ q
    by_cases hq : q < n
    · calc ∑ b : Fin n, (if p ∧ b.val = q then (1 : ℝ) else 0)
          ≤ ∑ b : Fin n, (if b = ⟨q, hq⟩ then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum (fun b _ => ?_)
            by_cases hb : b.val = q
            · have : b = ⟨q, hq⟩ := Fin.ext hb
              rw [if_pos this]
              split_ifs <;> norm_num
            · rw [if_neg (fun h => hb h.2)]
              split_ifs <;> norm_num
        _ = 1 := by simp
    · have : ∀ b : Fin n, (if p ∧ b.val = q then (1 : ℝ) else 0) = 0 :=
        fun b => if_neg (fun (h : p ∧ b.val = q) => hq (h.2 ▸ b.isLt))
      rw [Finset.sum_congr rfl (fun b _ => this b)]
      simp
  have a1 := h2 (a.val = s % n) (s / n)
  have a2 : ∑ b : Fin n, (if b.val = s % n ∧ a.val = s / n then (1 : ℝ) else 0) ≤ 1 := by
    have := h2 (a.val = s / n) (s % n)
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun b _ => ?_))) this
    by_cases h1 : b.val = s % n <;> by_cases h2 : a.val = s / n <;> simp [h1, h2]
  linarith

theorem sum_ind2 {n : ℕ} (p q : ℕ) (hp : p < n) (hq : q < n) (F : ℕ → ℕ → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, (if a.val = p ∧ b.val = q then F a.val b.val else 0) = F p q := by
  rw [Finset.sum_eq_single (⟨p, hp⟩ : Fin n)]
  · rw [Finset.sum_eq_single (⟨q, hq⟩ : Fin n)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.2)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro h
    exact ha (Fin.ext h.1)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- the quadratic form of a unit direction -/
theorem quad_dirM (n s : ℕ) (hn : 0 < n) (hs : s < n * n) (f g : ℕ → ℝ) :
    quad (dirM n s) (fun i => f i.val) (fun i => g i.val) = f (s % n) * g (s / n) + f (s / n) * g (s % n) := by
  have hp : s % n < n := Nat.mod_lt _ hn
  have hq : s / n < n := (Nat.div_lt_iff_lt_mul hn).mpr hs
  unfold quad dirM
  have h1 : ∀ (a b : Fin n), f a.val * ((if a.val = s % n ∧ b.val = s / n then (1 : ℝ) else 0) +
      (if b.val = s % n ∧ a.val = s / n then 1 else 0)) * g b.val =
      (if a.val = s % n ∧ b.val = s / n then f a.val * g b.val else 0) +
      (if a.val = s / n ∧ b.val = s % n then f a.val * g b.val else 0) := by
    intro a b
    have e : (b.val = s % n ∧ a.val = s / n) ↔ (a.val = s / n ∧ b.val = s % n) := and_comm
    by_cases c1 : a.val = s % n ∧ b.val = s / n <;> by_cases c2 : a.val = s / n ∧ b.val = s % n
    · rw [if_pos c1, if_pos (e.mpr c2), if_pos c1, if_pos c2]; ring
    · rw [if_pos c1, if_neg (fun h => c2 (e.mp h)), if_pos c1, if_neg c2]; ring
    · rw [if_neg c1, if_pos (e.mpr c2), if_neg c1, if_pos c2]; ring
    · rw [if_neg c1, if_neg (fun h => c2 (e.mp h)), if_neg c1, if_neg c2]; ring
  simp only [h1, Finset.sum_add_distrib]
  rw [sum_ind2 (s % n) (s / n) hp hq (fun a b => f a * g b), sum_ind2 (s / n) (s % n) hq hp (fun a b => f a * g b)]

/-- the product polynomial of a pair is the quadratic form of the unit direction -/
theorem evR_ppol (W hs cb : ℕ) (Sp : MSpec) (hn : 0 < Sp.n) (U V : ℤ) (s : ℕ) (hs' : s < Sp.n * Sp.n) (x : ℝ) :
    evR (ppol W hs cb Sp U V s) x =
      quad (dirM Sp.n s) (fun i => evR (mPhi W hs cb Sp U i.val) x) (fun i => evR (mPhi W hs cb Sp V i.val) x) := by
  rw [quad_dirM Sp.n s hn hs' (fun i => evR (mPhi W hs cb Sp U i) x) (fun i => evR (mPhi W hs cb Sp V i) x)]
  unfold ppol
  rw [evR_add, evR_mul, evR_mul]
  ring

/-- the trace of a pair is the quadratic form of twice the identity -/
theorem evR_trace (W hs cb : ℕ) (Sp : MSpec) (hn : 0 < Sp.n) (U V : ℤ) (x : ℝ) :
    evR (∑ i ∈ Finset.range Sp.n, ppol W hs cb Sp U V (i * (Sp.n + 1))) x =
      quad ((2 : ℝ) • (1 : Matrix (Fin Sp.n) (Fin Sp.n) ℝ)) (fun i => evR (mPhi W hs cb Sp U i.val) x)
        (fun i => evR (mPhi W hs cb Sp V i.val) x) := by
  have hidx : ∀ i, i < Sp.n → (i * (Sp.n + 1)) % Sp.n = i ∧ (i * (Sp.n + 1)) / Sp.n = i := by
    intro i hi
    have e : i * (Sp.n + 1) = Sp.n * i + i := by ring
    rw [e]
    exact ⟨by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi,
      by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi, Nat.add_zero]⟩
  rw [evR_sum]
  have h1 : ∀ i ∈ Finset.range Sp.n, evR (ppol W hs cb Sp U V (i * (Sp.n + 1))) x =
      2 * (evR (mPhi W hs cb Sp U i) x * evR (mPhi W hs cb Sp V i) x) := by
    intro i hi
    obtain ⟨e1, e2⟩ := hidx i (Finset.mem_range.mp hi)
    unfold ppol
    rw [e1, e2, evR_add, evR_mul, evR_mul]
    ring
  rw [Finset.sum_congr rfl h1, ← Fin.sum_univ_eq_sum_range
    (fun i => 2 * (evR (mPhi W hs cb Sp U i) x * evR (mPhi W hs cb Sp V i) x))]
  unfold quad
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-! ## The error of a quadratic form -/

theorem quad_error_sum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ a b, |D a b| ≤ 2)
    (φ φ' ψ ψ' : Fin n → ℝ) (ε ε' s s' : ℝ)
    (hε : ∑ k, |φ k - ψ k| ≤ ε) (hε' : ∑ k, |φ' k - ψ' k| ≤ ε')
    (hs1 : ∑ k, |ψ k| ≤ s) (hs2 : ∑ k, |ψ' k| ≤ s') :
    |quad D φ φ' - quad D ψ ψ'| ≤ 2 * (ε * s' + ε' * s + ε * ε') := by
  have hdec : quad D φ φ' - quad D ψ ψ' =
      (∑ k, ∑ l, (φ k - ψ k) * D k l * ψ' l) + (∑ k, ∑ l, ψ k * D k l * (φ' l - ψ' l)) +
      (∑ k, ∑ l, (φ k - ψ k) * D k l * (φ' l - ψ' l)) := by
    simp only [quad, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  have key : ∀ (α β : Fin n → ℝ) (A Bb : ℝ), ∑ k, |α k| ≤ A → ∑ k, |β k| ≤ Bb →
      |∑ k, ∑ l, α k * D k l * β l| ≤ 2 * (A * Bb) := by
    intro α β A Bb hA hB
    have hA0 : 0 ≤ A := le_trans (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hA
    calc |∑ k, ∑ l, α k * D k l * β l| ≤ ∑ k, ∑ l, |α k * D k l * β l| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ k, ∑ l, |α k| * 2 * |β l| := by
          refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => ?_))
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD k l) (abs_nonneg _)) (abs_nonneg _)
      _ = 2 * ((∑ k, |α k|) * ∑ l, |β l|) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun l _ => by ring)
      _ ≤ 2 * (A * Bb) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hA hB (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hA0
  have h1 := key (fun k => φ k - ψ k) ψ' ε s' hε hs2
  have h2 := key ψ (fun l => φ' l - ψ' l) s ε' hs1 hε'
  have h3 := key (fun k => φ k - ψ k) (fun l => φ' l - ψ' l) ε ε' hε hε'
  rw [hdec]
  calc _ ≤ |∑ k, ∑ l, (φ k - ψ k) * D k l * ψ' l| + |∑ k, ∑ l, ψ k * D k l * (φ' l - ψ' l)| +
        |∑ k, ∑ l, (φ k - ψ k) * D k l * (φ' l - ψ' l)| := abs_add_three _ _ _
    _ ≤ 2 * (ε * s') + 2 * (s * ε') + 2 * (ε * ε') := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

theorem quad_scale {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (c c' : ℝ) (u v : Fin n → ℝ) :
    quad D (fun i => c * u i) (fun i => c' * v i) = c * c' * quad D u v := by
  unfold quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by ring)

/-! ## The transformed features at the values of the grid -/

theorem evR_mPhi (W hs cb : ℕ) (Sp : MSpec) (U : ℤ) (j : ℕ) (x : ℝ) :
    evR (mPhi W hs cb Sp U j) x = ∑ m ∈ Finset.range (Sp.n + 1), (U : ℝ) ^ m * evR (mP W hs cb Sp m j) x := by
  unfold mPhi
  rw [evR_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [evR_mul, evR_C]
  push_cast
  rfl

/-- **The transformed features of the certificate at the values of the grid**: the error against the features of
the true matrix `ν = N L`, divided by `8^k` (sum over the features). -/
theorem mom_feature_error (hg : Good N S B W) (hN : 1 ≤ N) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W)
    (hgs : 2 * (N + 1) ≤ g + 1) {IR2 A : TM} {cts : List TM} {af : ℝ → ℝ}
    (hI : EOK (mkCtx N S B W) IR2 (fun _ => (Real.sqrt 2)⁻¹)) (hA : EOK (mkCtx N S B W) A af)
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (d : ℕ) (k : Fin d) (Sp : MSpec) (hd : cert.d = d)
    (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp)
    (pv : MomentPivots d) (hpv : (pv k).val = cert.mpiv.getD k.val 0)
    (hc8 : 8 ≤ cert.cube) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (U : ℤ) (hU : U.natAbs ≤ cert.cube) :
    ∑ j : Fin (d - k.val),
      |tvec (momentKernelMatrix (af x) d pv k * mL W (N + 1) cert.cb cert.S1 Sp d k (pv k).val x)
          (fun r => ((U : ℝ) / 8) ^ r.val) j / 8 ^ k.val -
        evR (mPhi W (N + 1) cert.cb Sp U j.val) x / 2 ^ cert.S1| ≤
      ((mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).eps : ℝ) / 2 ^ (cert.S1 + 2 * S) := by
  have hn : Sp.n = d - k.val := by have := hM.nk; omega
  obtain ⟨hne, hpe⟩ := mom_pivot_error hg hN cert hcb hgs hI hA hcts d k Sp hd hM pv hpv (by omega) x hx
  set ν := momentKernelMatrix (af x) d pv k * mL W (N + 1) cert.cb cert.S1 Sp d k (pv k).val x with hν
  have h8 : (0 : ℝ) < 8 ^ k.val := by positivity
  have hS1 : (0 : ℝ) < 2 ^ cert.S1 := by positivity
  have hcR : (0 : ℝ) < (cert.cube : ℝ) := by
    have : 0 < cert.cube := by omega
    exact_mod_cast this
  have hUabs : |(U : ℝ) / 8| ≤ (cert.cube : ℝ) / 8 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hU
  -- the error of one feature: the term of the pivot
  have hterm : ∀ j : Fin (d - k.val),
      tvec ν (fun r => ((U : ℝ) / 8) ^ r.val) j / 8 ^ k.val - evR (mPhi W (N + 1) cert.cb Sp U j.val) x / 2 ^ cert.S1 =
        ((U : ℝ) / 8) ^ (pv k).val / 8 ^ k.val *
          (ν (pv k) j - (8 : ℝ) ^ ((pv k).val + k.val) * evR (mP W (N + 1) cert.cb Sp (pv k).val j.val) x / 2 ^ cert.S1) := by
    intro j
    have hfree : ∀ i : Fin (d - k.val), ν ((pv k).succAbove i) j =
        (8 : ℝ) ^ (((pv k).succAbove i).val + k.val) *
          evR (mP W (N + 1) cert.cb Sp ((pv k).succAbove i).val j.val) x / 2 ^ cert.S1 := by
      intro i
      rw [hν, mom_free, succAbove_val]
      rfl
    have e1 : evR (mPhi W (N + 1) cert.cb Sp U j.val) x =
        ∑ r : Fin (d - k.val + 1), (U : ℝ) ^ r.val * evR (mP W (N + 1) cert.cb Sp r.val j.val) x := by
      rw [evR_mPhi, hn, sum_range_fin]
    have e2 : tvec ν (fun r => ((U : ℝ) / 8) ^ r.val) j / 8 ^ k.val -
        evR (mPhi W (N + 1) cert.cb Sp U j.val) x / 2 ^ cert.S1 =
        ∑ r : Fin (d - k.val + 1), ((U : ℝ) / 8) ^ r.val / 8 ^ k.val *
          (ν r j - (8 : ℝ) ^ (r.val + k.val) * evR (mP W (N + 1) cert.cb Sp r.val j.val) x / 2 ^ cert.S1) := by
      rw [e1]
      unfold tvec
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have h8r : ((U : ℝ) / 8) ^ r.val * 8 ^ r.val = (U : ℝ) ^ r.val := by
        rw [← mul_pow]
        congr 1
        field_simp
      rw [pow_add, ← h8r]
      beta_reduce
      generalize ((U : ℝ) / 8) ^ r.val = t
      field_simp
    rw [e2, Fin.sum_univ_succAbove _ (pv k)]
    have hz : ∑ i : Fin (d - k.val), ((U : ℝ) / 8) ^ ((pv k).succAbove i).val / 8 ^ k.val *
        (ν ((pv k).succAbove i) j - (8 : ℝ) ^ (((pv k).succAbove i).val + k.val) *
          evR (mP W (N + 1) cert.cb Sp ((pv k).succAbove i).val j.val) x / 2 ^ cert.S1) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hfree i, sub_self, mul_zero])
    rw [hz, add_zero]
  calc ∑ j : Fin (d - k.val), |tvec ν (fun r => ((U : ℝ) / 8) ^ r.val) j / 8 ^ k.val -
          evR (mPhi W (N + 1) cert.cb Sp U j.val) x / 2 ^ cert.S1|
      ≤ ∑ j : Fin (d - k.val), (((cert.cube : ℝ) / 8) ^ (pv k).val / 8 ^ k.val) *
          |ν (pv k) j - (8 : ℝ) ^ ((pv k).val + k.val) * evR (mP W (N + 1) cert.cb Sp (pv k).val j.val) x / 2 ^ cert.S1| := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [hterm j, abs_mul, abs_div, abs_pow, abs_of_pos h8]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hUabs _) h8.le
    _ = (((cert.cube : ℝ) / 8) ^ (pv k).val / 8 ^ k.val) * ∑ j : Fin (d - k.val),
          |ν (pv k) j - (8 : ℝ) ^ ((pv k).val + k.val) * evR (mP W (N + 1) cert.cb Sp (pv k).val j.val) x / 2 ^ cert.S1| := by
        rw [Finset.mul_sum]
    _ ≤ (((cert.cube : ℝ) / 8) ^ (pv k).val / 8 ^ k.val) *
          (((mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).eps : ℝ) * 8 ^ (k.val + (pv k).val) /
            ((cert.cube : ℝ) ^ (pv k).val * 2 ^ (cert.S1 + 2 * S))) := mul_le_mul_of_nonneg_left hpe (by positivity)
    _ = _ := by
        rw [div_pow, pow_add]
        field_simp

/-- the sum of the absolute values of the transformed features of the certificate -/
theorem mom_feature_sum {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : N + 1 ≤ g) {IR2 A : TM}
    {cts : List TM} (k : ℕ) (Sp : MSpec) (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)
    (U : ℤ) (hU : U.natAbs ≤ cert.cube) (x : ℝ) (hx : |x| ≤ 1) :
    ∑ j ∈ Finset.range Sp.n, |evR (mPhi W (N + 1) cert.cb Sp U j) x| ≤
      ((mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp).sphi : ℝ) := by
  have hdig := fun m => hM.digits m
  simp only [mkShp_W, mk_m] at hdig
  have hP : ∀ m j, Deg (N + 1) (mP W (N + 1) cert.cb Sp m j) := fun m j => rowP_deg hcb _ (hdig m).2 j
  have h1 := mPhi_nrm cert hcb hgs k Sp hM U hU
  calc ∑ j ∈ Finset.range Sp.n, |evR (mPhi W (N + 1) cert.cb Sp U j) x|
      ≤ ∑ j ∈ Finset.range Sp.n, (nrm (N + 1) (mPhi W (N + 1) cert.cb Sp U j) : ℝ) :=
        Finset.sum_le_sum (fun j _ => abs_evR_le (mPhi_deg hP U j) hx)
    _ ≤ _ := by exact_mod_cast h1

end Direct8.V2
end
end

-- ===================== Direct8.V2.MomI =====================
section


/-!
# Version 2, stage B of the moment blocks: the value of a block at a point, with the error

* `mval`: the part of the value of a moment block at a point that depends on the point (pairs and single
  coordinates; `moment_block_mval`);
* `mchk`: what the checker computes for a block and a direction at a point of the grid;
* `mom_block_error`: `|mchk - 2^(2 S1) · 1536 · mval| ≤ (weights) · pe / 2^(4 S)`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-- the part of the value of a moment block that depends on the point -/
def mval {m n : ℕ} (k : ℕ) (ν : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (u v t : ℝ) : ℝ :=
  2 * (GenericMoments.kernelQ k u v t * momB ν V u v + GenericMoments.kernelQ k u t v * momB ν V u t +
    GenericMoments.kernelQ k v t u * momB ν V v t) +
  (momSingle k ν V u + momSingle k ν V v + momSingle k ν V t)

/-- the value of a moment block at a point: `mval` plus a constant -/
theorem moment_block_mval (a : ℝ) (d : ℕ) (p : MomentPivots d) (k : Fin d)
    (L V : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ) (hV : V.IsSymm) (y : Fin 3 → ℝ) :
    ∑ i, ∑ j, (L * V * L.transpose) i j * MvPolynomial.eval y (momentBilinearKernel a d p k i j) =
      mval k.val (momentKernelMatrix a d p k * L) V (y 0) (y 1) (y 2) +
      (if k.val = 0 then 1 else 0) / 7 *
        ∑ r, ∑ c, ((momentKernelMatrix a d p k * L) * V * (momentKernelMatrix a d p k * L).transpose) r c := by
  rw [eval_moment_block_pairs a d p k L V hV y]
  rfl

/-- the form of a direction on the transformed features of the certificate at two values of the grid -/
def mq (W hs cb : ℕ) (Sp : MSpec) {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) (U V : ℤ) : ℝ :=
  quad D (fun j => evR (mPhi W hs cb Sp U j.val) x) (fun j => evR (mPhi W hs cb Sp V j.val) x)

/-- the terms of one coordinate -/
def msingle (W hs cb : ℕ) (Sp : MSpec) (k : ℕ) {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) (U : ℤ) : ℝ :=
  512 * ((64 - U * U : ℤ) : ℝ) ^ k * mq W hs cb Sp D x U U + (if k = 0 then 1024 * mq W hs cb Sp D x U 8 else 0)

/-- what the checker computes for a moment block and a direction at the point with the indices `i0, i1, i2` -/
def mchk (W hs cb : ℕ) (Sp : MSpec) (k : ℕ) {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) (i0 i1 i2 : ℕ) : ℝ :=
  3072 * (qZ (qbI i0 i1 i2) (aaI i0 i1) k : ℝ) * mq W hs cb Sp D x ((i0 : ℤ) - 8) ((i1 : ℤ) - 8) +
  3072 * (qZ (qbI i0 i2 i1) (aaI i0 i2) k : ℝ) * mq W hs cb Sp D x ((i0 : ℤ) - 8) ((i2 : ℤ) - 8) +
  3072 * (qZ (qbI i1 i2 i0) (aaI i1 i2) k : ℝ) * mq W hs cb Sp D x ((i1 : ℤ) - 8) ((i2 : ℤ) - 8) +
  (msingle W hs cb Sp k D x ((i0 : ℤ) - 8) + msingle W hs cb Sp k D x ((i1 : ℤ) - 8) +
    msingle W hs cb Sp k D x ((i2 : ℤ) - 8))

/-- the sum of the weights of a block at a point -/
def mwsum (k : ℕ) (i0 i1 i2 : ℕ) : ℝ :=
  3072 * |(qZ (qbI i0 i1 i2) (aaI i0 i1) k : ℝ)| + 3072 * |(qZ (qbI i0 i2 i1) (aaI i0 i2) k : ℝ)| +
  3072 * |(qZ (qbI i1 i2 i0) (aaI i1 i2) k : ℝ)| +
  ((512 * |((64 - ((i0 : ℤ) - 8) * ((i0 : ℤ) - 8) : ℤ) : ℝ)| ^ k + (if k = 0 then 1024 else 0)) +
   (512 * |((64 - ((i1 : ℤ) - 8) * ((i1 : ℤ) - 8) : ℤ) : ℝ)| ^ k + (if k = 0 then 1024 else 0)) +
   (512 * |((64 - ((i2 : ℤ) - 8) * ((i2 : ℤ) - 8) : ℤ) : ℝ)| ^ k + (if k = 0 then 1024 else 0)))

/-- the error of the products of a moment block (units `2^-(4 S)` at the scale `2^(2 S1)`) -/
def mpe (S eps sphi : ℕ) : ℕ := 2 * eps * (2 * sphi * 2 ^ (2 * S) + eps)

section block
variable (hg : Good N S B W) (hN : 1 ≤ N) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W)
  (hgs : 2 * (N + 1) ≤ g + 1) {IR2 A : TM} {cts : List TM} {af : ℝ → ℝ}
  (hI : EOK (mkCtx N S B W) IR2 (fun _ => (Real.sqrt 2)⁻¹)) (hA : EOK (mkCtx N S B W) A af)
  (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
  (d : ℕ) (k : Fin d) (Sp : MSpec) (hd : cert.d = d)
  (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp)
  (pv : MomentPivots d) (hpv : (pv k).val = cert.mpiv.getD k.val 0) (hc8 : 8 ≤ cert.cube)
  (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
  (D : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ) (hD : ∀ a b, |D a b| ≤ 2)

include hg hN hcb hgs hI hA hcts hd hM hpv hc8 hx hD in
/-- **The form of a direction for a pair of values of the grid**: certificate against the true matrix. -/
theorem mq_error (U V : ℤ) (hU : U.natAbs ≤ cert.cube) (hV : V.natAbs ≤ cert.cube) :
    |mq W (N + 1) cert.cb Sp D x U V - 2 ^ (2 * cert.S1) / 64 ^ k.val *
        momB (momentKernelMatrix (af x) d pv k * mL W (N + 1) cert.cb cert.S1 Sp d k (pv k).val x) D
          ((U : ℝ) / 8) ((V : ℝ) / 8)| ≤
      (mpe S (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).eps
        (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).sphi : ℝ) / 2 ^ (4 * S) := by
  have hn : Sp.n = d - k.val := by have := hM.nk; omega
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
  set ν := momentKernelMatrix (af x) d pv k * mL W (N + 1) cert.cb cert.S1 Sp d k (pv k).val x with hν
  set eps := (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).eps with heps
  set sphi := (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).sphi with hsphi
  have hS1 : (0 : ℝ) < 2 ^ cert.S1 := by positivity
  have h8 : (0 : ℝ) < 8 ^ k.val := by positivity
  -- the vectors
  let ψ : ℤ → Fin (d - k.val) → ℝ := fun U j => tvec ν (fun r => ((U : ℝ) / 8) ^ r.val) j / 8 ^ k.val
  let φ : ℤ → Fin (d - k.val) → ℝ := fun U j => evR (mPhi W (N + 1) cert.cb Sp U j.val) x / 2 ^ cert.S1
  have hfe : ∀ U : ℤ, U.natAbs ≤ cert.cube → ∑ j, |ψ U j - φ U j| ≤ (eps : ℝ) / 2 ^ (cert.S1 + 2 * S) :=
    fun U hU => mom_feature_error hg hN cert hcb hgs hI hA hcts d k Sp hd hM pv hpv hc8 x hx U hU
  have hfs : ∀ U : ℤ, U.natAbs ≤ cert.cube → ∑ j, |φ U j| ≤ (sphi : ℝ) / 2 ^ cert.S1 := by
    intro U hU
    have h1 := mom_feature_sum cert hcb (by omega) k.val Sp hM U hU x hxabs
    rw [hn, sum_range_fin] at h1
    calc ∑ j, |φ U j| = (∑ j : Fin (d - k.val), |evR (mPhi W (N + 1) cert.cb Sp U j.val) x|) / 2 ^ cert.S1 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun j _ => by rw [abs_div, abs_of_pos hS1])
      _ ≤ _ := div_le_div_of_nonneg_right h1 hS1.le
  have hq := quad_error_sum D hD (ψ U) (ψ V) (φ U) (φ V) _ _ _ _ (hfe U hU) (hfe V hV) (hfs U hU) (hfs V hV)
  -- the two forms
  have e1 : mq W (N + 1) cert.cb Sp D x U V = 2 ^ (2 * cert.S1) * quad D (φ U) (φ V) := by
    unfold mq
    have := quad_scale D (2 ^ cert.S1) (2 ^ cert.S1) (φ U) (φ V)
    rw [show (2 : ℝ) ^ (2 * cert.S1) = 2 ^ cert.S1 * 2 ^ cert.S1 by rw [two_mul, pow_add], ← this]
    congr 1 <;> funext j <;> simp only [φ] <;> field_simp
  have e2 : momB ν D ((U : ℝ) / 8) ((V : ℝ) / 8) = 64 ^ k.val * quad D (ψ U) (ψ V) := by
    unfold momB
    have := quad_scale D (8 ^ k.val) (8 ^ k.val) (ψ U) (ψ V)
    rw [show (64 : ℝ) ^ k.val = 8 ^ k.val * 8 ^ k.val by rw [← mul_pow]; norm_num, ← this]
    congr 1 <;> funext j <;> simp only [ψ] <;> field_simp
  rw [e1, e2]
  have h64 : (0 : ℝ) < 64 ^ k.val := by positivity
  have e3 : (2 : ℝ) ^ (2 * cert.S1) * quad D (φ U) (φ V) -
      2 ^ (2 * cert.S1) / 64 ^ k.val * (64 ^ k.val * quad D (ψ U) (ψ V)) =
      -(2 ^ (2 * cert.S1) * (quad D (ψ U) (ψ V) - quad D (φ U) (φ V))) := by
    field_simp
    ring
  rw [e3, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * cert.S1))]
  refine le_trans (mul_le_mul_of_nonneg_left hq (by positivity)) (le_of_eq ?_)
  unfold mpe
  push_cast
  rw [show (2 : ℝ) ^ (cert.S1 + 2 * S) = 2 ^ cert.S1 * 2 ^ (2 * S) by rw [pow_add],
    show (2 : ℝ) ^ (2 * cert.S1) = 2 ^ cert.S1 * 2 ^ cert.S1 by rw [two_mul, pow_add],
    show (2 : ℝ) ^ (4 * S) = 2 ^ (2 * S) * 2 ^ (2 * S) by rw [← pow_add]; congr 1; ring]
  field_simp
  ring

include hg hN hcb hgs hI hA hcts hd hM hpv hc8 hx hD in
/-- **The value of a moment block at a point of the grid, with the error.** -/
theorem mom_block_error (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube) (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) :
    |mchk W (N + 1) cert.cb Sp k.val D x i0 i1 i2 - 2 ^ (2 * cert.S1) * (1536 *
        mval k.val (momentKernelMatrix (af x) d pv k * mL W (N + 1) cert.cb cert.S1 Sp d k (pv k).val x) D
          ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8))| ≤
      mwsum k.val i0 i1 i2 *
        ((mpe S (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).eps
          (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).sphi : ℝ) / 2 ^ (4 * S)) := by
  set ν := momentKernelMatrix (af x) d pv k * mL W (N + 1) cert.cb cert.S1 Sp d k (pv k).val x with hν
  set E := (mpe S (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).eps
      (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).sphi : ℝ) / 2 ^ (4 * S) with hE
  have hmq := fun (U V : ℤ) (hU : U.natAbs ≤ cert.cube) (hV : V.natAbs ≤ cert.cube) =>
    mq_error hg hN cert hcb hgs hI hA hcts d k Sp hd hM pv hpv hc8 x hx D hD U V hU hV
  have h64 : (0 : ℝ) < 64 ^ k.val := by positivity
  have hY : ∀ i : ℕ, i ≤ 8 + cert.cube → ((i : ℤ) - 8).natAbs ≤ cert.cube := fun i hi => by omega
  have h8 : ((8 : ℤ)).natAbs ≤ cert.cube := hc8
  -- a pair
  have hpair : ∀ (ia ib ic : ℕ), ia ≤ 8 + cert.cube → ib ≤ 8 + cert.cube → ic ≤ 8 + cert.cube →
      |3072 * (qZ (qbI ia ib ic) (aaI ia ib) k.val : ℝ) * mq W (N + 1) cert.cb Sp D x ((ia : ℤ) - 8) ((ib : ℤ) - 8) -
        2 ^ (2 * cert.S1) * (1536 * (2 * (GenericMoments.kernelQ k.val ((((ia : ℤ) - 8 : ℤ) : ℝ) / 8)
          ((((ib : ℤ) - 8 : ℤ) : ℝ) / 8) ((((ic : ℤ) - 8 : ℤ) : ℝ) / 8) *
          momB ν D ((((ia : ℤ) - 8 : ℤ) : ℝ) / 8) ((((ib : ℤ) - 8 : ℤ) : ℝ) / 8))))| ≤
        3072 * |(qZ (qbI ia ib ic) (aaI ia ib) k.val : ℝ)| * E := by
    intro ia ib ic ha hb hc
    have hq := qZ_kernel ((ia : ℤ) - 8) ((ib : ℤ) - 8) ((ic : ℤ) - 8) k.val
    have hqq : (qZ (qbI ia ib ic) (aaI ia ib) k.val : ℝ) = 64 ^ k.val * GenericMoments.kernelQ k.val
        ((((ia : ℤ) - 8 : ℤ) : ℝ) / 8) ((((ib : ℤ) - 8 : ℤ) : ℝ) / 8) ((((ic : ℤ) - 8 : ℤ) : ℝ) / 8) := hq
    have e : 3072 * (qZ (qbI ia ib ic) (aaI ia ib) k.val : ℝ) * mq W (N + 1) cert.cb Sp D x ((ia : ℤ) - 8) ((ib : ℤ) - 8) -
        2 ^ (2 * cert.S1) * (1536 * (2 * (GenericMoments.kernelQ k.val ((((ia : ℤ) - 8 : ℤ) : ℝ) / 8)
          ((((ib : ℤ) - 8 : ℤ) : ℝ) / 8) ((((ic : ℤ) - 8 : ℤ) : ℝ) / 8) *
          momB ν D ((((ia : ℤ) - 8 : ℤ) : ℝ) / 8) ((((ib : ℤ) - 8 : ℤ) : ℝ) / 8)))) =
        3072 * (qZ (qbI ia ib ic) (aaI ia ib) k.val : ℝ) * (mq W (N + 1) cert.cb Sp D x ((ia : ℤ) - 8) ((ib : ℤ) - 8) -
          2 ^ (2 * cert.S1) / 64 ^ k.val * momB ν D ((((ia : ℤ) - 8 : ℤ) : ℝ) / 8) ((((ib : ℤ) - 8 : ℤ) : ℝ) / 8)) := by
      rw [hqq]
      field_simp
      ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3072)]
    exact mul_le_mul_of_nonneg_left (hmq _ _ (hY ia ha) (hY ib hb)) (by positivity)
  -- a single coordinate
  have hsingle : ∀ (iu : ℕ), iu ≤ 8 + cert.cube →
      |msingle W (N + 1) cert.cb Sp k.val D x ((iu : ℤ) - 8) -
        2 ^ (2 * cert.S1) * (1536 * momSingle k.val ν D ((((iu : ℤ) - 8 : ℤ) : ℝ) / 8))| ≤
        (512 * |((64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8) : ℤ) : ℝ)| ^ k.val + (if k.val = 0 then 1024 else 0)) * E := by
    intro iu hiu
    have hpw : (1 - ((((iu : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2) ^ k.val =
        ((64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8) : ℤ) : ℝ) ^ k.val / 64 ^ k.val := by
      rw [← div_pow]
      congr 1
      push_cast
      field_simp
      ring
    have a1 := hmq _ _ (hY iu hiu) (hY iu hiu)
    have a2 := hmq _ _ (hY iu hiu) h8
    have e88 : (((8 : ℤ) : ℝ)) / 8 = 1 := by norm_num
    rw [e88] at a2
    unfold msingle momSingle
    rw [hpw, ← abs_pow]
    generalize mq W (N + 1) cert.cb Sp D x ((iu : ℤ) - 8) ((iu : ℤ) - 8) = m1 at a1 ⊢
    generalize mq W (N + 1) cert.cb Sp D x ((iu : ℤ) - 8) 8 = m2 at a2 ⊢
    generalize momB ν D ((((iu : ℤ) - 8 : ℤ) : ℝ) / 8) ((((iu : ℤ) - 8 : ℤ) : ℝ) / 8) = B1 at a1 ⊢
    generalize momB ν D ((((iu : ℤ) - 8 : ℤ) : ℝ) / 8) 1 = B2 at a2 ⊢
    generalize hdk : ((64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8) : ℤ) : ℝ) ^ k.val = dk
    generalize (2 : ℝ) ^ (2 * cert.S1) = c at a1 a2 ⊢
    by_cases hk0 : k.val = 0
    · have hs64 : (64 : ℝ) ^ k.val = 1 := by rw [hk0, pow_zero]
      have hdk1 : dk = 1 := by rw [← hdk, hk0, pow_zero]
      rw [if_pos hk0, if_pos hk0, if_pos hk0, hs64, hdk1, abs_one]
      rw [hs64] at a1 a2
      rw [div_one] at a1 a2
      rw [abs_le] at a1 a2 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · rw [if_neg hk0, if_neg hk0, if_neg hk0]
      have e : 512 * dk * m1 + 0 - c * (1536 * (1 / 3 * (dk / 64 ^ k.val) * B1 + 2 / 3 * 0 * B2)) =
          512 * dk * (m1 - c / 64 ^ k.val * B1) := by
        field_simp
        ring
      rw [e, add_zero, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 512)]
      exact mul_le_mul_of_nonneg_left a1 (by positivity)
  -- together
  have p1 := hpair i0 i1 i2 h0 h1 h2
  have p2 := hpair i0 i2 i1 h0 h2 h1
  have p3 := hpair i1 i2 i0 h1 h2 h0
  have s0 := hsingle i0 h0
  have s1 := hsingle i1 h1
  have s2 := hsingle i2 h2
  unfold mchk mval mwsum
  have hsplit : ∀ (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 c : ℝ),
      (a1 + a2 + a3 + (a4 + a5 + a6)) - c * (1536 * (2 * (b1 + b2 + b3) + (b4 + b5 + b6))) =
      (a1 - c * (1536 * (2 * b1))) + (a2 - c * (1536 * (2 * b2))) + (a3 - c * (1536 * (2 * b3))) +
      (a4 - c * (1536 * b4)) + (a5 - c * (1536 * b5)) + (a6 - c * (1536 * b6)) := by
    intros; ring
  rw [hsplit]
  have habs6 : ∀ (t1 t2 t3 t4 t5 t6 : ℝ), |t1 + t2 + t3 + t4 + t5 + t6| ≤ |t1| + |t2| + |t3| + |t4| + |t5| + |t6| := by
    intro t1 t2 t3 t4 t5 t6
    have := abs_add_le (t1 + t2 + t3 + t4 + t5) t6
    have := abs_add_le (t1 + t2 + t3 + t4) t5
    have := abs_add_le (t1 + t2 + t3) t4
    have := abs_add_le (t1 + t2) t3
    have := abs_add_le t1 t2
    linarith
  refine le_trans (habs6 _ _ _ _ _ _) ?_
  linarith [p1, p2, p3, s0, s1, s2]

end block

end Direct8.V2
end
end

-- ===================== Direct8.V2.Tile =====================
section


/-!
# Version 2: the blocks of the directions of a row

The directions of a row are those of the Gram blocks, one block after the other. `offL lens k` is the number of
directions before the block `k`, `tile` defines a function on all directions from functions on the directions of
the blocks, and sums over all directions are sums over the blocks (`sum_tile`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2

/-- the number of directions before the block `k` -/
def offL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | l :: ls, k + 1 => l + offL ls k

theorem offL_zero (lens : List ℕ) : offL lens 0 = 0 := by cases lens <;> rfl

/-- a function on all directions from functions on the directions of the blocks -/
def tile {α : Type} (dflt : α) : List ℕ → (ℕ → ℕ → α) → ℕ → α
  | [], _, _ => dflt
  | l :: ls, f, t => if t < l then f 0 t else tile dflt ls (fun k e => f (k + 1) e) (t - l)

theorem tile_at {α : Type} (dflt : α) : ∀ (lens : List ℕ) (f : ℕ → ℕ → α) (k e : ℕ), k < lens.length →
    e < lens.getD k 0 → tile dflt lens f (offL lens k + e) = f k e
  | [], _, _, _, h, _ => by simp at h
  | l :: ls, f, 0, e, _, he => by
    have he' : e < l := he
    show (if 0 + e < l then f 0 (0 + e) else _) = _
    rw [Nat.zero_add, if_pos he']
  | l :: ls, f, k + 1, e, hk, he => by
    show (if l + offL ls k + e < l then _ else tile dflt ls (fun k e => f (k + 1) e) (l + offL ls k + e - l)) = _
    rw [if_neg (by omega), show l + offL ls k + e - l = offL ls k + e by omega]
    exact tile_at dflt ls (fun k e => f (k + 1) e) k e (by simpa using hk) he

theorem tile_cover : ∀ (lens : List ℕ) (t : ℕ), t < lens.sum →
    ∃ k e, k < lens.length ∧ e < lens.getD k 0 ∧ t = offL lens k + e
  | [], _, h => by simp at h
  | l :: ls, t, h => by
    by_cases ht : t < l
    · exact ⟨0, t, by simp, ht, by show t = 0 + t; omega⟩
    · rw [List.sum_cons] at h
      obtain ⟨k, e, hk, he, hte⟩ := tile_cover ls (t - l) (by omega)
      exact ⟨k + 1, e, by simpa using hk, he, by show t = l + offL ls k + e; omega⟩

/-- a property of all values of the functions of the blocks holds for the tiled function -/
theorem tile_prop {α : Type} (dflt : α) (P : α → Prop) (hd : P dflt) : ∀ (lens : List ℕ) (f : ℕ → ℕ → α),
    (∀ k e, P (f k e)) → ∀ t, P (tile dflt lens f t)
  | [], _, _, _ => hd
  | l :: ls, f, hf, t => by
    show P (if t < l then f 0 t else tile dflt ls (fun k e => f (k + 1) e) (t - l))
    split_ifs
    · exact hf 0 t
    · exact tile_prop dflt P hd ls _ (fun k e => hf (k + 1) e) _

/-- **A sum over all directions is the sum over the blocks.** -/
theorem sum_tile {M : Type} [AddCommMonoid M] : ∀ (lens : List ℕ) (F : ℕ → M),
    ∑ t ∈ Finset.range lens.sum, F t =
      ∑ k ∈ Finset.range lens.length, ∑ e ∈ Finset.range (lens.getD k 0), F (offL lens k + e)
  | [], F => by simp
  | l :: ls, F => by
    rw [List.sum_cons, Finset.sum_range_add, List.length_cons, Finset.sum_range_succ', sum_tile ls (fun t => F (l + t))]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun e _ => ?_))
      show F (l + (offL ls k + e)) = F (l + offL ls k + e)
      rw [Nat.add_assoc]
    · exact Finset.sum_congr rfl (fun e _ => by show F e = F (0 + e); rw [Nat.zero_add])

theorem offL_le : ∀ (lens : List ℕ) (k : ℕ), k < lens.length → offL lens k + lens.getD k 0 ≤ lens.sum
  | [], _, h => by simp at h
  | l :: ls, 0, _ => by
    show 0 + l ≤ (l :: ls).sum
    rw [List.sum_cons]; omega
  | l :: ls, k + 1, h => by
    have ih := offL_le ls k (by simpa using h)
    show l + offL ls k + ls.getD k 0 ≤ (l :: ls).sum
    rw [List.sum_cons]; omega

theorem offL_mono : ∀ (lens : List ℕ) (k k' : ℕ), k < k' → k' < lens.length →
    offL lens k + lens.getD k 0 ≤ offL lens k'
  | [], _, _, _, h => by simp at h
  | l :: ls, _, 0, h, _ => by omega
  | l :: ls, 0, k' + 1, _, _ => by
    show 0 + l ≤ l + offL ls k'
    omega
  | l :: ls, k + 1, k' + 1, h, h' => by
    have ih := offL_mono ls k k' (by omega) (by simpa using h')
    show l + offL ls k + ls.getD k 0 ≤ l + offL ls k'
    omega

/-- the offsets of a list followed by another one -/
theorem offL_append_left : ∀ (A Bl : List ℕ) (k : ℕ), k ≤ A.length → offL (A ++ Bl) k = offL A k + (if k = A.length then 0 else 0)
  | [], Bl, k, h => by
    have : k = 0 := by simpa using h
    subst this
    simp [offL_zero]
  | a :: A, Bl, 0, _ => by simp [offL]
  | a :: A, Bl, k + 1, h => by
    have ih := offL_append_left A Bl k (by simpa using h)
    simp only [ite_self, Nat.add_zero] at ih ⊢
    show a + offL (A ++ Bl) k = a + offL A k
    rw [ih]

theorem offL_length : ∀ (A : List ℕ), offL A A.length = A.sum
  | [] => rfl
  | a :: A => by
    show a + offL A A.length = _
    rw [offL_length A, List.sum_cons]

theorem offL_append_right : ∀ (A Bl : List ℕ) (q : ℕ), offL (A ++ Bl) (A.length + q) = A.sum + offL Bl q
  | [], Bl, q => by simp
  | a :: A, Bl, q => by
    show offL (a :: (A ++ Bl)) (A.length + 1 + q) = _
    rw [show A.length + 1 + q = (A.length + q) + 1 by ring]
    show a + offL (A ++ Bl) (A.length + q) = _
    rw [offL_append_right A Bl q, List.sum_cons, Nat.add_assoc]

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowA =====================
section


/-!
# Version 2, the row of a point: the blocks of the moment directions

The polynomials of the blocks of the moment part of the row of a point (`momF` for the three pairs, `eP` for the
single coordinates) at a block of a direction of the moment block `k` and at the block `0`, evaluated at `x`:
they are the quantities `mchk` of the block (`mom_dir_eval`, `mom_zero_eval`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-! ## The blocks of the row of a pair -/

/-- the block `e` of the window of the moment block `k`: only the block `k` contributes -/
theorem pairF_window (W hs cb : ℕ) (ms : List MSpec) (k k' e : ℕ) (hk : k < ms.length) (hk' : k' < ms.length)
    (he : e < (ms.getD k mspec0).gath.length) (U V : ℤ) :
    pairF W hs cb (ms.getD k' mspec0) (1 + mOff ms k') U V (1 + mOff ms k + e) =
      if k' = k then ppol W hs cb (ms.getD k mspec0) U V ((ms.getD k mspec0).gath.getD e (0, false)).1 else 0 := by
  unfold pairF
  rw [if_neg (by omega), sub_zero]
  rcases Nat.lt_trichotomy k' k with h | h | h
  · rw [if_neg (by omega)]
    have := mOff_mono ms k' k h hk
    exact win_out _ _ _ _ (Or.inr (by omega))
  · subst h
    rw [if_pos rfl]
    exact win_at _ _ _ e he
  · rw [if_neg (by omega)]
    have := mOff_mono ms k k' h hk'
    exact win_out _ _ _ _ (Or.inl (by omega))

theorem pairF_block0 (W hs cb : ℕ) (Sp : MSpec) (base : ℕ) (hbase : 1 ≤ base) (U V : ℤ) :
    pairF W hs cb Sp base U V 0 = -∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then
      ppol W hs cb Sp U V (Sp.gath.getD e (0, false)).1 else 0) := by
  unfold pairF
  rw [win_out _ _ _ _ (Or.inl (by omega)), if_pos rfl, zero_sub]

theorem evR_ppol' (W hs cb : ℕ) (Sp : MSpec) (n : ℕ) (hn : Sp.n = n) (hpos : 0 < n) (U V : ℤ) (s : ℕ)
    (hs' : s < n * n) (x : ℝ) : evR (ppol W hs cb Sp U V s) x = mq W hs cb Sp (dirM n s) x U V := by
  subst hn
  exact evR_ppol W hs cb Sp hpos U V s hs' x

theorem evR_trace' (W hs cb : ℕ) (Sp : MSpec) (n : ℕ) (hn : Sp.n = n) (hpos : 0 < n) (U V : ℤ) (x : ℝ) :
    evR (∑ i ∈ Finset.range Sp.n, ppol W hs cb Sp U V (i * (Sp.n + 1))) x =
      mq W hs cb Sp ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) x U V := by
  subst hn
  exact evR_trace W hs cb Sp hpos U V x

theorem mq_zero_dim (W hs cb : ℕ) (Sp : MSpec) (D : Matrix (Fin 0) (Fin 0) ℝ) (x : ℝ) (U V : ℤ) :
    mq W hs cb Sp D x U V = 0 := by
  unfold mq quad
  simp

section mom
variable {g r : ℕ} (cert : Cert2) {IR2 A : TM} {cts : List TM} (d : ℕ) (hlen : cert.ms.length = d)
  (hS : MSet N S B W g r cert IR2 A cts)

include hlen hS in
/-- the dimension of the block `k` -/
theorem mset_n (k : ℕ) (hk : k < d) : (cert.ms.getD k mspec0).n + k = cert.d :=
  (hS.ok k (by rw [hlen]; exact hk)).nk

include hlen hS in
/-- the sources of the directions of a block are entries of the block -/
theorem mset_src (k : ℕ) (hk : k < d) (e : ℕ) (he : e < (cert.ms.getD k mspec0).gath.length) :
    ((cert.ms.getD k mspec0).gath.getD e (0, false)).1 < (cert.ms.getD k mspec0).n * (cert.ms.getD k mspec0).n :=
  srcOkM_spec _ _ (hS.ok k (by rw [hlen]; exact hk)).src _
    (by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem _)

include hlen hS in
/-- **One pair at a block of a direction.** -/
theorem pairW_dir (hd : cert.d = d) (k : Fin d) (e : ℕ) (he : e < (cert.ms.getD k.val mspec0).gath.length)
    (ia ib ic : ℕ) (x : ℝ) :
    evR (pairW W (N + 1) cert.cb cert.ms ia ib ic (1 + mOff cert.ms k.val + e)) x =
      3072 * (qZ (qbI ia ib ic) (aaI ia ib) k.val : ℝ) *
        mq W (N + 1) cert.cb (cert.ms.getD k.val mspec0)
          (dirM (d - k.val) ((cert.ms.getD k.val mspec0).gath.getD e (0, false)).1) x ((ia : ℤ) - 8) ((ib : ℤ) - 8) := by
  have hk : k.val < cert.ms.length := by rw [hlen]; exact k.isLt
  have hn : (cert.ms.getD k.val mspec0).n = d - k.val := by
    have := mset_n cert d hlen hS k.val k.isLt; omega
  have hsrc := mset_src cert d hlen hS k.val k.isLt e he
  rw [hn] at hsrc
  have hpos : 0 < d - k.val := by have := k.isLt; omega
  unfold pairW
  rw [evR_sum, Finset.sum_eq_single k.val]
  · rw [evR_mul, evR_C, pairF_window _ _ _ _ k.val k.val e hk hk he, if_pos rfl,
      evR_ppol' _ _ _ _ (d - k.val) hn hpos _ _ _ hsrc]
    push_cast
    rfl
  · intro k' hk' hne
    rw [pairF_window _ _ _ _ k.val k' e hk (Finset.mem_range.mp hk') he, if_neg hne, mul_zero, evR_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hk) h

include hlen hS in
/-- **One pair at the block `0`.** -/
theorem pairW_zero (hd : cert.d = d) (ia ib ic : ℕ) (x : ℝ) :
    evR (pairW W (N + 1) cert.cb cert.ms ia ib ic 0) x =
      -∑ k : Fin d, 3072 * (qZ (qbI ia ib ic) (aaI ia ib) k.val : ℝ) *
        mq W (N + 1) cert.cb (cert.ms.getD k.val mspec0) ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ)) x
          ((ia : ℤ) - 8) ((ib : ℤ) - 8) := by
  unfold pairW
  rw [evR_sum, hlen, sum_range_fin, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hk : k.val < cert.ms.length := by rw [hlen]; exact k.isLt
  have hn : (cert.ms.getD k.val mspec0).n = d - k.val := by
    have := mset_n cert d hlen hS k.val k.isLt; omega
  have hpos : 0 < d - k.val := by have := k.isLt; omega
  rw [evR_mul, evR_C, pairF_block0 _ _ _ _ _ (by omega), evR_neg,
    (hS.ok k.val hk).sum_flag (fun s => ppol W (N + 1) cert.cb (cert.ms.getD k.val mspec0) ((ia : ℤ) - 8) ((ib : ℤ) - 8) s),
    evR_trace' _ _ _ _ (d - k.val) hn hpos]
  push_cast
  ring

include hlen hS in
/-- **The pairs of one coordinate at a block of a direction.** -/
theorem eP_dir (hd : cert.d = d) (k : Fin d) (e : ℕ) (he : e < (cert.ms.getD k.val mspec0).gath.length)
    (U : ℤ) (x : ℝ) :
    evR (eP W (N + 1) cert.cb cert.ms U (1 + mOff cert.ms k.val + e)) x =
      msingle W (N + 1) cert.cb (cert.ms.getD k.val mspec0) k.val
        (dirM (d - k.val) ((cert.ms.getD k.val mspec0).gath.getD e (0, false)).1) x U := by
  have hk : k.val < cert.ms.length := by rw [hlen]; exact k.isLt
  have h0 : 0 < cert.ms.length := by omega
  have hn : (cert.ms.getD k.val mspec0).n = d - k.val := by
    have := mset_n cert d hlen hS k.val k.isLt; omega
  have hsrc := mset_src cert d hlen hS k.val k.isLt e he
  rw [hn] at hsrc
  have hpos : 0 < d - k.val := by have := k.isLt; omega
  unfold eP msingle
  rw [evR_add, evR_sum, Finset.sum_eq_single k.val]
  · rw [evR_mul, evR_C, pairF_window _ _ _ _ k.val k.val e hk hk he, if_pos rfl,
      evR_ppol' _ _ _ _ (d - k.val) hn hpos _ _ _ hsrc, evR_mul, evR_C,
      pairF_window _ _ _ _ k.val 0 e hk h0 he]
    by_cases hk0 : k.val = 0
    · have hk0' : (0 : ℕ) = k.val := hk0.symm
      rw [if_pos hk0', if_pos hk0, evR_ppol' _ _ _ _ (d - k.val) hn hpos _ _ _ hsrc]
      push_cast
      rfl
    · have hk0' : ¬ (0 : ℕ) = k.val := fun h => hk0 h.symm
      rw [if_neg hk0', if_neg hk0, evR_zero, mul_zero]
      push_cast
      rfl
  · intro k' hk' hne
    rw [pairF_window _ _ _ _ k.val k' e hk (Finset.mem_range.mp hk') he, if_neg hne, mul_zero, evR_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hk) h

include hlen hS in
/-- **The pairs of one coordinate at the block `0`.** -/
theorem eP_zero (hd : cert.d = d) (hd0 : 0 < d) (U : ℤ) (x : ℝ) :
    evR (eP W (N + 1) cert.cb cert.ms U 0) x =
      -∑ k : Fin d, msingle W (N + 1) cert.cb (cert.ms.getD k.val mspec0) k.val
        ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ)) x U := by
  have h0 : 0 < cert.ms.length := by omega
  have key : ∀ (k : ℕ) (hk : k < d) (V : ℤ),
      evR (pairF W (N + 1) cert.cb (cert.ms.getD k mspec0) (1 + mOff cert.ms k) U V 0) x =
        -mq W (N + 1) cert.cb (cert.ms.getD k mspec0) ((2 : ℝ) • (1 : Matrix (Fin (d - k)) (Fin (d - k)) ℝ)) x U V := by
    intro k hk V
    have hk' : k < cert.ms.length := by rw [hlen]; exact hk
    have hn : (cert.ms.getD k mspec0).n = d - k := by
      have := mset_n cert d hlen hS k hk; omega
    rw [pairF_block0 _ _ _ _ _ (by omega), evR_neg,
      (hS.ok k hk').sum_flag (fun s => ppol W (N + 1) cert.cb (cert.ms.getD k mspec0) U V s),
      evR_trace' _ _ _ _ (d - k) hn (by omega)]
  unfold eP
  rw [evR_add, evR_sum, hlen, sum_range_fin, evR_mul, evR_C, key 0 hd0 8]
  have hsplit : ∑ k : Fin d, msingle W (N + 1) cert.cb (cert.ms.getD k.val mspec0) k.val
        ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ)) x U =
      (∑ k : Fin d, 512 * ((64 - U * U : ℤ) : ℝ) ^ k.val *
        mq W (N + 1) cert.cb (cert.ms.getD k.val mspec0) ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ)) x U U) +
      1024 * mq W (N + 1) cert.cb (cert.ms.getD 0 mspec0) ((2 : ℝ) • (1 : Matrix (Fin (d - 0)) (Fin (d - 0)) ℝ)) x U 8 := by
    unfold msingle
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (⟨0, hd0⟩ : Fin d)]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg (fun h => hk (Fin.ext h))]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsplit, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [evR_mul, evR_C, key k.val k.isLt U]
    push_cast
    ring
  · push_cast
    ring

end mom

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowB =====================
section


/-!
# Version 2, the row of a point: the scalar blocks

* `getD_sblocks`: the prepared scalar blocks of the certificate and their windows (`sOff`);
* `scalGo_spec`: the loop over the scalar blocks of the row of a point;
* `cast_encR`: the value of a rounded block; `flat_win`, `flat_extend`: rows with windows.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-! ## The prepared scalar blocks -/

def sspec0 : SSpec := ⟨0, 0, false, false, 0, [], [], [], []⟩

/-- the number of the directions of the scalar blocks before the block `q` -/
def sOff (ss : List SSpec) (q : ℕ) : ℕ := offL (ss.map (fun S => S.gath.length)) q

theorem length_sblocks (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) : ∀ (ss : List SSpec) (base : ℕ),
    (sblocks c sh cert fp ss base).length = ss.length
  | [], _ => rfl
  | S :: Ss, base => by
    show (_ :: sblocks c sh cert fp Ss (Nat.add base S.gath.length)).length = _
    rw [List.length_cons, length_sblocks c sh cert fp Ss, List.length_cons]

theorem getD_sblocks (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (dflt : SB) :
    ∀ (ss : List SSpec) (base q : ℕ), q < ss.length →
      (sblocks c sh cert fp ss base).getD q dflt = sblock c sh cert fp (base + sOff ss q) (ss.getD q sspec0)
  | [], _, _, h => by simp at h
  | S :: Ss, base, 0, _ => by
    show (sblock c sh cert fp base S :: _).getD 0 dflt = _
    rw [List.getD_cons_zero]
    show _ = sblock c sh cert fp (base + 0) S
    rw [Nat.add_zero]
  | S :: Ss, base, q + 1, h => by
    show (_ :: sblocks c sh cert fp Ss (Nat.add base S.gath.length)).getD (q + 1) dflt = _
    rw [List.getD_cons_succ, getD_sblocks c sh cert fp dflt Ss _ q (by simpa using h), List.getD_cons_succ]
    show sblock c sh cert fp (base + S.gath.length + sOff Ss q) _ = sblock c sh cert fp (base + (S.gath.length + sOff Ss q)) _
    rw [Nat.add_assoc]

theorem mOff_eq : ∀ (ms : List MSpec) (k : ℕ), mOff ms k = offL (ms.map (fun S => S.gath.length)) k
  | [], _ => rfl
  | S :: Ss, 0 => rfl
  | S :: Ss, k + 1 => by
    show S.gath.length + mOff Ss k = S.gath.length + offL (Ss.map (fun S => S.gath.length)) k
    rw [mOff_eq Ss k]

theorem sblock_base (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).base = sh.G * base := rfl

theorem sblock_cnt (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).cnt = Sp.gath.length := rfl

theorem sblock_biasL (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).biasL = sh.hbR * ones sh.G Sp.gath.length := rfl

theorem sblock_sphi (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).sphi = dotN (sbZbs cert.cube Sp) (sbRowN sh Sp) := rfl

/-! ## The loop over the scalar blocks -/

theorem scalGo_spec (sh : Shp) (pt : PtC) (dB : SB) : ∀ (Bs : List SB) (p rho eM eR : ℕ),
    (scalGo sh pt Bs p rho eM eR).1.p =
      p + ∑ q ∈ Finset.range Bs.length, (evalS sh (Bs.getD q dB) pt).1 * 2 ^ (Bs.getD q dB).base ∧
    (scalGo sh pt Bs p rho eM eR).1.n = rho + ∑ q ∈ Finset.range Bs.length, (evalS sh (Bs.getD q dB) pt).2.1 ∧
    (scalGo sh pt Bs p rho eM eR).2.1 =
      eM + ∑ q ∈ Finset.range Bs.length, (Bs.getD q dB).cnt * (evalS sh (Bs.getD q dB) pt).2.2 ∧
    (scalGo sh pt Bs p rho eM eR).2.2 = eR + ∑ q ∈ Finset.range Bs.length, (evalS sh (Bs.getD q dB) pt).2.2
  | [], _, _, _, _ => by simp [scalGo]
  | Bk :: Bs, p, rho, eM, eR => by
    have hdef : scalGo sh pt (Bk :: Bs) p rho eM eR = scalGo sh pt Bs (Nat.add p (Nat.shiftLeft (evalS sh Bk pt).1 Bk.base))
        (Nat.add rho (evalS sh Bk pt).2.1) (Nat.add eM (Nat.mul Bk.cnt (evalS sh Bk pt).2.2))
        (Nat.add eR (evalS sh Bk pt).2.2) := rfl
    obtain ⟨h1, h2, h3, h4⟩ := scalGo_spec sh pt dB Bs (Nat.add p (Nat.shiftLeft (evalS sh Bk pt).1 Bk.base))
      (Nat.add rho (evalS sh Bk pt).2.1) (Nat.add eM (Nat.mul Bk.cnt (evalS sh Bk pt).2.2))
      (Nat.add eR (evalS sh Bk pt).2.2)
    have e1 : Nat.shiftLeft (evalS sh Bk pt).1 Bk.base = (evalS sh Bk pt).1 * 2 ^ Bk.base := Nat.shiftLeft_eq _ _
    rw [hdef, h1, h2, h3, h4, e1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq, Nat.mul_eq]
      ring

/-! ## Rounded blocks and rows with windows -/

/-- the value of the biased number of a block of rounded coefficients -/
theorem cast_encR {g r : ℕ} (hW : 1 ≤ W) {Q : Polynomial ℤ} {Bd : ℕ} (hQ : Deg g Q)
    (hc : ∀ t, (Q.coeff t).natAbs ≤ Bd) (hB : Bd < 2 ^ (W - 1 - r)) :
    ((enc W (2 ^ (W - 1 - r)) g Q.coeff : ℕ) : ℤ) = Q.eval (2 ^ W) + 2 ^ (W - 1 - r) * (ones W g : ℤ) := by
  rw [enc_cast (by omega) _ _ _ (fun i _ => by
    have h1 := hc i
    have h2 : ((Q.coeff i).natAbs : ℤ) < 2 ^ (W - 1 - r) := by exact_mod_cast lt_of_le_of_lt h1 hB
    have h3 : -((Q.coeff i).natAbs : ℤ) ≤ Q.coeff i := by
      rw [← Int.abs_eq_natAbs]; exact neg_abs_le _
    linarith), hQ.eval]

/-- a rounded coefficient below the bound of the biased digits -/
theorem round_bound_lt {r X : ℕ} (hr : r + 2 ≤ W) (hX : X < 2 ^ (W - 2)) : X / 2 ^ r + 1 < 2 ^ (W - 1 - r) := by
  have h1 : X / 2 ^ r < 2 ^ (W - 2 - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← pow_add]
    rw [show W - 2 - r + r = W - 2 by omega]
    exact hX
  have h2 : 2 ^ (W - 1 - r) = 2 * 2 ^ (W - 2 - r) := by
    rw [show W - 1 - r = (W - 2 - r) + 1 by omega, pow_succ]; ring
  have h3 : 0 < 2 ^ (W - 2 - r) := Nat.two_pow_pos _
  omega

theorem flat_win (g n base len : ℕ) (h : base + len ≤ n) (F : ℕ → Polynomial ℤ) :
    (flat g n (win base len F)).eval (2 ^ W) =
      ∑ e ∈ Finset.range len, (F e).eval (2 ^ W) * 2 ^ (W * g * (base + e)) := by
  rw [eval_flat]
  have h1 : ∀ b ∈ Finset.range n, (win base len F b).eval ((2 : ℤ) ^ W) * (2 ^ (W * g)) ^ b =
      win base len (fun e => (F e).eval (2 ^ W)) b * (2 ^ (W * g)) ^ b := fun b _ => by rw [eval_win]
  rw [Finset.sum_congr rfl h1, sum_win_mul base len n h]
  exact Finset.sum_congr rfl (fun e _ => by rw [← pow_mul])

theorem flat_extend {g n n' : ℕ} (h : n ≤ n') (F : ℕ → Polynomial ℤ) (hz : ∀ b, n ≤ b → b < n' → F b = 0) :
    flat g n' F = flat g n F := by
  unfold flat
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range m, F (n + x) * Polynomial.X ^ (g * (n + x)) = 0 :=
    Finset.sum_eq_zero (fun x hx => by
      rw [hz (n + x) (by omega) (by have := Finset.mem_range.mp hx; omega), zero_mul])
  rw [this, add_zero]

theorem flat_finsum (g n M : ℕ) (P : ℕ → ℕ → Polynomial ℤ) :
    flat g n (fun b => ∑ q ∈ Finset.range M, P q b) = ∑ q ∈ Finset.range M, flat g n (P q) := by
  unfold flat
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => by rw [Finset.sum_mul])

/-- the bias of the rounded blocks of a scalar block -/
theorem ones_blocks (g len : ℕ) (hW : 0 < W) (c : ℤ) :
    ∑ e ∈ Finset.range len, c * (ones W g : ℤ) * 2 ^ (W * g * e) = c * (ones W g : ℤ) * (ones (W * g) len : ℤ) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have h0 : ones W 0 = 0 := by
      show (2 ^ (W * 0) - 1) / (2 ^ W - 1) = 0
      rw [Nat.mul_zero, pow_zero, Nat.sub_self, Nat.zero_div]
    rw [h0]
    simp
  · rw [ones_sum (Nat.mul_pos hW hg) len]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => by rw [← pow_mul])

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowC =====================
section


/-!
# Version 2, the row of a point: the assembly (abstract)

The row of a point is a signed number: the rounded row of the moment blocks of the three pairs, the three rounded
rows of the single coordinates, and for every scalar block its local row of rounded directions (in the window of
the block) minus its block of `T₀` (in the block `0`). `rowF` is the function of the blocks of this row,
`row_assemble` its value, `rowF_bnd` the bound of its coefficients, `rowF_mom`, `rowF_scal`, `rowF_zero` its
blocks.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

set_option maxRecDepth 100000

variable {W : ℕ}

/-- the blocks of the row of a point: `M` the four (unrounded) rows of the moment blocks, `R q` the rounded
directions of the scalar block `q` (window `nm + offL lens q`), `RT q` its block of `T₀` -/
def rowF (r nm : ℕ) (lens : List ℕ) (M0 M1 M2 M3 : ℕ → Polynomial ℤ) (R : ℕ → ℕ → Polynomial ℤ)
    (RT : ℕ → Polynomial ℤ) (b : ℕ) : Polynomial ℤ :=
  (rnd r (M0 b) + rnd r (M1 b) + rnd r (M2 b) + rnd r (M3 b)) +
    (∑ q ∈ Finset.range lens.length, win (nm + offL lens q) (lens.getD q 0) (R q) b) -
    (if b = 0 then ∑ q ∈ Finset.range lens.length, RT q else 0)

section assemble
variable {g r nm : ℕ} (lens : List ℕ) (M0 M1 M2 M3 : ℕ → Polynomial ℤ) (R : ℕ → ℕ → Polynomial ℤ)
  (RT : ℕ → Polynomial ℤ)

/-- a window of a scalar block does not contain the block `0` -/
theorem win_zero_scal (hnm : 1 ≤ nm) (q : ℕ) : win (nm + offL lens q) (lens.getD q 0) (R q) 0 = 0 :=
  win_out _ _ _ _ (Or.inl (by omega))

/-- the block `0` of the row -/
theorem rowF_zero (hnm : 1 ≤ nm) :
    rowF r nm lens M0 M1 M2 M3 R RT 0 =
      (rnd r (M0 0) + rnd r (M1 0) + rnd r (M2 0) + rnd r (M3 0)) - ∑ q ∈ Finset.range lens.length, RT q := by
  unfold rowF
  rw [if_pos rfl, Finset.sum_eq_zero (fun q _ => win_zero_scal lens R hnm q), add_zero]

/-- a block of the moment directions -/
theorem rowF_mom (b : ℕ) (hb0 : b ≠ 0) (hb : b < nm) :
    rowF r nm lens M0 M1 M2 M3 R RT b = rnd r (M0 b) + rnd r (M1 b) + rnd r (M2 b) + rnd r (M3 b) := by
  unfold rowF
  rw [if_neg hb0, Finset.sum_eq_zero (fun q _ => win_out _ _ _ _ (Or.inl (by omega))), add_zero, sub_zero]

/-- a block of a direction of a scalar block -/
theorem rowF_scal (hnm : 1 ≤ nm) (hM : ∀ b, nm ≤ b → M0 b = 0 ∧ M1 b = 0 ∧ M2 b = 0 ∧ M3 b = 0) (q e : ℕ)
    (hq : q < lens.length) (he : e < lens.getD q 0) :
    rowF r nm lens M0 M1 M2 M3 R RT (nm + offL lens q + e) = R q e := by
  unfold rowF
  obtain ⟨h0, h1, h2, h3⟩ := hM (nm + offL lens q + e) (by omega)
  have hrz : rnd r (0 : Polynomial ℤ) = 0 := by
    ext t; rw [coeff_rnd]; simp
  rw [h0, h1, h2, h3, hrz, if_neg (by omega), sub_zero, add_zero, add_zero, add_zero, zero_add,
    Finset.sum_eq_single q]
  · exact win_at _ _ _ e he
  · intro q' hq' hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := offL_mono lens q' q h hq
      exact win_out _ _ _ _ (Or.inr (by omega))
    · have := offL_mono lens q q' h (Finset.mem_range.mp hq')
      exact win_out _ _ _ _ (Or.inl (by omega))
  · intro h
    exact absurd (Finset.mem_range.mpr hq) h

/-- **The value of the assembled row.** `m_i`: the biased rounded rows of the moment blocks; `x q`, `t q`: the
local row and the block of `T₀` of the scalar block `q`. -/
theorem row_assemble (hr : r + 1 ≤ W) (n : ℕ) (hnm : 1 ≤ nm) (hn : nm + lens.sum ≤ n)
    {B0 B1 B2 B3 : ℕ} (hM0 : Bnd g nm M0 B0) (hM1 : Bnd g nm M1 B1) (hM2 : Bnd g nm M2 B2) (hM3 : Bnd g nm M3 B3)
    (hB0 : B0 < 2 ^ (W - 1)) (hB1 : B1 < 2 ^ (W - 1)) (hB2 : B2 < 2 ^ (W - 1)) (hB3 : B3 < 2 ^ (W - 1))
    (hMz : ∀ b, nm ≤ b → M0 b = 0 ∧ M1 b = 0 ∧ M2 b = 0 ∧ M3 b = 0)
    (m0 m1 m2 m3 : ℕ)
    (hm0 : m0 = enc W (2 ^ (W - 1 - r)) (g * nm) (fun t => (flat g nm M0).coeff t / 2 ^ r))
    (hm1 : m1 = enc W (2 ^ (W - 1 - r)) (g * nm) (fun t => (flat g nm M1).coeff t / 2 ^ r))
    (hm2 : m2 = enc W (2 ^ (W - 1 - r)) (g * nm) (fun t => (flat g nm M2).coeff t / 2 ^ r))
    (hm3 : m3 = enc W (2 ^ (W - 1 - r)) (g * nm) (fun t => (flat g nm M3).coeff t / 2 ^ r))
    (x t : ℕ → ℕ) {Bs : ℕ} (hBs : Bs < 2 ^ (W - 1 - r))
    (hx : ∀ q, q < lens.length → x q = ∑ e ∈ Finset.range (lens.getD q 0),
      enc W (2 ^ (W - 1 - r)) g (R q e).coeff * 2 ^ (W * g * e))
    (ht : ∀ q, q < lens.length → t q = enc W (2 ^ (W - 1 - r)) g (RT q).coeff)
    (hRd : ∀ q e, Deg g (R q e)) (hRc : ∀ q e s, ((R q e).coeff s).natAbs ≤ Bs)
    (hTd : ∀ q, Deg g (RT q)) (hTc : ∀ q s, ((RT q).coeff s).natAbs ≤ Bs) :
    ((m0 + m1 + m2 + m3 + lens.length * ((2 ^ (W - 1) * ones W g) >>> r) +
        ∑ q ∈ Finset.range lens.length, x q * 2 ^ (W * g * (nm + offL lens q)) : ℕ) : ℤ) -
      ((4 * ((2 ^ (W - 1) * ones W (g * nm)) >>> r) +
        (∑ q ∈ Finset.range lens.length, (((2 ^ (W - 1) * ones W g) >>> r) * ones (W * g) (lens.getD q 0)) *
          2 ^ (W * g * (nm + offL lens q))) + ∑ q ∈ Finset.range lens.length, t q : ℕ) : ℤ) =
      (flat g n (rowF r nm lens M0 M1 M2 M3 R RT)).eval (2 ^ W) := by
  have hW : 1 ≤ W := by omega
  have hnpos : 0 < n := by omega
  -- the rows of the moment blocks
  have c0 := cast_round_row hr hM0 hB0
  have c1 := cast_round_row hr hM1 hB1
  have c2 := cast_round_row hr hM2 hB2
  have c3 := cast_round_row hr hM3 hB3
  rw [← hm0] at c0
  rw [← hm1] at c1
  rw [← hm2] at c2
  rw [← hm3] at c3
  have hext : ∀ (M : ℕ → Polynomial ℤ), (∀ b, nm ≤ b → M b = 0) →
      (flat g n (fun b => rnd r (M b))).eval ((2 : ℤ) ^ W) = (flat g nm (fun b => rnd r (M b))).eval (2 ^ W) := by
    intro M hz
    rw [flat_extend (n := nm) (n' := n) (by omega) _ (fun b hb _ => by
      rw [hz b hb]; ext s; rw [coeff_rnd]; simp)]
  -- the scalar blocks
  have hhb : (2 ^ (W - 1) * ones W g) >>> r = 2 ^ (W - 1 - r) * ones W g := hbR_eq hr
  have hxq : ∀ q, q < lens.length → ((x q : ℕ) : ℤ) =
      (∑ e ∈ Finset.range (lens.getD q 0), (R q e).eval (2 ^ W) * 2 ^ (W * g * e)) +
        2 ^ (W - 1 - r) * (ones W g : ℤ) * (ones (W * g) (lens.getD q 0) : ℤ) := by
    intro q hq
    rw [hx q hq, ← ones_blocks g (lens.getD q 0) (by omega), ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [cast_encR hW (hRd q e) (hRc q e) hBs]
    ring
  have htq : ∀ q, q < lens.length → ((t q : ℕ) : ℤ) = (RT q).eval (2 ^ W) + 2 ^ (W - 1 - r) * (ones W g : ℤ) := by
    intro q hq
    rw [ht q hq, cast_encR hW (hTd q) (hTc q) hBs]
  -- the row
  have hrow : (flat g n (rowF r nm lens M0 M1 M2 M3 R RT)).eval ((2 : ℤ) ^ W) =
      ((flat g nm (fun b => rnd r (M0 b))).eval (2 ^ W) + (flat g nm (fun b => rnd r (M1 b))).eval (2 ^ W) +
        (flat g nm (fun b => rnd r (M2 b))).eval (2 ^ W) + (flat g nm (fun b => rnd r (M3 b))).eval (2 ^ W)) +
      (∑ q ∈ Finset.range lens.length, ∑ e ∈ Finset.range (lens.getD q 0),
        (R q e).eval (2 ^ W) * 2 ^ (W * g * (nm + offL lens q + e))) -
      ∑ q ∈ Finset.range lens.length, (RT q).eval (2 ^ W) := by
    have e1 : rowF r nm lens M0 M1 M2 M3 R RT = fun b =>
        ((((fun b => rnd r (M0 b)) b + (fun b => rnd r (M1 b)) b) + (fun b => rnd r (M2 b)) b) + (fun b => rnd r (M3 b)) b +
          (fun b => ∑ q ∈ Finset.range lens.length, win (nm + offL lens q) (lens.getD q 0) (R q) b) b) -
        (fun b => if b = 0 then ∑ q ∈ Finset.range lens.length, RT q else 0) b := by
      funext b; rfl
    rw [e1, flat_sub, flat_add, flat_add, flat_add, flat_add, flat_finsum, eval_sub, eval_add, eval_add, eval_add,
      eval_add, eval_finsetSum, flat_block0 g n hnpos, eval_finsetSum,
      hext M0 (fun b hb => (hMz b hb).1), hext M1 (fun b hb => (hMz b hb).2.1),
      hext M2 (fun b hb => (hMz b hb).2.2.1), hext M3 (fun b hb => (hMz b hb).2.2.2)]
    congr 2
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq' := Finset.mem_range.mp hq
    have := offL_le lens q hq'
    exact flat_win g n _ _ (by omega) (R q)
  have hhbm : (2 ^ (W - 1) * ones W (g * nm)) >>> r = 2 ^ (W - 1 - r) * ones W (g * nm) := hbR_eq hr
  rw [hhbm] at c0 c1 c2 c3
  push_cast at c0 c1 c2 c3
  rw [hrow, hhb, hhbm]
  push_cast
  rw [c0, c1, c2, c3, Finset.sum_congr rfl (fun q hq => by rw [hxq q (Finset.mem_range.mp hq)]),
    Finset.sum_congr rfl (fun q hq => htq q (Finset.mem_range.mp hq))]
  have hs1 : ∑ q ∈ Finset.range lens.length,
        ((∑ e ∈ Finset.range (lens.getD q 0), (R q e).eval ((2 : ℤ) ^ W) * 2 ^ (W * g * e)) +
          2 ^ (W - 1 - r) * (ones W g : ℤ) * (ones (W * g) (lens.getD q 0) : ℤ)) * 2 ^ (W * g * (nm + offL lens q)) =
      (∑ q ∈ Finset.range lens.length, ∑ e ∈ Finset.range (lens.getD q 0),
        (R q e).eval ((2 : ℤ) ^ W) * 2 ^ (W * g * (nm + offL lens q + e))) +
      ∑ q ∈ Finset.range lens.length, 2 ^ (W - 1 - r) * (ones W g : ℤ) * (ones (W * g) (lens.getD q 0) : ℤ) *
        2 ^ (W * g * (nm + offL lens q)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Nat.mul_add (W * g) (nm + offL lens q) e, pow_add]
    ring
  have hs2 : ∑ q ∈ Finset.range lens.length, ((RT q).eval ((2 : ℤ) ^ W) + 2 ^ (W - 1 - r) * (ones W g : ℤ)) =
      (∑ q ∈ Finset.range lens.length, (RT q).eval ((2 : ℤ) ^ W)) +
        (lens.length : ℤ) * (2 ^ (W - 1 - r) * (ones W g : ℤ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hs1, hs2]
  ring

/-- **The bound of the coefficients of the assembled row.** -/
theorem rowF_bnd {g0 : ℕ} (hnm : 1 ≤ nm) (n : ℕ)
    {B0 B1 B2 B3 : ℕ} (hM0 : ∀ b, Deg g0 (M0 b) ∧ ∀ s, ((M0 b).coeff s).natAbs ≤ B0)
    (hM1 : ∀ b, Deg g0 (M1 b) ∧ ∀ s, ((M1 b).coeff s).natAbs ≤ B1)
    (hM2 : ∀ b, Deg g0 (M2 b) ∧ ∀ s, ((M2 b).coeff s).natAbs ≤ B2)
    (hM3 : ∀ b, Deg g0 (M3 b) ∧ ∀ s, ((M3 b).coeff s).natAbs ≤ B3)
    (hMz : ∀ b, nm ≤ b → M0 b = 0 ∧ M1 b = 0 ∧ M2 b = 0 ∧ M3 b = 0)
    (bs : ℕ → ℕ) (hRd : ∀ q e, Deg g0 (R q e)) (hRc : ∀ q e s, ((R q e).coeff s).natAbs ≤ bs q)
    (hTd : ∀ q, Deg g0 (RT q)) (hTc : ∀ q s, ((RT q).coeff s).natAbs ≤ bs q) :
    Bnd g0 n (rowF r nm lens M0 M1 M2 M3 R RT)
      ((∑ q ∈ Finset.range lens.length, bs q) +
        ((B0 / 2 ^ r + 1) + (B1 / 2 ^ r + 1) + (B2 / 2 ^ r + 1) + (B3 / 2 ^ r + 1))) := by
  have hrd : ∀ (M : ℕ → Polynomial ℤ) (Bd : ℕ), (∀ b, Deg g0 (M b) ∧ ∀ s, ((M b).coeff s).natAbs ≤ Bd) →
      ∀ b, Deg g0 (rnd r (M b)) ∧ ∀ s, ((rnd r (M b)).coeff s).natAbs ≤ Bd / 2 ^ r + 1 := by
    intro M Bd h b
    refine ⟨(h b).1.rnd r, fun s => ?_⟩
    rw [coeff_rnd]
    exact natAbs_ediv_pow_le _ _ r ((h b).2 s)
  have r0 := hrd M0 B0 hM0
  have r1 := hrd M1 B1 hM1
  have r2 := hrd M2 B2 hM2
  have r3 := hrd M3 B3 hM3
  have hwd : ∀ q b, Deg g0 (win (nm + offL lens q) (lens.getD q 0) (R q) b) := by
    intro q b
    unfold win
    split_ifs
    · exact hRd q _
    · exact Deg.zero _
  refine ⟨fun b _ => ?_, fun b _ s => ?_⟩
  · unfold rowF
    refine Deg.sub (Deg.add (Deg.add (Deg.add (Deg.add (r0 b).1 (r1 b).1) (r2 b).1) (r3 b).1)
      (Deg.sum _ _ (fun q _ => hwd q b))) ?_
    split_ifs
    · exact Deg.sum _ _ (fun q _ => hTd q)
    · exact Deg.zero _
  · have hm4 : ((rnd r (M0 b) + rnd r (M1 b) + rnd r (M2 b) + rnd r (M3 b)).coeff s).natAbs ≤
        (B0 / 2 ^ r + 1) + (B1 / 2 ^ r + 1) + (B2 / 2 ^ r + 1) + (B3 / 2 ^ r + 1) := by
      rw [coeff_add, coeff_add, coeff_add]
      have a0 := (r0 b).2 s
      have a1 := (r1 b).2 s
      have a2 := (r2 b).2 s
      have a3 := (r3 b).2 s
      have t1 := Int.natAbs_add_le ((rnd r (M0 b)).coeff s + (rnd r (M1 b)).coeff s + (rnd r (M2 b)).coeff s)
        ((rnd r (M3 b)).coeff s)
      have t2 := Int.natAbs_add_le ((rnd r (M0 b)).coeff s + (rnd r (M1 b)).coeff s) ((rnd r (M2 b)).coeff s)
      have t3 := Int.natAbs_add_le ((rnd r (M0 b)).coeff s) ((rnd r (M1 b)).coeff s)
      omega
    by_cases hb0 : b = 0
    · subst hb0
      rw [rowF_zero lens M0 M1 M2 M3 R RT hnm, coeff_sub]
      have ht : ((∑ q ∈ Finset.range lens.length, RT q).coeff s).natAbs ≤ ∑ q ∈ Finset.range lens.length, bs q := by
        rw [finsetSum_coeff]
        exact le_trans (Int.natAbs_sum_le _ _) (Finset.sum_le_sum (fun q _ => hTc q s))
      have := Int.natAbs_sub_le ((rnd r (M0 0) + rnd r (M1 0) + rnd r (M2 0) + rnd r (M3 0)).coeff s)
        ((∑ q ∈ Finset.range lens.length, RT q).coeff s)
      omega
    · unfold rowF
      rw [if_neg hb0, sub_zero, coeff_add]
      have hw : ((∑ q ∈ Finset.range lens.length, win (nm + offL lens q) (lens.getD q 0) (R q) b).coeff s).natAbs ≤
          ∑ q ∈ Finset.range lens.length, bs q := by
        rw [finsetSum_coeff]
        refine le_trans (Int.natAbs_sum_le _ _) (Finset.sum_le_sum (fun q _ => ?_))
        unfold win
        split_ifs
        · exact hRc q _ s
        · simp
      by_cases hbm : b < nm
      · have hz : (∑ q ∈ Finset.range lens.length, win (nm + offL lens q) (lens.getD q 0) (R q) b) = 0 :=
          Finset.sum_eq_zero (fun q _ => win_out _ _ _ _ (Or.inl (by omega)))
        rw [hz, coeff_zero, add_zero]
        omega
      · obtain ⟨h0, h1, h2, h3⟩ := hMz b (by omega)
        have hrz : rnd r (0 : Polynomial ℤ) = 0 := by
          ext t; rw [coeff_rnd]; simp
        rw [h0, h1, h2, h3, hrz]
        simp only [add_zero, coeff_zero, zero_add]
        omega

end assemble

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowD =====================
section


/-!
# Version 2, the row of a point: the prepared data of the checker

The fields of `prepare2` (`prep_*`), the facts of its flag (`POk`), the lists of the bounds and of the errors of
the moment blocks (`getD_pSM`, `getD_pPeM`, `getD_wsE`), and the rows of the single coordinates in the list
(`getD_eRows`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-! ## Lists -/

theorem getD_zip3_map {α β γ δ : Type} (f : (α × β) × γ → δ) (dd : δ) (da : α) (db : β) (dc : γ) :
    ∀ (as : List α) (bs : List β) (cs : List γ) (k : ℕ), k < as.length → as.length = bs.length →
      as.length = cs.length → (((as.zip bs).zip cs).map f).getD k dd = f ((as.getD k da, bs.getD k db), cs.getD k dc)
  | [], _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp at h
  | a :: as, b :: bs, c :: cs, 0, _, _, _ => rfl
  | a :: as, b :: bs, c :: cs, k + 1, hk, h1, h2 => by
    simp only [List.zip_cons_cons, List.map_cons, List.getD_cons_succ]
    exact getD_zip3_map f dd da db dc as bs cs k (by simpa using hk) (by simpa using h1) (by simpa using h2)

theorem sumN_map_range {α : Type} (L : List α) (d : α) (f : α → ℕ) :
    sumN (L.map f) = ∑ q ∈ Finset.range L.length, f (L.getD q d) := by
  rw [list_sum_getD, List.length_map]
  exact Finset.sum_congr rfl (fun q hq => getD_map' f L q d 0 (Finset.mem_range.mp hq))

theorem addL_single (a : ℕ) (as : List ℕ) (b : ℕ) : addL (a :: as) [b] = (a + b) :: as := by
  cases as <;> rfl

/-! ## The prepared data -/

/-- the model of `1/√2` of the prepared data -/
def pIR (N S B W : ℕ) (cert : Cert2) : TM := ir2TM (mkCtx N S B W) cert.r2

/-- the models of the contacts of the prepared data -/
def pCts (N S B W : ℕ) (cert : Cert2) (A2 : TM) : List TM := contactTMs (mkCtx N S B W) (pIR N S B W cert) A2

/-- the prepared contact families -/
def pFp (N S B W : ℕ) (cert : Cert2) (A2 : TM) : List FamP :=
  cert.fams.map (famPrep2 (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pCts N S B W cert A2))

/-- the prepared moment block `k` -/
def pMB (N S B W : ℕ) (cert : Cert2) (A2 : TM) (k : ℕ) : MB :=
  mB N S B W cert.g cert.r cert (pIR N S B W cert) A2 (pCts N S B W cert A2) k

/-- the prepared scalar block `q` -/
def pSB (N S B W : ℕ) (cert : Cert2) (A2 : TM) (q : ℕ) : SB :=
  sblock (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2) (nMom cert.ms + sOff cert.ss q)
    (cert.ss.getD q sspec0)

/-- the bounds `2 sphi²` of the products of the moment blocks -/
def pSM (N S B W : ℕ) (cert : Cert2) (A2 : TM) : List ℕ :=
  ((mblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pIR N S B W cert) A2 (pCts N S B W cert A2) cert.ms 0).map
    (·.sphi)).map (fun s => Nat.mul 2 (Nat.mul s s))

/-- the errors of the products of the moment blocks, times the numbers of their directions plus one -/
def pPeM (N S B W : ℕ) (cert : Cert2) (A2 : TM) : List ℕ :=
  (((mblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pIR N S B W cert) A2 (pCts N S B W cert A2) cert.ms 0).zip
    ((mblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pIR N S B W cert) A2 (pCts N S B W cert A2) cert.ms 0).map
      (·.sphi))).zip cert.ms).map (fun x => Nat.mul (Nat.add x.2.gath.length 1)
        (Nat.mul (Nat.mul 2 x.1.1.eps) (Nat.add (Nat.mul (Nat.mul 2 x.1.2) (Nat.pow 2 (Nat.mul 2 S))) x.1.1.eps)))

/-- the weights of the three pairs of a point -/
def pWB (cert : Cert2) : List ℕ := (qbndR cert.cube cert.d).map (fun b => Nat.mul 9216 b)

/-- the weights of the terms of one coordinate with `|64 - U²| = dU` -/
def wsE (dU dh : ℕ) : List ℕ := addL ((powList dU dh 1).map (fun x => Nat.mul 512 x)) [1024]

section prep
variable (A2 : TM) (hs : List TM) (cert : Cert2)

theorem prep_sh : (prepare2 (mkCtx N S B W) A2 hs cert).sh = mkShp W cert.g cert.r := rfl

theorem prep_hi : (prepare2 (mkCtx N S B W) A2 hs cert).hi = 8 + cert.cube := rfl

theorem prep_sbs : (prepare2 (mkCtx N S B W) A2 hs cert).sbs =
    sblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2) cert.ss (nMom cert.ms) := rfl

theorem prep_tab : (prepare2 (mkCtx N S B W) A2 hs cert).tab =
    pairTab (mkShp W cert.g cert.r) (2 ^ KMof W cert.g cert)
      (mMs N S B W cert.g cert.r cert (pIR N S B W cert) A2 (pCts N S B W cert A2)) 19 0 := rfl

theorem prep_rhoBias : (prepare2 (mkCtx N S B W) A2 hs cert).rhoBias =
    (sblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2) cert.ss (nMom cert.ms)).length *
      ((2 ^ (W - 1) * ones W cert.g) >>> cert.r) := rfl

theorem prep_biasMR : (prepare2 (mkCtx N S B W) A2 hs cert).biasMR =
    (2 ^ (W - 1) * ones W (nMom cert.ms * cert.g)) >>> cert.r := rfl

theorem prep_biasScal : (prepare2 (mkCtx N S B W) A2 hs cert).biasScal =
    sumN ((sblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2) cert.ss (nMom cert.ms)).map
      (fun Bk => Nat.shiftLeft Bk.biasL Bk.base)) := rfl

theorem prep_errConst : (prepare2 (mkCtx N S B W) A2 hs cert).errConst =
    8 * cert.g * (1 + cert.es.length) + cdivN (dotN (pWB cert) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) := rfl

theorem prep_rbS : (prepare2 (mkCtx N S B W) A2 hs cert).rbS =
    sumN ((sblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2) cert.ss (nMom cert.ms)).map
      (fun Bk => Nat.add (Nat.shiftRight (Nat.mul (wBound cert.cube) (Nat.mul Bk.sphi Bk.sphi)) cert.r) 1)) +
    ((dotN (pWB cert) (pSM N S B W cert A2)) >>> cert.r + 1) := rfl

/-- the row of the coordinate with the index `iu` in the prepared data -/
def pERow (N S B W : ℕ) (A2 : TM) (hs : List TM) (cert : Cert2) (iu : ℕ) : ℕ × ℕ × ℕ :=
  eRow (mkCtx N S B W) (mkShp W cert.g cert.r) cert.S1 cert.d
    (pairTab (mkShp W cert.g cert.r) (2 ^ KMof W cert.g cert)
      (mMs N S B W cert.g cert.r cert (pIR N S B W cert) A2 (pCts N S B W cert A2)) 19 0) hs
    (pPeM N S B W cert A2) (pSM N S B W cert A2)
    (Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 cert.r)) (ones W (Nat.mul (nMom cert.ms) cert.g)))
    (Nat.add (biasOf W (Nat.mul (nMom cert.ms) cert.g)) (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) cert.g) 1))))
    (Nat.sub (Nat.pow 2 (Nat.mul W (Nat.add (Nat.mul (nMom cert.ms) cert.g) 1))) 1) (Nat.pow 2 (Nat.add (Nat.mul 4 S) cert.r)) iu

theorem getD_eRows (c : Ctx) (sh : Shp) (S1 dh : ℕ) (tab : List (List PairE)) (hs : List TM) (peM sM : List ℕ)
    (rmM cMom maskKM eDiv : ℕ) : ∀ (n i0 j : ℕ), j < n →
      (eRows c sh S1 dh tab hs peM sM rmM cMom maskKM eDiv n i0).getD j (0, 0, 0) =
        eRow c sh S1 dh tab hs peM sM rmM cMom maskKM eDiv (i0 + j)
  | 0, _, _, h => by omega
  | n + 1, i0, 0, _ => rfl
  | n + 1, i0, j + 1, h => by
    show (_ :: eRows c sh S1 dh tab hs peM sM rmM cMom maskKM eDiv n (i0 + 1)).getD (j + 1) (0, 0, 0) = _
    rw [List.getD_cons_succ, getD_eRows c sh S1 dh tab hs peM sM rmM cMom maskKM eDiv n (i0 + 1) j (by omega)]
    rw [show i0 + 1 + j = i0 + (j + 1) by ring]

theorem length_eRows (c : Ctx) (sh : Shp) (S1 dh : ℕ) (tab : List (List PairE)) (hs : List TM) (peM sM : List ℕ)
    (rmM cMom maskKM eDiv : ℕ) : ∀ (n i0 : ℕ),
      (eRows c sh S1 dh tab hs peM sM rmM cMom maskKM eDiv n i0).length = n
  | 0, _ => rfl
  | n + 1, i0 => by
    show (_ :: eRows c sh S1 dh tab hs peM sM rmM cMom maskKM eDiv n (i0 + 1)).length = _
    rw [List.length_cons, length_eRows c sh S1 dh tab hs peM sM rmM cMom maskKM eDiv n (i0 + 1)]

theorem prep_Es (iu : ℕ) (hiu : iu ≤ 18) :
    (prepare2 (mkCtx N S B W) A2 hs cert).Es.getD iu 0 = (pERow N S B W A2 hs cert iu).1 := by
  show ((eRows _ _ _ _ _ _ _ _ _ _ _ _ 19 0).map (·.1)).getD iu 0 = _
  rw [getD_map' _ _ iu (0, 0, 0) 0 (by rw [length_eRows]; omega), getD_eRows _ _ _ _ _ _ _ _ _ _ _ _ 19 0 iu (by omega),
    Nat.zero_add]
  rfl

theorem prep_errE (iu : ℕ) (hiu : iu ≤ 18) :
    (prepare2 (mkCtx N S B W) A2 hs cert).errE.getD iu 0 = (pERow N S B W A2 hs cert iu).2.1 := by
  show ((eRows _ _ _ _ _ _ _ _ _ _ _ _ 19 0).map (·.2.1)).getD iu 0 = _
  rw [getD_map' _ _ iu (0, 0, 0) 0 (by rw [length_eRows]; omega), getD_eRows _ _ _ _ _ _ _ _ _ _ _ _ 19 0 iu (by omega),
    Nat.zero_add]
  rfl

theorem prep_rbE (iu : ℕ) (hiu : iu ≤ 18) :
    (prepare2 (mkCtx N S B W) A2 hs cert).rbE.getD iu 0 = (pERow N S B W A2 hs cert iu).2.2 := by
  show ((eRows _ _ _ _ _ _ _ _ _ _ _ _ 19 0).map (·.2.2)).getD iu 0 = _
  rw [getD_map' _ _ iu (0, 0, 0) 0 (by rw [length_eRows]; omega), getD_eRows _ _ _ _ _ _ _ _ _ _ _ _ 19 0 iu (by omega),
    Nat.zero_add]
  rfl

/-- the facts of the flag of the prepared data -/
structure POk (N S B W : ℕ) (A2 : TM) (hs : List TM) (cert : Cert2) : Prop where
  fams : allB ((pFp N S B W cert A2).map (·.ok)) = true
  sbs : allB ((sblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2) cert.ss (nMom cert.ms)).map
    (·.ok)) = true
  mbs : allB ((mblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pIR N S B W cert) A2 (pCts N S B W cert A2)
    cert.ms 0).map (·.ok)) = true
  ir : (pIR N S B W cert).ok = true
  a2 : A2.ok = true
  hsok : allOk hs = true
  hlen : hs.length = 2 * cert.d
  sT : S + 6 * cert.d ≤ 2 * cert.S1
  bM : dotN (pWB cert) (pSM N S B W cert A2) < 2 ^ (W - 2)
  bE : dotN (wsE 64 cert.d) (pSM N S B W cert A2) +
    1024 * cert.cube ^ (2 * cert.d) * 2 ^ (2 * cert.S1 - (S + 6 * cert.d)) * sumS hs < 2 ^ (W - 2)
  par : paramsOk (mkCtx N S B W) cert = true
  tot : nMom cert.ms + sumN (cert.ss.map (fun S => S.gath.length)) = cert.es.length + 1

theorem prep_pok (h : (prepare2 (mkCtx N S B W) A2 hs cert).ok = true) : POk N S B W A2 hs cert := by
  have h' : (allB ((pFp N S B W cert A2).map (·.ok)) &&
      allB ((sblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2) cert.ss (nMom cert.ms)).map (·.ok)) &&
      allB ((mblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pIR N S B W cert) A2 (pCts N S B W cert A2)
        cert.ms 0).map (·.ok)) && (pIR N S B W cert).ok && A2.ok && allOk hs &&
      Nat.beq hs.length (Nat.mul 2 cert.d) && Nat.ble (Nat.add S (Nat.mul 6 cert.d)) (Nat.mul 2 cert.S1) &&
      Nat.blt (dotN (pWB cert) (pSM N S B W cert A2)) (Nat.pow 2 (Nat.sub W 2)) &&
      Nat.blt (Nat.add (dotN (wsE 64 cert.d) (pSM N S B W cert A2))
        (Nat.mul (Nat.mul (Nat.mul 1024 (Nat.pow cert.cube (Nat.mul 2 cert.d)))
          (Nat.pow 2 (Nat.sub (Nat.mul 2 cert.S1) (Nat.add S (Nat.mul 6 cert.d))))) (sumS hs))) (Nat.pow 2 (Nat.sub W 2)) &&
      paramsOk (mkCtx N S B W) cert &&
      Nat.beq (Nat.add (nMom cert.ms) (sumN (cert.ss.map (fun S => S.gath.length)))) (Nat.add cert.es.length 1)) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h'
  exact ⟨h1, h2, h3, h4, h5, h6, Nat.eq_of_beq_eq_true h7, (ble_true_iff _ _).mp h8, (blt_true_iff _ _).mp h9,
    (blt_true_iff _ _).mp h10, h11, Nat.eq_of_beq_eq_true h12⟩

/-- the conditions on the parameters -/
structure ParOk (W : ℕ) (m : ℕ) (cert : Cert2) : Prop where
  cb : cert.cb + 3 ≤ W
  cbU : cert.cbU + 3 ≤ W
  cbC : cert.cbC + 3 ≤ W
  r : cert.r + 1 ≤ W
  rS : cert.r ≤ 2 * cert.S1
  gm : 2 * m + cert.nC ≤ cert.g + 2
  nC : 0 < cert.nC
  w66 : 66 ≤ W
  ms : cert.ms.length = cert.d
  g256 : cert.g ≤ 256
  gW : cert.g + 9 ≤ W
  c8 : 8 ≤ cert.cube
  c10 : cert.cube ≤ 10

theorem paramsOk_spec (h : paramsOk (mkCtx N S B W) cert = true) : ParOk W (N + 1) cert := by
  have h' : (Nat.ble (Nat.add cert.cb 3) W && Nat.ble (Nat.add cert.cbU 3) W && Nat.ble (Nat.add cert.cbC 3) W &&
      Nat.ble (Nat.add cert.r 1) W && Nat.ble cert.r (Nat.mul 2 cert.S1) &&
      Nat.ble (Nat.add (Nat.mul 2 (N + 1)) cert.nC) (Nat.add cert.g 2) && Nat.blt 0 cert.nC && Nat.ble 66 W &&
      Nat.beq cert.ms.length cert.d && Nat.ble cert.g 256 && Nat.ble (Nat.add cert.g 9) W &&
      Nat.ble 8 cert.cube && Nat.ble cert.cube 10) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h'
  exact ⟨(ble_true_iff _ _).mp h1, (ble_true_iff _ _).mp h2, (ble_true_iff _ _).mp h3, (ble_true_iff _ _).mp h4,
    (ble_true_iff _ _).mp h5, (ble_true_iff _ _).mp h6, (blt_true_iff _ _).mp h7, (ble_true_iff _ _).mp h8,
    Nat.eq_of_beq_eq_true h9, (ble_true_iff _ _).mp h10, (ble_true_iff _ _).mp h11, (ble_true_iff _ _).mp h12,
    (ble_true_iff _ _).mp h13⟩

end prep

/-! ## The lists of the bounds -/

section lists
variable (A2 : TM) (cert : Cert2)

theorem length_pSM : (pSM N S B W cert A2).length = cert.ms.length := by
  unfold pSM
  rw [List.length_map, List.length_map, length_mblocks]

theorem getD_pSM (k : ℕ) (hk : k < cert.ms.length) :
    (pSM N S B W cert A2).getD k 0 = 2 * ((pMB N S B W cert A2 k).sphi * (pMB N S B W cert A2 k).sphi) := by
  unfold pSM
  rw [List.map_map, getD_map' _ _ k mb0 0 (by rw [length_mblocks]; exact hk), getD_mblocks _ _ _ _ _ _ _ _ k hk,
    Nat.zero_add]
  rfl

theorem length_pPeM : (pPeM N S B W cert A2).length = cert.ms.length := by
  unfold pPeM
  rw [List.length_map, List.length_zip, List.length_zip, List.length_map, length_mblocks]
  simp

theorem getD_pPeM (k : ℕ) (hk : k < cert.ms.length) :
    (pPeM N S B W cert A2).getD k 0 = ((cert.ms.getD k mspec0).gath.length + 1) *
      mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi := by
  unfold pPeM
  rw [getD_zip3_map _ 0 mb0 0 mspec0 _ _ _ k (by rw [length_mblocks]; exact hk)
    (by rw [List.length_map]) (by rw [length_mblocks]),
    getD_map' _ _ k mb0 0 (by rw [length_mblocks]; exact hk), getD_mblocks _ _ _ _ _ _ _ _ k hk, Nat.zero_add]
  rfl

theorem length_pWB : (pWB cert).length = cert.d := by
  unfold pWB qbndR
  rw [List.length_map]
  have : ∀ (c2 n b0 b1 : ℕ), (qbnd c2 n b0 b1).length = n := by
    intro c2 n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro b0 b1
      show (b0 :: qbnd c2 n b1 _).length = n + 1
      rw [List.length_cons, ih]
  exact this _ _ _ _

theorem length_wsE (dU dh : ℕ) (hdh : 0 < dh) : (wsE dU dh).length = dh := by
  unfold wsE
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dh ≠ 0)
  have hdef : powList dU (n + 1) 1 = 1 :: powList dU n (Nat.mul 1 dU) := rfl
  rw [hdef, List.map_cons, addL_single, List.length_cons, List.length_map, (powList_spec dU n _).1]

theorem getD_wsE (dU dh k : ℕ) (hk : k < dh) :
    (wsE dU dh).getD k 0 = 512 * dU ^ k + (if k = 0 then 1024 else 0) := by
  unfold wsE
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dh ≠ 0)
  have hdef : powList dU (n + 1) 1 = 1 :: powList dU n (Nat.mul 1 dU) := rfl
  rw [hdef, List.map_cons, addL_single]
  cases k with
  | zero =>
    rw [List.getD_cons_zero, if_pos rfl]
    rfl
  | succ k =>
    rw [List.getD_cons_succ, getD_map' _ _ k 0 0 (by rw [(powList_spec dU n _).1]; omega),
      (powList_spec dU n _).2 k (by omega), if_neg (by omega)]
    show 512 * (1 * dU * dU ^ k) = _
    rw [pow_succ]
    ring

end lists

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowE =====================
section


/-!
# Version 2, the row of a point: the bounds of the rows of the moment blocks

* `mset_of_pok`, `sok_of_pok`: the facts of the moment blocks and of the scalar blocks from the flag of the
  prepared data;
* `momF_bnd`, `eF_bnd`: the coefficients of the (unrounded) rows of the moment blocks are bounded by the sums that
  the checker computes; `momF_deg2`, `eF_deg2`: their degrees; `momF_out`, `eF_out`: they vanish outside the
  blocks of the moment directions.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

theorem qbnd_pos (c2 : ℕ) : ∀ (n b0 b1 : ℕ), 1 ≤ b0 → 1 ≤ b1 → ∀ i, i < n → 1 ≤ (qbnd c2 n b0 b1).getD i 0
  | 0, _, _, _, _, i, hi => by omega
  | n + 1, b0, b1, h0, h1, i, hi => by
    have hdef : qbnd c2 (n + 1) b0 b1 = b0 :: qbnd c2 n b1 (Nat.add (Nat.mul c2 b1) (Nat.mul 4096 b0)) := rfl
    rw [hdef]
    cases i with
    | zero => exact h0
    | succ i =>
      rw [List.getD_cons_succ]
      exact qbnd_pos c2 n b1 _ h1 (by show 1 ≤ c2 * b1 + 4096 * b0; omega) i (by omega)

theorem qbB_cast (R : ℕ) : ((qbB R : ℕ) : ℤ) = 8 * (R : ℤ) + (R : ℤ) * (R : ℤ) := by
  show ((8 * R + R * R : ℕ) : ℤ) = _
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  rfl

theorem qbndR_pos (R n : ℕ) (hR : 1 ≤ R) (i : ℕ) (hi : i < n) : 1 ≤ (qbndR R n).getD i 0 :=
  qbnd_pos _ n 1 (qbB R) (le_refl _) (by show 1 ≤ 8 * R + R * R; omega) i hi

theorem getD_pWB (cert : Cert2) (k : ℕ) (hk : k < cert.d) :
    (pWB cert).getD k 0 = 9216 * (qbndR cert.cube cert.d).getD k 0 := by
  unfold pWB
  have hl : (qbndR cert.cube cert.d).length = cert.d := by
    have := length_pWB cert
    unfold pWB at this
    rw [List.length_map] at this
    exact this
  rw [getD_map' _ _ k 0 0 (by rw [hl]; exact hk)]
  rfl

section pok
variable {A2 : TM} {hs : List TM} {cert : Cert2} (hP : POk N S B W A2 hs cert)

include hP in
/-- the facts of the moment blocks -/
theorem mset_of_pok (hd9 : cert.d ≤ 9) :
    MSet N S B W cert.g cert.r cert (pIR N S B W cert) A2 (pCts N S B W cert A2) := by
  have hpar := paramsOk_spec cert hP.par
  have hok : ∀ k, k < cert.ms.length → (pMB N S B W cert A2 k).ok = true := by
    intro k hk
    have h1 := getD_mblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pIR N S B W cert) A2 (pCts N S B W cert A2)
      cert.ms 0 k hk
    rw [Nat.zero_add] at h1
    have hmem : (pMB N S B W cert A2 k).ok ∈ (mblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pIR N S B W cert) A2
        (pCts N S B W cert A2) cert.ms 0).map (·.ok) := by
      refine List.mem_map.mpr ⟨_, ?_, rfl⟩
      show mblock _ _ _ _ _ _ k _ ∈ _
      rw [← h1, List.getD_eq_getElem _ _ (by rw [length_mblocks]; exact hk)]
      exact List.getElem_mem _
    exact allB_mem _ hP.mbs _ hmem
  refine ⟨fun k hk => mblock_mok _ _ _ _ _ _ _ _ (hok k hk), by rw [hpar.ms]; omega, fun k hk => ?_, hpar.c8, hpar.c10⟩
  have hbM := hP.bM
  rw [dotN_eq _ _ (by rw [length_pWB, length_pSM, hpar.ms]), length_pWB] at hbM
  have hkd : k < cert.d := by rw [← hpar.ms]; exact hk
  have h1 := Finset.single_le_sum (f := fun k => (pWB cert).getD k 0 * (pSM N S B W cert A2).getD k 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hkd)
  have h2 : 1 ≤ (pWB cert).getD k 0 := by
    rw [getD_pWB cert k hkd]
    have := qbndR_pos cert.cube cert.d (by have := hpar.c8; omega) k hkd
    omega
  have h3 := getD_pSM (N := N) (S := S) (B := B) (W := W) A2 cert k hk
  have h4 : (pSM N S B W cert A2).getD k 0 ≤ (pWB cert).getD k 0 * (pSM N S B W cert A2).getD k 0 :=
    Nat.le_mul_of_pos_left _ h2
  have h5 := (pow_sub2_lt (W := W) (by have := hpar.w66; omega)).1
  show 2 * ((pMB N S B W cert A2 k).sphi * (pMB N S B W cert A2 k).sphi) < 2 ^ (W - 1)
  rw [← h3]
  have h1' : (pWB cert).getD k 0 * (pSM N S B W cert A2).getD k 0 ≤
      ∑ k ∈ Finset.range cert.d, (pWB cert).getD k 0 * (pSM N S B W cert A2).getD k 0 := h1
  omega

include hP in
/-- the facts of the scalar blocks -/
theorem sok_of_pok (q : ℕ) (hq : q < cert.ss.length) :
    SOk (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2) (cert.ss.getD q sspec0) := by
  have h1 := getD_sblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2)
    (pSB N S B W cert A2 q) cert.ss (nMom cert.ms) q hq
  have hmem : (pSB N S B W cert A2 q).ok ∈ (sblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2)
      cert.ss (nMom cert.ms)).map (·.ok) := by
    refine List.mem_map.mpr ⟨_, ?_, rfl⟩
    show sblock _ _ _ _ _ _ ∈ _
    rw [← h1, List.getD_eq_getElem _ _ (by rw [length_sblocks]; exact hq)]
    exact List.getElem_mem _
  exact sblock_sok _ _ _ _ _ _ (allB_mem _ hP.sbs _ hmem)

end pok

/-! ## Rows with weights -/

theorem Bnd.cmul {g n : ℕ} {P : ℕ → Polynomial ℤ} {Bd : ℕ} (c : ℤ) (hP : Bnd g n P Bd) :
    Bnd g n (fun b => C c * P b) (c.natAbs * Bd) :=
  ⟨fun b hb => (hP.deg b hb).C_mul _, fun b hb t => by
    rw [coeff_C_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hP.coef b hb t)⟩

theorem hBound_eq : ∀ (ss : List Sc) (Ts : List TM), ss.length = Ts.length →
    hBound ss Ts = ∑ j ∈ Finset.range ss.length, (ss.getD j (false, 0)).2 * (Ts.getD j zeroTM).s
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, T :: Ts, h => by
    show Nat.add (Nat.mul s.2 T.s) (hBound ss Ts) = _
    rw [hBound_eq ss Ts (by simpa using h), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq, Nat.mul_eq]
    ring

theorem hErr_eq : ∀ (ss : List Sc) (Ts : List TM), ss.length = Ts.length →
    hErr ss Ts = ∑ j ∈ Finset.range ss.length, (ss.getD j (false, 0)).2 * (Ts.getD j zeroTM).e
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, T :: Ts, h => by
    show Nat.add (Nat.mul s.2 T.e) (hErr ss Ts) = _
    rw [hErr_eq ss Ts (by simpa using h), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq, Nat.mul_eq]
    ring

/-! ## The degrees -/

theorem pairF_deg2 (W hs cb : ℕ) (Sp : MSpec) (hPd : ∀ m j, Deg hs (mP W hs cb Sp m j)) (base : ℕ) (U V : ℤ) (b : ℕ) :
    Deg (2 * hs - 1) (pairF W hs cb Sp base U V b) := by
  have hpp : ∀ s, Deg (2 * hs - 1) (ppol W hs cb Sp U V s) := fun s =>
    (((mPhi_deg hPd U _).mul (mPhi_deg hPd V _)).add ((mPhi_deg hPd V _).mul (mPhi_deg hPd U _))).mono (by omega)
  unfold pairF
  refine Deg.sub ?_ ?_
  · unfold win
    split_ifs
    · exact hpp _
    · exact Deg.zero _
  · split_ifs
    · refine Deg.sum _ _ (fun e _ => ?_)
      split_ifs
      · exact hpp _
      · exact Deg.zero _
    · exact Deg.zero _

section bounds
variable {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g + 1) {IR2 A : TM}
  {cts : List TM} (hS : MSet N S B W g r cert IR2 A cts)

include hcb hS in
theorem mset_mP_deg (k : ℕ) (hk : k < cert.ms.length) (m j : ℕ) :
    Deg (N + 1) (mP W (N + 1) cert.cb (cert.ms.getD k mspec0) m j) := by
  have hdig := (hS.ok k hk).digits m
  simp only [mkShp_W, mk_m] at hdig
  exact rowP_deg hcb _ hdig.2 j

include hcb hS in
/-- the degrees of the blocks of one pair -/
theorem pairW_deg2 (ia ib ic b : ℕ) : Deg (2 * (N + 1) - 1) (pairW W (N + 1) cert.cb cert.ms ia ib ic b) :=
  Deg.sum _ _ (fun k hk => (pairF_deg2 W (N + 1) cert.cb _
    (mset_mP_deg cert hcb hS k (Finset.mem_range.mp hk)) _ _ _ b).C_mul _)

include hcb hS in
theorem momF_deg2 (i0 i1 i2 b : ℕ) : Deg (2 * (N + 1) - 1) (momF W (N + 1) cert.cb cert.ms i0 i1 i2 b) :=
  ((pairW_deg2 cert hcb hS i0 i1 i2 b).add (pairW_deg2 cert hcb hS i0 i2 i1 b)).add (pairW_deg2 cert hcb hS i1 i2 i0 b)

include hcb hS in
theorem eP_deg2 (hpos : 0 < cert.ms.length) (U : ℤ) (b : ℕ) :
    Deg (2 * (N + 1) - 1) (eP W (N + 1) cert.cb cert.ms U b) :=
  (Deg.sum _ _ (fun k hk => (pairF_deg2 W (N + 1) cert.cb _
    (mset_mP_deg cert hcb hS k (Finset.mem_range.mp hk)) _ _ _ b).C_mul _)).add
  ((pairF_deg2 W (N + 1) cert.cb _ (mset_mP_deg cert hcb hS 0 hpos) _ _ _ b).C_mul _)

/-- a block of a pair outside of the blocks of the moment directions vanishes -/
theorem pairF_out (hs' cb : ℕ) (ms : List MSpec) (k : ℕ) (hk : k < ms.length) (U V : ℤ) (b : ℕ) (hb : nMom ms ≤ b) :
    pairF W hs' cb (ms.getD k mspec0) (1 + mOff ms k) U V b = 0 := by
  have h1 := mwin_le ms k hk
  have hnm : 1 ≤ nMom ms := by rw [nMom_eq]; omega
  unfold pairF
  rw [win_out _ _ _ _ (Or.inr (by omega)), if_neg (by omega), sub_zero]

theorem pairW_out (hs' cb : ℕ) (ms : List MSpec) (ia ib ic b : ℕ) (hb : nMom ms ≤ b) :
    pairW W hs' cb ms ia ib ic b = 0 :=
  Finset.sum_eq_zero (fun k hk => by rw [pairF_out hs' cb ms k (Finset.mem_range.mp hk) _ _ b hb, mul_zero])

theorem momF_out (hs' cb : ℕ) (ms : List MSpec) (i0 i1 i2 b : ℕ) (hb : nMom ms ≤ b) :
    momF W hs' cb ms i0 i1 i2 b = 0 := by
  unfold momF
  rw [pairW_out hs' cb ms _ _ _ b hb, pairW_out hs' cb ms _ _ _ b hb, pairW_out hs' cb ms _ _ _ b hb]
  simp

theorem eF_out (hs' cb : ℕ) (ms : List MSpec) (hpos : 0 < ms.length) (U : ℤ) (T : Polynomial ℤ) (b : ℕ)
    (hb : nMom ms ≤ b) : eF W hs' cb ms U T b = 0 := by
  have hnm : 1 ≤ nMom ms := by rw [nMom_eq]; omega
  unfold eF eP
  rw [if_neg (by omega), pairF_out hs' cb ms 0 hpos _ _ b hb,
    Finset.sum_eq_zero (fun k hk => by rw [pairF_out hs' cb ms k (Finset.mem_range.mp hk) _ _ b hb, mul_zero])]
  simp

include hcb hgs hS in
/-- **The coefficients of the blocks of the three pairs of a point.** -/
theorem momF_bnd (n : ℕ) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube) (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) :
    Bnd g n (momF W (N + 1) cert.cb cert.ms i0 i1 i2)
      (∑ k ∈ Finset.range cert.ms.length, 9216 * (qbndR cert.cube cert.ms.length).getD k 0 *
        (2 * ((mB N S B W g r cert IR2 A cts k).sphi * (mB N S B W g r cert IR2 A cts k).sphi))) := by
  have hY : ∀ i : ℕ, i ≤ 8 + cert.cube → ((i : ℤ) - 8).natAbs ≤ cert.cube := fun i hi => by
    have := hS.c8
    omega
  have hpair : ∀ (ia ib ic : ℕ), ia ≤ 8 + cert.cube → ib ≤ 8 + cert.cube → ic ≤ 8 + cert.cube →
      Bnd g n (pairW W (N + 1) cert.cb cert.ms ia ib ic)
        (∑ k ∈ Finset.range cert.ms.length, 3072 * (qbndR cert.cube cert.ms.length).getD k 0 *
          (2 * ((mB N S B W g r cert IR2 A cts k).sphi * (mB N S B W g r cert IR2 A cts k).sphi))) := by
    intro ia ib ic ha hb hc
    have h8 := hS.c8
    have h10 := hS.c10
    have a1 := aaI_bounds ia ib (by omega) (by omega)
    have hqb := qbI_abs ia ib ic cert.cube h8 ha hb hc
    have hq := qbnd_spec (qbI ia ib ic) (aaI ia ib) (2 * qbB cert.cube)
      (by rw [Nat.cast_mul, qbB_cast]; push_cast; linarith) a1 cert.ms.length 0 1 (qbB cert.cube)
      (by simp [qZ]) (by
        show |qbI ia ib ic| ≤ ((qbB cert.cube : ℕ) : ℤ)
        rw [qbB_cast]; exact hqb)
    refine Bnd.wsum (fun k => 3072 * qZ (qbI ia ib ic) (aaI ia ib) k) (fun k => 3072 * (qbndR cert.cube cert.ms.length).getD k 0)
      (fun k hk => pairF_bnd cert hcb hgs k _ (hS.ok k hk) _ n (by omega) _ _ (hY ia ha) (hY ib hb)) (fun k hk => ?_)
    have := hq k hk
    rw [Nat.zero_add] at this
    rw [Int.natAbs_mul]
    have h3 : (qZ (qbI ia ib ic) (aaI ia ib) k).natAbs ≤ (qbndR cert.cube cert.ms.length).getD k 0 := by
      have : ((qZ (qbI ia ib ic) (aaI ia ib) k).natAbs : ℤ) ≤ ((qbndR cert.cube cert.ms.length).getD k 0 : ℤ) := by
        rw [← Int.abs_eq_natAbs]; exact this
      exact_mod_cast this
    exact Nat.mul_le_mul_left _ h3
  have hsum := ((hpair i0 i1 i2 h0 h1 h2).add (hpair i0 i2 i1 h0 h2 h1)).add (hpair i1 i2 i0 h1 h2 h0)
  refine Bnd.mono hsum (le_of_eq ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

include hcb hgs hS in
/-- **The coefficients of the blocks of the pairs of one coordinate.** -/
theorem eP_bnd (hpos : 0 < cert.ms.length) (n : ℕ) (U : ℤ) (hU : U.natAbs ≤ cert.cube) (dU : ℕ) (hdU : dU = (64 - U * U).natAbs) :
    Bnd g n (eP W (N + 1) cert.cb cert.ms U)
      (∑ k ∈ Finset.range cert.ms.length, (512 * dU ^ k + (if k = 0 then 1024 else 0)) *
        (2 * ((mB N S B W g r cert IR2 A cts k).sphi * (mB N S B W g r cert IR2 A cts k).sphi))) := by
  have h8 : ((8 : ℤ)).natAbs ≤ cert.cube := hS.c8
  have b1 := Bnd.wsum (g := g) (n := n) (M := cert.ms.length) (fun k => 512 * (64 - U * U) ^ k) (fun k => 512 * dU ^ k)
    (fun k hk => pairF_bnd cert hcb hgs k _ (hS.ok k hk) (1 + mOff cert.ms k) n (by omega) U U hU hU)
    (fun k _ => by
      rw [Int.natAbs_mul, Int.natAbs_pow, ← hdU]
      simp)
  have b2 := Bnd.cmul (1024 : ℤ) (pairF_bnd cert hcb hgs 0 _ (hS.ok 0 hpos) (1 + mOff cert.ms 0) n (by omega) U 8 hU h8)
  refine Bnd.mono (b1.add b2) (le_of_eq ?_)
  have e : ∑ k ∈ Finset.range cert.ms.length, (512 * dU ^ k + (if k = 0 then 1024 else 0)) *
        (2 * ((mB N S B W g r cert IR2 A cts k).sphi * (mB N S B W g r cert IR2 A cts k).sphi)) =
      (∑ k ∈ Finset.range cert.ms.length, 512 * dU ^ k *
        (2 * ((mB N S B W g r cert IR2 A cts k).sphi * (mB N S B W g r cert IR2 A cts k).sphi))) +
      1024 * (2 * ((mB N S B W g r cert IR2 A cts 0).sphi * (mB N S B W g r cert IR2 A cts 0).sphi)) := by
    have : ∀ k ∈ Finset.range cert.ms.length, (512 * dU ^ k + (if k = 0 then 1024 else 0)) *
        (2 * ((mB N S B W g r cert IR2 A cts k).sphi * (mB N S B W g r cert IR2 A cts k).sphi)) =
        512 * dU ^ k * (2 * ((mB N S B W g r cert IR2 A cts k).sphi * (mB N S B W g r cert IR2 A cts k).sphi)) +
        (if k = 0 then 1024 * (2 * ((mB N S B W g r cert IR2 A cts 0).sphi * (mB N S B W g r cert IR2 A cts 0).sphi))
          else 0) := by
      intro k _
      split_ifs with hk
      · subst hk; ring
      · ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range cert.ms.length) 0,
      if_pos (Finset.mem_range.mpr hpos)]
  rw [e]
  rfl

end bounds

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowG =====================
section


/-!
# Version 2, the row of a point: the bounds of the checker

The sums that bound the coefficients of the rows of the moment blocks are the numbers that the checker computes
(`bM_eq`, `bE_eq`), the target of one coordinate (`tgt_coeff`, `hBound_le`), and the row of one coordinate with
its bound (`eF_bnd`, `eF_small`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

theorem bM_eq (A2 : TM) (cert : Cert2) (hms : cert.ms.length = cert.d) :
    ∑ k ∈ Finset.range cert.ms.length, 9216 * (qbndR cert.cube cert.ms.length).getD k 0 *
        (2 * ((pMB N S B W cert A2 k).sphi * (pMB N S B W cert A2 k).sphi)) =
      dotN (pWB cert) (pSM N S B W cert A2) := by
  rw [dotN_eq _ _ (by rw [length_pWB, length_pSM, hms]), length_pWB, hms]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  rw [getD_pWB cert k hk', getD_pSM A2 cert k (by rw [hms]; exact hk')]

theorem bE_eq (A2 : TM) (cert : Cert2) (hms : cert.ms.length = cert.d) (hpos : 0 < cert.d) (dU : ℕ) :
    ∑ k ∈ Finset.range cert.ms.length, (512 * dU ^ k + (if k = 0 then 1024 else 0)) *
        (2 * ((pMB N S B W cert A2 k).sphi * (pMB N S B W cert A2 k).sphi)) =
      dotN (wsE dU cert.d) (pSM N S B W cert A2) := by
  rw [dotN_eq _ _ (by rw [length_wsE dU cert.d hpos, length_pSM, hms]), length_wsE dU cert.d hpos, hms]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  rw [getD_wsE dU cert.d k hk', getD_pSM A2 cert k (by rw [hms]; exact hk')]

theorem wsE_mono (dU dh : ℕ) (hdh : 0 < dh) (hdU : dU ≤ 64) (sM : List ℕ) (hl : sM.length = dh) :
    dotN (wsE dU dh) sM ≤ dotN (wsE 64 dh) sM := by
  rw [dotN_eq _ _ (by rw [length_wsE dU dh hdh, hl]), dotN_eq _ _ (by rw [length_wsE 64 dh hdh, hl]),
    length_wsE dU dh hdh, length_wsE 64 dh hdh]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  rw [getD_wsE dU dh k hk', getD_wsE 64 dh k hk']
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdU k)) _)

theorem sumS_eq : ∀ (Ts : List TM), sumS Ts = ∑ j ∈ Finset.range Ts.length, (Ts.getD j zeroTM).s
  | [] => rfl
  | T :: Ts => by
    show Nat.add T.s (sumS Ts) = _
    rw [sumS_eq Ts, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq]
    ring

/-- the magnitudes of the scalars of the target of one coordinate -/
theorem targetSc_mag (U : ℤ) (sT D : ℕ) (j : ℕ) (hj : j < D) :
    ((targetSc U sT D D 1 (scI U)).getD j (false, 0)).2 = U.natAbs * U.natAbs ^ j * (1024 * 8 ^ (D - (1 + j)) * 2 ^ sT) := by
  obtain ⟨_, t2⟩ := targetSc_spec U sT D D 1 (scI U)
  have h := t2 j hj
  rw [scI_val] at h
  rw [← scVal_natAbs, h, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

/-- the coefficients of the target polynomial of one coordinate -/
theorem tgt_coeff (U : ℤ) (sT D : ℕ) (hs : List TM) (hlen : hs.length = D) (Fq : ℕ → Polynomial ℤ)
    (hFd : ∀ j, Deg (N + 1) (Fq j)) (hFn : ∀ j, j < D → nrm (N + 1) (Fq j) ≤ (hs.getD j zeroTM).s) (t : ℕ) :
    ((tgtP U sT D Fq).coeff t).natAbs ≤ hBound (targetSc U sT D D 1 (scI U)) hs := by
  obtain ⟨t1, _⟩ := targetSc_spec U sT D D 1 (scI U)
  rw [hBound_eq _ _ (by rw [t1, hlen]), t1]
  unfold tgtP
  refine le_trans (natAbs_coeff_lin _ _ hFd t) (Finset.sum_le_sum (fun j hj => ?_))
  have hj' := Finset.mem_range.mp hj
  rw [targetSc_mag U sT D j hj', Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (hFn j hj')

theorem hBound_le (U : ℤ) (R : ℕ) (hR : 8 ≤ R) (hU : U.natAbs ≤ R) (sT D : ℕ) (hs : List TM) (hlen : hs.length = D) :
    hBound (targetSc U sT D D 1 (scI U)) hs ≤ 1024 * R ^ D * 2 ^ sT * sumS hs := by
  obtain ⟨t1, _⟩ := targetSc_spec U sT D D 1 (scI U)
  rw [hBound_eq _ _ (by rw [t1, hlen]), t1, sumS_eq, hlen, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  rw [targetSc_mag U sT D j hj']
  refine Nat.mul_le_mul_right _ ?_
  have h1 : U.natAbs * U.natAbs ^ j ≤ R * R ^ j := Nat.mul_le_mul hU (Nat.pow_le_pow_left hU j)
  have h2 : R * R ^ j * 8 ^ (D - (1 + j)) ≤ R ^ D := by
    calc R * R ^ j * 8 ^ (D - (1 + j)) ≤ R * R ^ j * R ^ (D - (1 + j)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR _)
      _ = R ^ D := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
  calc U.natAbs * U.natAbs ^ j * (1024 * 8 ^ (D - (1 + j)) * 2 ^ sT)
      ≤ R * R ^ j * (1024 * 8 ^ (D - (1 + j)) * 2 ^ sT) := Nat.mul_le_mul_right _ h1
    _ = 1024 * (R * R ^ j * 8 ^ (D - (1 + j))) * 2 ^ sT := by ring
    _ ≤ 1024 * R ^ D * 2 ^ sT := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)

theorem hErr_scal (U : ℤ) (sT D : ℕ) (hs : List TM) (hlen : hs.length = D) :
    hErr (targetSc U sT D D 1 (scI U)) hs = ∑ j ∈ Finset.range D,
      U.natAbs * U.natAbs ^ j * (1024 * 8 ^ (D - (1 + j)) * 2 ^ sT) * (hs.getD j zeroTM).e := by
  obtain ⟨t1, _⟩ := targetSc_spec U sT D D 1 (scI U)
  rw [hErr_eq _ _ (by rw [t1, hlen]), t1]
  exact Finset.sum_congr rfl (fun j hj => by rw [targetSc_mag U sT D j (Finset.mem_range.mp hj)])

/-- `|64 - U²|` as a natural number: at most `64` for the values of the grid -/
theorem dU_spec (iu : ℕ) (hiu : iu ≤ 18) :
    Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8)) = (64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8)).natAbs ∧
      Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8)) ≤ 64 :=
  ⟨rfl, natAbs_le_of_abs (dY_abs iu hiu)⟩

section eF
variable {A2 : TM} {hs : List TM} {cert : Cert2} (hP : POk N S B W A2 hs cert) (hd9 : cert.d ≤ 9) (hd1 : 1 ≤ cert.d)
  (Fq : ℕ → Polynomial ℤ) (hFd : ∀ j, Deg (N + 1) (Fq j))
  (hFn : ∀ j, j < 2 * cert.d → nrm (N + 1) (Fq j) ≤ (hs.getD j zeroTM).s)

include hP hd9 hd1 hFd hFn in
/-- **The coefficients of the row of one coordinate.** -/
theorem eF_bnd (n : ℕ) (iu : ℕ) (hiu : iu ≤ 8 + cert.cube) :
    Bnd cert.g n (eF W (N + 1) cert.cb cert.ms ((iu : ℤ) - 8)
        (tgtP ((iu : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
      (dotN (wsE (Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8))) cert.d) (pSM N S B W cert A2) +
        hBound (targetSc ((iu : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((iu : ℤ) - 8))) hs) := by
  have hpar := paramsOk_spec cert hP.par
  have hS := mset_of_pok hP hd9
  have h8 := hpar.c8
  have h10 := hpar.c10
  obtain ⟨hdU, _⟩ := dU_spec iu (by omega)
  have hpos : 0 < cert.ms.length := by rw [hpar.ms]; omega
  have b1 := eP_bnd cert (by have := hpar.cb; omega) (by have := hpar.gm; have := hpar.nC; omega) hS hpos n
    ((iu : ℤ) - 8) (by omega) _ hdU
  have e := bE_eq (N := N) (S := S) (B := B) (W := W) A2 cert hpar.ms (by omega)
    (Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8)))
  have b1' : Bnd cert.g n (eP W (N + 1) cert.cb cert.ms ((iu : ℤ) - 8))
      (dotN (wsE (Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8))) cert.d) (pSM N S B W cert A2)) := by
    rw [← e]; exact b1
  have hgN : N + 1 ≤ cert.g := by have := hpar.gm; have := hpar.nC; omega
  have b2 : Bnd cert.g n (fun b => if b = 0 then
        tgtP ((iu : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq else 0)
      (hBound (targetSc ((iu : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((iu : ℤ) - 8))) hs) := by
    refine ⟨fun b _ => ?_, fun b _ t => ?_⟩
    · split_ifs
      · exact (Deg.sum _ _ (fun j _ => (hFd j).C_mul _)).mono hgN
      · exact Deg.zero _
    · split_ifs
      · exact tgt_coeff _ _ _ hs hP.hlen Fq hFd hFn t
      · simp
  exact b1'.add b2

include hP hd1 in
/-- the bound of the row of one coordinate is below the bound of the digits -/
theorem eF_small (iu : ℕ) (hiu : iu ≤ 8 + cert.cube) :
    dotN (wsE (Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8))) cert.d) (pSM N S B W cert A2) +
        hBound (targetSc ((iu : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((iu : ℤ) - 8))) hs <
      2 ^ (W - 2) := by
  have hpar := paramsOk_spec cert hP.par
  have h8 := hpar.c8
  have h10 := hpar.c10
  obtain ⟨_, hdU⟩ := dU_spec iu (by omega)
  have h1 := wsE_mono _ cert.d (by omega) hdU (pSM N S B W cert A2) (by rw [length_pSM, hpar.ms])
  have h2 := hBound_le ((iu : ℤ) - 8) cert.cube h8 (by omega) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) hs hP.hlen
  have h3 := hP.bE
  omega

end eF

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowH =====================
section


/-!
# Version 2, the row of a point: its value and the bound of its coefficients

`pointRowPt`: the row of a point with the integers of the scalar blocks as a parameter (`pointRow_pt`). `SPt`: the
local row of a scalar block (from `evalS_spec`). `ptF`: the polynomials of the blocks of the row of a point.
`row_int`: the signed number of the row is the value of `ptF`, and the coefficients of `ptF` are bounded by the
bound that the checker computes.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-- the row of a point with the integers `pt` of the scalar blocks -/
def pointRowPt (P : Prep) (i0 i1 i2 : ℕ) (pt : PtC) : PN × ℕ × ℕ × ℕ × Bool :=
  let a := momPair P.tab i1 i2 i0 (momPair P.tab i0 i2 i1 (momPair P.tab i0 i1 i2 ⟨0, 0⟩))
  let p0 := Nat.add (Nat.add (momRow P a) (P.Es.getD i0 0)) (Nat.add (P.Es.getD i1 0) (P.Es.getD i2 0))
  let sc := scalGo P.sh pt P.sbs (Nat.add p0 P.rhoBias) 0 0 0
  let em := Nat.add P.errConst (Nat.add (Nat.add (P.errE.getD i0 0) (P.errE.getD i1 0)) (P.errE.getD i2 0))
  (⟨sc.1.p, Nat.add (Nat.add (Nat.mul 4 P.biasMR) P.biasScal) sc.1.n⟩,
   Nat.add em sc.2.1, Nat.add em sc.2.2,
   Nat.add P.rbS (Nat.add (Nat.add (P.rbE.getD i0 0) (P.rbE.getD i1 0)) (P.rbE.getD i2 0)),
   inCube P.hi i0 && inCube P.hi i1 && inCube P.hi i2)

theorem pointRow_pt (P : Prep) (i0 i1 i2 : ℕ) : pointRow P i0 i1 i2 = pointRowPt P i0 i1 i2 (mkPt i0 i1 i2) := rfl

/-- the local row of a scalar block at a point: rounded directions `R`, the block `RT` of `T₀` -/
structure SPt (N W : ℕ) (cert : Cert2) (Bk : SB) (len : ℕ) (pt : PtC) (R : ℕ → Polynomial ℤ) (RT : Polynomial ℤ) :
    Prop where
  loc : (evalS (mkShp W cert.g cert.r) Bk pt).1 = ∑ e ∈ Finset.range len,
    enc W (2 ^ (W - 1 - cert.r)) cert.g (R e).coeff * 2 ^ (W * cert.g * e)
  t0 : (evalS (mkShp W cert.g cert.r) Bk pt).2.1 = enc W (2 ^ (W - 1 - cert.r)) cert.g RT.coeff
  degR : ∀ e, Deg (2 * (N + 1) - 1) (R e)
  coefR : ∀ e t, ((R e).coeff t).natAbs ≤ (wBound cert.cube) * (Bk.sphi * Bk.sphi) / 2 ^ cert.r + 1
  degT : Deg (2 * (N + 1) - 1) RT
  coefT : ∀ t, (RT.coeff t).natAbs ≤ (wBound cert.cube) * (Bk.sphi * Bk.sphi) / 2 ^ cert.r + 1

/-- the polynomials of the blocks of the row of the point with the indices `i0, i1, i2` -/
def ptF (N S W : ℕ) (cert : Cert2) (Fq : ℕ → Polynomial ℤ) (i0 i1 i2 : ℕ) (R : ℕ → ℕ → Polynomial ℤ)
    (RT : ℕ → Polynomial ℤ) : ℕ → Polynomial ℤ :=
  rowF cert.r (nMom cert.ms) (cert.ss.map (fun S => S.gath.length))
    (momF W (N + 1) cert.cb cert.ms i0 i1 i2)
    (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8) (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
    (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8) (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
    (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8) (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
    R RT

/-! ## The loop over the prepared scalar blocks -/

section scal
variable (A2 : TM) (hs : List TM) (cert : Cert2)

theorem lens_getD (q : ℕ) (hq : q < cert.ss.length) :
    (cert.ss.map (fun S => S.gath.length)).getD q 0 = (cert.ss.getD q sspec0).gath.length :=
  getD_map' _ _ q sspec0 0 hq

theorem pSB_base (q : ℕ) : (pSB N S B W cert A2 q).base =
    W * cert.g * (nMom cert.ms + offL (cert.ss.map (fun S => S.gath.length)) q) := rfl

theorem pSB_cnt (q : ℕ) : (pSB N S B W cert A2 q).cnt = (cert.ss.getD q sspec0).gath.length := rfl

theorem pSB_biasL (q : ℕ) : (pSB N S B W cert A2 q).biasL =
    ((2 ^ (W - 1) * ones W cert.g) >>> cert.r) * ones (W * cert.g) (cert.ss.getD q sspec0).gath.length := rfl

theorem scalGo_prep (pt : PtC) (p rho eM eR : ℕ) :
    (scalGo (mkShp W cert.g cert.r) pt (prepare2 (mkCtx N S B W) A2 hs cert).sbs p rho eM eR).1.p =
      p + ∑ q ∈ Finset.range cert.ss.length, (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) pt).1 *
        2 ^ (W * cert.g * (nMom cert.ms + offL (cert.ss.map (fun S => S.gath.length)) q)) ∧
    (scalGo (mkShp W cert.g cert.r) pt (prepare2 (mkCtx N S B W) A2 hs cert).sbs p rho eM eR).1.n =
      rho + ∑ q ∈ Finset.range cert.ss.length, (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) pt).2.1 ∧
    (scalGo (mkShp W cert.g cert.r) pt (prepare2 (mkCtx N S B W) A2 hs cert).sbs p rho eM eR).2.1 =
      eM + ∑ q ∈ Finset.range cert.ss.length, (cert.ss.getD q sspec0).gath.length *
        (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) pt).2.2 ∧
    (scalGo (mkShp W cert.g cert.r) pt (prepare2 (mkCtx N S B W) A2 hs cert).sbs p rho eM eR).2.2 =
      eR + ∑ q ∈ Finset.range cert.ss.length, (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) pt).2.2 := by
  rw [prep_sbs]
  obtain ⟨h1, h2, h3, h4⟩ := scalGo_spec (mkShp W cert.g cert.r) pt (pSB N S B W cert A2 0)
    (sblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2) cert.ss (nMom cert.ms)) p rho eM eR
  rw [length_sblocks] at h1 h2 h3 h4
  have hget : ∀ q ∈ Finset.range cert.ss.length,
      (sblocks (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pFp N S B W cert A2) cert.ss (nMom cert.ms)).getD q
        (pSB N S B W cert A2 0) = pSB N S B W cert A2 q :=
    fun q hq => getD_sblocks _ _ _ _ _ cert.ss (nMom cert.ms) q (Finset.mem_range.mp hq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    congr 1
    exact Finset.sum_congr rfl (fun q hq => by rw [hget q hq, pSB_base])
  · rw [h2]
    congr 1
    exact Finset.sum_congr rfl (fun q hq => by rw [hget q hq])
  · rw [h3]
    congr 1
    exact Finset.sum_congr rfl (fun q hq => by rw [hget q hq, pSB_cnt])
  · rw [h4]
    congr 1
    exact Finset.sum_congr rfl (fun q hq => by rw [hget q hq])

theorem prep_biasScal' : (prepare2 (mkCtx N S B W) A2 hs cert).biasScal =
    ∑ q ∈ Finset.range cert.ss.length,
      (((2 ^ (W - 1) * ones W cert.g) >>> cert.r) * ones (W * cert.g) ((cert.ss.map (fun S => S.gath.length)).getD q 0)) *
        2 ^ (W * cert.g * (nMom cert.ms + offL (cert.ss.map (fun S => S.gath.length)) q)) := by
  rw [prep_biasScal, sumN_map_range _ (pSB N S B W cert A2 0), length_sblocks]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hq' := Finset.mem_range.mp hq
  rw [getD_sblocks _ _ _ _ _ cert.ss (nMom cert.ms) q hq', lens_getD cert q hq']
  show Nat.shiftLeft (pSB N S B W cert A2 q).biasL (pSB N S B W cert A2 q).base = _
  rw [pSB_biasL, pSB_base]
  exact Nat.shiftLeft_eq _ _

theorem prep_rbS' : (prepare2 (mkCtx N S B W) A2 hs cert).rbS =
    (∑ q ∈ Finset.range cert.ss.length,
      ((wBound cert.cube) * ((pSB N S B W cert A2 q).sphi * (pSB N S B W cert A2 q).sphi) / 2 ^ cert.r + 1)) +
    (dotN (pWB cert) (pSM N S B W cert A2) / 2 ^ cert.r + 1) := by
  rw [prep_rbS, sumN_map_range _ (pSB N S B W cert A2 0), length_sblocks, Nat.shiftRight_eq_div_pow]
  congr 1
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [getD_sblocks _ _ _ _ _ cert.ss (nMom cert.ms) q (Finset.mem_range.mp hq)]
  show ((wBound cert.cube) * ((pSB N S B W cert A2 q).sphi * (pSB N S B W cert A2 q).sphi)) >>> cert.r + 1 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem pERow_rb (iu : ℕ) : (pERow N S B W A2 hs cert iu).2.2 =
    (dotN (wsE (Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8))) cert.d) (pSM N S B W cert A2) +
      hBound (targetSc ((iu : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((iu : ℤ) - 8))) hs) /
      2 ^ cert.r + 1 := by
  show (dotN (wsE (Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8))) cert.d) (pSM N S B W cert A2) +
      hBound (targetSc ((iu : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((iu : ℤ) - 8))) hs) >>>
      cert.r + 1 = _
  rw [Nat.shiftRight_eq_div_pow]

end scal

/-! ## The row -/

/-- **The row of a point: its value and the bound of its coefficients.** -/
theorem row_int {A2 : TM} {hs : List TM} {cert : Cert2} (hP : POk N S B W A2 hs cert) (hd9 : cert.d ≤ 9)
    (hd1 : 1 ≤ cert.d) (hr2 : cert.r + 2 ≤ W) (Fq : ℕ → Polynomial ℤ) (hFd : ∀ j, Deg (N + 1) (Fq j))
    (hFv : ∀ j, j < 2 * cert.d → (tmSN (mkCtx N S B W) (hs.getD j zeroTM)).val = (Fq j).eval (2 ^ W))
    (hFn : ∀ j, j < 2 * cert.d → nrm (N + 1) (Fq j) ≤ (hs.getD j zeroTM).s)
    (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube) (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) (pt : PtC)
    (R : ℕ → ℕ → Polynomial ℤ) (RT : ℕ → Polynomial ℤ)
    (hR : ∀ q, q < cert.ss.length →
      SPt N W cert (pSB N S B W cert A2 q) (cert.ss.getD q sspec0).gath.length pt (R q) (RT q))
    (hRz : ∀ q, cert.ss.length ≤ q → (∀ e, R q e = 0) ∧ RT q = 0) :
    (pointRowPt (prepare2 (mkCtx N S B W) A2 hs cert) i0 i1 i2 pt).1.val =
      (flat cert.g (cert.es.length + 1) (ptF N S W cert Fq i0 i1 i2 R RT)).eval (2 ^ W) ∧
    Bnd (2 * (N + 1) - 1) (cert.es.length + 1) (ptF N S W cert Fq i0 i1 i2 R RT)
      (pointRowPt (prepare2 (mkCtx N S B W) A2 hs cert) i0 i1 i2 pt).2.2.2.1 := by
  unfold ptF
  have hpar := paramsOk_spec cert hP.par
  have h10 := hpar.c10
  have hS := mset_of_pok hP hd9
  have hcb2 : cert.cb + 2 ≤ W := by have := hpar.cb; omega
  have hgs : 2 * (N + 1) ≤ cert.g + 1 := by have := hpar.gm; have := hpar.nC; omega
  have hpos : 0 < cert.ms.length := by rw [hpar.ms]; omega
  have hW2 : 2 ≤ W := by have := hpar.w66; omega
  have hp1 := (pow_sub2_lt hW2).1
  have hnm1 : 1 ≤ nMom cert.ms := by rw [nMom_eq]; omega
  have hlen : (cert.ss.map (fun S => S.gath.length)).length = cert.ss.length := List.length_map _
  have htot : nMom cert.ms + (cert.ss.map (fun S => S.gath.length)).sum = cert.es.length + 1 := by
    rw [← hP.tot, sumN_eq]
  -- the rows of the moment blocks: bounds
  have hM0 : ∀ n, Bnd cert.g n (momF W (N + 1) cert.cb cert.ms i0 i1 i2) (dotN (pWB cert) (pSM N S B W cert A2)) := by
    intro n
    rw [← bM_eq A2 cert hpar.ms]
    exact momF_bnd cert hcb2 hgs hS n i0 i1 i2 h0 h1 h2
  have hB0 : dotN (pWB cert) (pSM N S B W cert A2) < 2 ^ (W - 1) := lt_trans hP.bM hp1
  have hME := fun (n iu : ℕ) (hiu : iu ≤ 8 + cert.cube) => eF_bnd hP hd9 hd1 Fq hFd hFn n iu hiu
  have hBE := fun (iu : ℕ) (hiu : iu ≤ 8 + cert.cube) => lt_trans (eF_small (hs := hs) hP hd1 iu hiu) hp1
  have hMz : ∀ b, nMom cert.ms ≤ b → momF W (N + 1) cert.cb cert.ms i0 i1 i2 b = 0 ∧
      eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8) (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) b = 0 ∧
      eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8) (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) b = 0 ∧
      eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8) (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) b = 0 :=
    fun b hb => ⟨momF_out _ _ _ _ _ _ b hb, eF_out _ _ _ hpos _ _ b hb, eF_out _ _ _ hpos _ _ b hb,
      eF_out _ _ _ hpos _ _ b hb⟩
  -- the scalar blocks
  have hwb : ∀ q, q < cert.ss.length →
      (wBound cert.cube) * ((pSB N S B W cert A2 q).sphi * (pSB N S B W cert A2 q).sphi) / 2 ^ cert.r + 1 < 2 ^ (W - 1 - cert.r) :=
    fun q hq => round_bound_lt hr2 (sok_of_pok hP q hq).wb
  have hg0 : 2 * (N + 1) - 1 ≤ cert.g := by omega
  have hRd0 : ∀ q e, Deg (2 * (N + 1) - 1) (R q e) := by
    intro q e
    by_cases hq : q < cert.ss.length
    · exact (hR q hq).degR e
    · rw [(hRz q (by omega)).1 e]; exact Deg.zero _
  have hTd0 : ∀ q, Deg (2 * (N + 1) - 1) (RT q) := by
    intro q
    by_cases hq : q < cert.ss.length
    · exact (hR q hq).degT
    · rw [(hRz q (by omega)).2]; exact Deg.zero _
  have hRc0 : ∀ q e s, ((R q e).coeff s).natAbs ≤
      (wBound cert.cube) * ((pSB N S B W cert A2 q).sphi * (pSB N S B W cert A2 q).sphi) / 2 ^ cert.r + 1 := by
    intro q e s
    by_cases hq : q < cert.ss.length
    · exact (hR q hq).coefR e s
    · rw [(hRz q (by omega)).1 e]; simp
  have hTc0 : ∀ q s, ((RT q).coeff s).natAbs ≤
      (wBound cert.cube) * ((pSB N S B W cert A2 q).sphi * (pSB N S B W cert A2 q).sphi) / 2 ^ cert.r + 1 := by
    intro q s
    by_cases hq : q < cert.ss.length
    · exact (hR q hq).coefT s
    · rw [(hRz q (by omega)).2]; simp
  have hBs : 2 ^ (W - 1 - cert.r) - 1 < 2 ^ (W - 1 - cert.r) := Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)
  have hRc1 : ∀ q e s, ((R q e).coeff s).natAbs ≤ 2 ^ (W - 1 - cert.r) - 1 := by
    intro q e s
    by_cases hq : q < cert.ss.length
    · have := hRc0 q e s; have := hwb q hq; omega
    · rw [(hRz q (by omega)).1 e]; simp
  have hTc1 : ∀ q s, ((RT q).coeff s).natAbs ≤ 2 ^ (W - 1 - cert.r) - 1 := by
    intro q s
    by_cases hq : q < cert.ss.length
    · have := hTc0 q s; have := hwb q hq; omega
    · rw [(hRz q (by omega)).2]; simp
  constructor
  · -- the value
    have hm0 : momRow (prepare2 (mkCtx N S B W) A2 hs cert)
        (momPair (prepare2 (mkCtx N S B W) A2 hs cert).tab i1 i2 i0 (momPair (prepare2 (mkCtx N S B W) A2 hs cert).tab i0 i2 i1
          (momPair (prepare2 (mkCtx N S B W) A2 hs cert).tab i0 i1 i2 ⟨0, 0⟩))) =
        enc W (2 ^ (W - 1 - cert.r)) (cert.g * nMom cert.ms)
          (fun t => (flat cert.g (nMom cert.ms) (momF W (N + 1) cert.cb cert.ms i0 i1 i2)).coeff t / 2 ^ cert.r) :=
      momRow_spec hpar.r cert hcb2 hgs hS i0 i1 i2 h0 h1 h2 _ (prep_tab A2 hs cert) (hM0 (nMom cert.ms)) hB0
    have he : ∀ (iu : ℕ) (hiu : iu ≤ 8 + cert.cube), (pERow N S B W A2 hs cert iu).1 =
        enc W (2 ^ (W - 1 - cert.r)) (cert.g * nMom cert.ms) (fun t => (flat cert.g (nMom cert.ms)
          (eF W (N + 1) cert.cb cert.ms ((iu : ℤ) - 8)
            (tgtP ((iu : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))).coeff t / 2 ^ cert.r) :=
      fun iu hiu => eRow_spec hpar.r cert hcb2 hgs hS hpos iu hiu cert.d hpar.ms.symm _ rfl cert.S1 hs hP.hlen Fq hFv
        _ _ _ (hME (nMom cert.ms) iu hiu) (hBE iu hiu)
    obtain ⟨s1, s2, _, _⟩ := scalGo_prep A2 hs cert pt
      (Nat.add (Nat.add (Nat.add (momRow (prepare2 (mkCtx N S B W) A2 hs cert)
        (momPair (prepare2 (mkCtx N S B W) A2 hs cert).tab i1 i2 i0 (momPair (prepare2 (mkCtx N S B W) A2 hs cert).tab i0 i2 i1
          (momPair (prepare2 (mkCtx N S B W) A2 hs cert).tab i0 i1 i2 ⟨0, 0⟩))))
        ((prepare2 (mkCtx N S B W) A2 hs cert).Es.getD i0 0))
        (Nat.add ((prepare2 (mkCtx N S B W) A2 hs cert).Es.getD i1 0) ((prepare2 (mkCtx N S B W) A2 hs cert).Es.getD i2 0)))
        (prepare2 (mkCtx N S B W) A2 hs cert).rhoBias) 0 0 0
    have hval := row_assemble (W := W) (g := cert.g) (r := cert.r) (nm := nMom cert.ms)
      (cert.ss.map (fun S => S.gath.length))
      (momF W (N + 1) cert.cb cert.ms i0 i1 i2)
      (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8) (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
      (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8) (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
      (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8) (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
      R RT hpar.r (cert.es.length + 1) hnm1 (le_of_eq htot)
      (hM0 _) (hME _ i0 h0) (hME _ i1 h1) (hME _ i2 h2) hB0 (hBE i0 h0) (hBE i1 h1) (hBE i2 h2) hMz
      _ _ _ _ hm0 (he i0 h0) (he i1 h1) (he i2 h2)
      (fun q => (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) pt).1)
      (fun q => (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) pt).2.1) hBs
      (fun q hq => by
        rw [hlen] at hq
        rw [lens_getD cert q hq]
        exact (hR q hq).loc)
      (fun q hq => by
        rw [hlen] at hq
        exact (hR q hq).t0)
      (fun q e => (hRd0 q e).mono hg0) hRc1 (fun q => (hTd0 q).mono hg0) hTc1
    rw [← hval]
    show (((scalGo (mkShp W cert.g cert.r) pt (prepare2 (mkCtx N S B W) A2 hs cert).sbs _ 0 0 0).1.p : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 4 (prepare2 (mkCtx N S B W) A2 hs cert).biasMR)
        (prepare2 (mkCtx N S B W) A2 hs cert).biasScal)
        (scalGo (mkShp W cert.g cert.r) pt (prepare2 (mkCtx N S B W) A2 hs cert).sbs _ 0 0 0).1.n : ℕ) : ℤ) = _
    rw [s1, s2, prep_Es A2 hs cert i0 (by omega), prep_Es A2 hs cert i1 (by omega), prep_Es A2 hs cert i2 (by omega), prep_rhoBias,
      prep_biasMR, prep_biasScal', length_sblocks, hlen, Nat.mul_comm (nMom cert.ms) cert.g]
    generalize momRow (prepare2 (mkCtx N S B W) A2 hs cert) _ = m0
    congr 1
    · congr 1
      show m0 + (pERow N S B W A2 hs cert i0).1 + ((pERow N S B W A2 hs cert i1).1 + (pERow N S B W A2 hs cert i2).1) +
        cert.ss.length * ((2 ^ (W - 1) * ones W cert.g) >>> cert.r) + _ = _
      ring
    · congr 1
      show 4 * ((2 ^ (W - 1) * ones W (cert.g * nMom cert.ms)) >>> cert.r) + _ + (0 + _) = _
      ring
  · -- the bound
    have hb := rowF_bnd (r := cert.r) (nm := nMom cert.ms) (g0 := 2 * (N + 1) - 1)
      (cert.ss.map (fun S => S.gath.length))
      (momF W (N + 1) cert.cb cert.ms i0 i1 i2)
      (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8) (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
      (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8) (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
      (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8) (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
      R RT hnm1 (cert.es.length + 1)
      (fun b => ⟨momF_deg2 cert hcb2 hS i0 i1 i2 b, fun s => (hM0 (b + 1)).coef b (Nat.lt_succ_self b) s⟩)
      (fun b => ⟨(eP_deg2 cert hcb2 hS hpos _ b).add (by
          split_ifs
          · exact (Deg.sum _ _ (fun j _ => (hFd j).C_mul _)).mono (by omega)
          · exact Deg.zero _), fun s => (hME (b + 1) i0 h0).coef b (Nat.lt_succ_self b) s⟩)
      (fun b => ⟨(eP_deg2 cert hcb2 hS hpos _ b).add (by
          split_ifs
          · exact (Deg.sum _ _ (fun j _ => (hFd j).C_mul _)).mono (by omega)
          · exact Deg.zero _), fun s => (hME (b + 1) i1 h1).coef b (Nat.lt_succ_self b) s⟩)
      (fun b => ⟨(eP_deg2 cert hcb2 hS hpos _ b).add (by
          split_ifs
          · exact (Deg.sum _ _ (fun j _ => (hFd j).C_mul _)).mono (by omega)
          · exact Deg.zero _), fun s => (hME (b + 1) i2 h2).coef b (Nat.lt_succ_self b) s⟩)
      hMz
      (fun q => (wBound cert.cube) * ((pSB N S B W cert A2 q).sphi * (pSB N S B W cert A2 q).sphi) / 2 ^ cert.r + 1)
      hRd0 hRc0 hTd0 hTc0
    refine Bnd.mono hb (le_of_eq ?_)
    show _ = Nat.add (prepare2 (mkCtx N S B W) A2 hs cert).rbS
      (Nat.add (Nat.add ((prepare2 (mkCtx N S B W) A2 hs cert).rbE.getD i0 0)
        ((prepare2 (mkCtx N S B W) A2 hs cert).rbE.getD i1 0)) ((prepare2 (mkCtx N S B W) A2 hs cert).rbE.getD i2 0))
    rw [prep_rbS', prep_rbE A2 hs cert i0 (by omega), prep_rbE A2 hs cert i1 (by omega), prep_rbE A2 hs cert i2 (by omega),
      pERow_rb, pERow_rb, pERow_rb, hlen]
    simp only [Nat.add_eq]
    ring

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowI =====================
section


/-!
# Version 2, the row of a point: the blocks of the moment directions (real numbers)

* `cPiv`: the moment pivots of the certificate as pivots of the Lean proof;
* `RowHyp`: the hypotheses on the models of the short context;
* `row_mom`: a block of a direction of a moment block of the row of a point approximates
  `2^(2 S1 - r) · 1536 · mval` of the true matrix of the block.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-- the moment pivots of the certificate -/
def cPiv (mpiv : List ℕ) (d : ℕ) : MomentPivots d := fun k =>
  ⟨Nat.min (mpiv.getD k.val 0) (d - k.val), by
    have : Nat.min (mpiv.getD k.val 0) (d - k.val) ≤ d - k.val := Nat.min_le_right _ _
    omega⟩

/-- the hypotheses on the models of the short context: `af` the height, `hf j` the coefficient `j + 1` of the
target -/
structure RowHyp (N S B W : ℕ) (A2 : TM) (hs : List TM) (cert : Cert2) (d : ℕ) (af : ℝ → ℝ) (hf : ℕ → ℝ → ℝ)
    (Fq : ℕ → Polynomial ℤ) : Prop where
  good : Good N S B W
  N1 : 1 ≤ N
  pok : POk N S B W A2 hs cert
  hd : cert.d = d
  d6 : 6 ≤ d
  d9 : d ≤ 9
  r2 : cert.r + 2 ≤ W
  g2 : 2 * (N + 1) ≤ cert.g
  encA : EOK (mkCtx N S B W) A2 af
  phys : ∀ y ∈ Set.Icc (-1 : ℝ) 1, physical (af y)
  Fd : ∀ j, Deg (N + 1) (Fq j)
  Fv : ∀ j, j < 2 * cert.d → (tmSN (mkCtx N S B W) (hs.getD j zeroTM)).val = (Fq j).eval (2 ^ W)
  Fn : ∀ j, j < 2 * cert.d → nrm (N + 1) (Fq j) ≤ (hs.getD j zeroTM).s
  Fe : ∀ j, j < 2 * cert.d → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    |hf j t - evR (Fq j) t / 2 ^ S| ≤ ((hs.getD j zeroTM).e : ℝ) / 2 ^ S

section hyp
variable {A2 : TM} {hs : List TM} {cert : Cert2} {d : ℕ} {af : ℝ → ℝ} {hf : ℕ → ℝ → ℝ} {Fq : ℕ → Polynomial ℤ}
  (H : RowHyp N S B W A2 hs cert d af hf Fq)

include H in
theorem RowHyp.par : ParOk W (N + 1) cert := paramsOk_spec cert H.pok.par

include H in
theorem RowHyp.mset : MSet N S B W cert.g cert.r cert (pIR N S B W cert) A2 (pCts N S B W cert A2) :=
  mset_of_pok H.pok (by rw [H.hd]; exact H.d9)

include H in
theorem RowHyp.encI : EOK (mkCtx N S B W) (pIR N S B W cert) (fun _ => (Real.sqrt 2)⁻¹) :=
  EOK.of_encl (ir2TM_sound H.good cert.r2 H.pok.ir)

include H in
theorem RowHyp.cts (l : ℕ) (hl : l < 4) :
    EOK (mkCtx N S B W) ((pCts N S B W cert A2).getD l zeroTM) (fun x => ctR (af x) l) :=
  contactTMs_eok H.good H.encI H.encA l hl

include H in
theorem RowHyp.mlen : cert.ms.length = d := by rw [H.par.ms, H.hd]

include H in
/-- the pivot of the block `k` -/
theorem RowHyp.piv (k : Fin d) : (cPiv cert.mpiv d k).val = cert.mpiv.getD k.val 0 := by
  have hk : k.val < cert.ms.length := by rw [H.mlen]; exact k.isLt
  have h1 := (H.mset.ok k.val hk).ple
  have h2 := (H.mset.ok k.val hk).nk
  rw [H.hd] at h2
  show Nat.min _ _ = _
  exact Nat.min_eq_left (by omega)

include H in
/-- **A block of a direction of a moment block of the row of a point.** -/
theorem row_mom (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube) (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) (R : ℕ → ℕ → Polynomial ℤ)
    (RT : ℕ → Polynomial ℤ) (k : Fin d) (e : ℕ) (he : e < (cert.ms.getD k.val mspec0).gath.length)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |evR (ptF N S W cert Fq i0 i1 i2 R RT (1 + mOff cert.ms k.val + e)) x -
        2 ^ (2 * cert.S1 - cert.r) * (1536 * mval k.val
          (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k *
            mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x)
          (dirM (d - k.val) ((cert.ms.getD k.val mspec0).gath.getD e (0, false)).1)
          ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8))| ≤
      4 * cert.g + mwsum k.val i0 i1 i2 *
        ((mpe S (pMB N S B W cert A2 k.val).eps (pMB N S B W cert A2 k.val).sphi : ℝ) / 2 ^ (4 * S)) / 2 ^ cert.r := by
  have hpar := H.par
  have hS := H.mset
  have hcb2 : cert.cb + 2 ≤ W := by have := hpar.cb; omega
  have hgs : 2 * (N + 1) ≤ cert.g + 1 := by have := hpar.gm; have := hpar.nC; omega
  have hk : k.val < cert.ms.length := by rw [H.mlen]; exact k.isLt
  have hpos : 0 < cert.ms.length := by omega
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
  have hwin := mwin_le cert.ms k.val hk
  have hd1 : 1 ≤ cert.d := by rw [H.hd]; have := H.d6; omega
  have hd9 : cert.d ≤ 9 := by rw [H.hd]; exact H.d9
  -- the block of the row
  have hb : ptF N S W cert Fq i0 i1 i2 R RT (1 + mOff cert.ms k.val + e) =
      rnd cert.r (momF W (N + 1) cert.cb cert.ms i0 i1 i2 (1 + mOff cert.ms k.val + e)) +
      rnd cert.r (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8)
        (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) +
      rnd cert.r (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8)
        (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) +
      rnd cert.r (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8)
        (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) :=
    rowF_mom _ _ _ _ _ _ _ _ (by omega) (by omega)
  -- the rounding
  have hrnd : ∀ (P : Polynomial ℤ), Deg cert.g P → |evR (rnd cert.r P) x - evR P x / 2 ^ cert.r| ≤ (cert.g : ℝ) := by
    intro P hP
    have h := abs_evR_rnd hP cert.r hxabs
    have hr0 : (0 : ℝ) < 2 ^ cert.r := by positivity
    have e : evR (rnd cert.r P) x - evR P x / 2 ^ cert.r = -(evR P x - 2 ^ cert.r * evR (rnd cert.r P) x) / 2 ^ cert.r := by
      field_simp
      ring
    rw [e, abs_div, abs_neg, abs_of_pos hr0, div_le_iff₀ hr0]
    exact h
  have hdeg0 := ((momF_bnd cert hcb2 hgs hS (1 + mOff cert.ms k.val + e + 1) i0 i1 i2 h0 h1 h2).deg
    (1 + mOff cert.ms k.val + e) (Nat.lt_succ_self _))
  have hdegE := fun (iu : ℕ) (hiu : iu ≤ 8 + cert.cube) =>
    (eF_bnd H.pok hd9 hd1 Fq H.Fd H.Fn (1 + mOff cert.ms k.val + e + 1) iu hiu).deg
      (1 + mOff cert.ms k.val + e) (Nat.lt_succ_self _)
  have r0 := hrnd _ hdeg0
  have r1 := hrnd _ (hdegE i0 h0)
  have r2 := hrnd _ (hdegE i1 h1)
  have r3 := hrnd _ (hdegE i2 h2)
  -- the unrounded polynomials: the quantity of the block
  have heF : ∀ (U : ℤ) (T : Polynomial ℤ), evR (eF W (N + 1) cert.cb cert.ms U T (1 + mOff cert.ms k.val + e)) x =
      msingle W (N + 1) cert.cb (cert.ms.getD k.val mspec0) k.val
        (dirM (d - k.val) ((cert.ms.getD k.val mspec0).gath.getD e (0, false)).1) x U := by
    intro U T
    unfold eF
    rw [if_neg (by omega), add_zero]
    exact eP_dir cert d H.mlen hS H.hd k e he U x
  have hraw : evR (momF W (N + 1) cert.cb cert.ms i0 i1 i2 (1 + mOff cert.ms k.val + e)) x +
      evR (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8)
        (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) x +
      evR (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8)
        (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) x +
      evR (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8)
        (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) x =
      mchk W (N + 1) cert.cb (cert.ms.getD k.val mspec0) k.val
        (dirM (d - k.val) ((cert.ms.getD k.val mspec0).gath.getD e (0, false)).1) x i0 i1 i2 := by
    rw [heF, heF, heF]
    unfold momF mchk
    rw [evR_add, evR_add, pairW_dir cert d H.mlen hS H.hd k e he, pairW_dir cert d H.mlen hS H.hd k e he,
      pairW_dir cert d H.mlen hS H.hd k e he]
    ring
  -- the error of the block
  have hblk := mom_block_error H.good H.N1 cert hcb2 hgs H.encI H.encA H.cts d k (cert.ms.getD k.val mspec0) H.hd
    (hS.ok k.val hk) (cPiv cert.mpiv d) (H.piv k) hS.c8 x hx
    (dirM (d - k.val) ((cert.ms.getD k.val mspec0).gath.getD e (0, false)).1) (dirM_entry _ _) i0 i1 i2 h0 h1 h2
  rw [← hraw] at hblk
  rw [hb, evR_add, evR_add, evR_add]
  have hr0 : (0 : ℝ) < 2 ^ cert.r := by positivity
  have hpw : (2 : ℝ) ^ (2 * cert.S1) = 2 ^ (2 * cert.S1 - cert.r) * 2 ^ cert.r := by
    rw [← pow_add]
    congr 1
    have := hpar.rS
    omega
  set V := 1536 * mval k.val
      (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k *
        mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x)
      (dirM (d - k.val) ((cert.ms.getD k.val mspec0).gath.getD e (0, false)).1)
      ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) with hV
  rw [hpw] at hblk
  have hdiv : |(evR (momF W (N + 1) cert.cb cert.ms i0 i1 i2 (1 + mOff cert.ms k.val + e)) x +
      evR (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8)
        (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) x +
      evR (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8)
        (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) x +
      evR (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8)
        (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) x) / 2 ^ cert.r -
        2 ^ (2 * cert.S1 - cert.r) * V| ≤
      mwsum k.val i0 i1 i2 *
        ((mpe S (pMB N S B W cert A2 k.val).eps (pMB N S B W cert A2 k.val).sphi : ℝ) / 2 ^ (4 * S)) / 2 ^ cert.r := by
    have e : ∀ (a c : ℝ), a / 2 ^ cert.r - c * V = (a - c * 2 ^ cert.r * V) / 2 ^ cert.r := by
      intro a c
      field_simp
    rw [e, abs_div, abs_of_pos hr0]
    exact div_le_div_of_nonneg_right hblk hr0.le
  generalize evR (momF W (N + 1) cert.cb cert.ms i0 i1 i2 (1 + mOff cert.ms k.val + e)) x = a0 at r0 hdiv ⊢
  generalize evR (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8)
      (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) x = a1 at r1 hdiv ⊢
  generalize evR (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8)
      (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) x = a2 at r2 hdiv ⊢
  generalize evR (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8)
      (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) (1 + mOff cert.ms k.val + e)) x = a3 at r3 hdiv ⊢
  rw [abs_le] at r0 r1 r2 r3 hdiv ⊢
  have e4 : (a0 + a1 + a2 + a3) / 2 ^ cert.r = a0 / 2 ^ cert.r + a1 / 2 ^ cert.r + a2 / 2 ^ cert.r + a3 / 2 ^ cert.r := by
    ring
  rw [e4] at hdiv
  constructor <;> linarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, hdiv.1, hdiv.2]

end hyp

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowJ =====================
section


/-!
# Version 2, the row of a point: the scalar blocks and the target (real numbers)

* `SRe`: the rounded directions of a scalar block approximate the values of the block; `scal_exists`: the
  polynomials of the scalar blocks of the row of a point (from `evalS_spec`);
* `row_scal`: a block of a direction of a scalar block of the row;
* `tgt_error`: the target polynomial of one coordinate.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-- the rounded directions of a scalar block and its block of `T₀` approximate the values of the block -/
structure SRe (N W : ℕ) (cert : Cert2) (d : ℕ) (b : ScalarBlockName) (Sp : SSpec) (af : ℝ → ℝ) (pt : Fin 3 → ℝ)
    (err : ℕ) (R : ℕ → Polynomial ℤ) (RT : Polynomial ℤ) : Prop where
  dir : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ e, e < Sp.gath.length →
    |evR (R e) y - 2 ^ (2 * cert.S1 - cert.r) * (1536 * sVal W (N + 1) cert.cb cert.S1 Sp d b (af y) y pt
      (sDir Sp (scalarBlockDimension b d) e))| ≤ (err : ℝ)
  t0 : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    |evR RT y - 2 ^ (2 * cert.S1 - cert.r) * (1536 * sVal W (N + 1) cert.cb cert.S1 Sp d b (af y) y pt
      (dirT (scalarBlockDimension b d) (Sp.n - 1)))| ≤ (err : ℝ)

/-- the scalar blocks of the certificate are scalar blocks of the Lean proof -/
def LayAll (N S B W : ℕ) (A2 : TM) (cert : Cert2) (d : ℕ) (bq : ℕ → ScalarBlockName) (Fam : ℕ → Fam2) : Prop :=
  ∀ q, q < cert.ss.length → LayB d (bq q) (cert.ss.getD q sspec0) (Fam q) ∧
    sbFam (pFp N S B W cert A2) (cert.ss.getD q sspec0) =
      famPrep2 (mkCtx N S B W) (mkShp W cert.g cert.r) cert (pCts N S B W cert A2) (Fam q)

section hyp
variable {A2 : TM} {hs : List TM} {cert : Cert2} {d : ℕ} {af : ℝ → ℝ} {hf : ℕ → ℝ → ℝ} {Fq : ℕ → Polynomial ℤ}
  (H : RowHyp N S B W A2 hs cert d af hf Fq) {bq : ℕ → ScalarBlockName} {Fam : ℕ → Fam2}
  (hLay : LayAll N S B W A2 cert d bq Fam)

include H hLay in
/-- **The polynomials of the scalar blocks of the row of a point.** -/
theorem scal_exists (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube) (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) :
    ∃ (R : ℕ → ℕ → Polynomial ℤ) (RT : ℕ → Polynomial ℤ),
      (∀ q, q < cert.ss.length →
        SPt N W cert (pSB N S B W cert A2 q) (cert.ss.getD q sspec0).gath.length (mkPt i0 i1 i2) (R q) (RT q) ∧
        SRe N W cert d (bq q) (cert.ss.getD q sspec0) af
          ![(((i0 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8]
          (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) (mkPt i0 i1 i2)).2.2 (R q) (RT q)) ∧
      ∀ q, cert.ss.length ≤ q → (∀ e, R q e = 0) ∧ RT q = 0 := by
  have hpar := H.par
  have h : ∀ q, ∃ (R : ℕ → Polynomial ℤ) (RT : Polynomial ℤ),
      (q < cert.ss.length →
        SPt N W cert (pSB N S B W cert A2 q) (cert.ss.getD q sspec0).gath.length (mkPt i0 i1 i2) R RT ∧
        SRe N W cert d (bq q) (cert.ss.getD q sspec0) af
          ![(((i0 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8]
          (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) (mkPt i0 i1 i2)).2.2 R RT) ∧
      (cert.ss.length ≤ q → (∀ e, R e = 0) ∧ RT = 0) := by
    intro q
    by_cases hq : q < cert.ss.length
    · obtain ⟨R, RT, c1, c2, c3, c4, c5, c6, c7⟩ := evalS_spec H.good H.N1 cert (by have := hpar.cb; omega)
        (by have := hpar.cbU; omega) H.g2 hpar.r hpar.rS H.cts H.phys d H.d6 (bq q) (cert.ss.getD q sspec0) (Fam q)
        (pFp N S B W cert A2) (nMom cert.ms + sOff cert.ss q) (hLay q hq).1 (hLay q hq).2 (sok_of_pok H.pok q hq)
        hpar.c8 hpar.c10 i0 i1 i2 h0 h1 h2
      exact ⟨R, RT, fun _ => ⟨⟨c1, c2, c5, fun e t => (c3 e).2 t, c6, c4.2⟩,
        ⟨fun y hy e he => (c7 y hy).1 e he, fun y hy => (c7 y hy).2⟩⟩, fun h => absurd hq (by omega)⟩
    · exact ⟨fun _ => 0, 0, fun h => absurd h hq, fun _ => ⟨fun _ => rfl, rfl⟩⟩
  choose R RT hR using h
  exact ⟨R, RT, fun q hq => (hR q).1 hq, fun q hq => (hR q).2 hq⟩

include H in
/-- a block of a direction of a scalar block of the row of a point -/
theorem row_scal_block (i0 i1 i2 : ℕ) (R : ℕ → ℕ → Polynomial ℤ) (RT : ℕ → Polynomial ℤ) (q e : ℕ)
    (hq : q < cert.ss.length) (he : e < (cert.ss.getD q sspec0).gath.length) :
    ptF N S W cert Fq i0 i1 i2 R RT (nMom cert.ms + sOff cert.ss q + e) = R q e := by
  have hpar := H.par
  have hpos : 0 < cert.ms.length := by rw [H.mlen]; have := H.d6; omega
  have hnm1 : 1 ≤ nMom cert.ms := by rw [nMom_eq]; omega
  exact rowF_scal _ _ _ _ _ R RT hnm1
    (fun b hb => ⟨momF_out _ _ _ _ _ _ b hb, eF_out _ _ _ hpos _ _ b hb, eF_out _ _ _ hpos _ _ b hb,
      eF_out _ _ _ hpos _ _ b hb⟩) q e (by rw [List.length_map]; exact hq) (by rw [lens_getD cert q hq]; exact he)

/-! ## The target of one coordinate -/

theorem pow8 (n : ℕ) : (8 : ℝ) ^ n = 2 ^ (3 * n) := by
  rw [pow_mul]; norm_num

include H in
/-- **The target polynomial of one coordinate.** -/
theorem tgt_error (U : ℤ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |evR (tgtP U (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) x -
        2 ^ (2 * cert.S1) * (1024 * ∑ j ∈ Finset.range (2 * cert.d), hf j x * ((U : ℝ) / 8) ^ (j + 1))| ≤
      (hErr (targetSc U (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI U)) hs : ℝ) := by
  have hsT := H.pok.sT
  have hS : (0 : ℝ) < 2 ^ S := by positivity
  rw [hErr_scal U _ _ hs H.pok.hlen]
  unfold tgtP
  rw [evR_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  push_cast
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j hj => ?_))
  have hj' := Finset.mem_range.mp hj
  have hfe := H.Fe j hj' x hx
  -- the scale
  have hk : (8 : ℝ) ^ (2 * cert.d - (1 + j)) * 2 ^ (2 * cert.S1 - (S + 6 * cert.d)) * 2 ^ S * 8 ^ (j + 1) =
      2 ^ (2 * cert.S1) := by
    rw [pow8, pow8, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have e : evR (C (U * U ^ j * (1024 * 8 ^ (2 * cert.d - (1 + j)) * 2 ^ (2 * cert.S1 - (S + 6 * cert.d)))) * Fq j) x -
      2 ^ (2 * cert.S1) * (1024 * (hf j x * ((U : ℝ) / 8) ^ (j + 1))) =
      ((U : ℝ) * (U : ℝ) ^ j * (1024 * 8 ^ (2 * cert.d - (1 + j)) * 2 ^ (2 * cert.S1 - (S + 6 * cert.d)))) * 2 ^ S *
        (evR (Fq j) x / 2 ^ S - hf j x) := by
    rw [evR_mul, evR_C, ← hk, div_pow]
    push_cast
    field_simp
    ring
  rw [e, abs_mul, abs_mul, abs_of_pos hS, abs_sub_comm]
  have habs : |(U : ℝ) * (U : ℝ) ^ j * (1024 * 8 ^ (2 * cert.d - (1 + j)) * 2 ^ (2 * cert.S1 - (S + 6 * cert.d)))| =
      (U.natAbs : ℝ) * (U.natAbs : ℝ) ^ j * (1024 * 8 ^ (2 * cert.d - (1 + j)) * 2 ^ (2 * cert.S1 - (S + 6 * cert.d))) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 1024 * 8 ^ (2 * cert.d - (1 + j)) * 2 ^ (2 * cert.S1 - (S + 6 * cert.d)))]
    have : |(U : ℝ)| = (U.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    rw [this]
  rw [habs]
  calc (U.natAbs : ℝ) * (U.natAbs : ℝ) ^ j * (1024 * 8 ^ (2 * cert.d - (1 + j)) * 2 ^ (2 * cert.S1 - (S + 6 * cert.d))) * 2 ^ S *
        |hf j x - evR (Fq j) x / 2 ^ S|
      ≤ (U.natAbs : ℝ) * (U.natAbs : ℝ) ^ j * (1024 * 8 ^ (2 * cert.d - (1 + j)) * 2 ^ (2 * cert.S1 - (S + 6 * cert.d))) * 2 ^ S *
        (((hs.getD j zeroTM).e : ℝ) / 2 ^ S) := mul_le_mul_of_nonneg_left hfe (by positivity)
    _ = _ := by field_simp

end hyp

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowK =====================
section


/-!
# Version 2, the row of a point: the block `0` and the sums of the errors

* `row_zero`: the block `0` of the row of a point approximates `2^(2 S1 - r)` times `1024 ∑ target - 1536 ∑ mval`
  of the moment blocks for the direction `2 I`, minus the blocks of `T₀` of the scalar blocks;
* `mwsum_le`, `em_dir`, `em_zero`: the errors of the moment blocks of a row are at most the error `em` that the
  checker computes.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

theorem two_one_entry (n : ℕ) (a b : Fin n) : |((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) a b| ≤ 2 := by
  rw [Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> norm_num

/-- the target of one coordinate: `∑ⱼ hⱼ u^j`, `j = 1, …, D` -/
def tgS (hf : ℕ → ℝ → ℝ) (D : ℕ) (x : ℝ) (iu : ℕ) : ℝ :=
  ∑ j ∈ Finset.range D, hf j x * ((((iu : ℤ) - 8 : ℤ) : ℝ) / 8) ^ (j + 1)

section hyp
variable {A2 : TM} {hs : List TM} {cert : Cert2} {d : ℕ} {af : ℝ → ℝ} {hf : ℕ → ℝ → ℝ} {Fq : ℕ → Polynomial ℤ}
  (H : RowHyp N S B W A2 hs cert d af hf Fq)

set_option maxHeartbeats 1000000 in
include H in
/-- **The block `0` of the row of a point.** -/
theorem row_zero (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube) (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) (R : ℕ → ℕ → Polynomial ℤ)
    (RT : ℕ → Polynomial ℤ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (sv0 errS : ℕ → ℝ)
    (hRT : ∀ q, q < cert.ss.length → |evR (RT q) x - 2 ^ (2 * cert.S1 - cert.r) * sv0 q| ≤ errS q) :
    |evR (ptF N S W cert Fq i0 i1 i2 R RT 0) x -
        2 ^ (2 * cert.S1 - cert.r) * (1024 * (tgS hf (2 * cert.d) x i0 + tgS hf (2 * cert.d) x i1 + tgS hf (2 * cert.d) x i2) -
          1536 * (∑ k : Fin d, mval k.val
            (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k *
              mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x)
            ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ))
            ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)) -
          ∑ q ∈ Finset.range cert.ss.length, sv0 q)| ≤
      4 * cert.g + ((∑ k : Fin d, mwsum k.val i0 i1 i2 *
          ((mpe S (pMB N S B W cert A2 k.val).eps (pMB N S B W cert A2 k.val).sphi : ℝ) / 2 ^ (4 * S))) +
        ((hErr (targetSc ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((i0 : ℤ) - 8))) hs : ℝ) +
         (hErr (targetSc ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((i1 : ℤ) - 8))) hs : ℝ) +
         (hErr (targetSc ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((i2 : ℤ) - 8))) hs : ℝ))) /
        2 ^ cert.r + ∑ q ∈ Finset.range cert.ss.length, errS q := by
  have hpar := H.par
  have hS := H.mset
  have hcb2 : cert.cb + 2 ≤ W := by have := hpar.cb; omega
  have hgs : 2 * (N + 1) ≤ cert.g + 1 := by have := hpar.gm; have := hpar.nC; omega
  have hd0 : 0 < d := by have := H.d6; omega
  have hpos : 0 < cert.ms.length := by rw [H.mlen]; exact hd0
  have hnm1 : 1 ≤ nMom cert.ms := by rw [nMom_eq]; omega
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
  have hd1 : 1 ≤ cert.d := by rw [H.hd]; omega
  have hd9 : cert.d ≤ 9 := by rw [H.hd]; exact H.d9
  have hr0 : (0 : ℝ) < 2 ^ cert.r := by positivity
  -- the block
  have hb : ptF N S W cert Fq i0 i1 i2 R RT 0 =
      (rnd cert.r (momF W (N + 1) cert.cb cert.ms i0 i1 i2 0) +
       rnd cert.r (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8)
        (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) 0) +
       rnd cert.r (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8)
        (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) 0) +
       rnd cert.r (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8)
        (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) 0)) -
      ∑ q ∈ Finset.range cert.ss.length, RT q := by
    have := rowF_zero (r := cert.r) (cert.ss.map (fun S => S.gath.length))
      (momF W (N + 1) cert.cb cert.ms i0 i1 i2)
      (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8) (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
      (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8) (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
      (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8) (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq))
      R RT hnm1
    rw [List.length_map] at this
    exact this
  -- the rounding
  have hrnd : ∀ (P : Polynomial ℤ), Deg cert.g P → |evR (rnd cert.r P) x - evR P x / 2 ^ cert.r| ≤ (cert.g : ℝ) := by
    intro P hP
    have h := abs_evR_rnd hP cert.r hxabs
    have e : evR (rnd cert.r P) x - evR P x / 2 ^ cert.r = -(evR P x - 2 ^ cert.r * evR (rnd cert.r P) x) / 2 ^ cert.r := by
      field_simp
      ring
    rw [e, abs_div, abs_neg, abs_of_pos hr0, div_le_iff₀ hr0]
    exact h
  have r0 := hrnd _ ((momF_bnd cert hcb2 hgs hS 1 i0 i1 i2 h0 h1 h2).deg 0 (by norm_num))
  have hdegE := fun (iu : ℕ) (hiu : iu ≤ 8 + cert.cube) => (eF_bnd H.pok hd9 hd1 Fq H.Fd H.Fn 1 iu hiu).deg 0 (by norm_num)
  have r1 := hrnd _ (hdegE i0 h0)
  have r2 := hrnd _ (hdegE i1 h1)
  have r3 := hrnd _ (hdegE i2 h2)
  -- the unrounded polynomials
  have heF : ∀ (U : ℤ) (T : Polynomial ℤ), evR (eF W (N + 1) cert.cb cert.ms U T 0) x =
      -(∑ k : Fin d, msingle W (N + 1) cert.cb (cert.ms.getD k.val mspec0) k.val
        ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ)) x U) + evR T x := by
    intro U T
    unfold eF
    rw [if_pos rfl, evR_add, eP_zero cert d H.mlen hS H.hd hd0 U x]
  have hraw : evR (momF W (N + 1) cert.cb cert.ms i0 i1 i2 0) x +
      evR (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8)
        (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) 0) x +
      evR (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8)
        (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) 0) x +
      evR (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8)
        (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) 0) x =
      -(∑ k : Fin d, mchk W (N + 1) cert.cb (cert.ms.getD k.val mspec0) k.val
        ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ)) x i0 i1 i2) +
      (evR (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) x +
       evR (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) x +
       evR (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) x) := by
    rw [heF, heF, heF]
    unfold momF mchk
    rw [evR_add, evR_add, pairW_zero cert d H.mlen hS H.hd, pairW_zero cert d H.mlen hS H.hd,
      pairW_zero cert d H.mlen hS H.hd]
    simp only [Finset.sum_add_distrib]
    ring
  -- the errors of the blocks
  have hblk : ∀ k : Fin d, |mchk W (N + 1) cert.cb (cert.ms.getD k.val mspec0) k.val
        ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ)) x i0 i1 i2 -
      2 ^ (2 * cert.S1) * (1536 * mval k.val
        (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k *
          mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x)
        ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ))
        ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8))| ≤
      mwsum k.val i0 i1 i2 *
        ((mpe S (pMB N S B W cert A2 k.val).eps (pMB N S B W cert A2 k.val).sphi : ℝ) / 2 ^ (4 * S)) := by
    intro k
    have hk : k.val < cert.ms.length := by rw [H.mlen]; exact k.isLt
    exact mom_block_error H.good H.N1 cert hcb2 hgs H.encI H.encA H.cts d k (cert.ms.getD k.val mspec0) H.hd
      (hS.ok k.val hk) (cPiv cert.mpiv d) (H.piv k) hS.c8 x hx _ (two_one_entry _) i0 i1 i2 h0 h1 h2
  have hsumblk := le_trans (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset (Fin d)))
    (Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => hblk k))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsumblk
  have t0 := tgt_error H ((i0 : ℤ) - 8) x hx
  have t1 := tgt_error H ((i1 : ℤ) - 8) x hx
  have t2 := tgt_error H ((i2 : ℤ) - 8) x hx
  -- the scalar blocks
  have hsc : |evR (∑ q ∈ Finset.range cert.ss.length, RT q) x -
      2 ^ (2 * cert.S1 - cert.r) * ∑ q ∈ Finset.range cert.ss.length, sv0 q| ≤
      ∑ q ∈ Finset.range cert.ss.length, errS q := by
    rw [evR_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun q hq => hRT q (Finset.mem_range.mp hq)))
  have hpw : (2 : ℝ) ^ (2 * cert.S1) = 2 ^ (2 * cert.S1 - cert.r) * 2 ^ cert.r := by
    rw [← pow_add]
    congr 1
    have := hpar.rS
    omega
  rw [hb, evR_sub, evR_add, evR_add, evR_add]
  unfold tgS
  rw [hpw] at hsumblk t0 t1 t2
  generalize evR (momF W (N + 1) cert.cb cert.ms i0 i1 i2 0) x = a0 at r0 hraw ⊢
  generalize evR (eF W (N + 1) cert.cb cert.ms ((i0 : ℤ) - 8)
      (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) 0) x = a1 at r1 hraw ⊢
  generalize evR (eF W (N + 1) cert.cb cert.ms ((i1 : ℤ) - 8)
      (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) 0) x = a2 at r2 hraw ⊢
  generalize evR (eF W (N + 1) cert.cb cert.ms ((i2 : ℤ) - 8)
      (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) 0) x = a3 at r3 hraw ⊢
  generalize evR (tgtP ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) x = T0 at t0 hraw
  generalize evR (tgtP ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) x = T1 at t1 hraw
  generalize evR (tgtP ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) Fq) x = T2 at t2 hraw
  generalize (∑ k : Fin d, mchk W (N + 1) cert.cb (cert.ms.getD k.val mspec0) k.val
      ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ)) x i0 i1 i2) = MC at hsumblk hraw
  generalize (∑ k : Fin d, mval k.val
      (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k *
        mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x)
      ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ))
      ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)) = MV at hsumblk ⊢
  generalize (∑ k : Fin d, mwsum k.val i0 i1 i2 *
      ((mpe S (pMB N S B W cert A2 k.val).eps (pMB N S B W cert A2 k.val).sphi : ℝ) / 2 ^ (4 * S))) = EM at hsumblk ⊢
  generalize (∑ j ∈ Finset.range (2 * cert.d), hf j x * ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ (j + 1)) = G0 at t0 ⊢
  generalize (∑ j ∈ Finset.range (2 * cert.d), hf j x * ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ (j + 1)) = G1 at t1 ⊢
  generalize (∑ j ∈ Finset.range (2 * cert.d), hf j x * ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ (j + 1)) = G2 at t2 ⊢
  generalize (hErr (targetSc ((i0 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((i0 : ℤ) - 8))) hs : ℝ) = e0 at t0 ⊢
  generalize (hErr (targetSc ((i1 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((i1 : ℤ) - 8))) hs : ℝ) = e1 at t1 ⊢
  generalize (hErr (targetSc ((i2 : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((i2 : ℤ) - 8))) hs : ℝ) = e2 at t2 ⊢
  generalize evR (∑ q ∈ Finset.range cert.ss.length, RT q) x = sT at hsc ⊢
  generalize (∑ q ∈ Finset.range cert.ss.length, sv0 q) = sV at hsc ⊢
  generalize (∑ q ∈ Finset.range cert.ss.length, errS q) = sE at hsc ⊢
  generalize (2 : ℝ) ^ (2 * cert.S1 - cert.r) = c at *
  generalize hρ : (2 : ℝ) ^ cert.r = ρ at *
  -- everything divided by `ρ`
  have hraw' : a0 / ρ + a1 / ρ + a2 / ρ + a3 / ρ = (-MC + (T0 + T1 + T2)) / ρ := by
    rw [← hraw]; ring
  have hdivM : |MC / ρ - c * (1536 * MV)| ≤ EM / ρ := by
    have e : MC / ρ - c * (1536 * MV) = (MC - c * ρ * (1536 * MV)) / ρ := by field_simp
    rw [e, abs_div, abs_of_pos hr0]
    exact div_le_div_of_nonneg_right hsumblk hr0.le
  have hdivT : ∀ (T G e : ℝ), |T - c * ρ * (1024 * G)| ≤ e → |T / ρ - c * (1024 * G)| ≤ e / ρ := by
    intro T G e h
    have e' : T / ρ - c * (1024 * G) = (T - c * ρ * (1024 * G)) / ρ := by field_simp
    rw [e', abs_div, abs_of_pos hr0]
    exact div_le_div_of_nonneg_right h hr0.le
  have d0 := hdivT T0 G0 e0 t0
  have d1 := hdivT T1 G1 e1 t1
  have d2 := hdivT T2 G2 e2 t2
  rw [abs_le] at r0 r1 r2 r3 hdivM d0 d1 d2 hsc ⊢
  have hsplit : (-MC + (T0 + T1 + T2)) / ρ = -(MC / ρ) + (T0 / ρ + T1 / ρ + T2 / ρ) := by ring
  have hE : (EM + (e0 + e1 + e2)) / ρ = EM / ρ + (e0 / ρ + e1 / ρ + e2 / ρ) := by ring
  rw [hsplit] at hraw'
  rw [hE]
  constructor <;> linarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, hdivM.1, hdivM.2, d0.1, d0.2, d1.1, d1.2,
    d2.1, d2.2, hsc.1, hsc.2, hraw']

end hyp

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowL =====================
section


/-!
# Version 2, the row of a point: the errors of the moment blocks are below the error of the checker

`mwsum_le`: the sum of the weights of a moment block at a point is at most the sum of the weights of the checker.
`em_dir`, `em_zero`: the sums of the errors of the moment directions and the error of the block `0` are at most
`em = errConst + errE(U₀) + errE(U₁) + errE(U₂)`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-- the weights of the terms of the coordinate with the index `iu` -/
def wsI (cert : Cert2) (iu : ℕ) : List ℕ := wsE (Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8))) cert.d

/-- the scalars of the target of the coordinate with the index `iu` -/
def tscI (S : ℕ) (cert : Cert2) (iu : ℕ) : List Sc :=
  targetSc ((iu : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1 (scI ((iu : ℤ) - 8))

theorem pERow_err (A2 : TM) (hs : List TM) (cert : Cert2) (iu : ℕ) : (pERow N S B W A2 hs cert iu).2.1 =
    cdivN (dotN (wsI cert iu) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) +
      (cdivN (hErr (tscI S cert iu) hs) (2 ^ cert.r) + cert.g) := rfl

/-- the error `em` of the moment blocks of the row of a point -/
def emOf (N S B W : ℕ) (A2 : TM) (hs : List TM) (cert : Cert2) (i0 i1 i2 : ℕ) : ℕ :=
  (8 * cert.g * (1 + cert.es.length) + cdivN (dotN (pWB cert) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r))) +
    ((pERow N S B W A2 hs cert i0).2.1 + (pERow N S B W A2 hs cert i1).2.1 + (pERow N S B W A2 hs cert i2).2.1)

theorem wsI_getD (cert : Cert2) (iu : ℕ) (k : ℕ) (hk : k < cert.d) :
    (((wsI cert iu).getD k 0 : ℕ) : ℝ) =
      512 * |((64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8) : ℤ) : ℝ)| ^ k + (if k = 0 then 1024 else 0) := by
  unfold wsI
  rw [getD_wsE _ _ k hk]
  have e : ((Int.natAbs (64 - (Int.ofNat iu - 8) * (Int.ofNat iu - 8)) : ℕ) : ℝ) =
      |((64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8) : ℤ) : ℝ)| := by
    show (((64 - ((iu : ℤ) - 8) * ((iu : ℤ) - 8)).natAbs : ℕ) : ℝ) = _
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, e]
  split_ifs <;> simp

/-- the sum of the weights of a moment block at a point -/
theorem mwsum_le (cert : Cert2) (k : ℕ) (hk : k < cert.d) (h8 : 8 ≤ cert.cube) (h10 : cert.cube ≤ 10) (i0 i1 i2 : ℕ)
    (h0 : i0 ≤ 8 + cert.cube) (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) :
    mwsum k i0 i1 i2 ≤ (((pWB cert).getD k 0 + (wsI cert i0).getD k 0 + (wsI cert i1).getD k 0 +
      (wsI cert i2).getD k 0 : ℕ) : ℝ) := by
  have hq : ∀ (ia ib ic : ℕ), ia ≤ 8 + cert.cube → ib ≤ 8 + cert.cube → ic ≤ 8 + cert.cube →
      |(qZ (qbI ia ib ic) (aaI ia ib) k : ℝ)| ≤ (((qbndR cert.cube cert.d).getD k 0 : ℕ) : ℝ) := by
    intro ia ib ic ha hb hc
    have a1 := aaI_bounds ia ib (by omega) (by omega)
    have hqb := qbI_abs ia ib ic cert.cube h8 ha hb hc
    have h := qbnd_spec (qbI ia ib ic) (aaI ia ib) (2 * qbB cert.cube)
      (by rw [Nat.cast_mul, qbB_cast]; push_cast; linarith) a1 cert.d 0 1 (qbB cert.cube)
      (by simp [qZ]) (by
        show |qbI ia ib ic| ≤ ((qbB cert.cube : ℕ) : ℤ)
        rw [qbB_cast]; exact hqb) k hk
    rw [Nat.zero_add] at h
    have h' : ((|qZ (qbI ia ib ic) (aaI ia ib) k| : ℤ) : ℝ) ≤ (((qbndR cert.cube cert.d).getD k 0 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Int.cast_abs] at h'
    exact h'
  have q1 := hq i0 i1 i2 h0 h1 h2
  have q2 := hq i0 i2 i1 h0 h2 h1
  have q3 := hq i1 i2 i0 h1 h2 h0
  have hw : (((pWB cert).getD k 0 : ℕ) : ℝ) = 9216 * (((qbndR cert.cube cert.d).getD k 0 : ℕ) : ℝ) := by
    rw [getD_pWB cert k hk]; push_cast; ring
  unfold mwsum
  push_cast
  rw [hw, wsI_getD cert i0 k hk, wsI_getD cert i1 k hk, wsI_getD cert i2 k hk]
  push_cast
  linarith

section hyp
variable {A2 : TM} {hs : List TM} {cert : Cert2} {d : ℕ} {af : ℝ → ℝ} {hf : ℕ → ℝ → ℝ} {Fq : ℕ → Polynomial ℤ}
  (H : RowHyp N S B W A2 hs cert d af hf Fq)

include H in
/-- the weighted sum of the errors of the products is the sum of the dot products of the checker -/
theorem tot_eq (i0 i1 i2 : ℕ) :
    ∑ k ∈ Finset.range cert.d, ((pWB cert).getD k 0 + (wsI cert i0).getD k 0 + (wsI cert i1).getD k 0 +
        (wsI cert i2).getD k 0) * (pPeM N S B W cert A2).getD k 0 =
      dotN (pWB cert) (pPeM N S B W cert A2) + dotN (wsI cert i0) (pPeM N S B W cert A2) +
        dotN (wsI cert i1) (pPeM N S B W cert A2) + dotN (wsI cert i2) (pPeM N S B W cert A2) := by
  have hpar := H.par
  have hd1 : 0 < cert.d := by rw [H.hd]; have := H.d6; omega
  have hl : (pPeM N S B W cert A2).length = cert.d := by rw [length_pPeM, hpar.ms]
  have hw : ∀ iu, (wsI cert iu).length = cert.d := fun iu => length_wsE _ cert.d hd1
  rw [dotN_eq _ _ (by rw [length_pWB, hl]), dotN_eq _ _ (by rw [hw, hl]), dotN_eq _ _ (by rw [hw, hl]),
    dotN_eq _ _ (by rw [hw, hl]), length_pWB, hw, hw, hw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

include H in
/-- the directions of the moment blocks are directions of the row -/
theorem mlen_sum_le : ∑ k ∈ Finset.range cert.d, (cert.ms.getD k mspec0).gath.length ≤ cert.es.length := by
  have hpar := H.par
  have h := H.pok.tot
  rw [nMom_eq, sumN_map_range cert.ms mspec0, hpar.ms] at h
  omega

include H in
/-- **The errors of the moment blocks are at most the error of the checker.** `Ek`: the error of the products of
a block, `len`: the numbers of the directions. -/
theorem em_bounds (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube) (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) :
    (∑ k ∈ Finset.range cert.d, ((cert.ms.getD k mspec0).gath.length : ℝ) * (4 * cert.g + mwsum k i0 i1 i2 *
        ((mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) / 2 ^ (4 * S)) / 2 ^ cert.r)) ≤
      (emOf N S B W A2 hs cert i0 i1 i2 : ℝ) ∧
    4 * (cert.g : ℝ) + ((∑ k ∈ Finset.range cert.d, mwsum k i0 i1 i2 *
        ((mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) / 2 ^ (4 * S))) +
      ((hErr (tscI S cert i0) hs : ℝ) + (hErr (tscI S cert i1) hs : ℝ) + (hErr (tscI S cert i2) hs : ℝ))) / 2 ^ cert.r ≤
      (emOf N S B W A2 hs cert i0 i1 i2 : ℝ) := by
  have hpar := H.par
  have hr0 : (0 : ℝ) < 2 ^ cert.r := by positivity
  have h4S : (0 : ℝ) < 2 ^ (4 * S) := by positivity
  have hE : (0 : ℝ) < 2 ^ (4 * S + cert.r) := by positivity
  have hEe : (2 : ℝ) ^ (4 * S + cert.r) = 2 ^ (4 * S) * 2 ^ cert.r := pow_add _ _ _
  -- one block
  have hterm : ∀ k ∈ Finset.range cert.d, mwsum k i0 i1 i2 *
        ((mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) / 2 ^ (4 * S)) / 2 ^ cert.r ≤
      ((((pWB cert).getD k 0 + (wsI cert i0).getD k 0 + (wsI cert i1).getD k 0 + (wsI cert i2).getD k 0 : ℕ) : ℝ) *
        (mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ)) / 2 ^ (4 * S + cert.r) := by
    intro k hk
    have hw := mwsum_le cert k (Finset.mem_range.mp hk) hpar.c8 hpar.c10 i0 i1 i2 h0 h1 h2
    have e : mwsum k i0 i1 i2 * ((mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) / 2 ^ (4 * S)) /
        2 ^ cert.r = mwsum k i0 i1 i2 * (mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) /
        2 ^ (4 * S + cert.r) := by
      rw [hEe]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)) hE.le
  have hpe : ∀ k ∈ Finset.range cert.d, ((pPeM N S B W cert A2).getD k 0 : ℝ) =
      (((cert.ms.getD k mspec0).gath.length : ℝ) + 1) * (mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) := by
    intro k hk
    rw [getD_pPeM A2 cert k (by rw [hpar.ms]; exact Finset.mem_range.mp hk)]
    push_cast
    ring
  have htot := tot_eq H i0 i1 i2
  have htotR : (∑ k ∈ Finset.range cert.d, (((pWB cert).getD k 0 + (wsI cert i0).getD k 0 + (wsI cert i1).getD k 0 +
        (wsI cert i2).getD k 0 : ℕ) : ℝ) * ((pPeM N S B W cert A2).getD k 0 : ℝ)) =
      (dotN (pWB cert) (pPeM N S B W cert A2) : ℝ) + (dotN (wsI cert i0) (pPeM N S B W cert A2) : ℝ) +
        (dotN (wsI cert i1) (pPeM N S B W cert A2) : ℝ) + (dotN (wsI cert i2) (pPeM N S B W cert A2) : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) htot
    push_cast at this ⊢
    exact this
  have c0 := cdivN_ge (dotN (pWB cert) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) (Nat.two_pow_pos _)
  have c1 := cdivN_ge (dotN (wsI cert i0) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) (Nat.two_pow_pos _)
  have c2 := cdivN_ge (dotN (wsI cert i1) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) (Nat.two_pow_pos _)
  have c3 := cdivN_ge (dotN (wsI cert i2) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) (Nat.two_pow_pos _)
  have e0 := cdivN_ge (hErr (tscI S cert i0) hs) (2 ^ cert.r) (Nat.two_pow_pos _)
  have e1 := cdivN_ge (hErr (tscI S cert i1) hs) (2 ^ cert.r) (Nat.two_pow_pos _)
  have e2 := cdivN_ge (hErr (tscI S cert i2) hs) (2 ^ cert.r) (Nat.two_pow_pos _)
  push_cast at c0 c1 c2 c3 e0 e1 e2
  have hsumdiv : ((dotN (pWB cert) (pPeM N S B W cert A2) : ℝ) + (dotN (wsI cert i0) (pPeM N S B W cert A2) : ℝ) +
        (dotN (wsI cert i1) (pPeM N S B W cert A2) : ℝ) + (dotN (wsI cert i2) (pPeM N S B W cert A2) : ℝ)) / 2 ^ (4 * S + cert.r) ≤
      (cdivN (dotN (pWB cert) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) : ℝ) +
        (cdivN (dotN (wsI cert i0) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) : ℝ) +
        (cdivN (dotN (wsI cert i1) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) : ℝ) +
        (cdivN (dotN (wsI cert i2) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) : ℝ) := by
    rw [add_div, add_div, add_div]
    linarith
  have hem : (emOf N S B W A2 hs cert i0 i1 i2 : ℝ) =
      8 * (cert.g : ℝ) * (1 + (cert.es.length : ℝ)) +
        (cdivN (dotN (pWB cert) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) : ℝ) +
      (((cdivN (dotN (wsI cert i0) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) : ℝ) +
          ((cdivN (hErr (tscI S cert i0) hs) (2 ^ cert.r) : ℝ) + cert.g)) +
        ((cdivN (dotN (wsI cert i1) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) : ℝ) +
          ((cdivN (hErr (tscI S cert i1) hs) (2 ^ cert.r) : ℝ) + cert.g)) +
        ((cdivN (dotN (wsI cert i2) (pPeM N S B W cert A2)) (2 ^ (4 * S + cert.r)) : ℝ) +
          ((cdivN (hErr (tscI S cert i2) hs) (2 ^ cert.r) : ℝ) + cert.g))) := by
    unfold emOf
    rw [pERow_err, pERow_err, pERow_err]
    push_cast
    ring
  have hlen := mlen_sum_le H
  have hlenR : (∑ k ∈ Finset.range cert.d, ((cert.ms.getD k mspec0).gath.length : ℝ)) ≤ (cert.es.length : ℝ) := by
    exact_mod_cast hlen
  have hg0 : (0 : ℝ) ≤ (cert.g : ℝ) := Nat.cast_nonneg _
  have hmpe0 : ∀ k, (0 : ℝ) ≤ (mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) :=
    fun k => Nat.cast_nonneg _
  constructor
  · -- the directions
    have hstep : ∀ k ∈ Finset.range cert.d, ((cert.ms.getD k mspec0).gath.length : ℝ) * (4 * cert.g + mwsum k i0 i1 i2 *
          ((mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) / 2 ^ (4 * S)) / 2 ^ cert.r) ≤
        4 * cert.g * ((cert.ms.getD k mspec0).gath.length : ℝ) +
          ((((pWB cert).getD k 0 + (wsI cert i0).getD k 0 + (wsI cert i1).getD k 0 + (wsI cert i2).getD k 0 : ℕ) : ℝ) *
            ((pPeM N S B W cert A2).getD k 0 : ℝ)) / 2 ^ (4 * S + cert.r) := by
      intro k hk
      have h1 := hterm k hk
      have hl0 : (0 : ℝ) ≤ ((cert.ms.getD k mspec0).gath.length : ℝ) := Nat.cast_nonneg _
      rw [hpe k hk]
      have h2 : ((cert.ms.getD k mspec0).gath.length : ℝ) *
          ((((pWB cert).getD k 0 + (wsI cert i0).getD k 0 + (wsI cert i1).getD k 0 + (wsI cert i2).getD k 0 : ℕ) : ℝ) *
            (mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) / 2 ^ (4 * S + cert.r)) ≤
          (((pWB cert).getD k 0 + (wsI cert i0).getD k 0 + (wsI cert i1).getD k 0 + (wsI cert i2).getD k 0 : ℕ) : ℝ) *
            ((((cert.ms.getD k mspec0).gath.length : ℝ) + 1) *
              (mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ)) / 2 ^ (4 * S + cert.r) := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hE.le
        have hw0 : (0 : ℝ) ≤ (((pWB cert).getD k 0 + (wsI cert i0).getD k 0 + (wsI cert i1).getD k 0 +
            (wsI cert i2).getD k 0 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_nonneg hw0 (hmpe0 k)]
      have h3 := mul_le_mul_of_nonneg_left h1 hl0
      rw [mul_add]
      linarith
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, htotR, hem]
    have hA := mul_le_mul_of_nonneg_left hlenR (by positivity : (0 : ℝ) ≤ 4 * (cert.g : ℝ))
    have hgn : (0 : ℝ) ≤ (cert.g : ℝ) * (cert.es.length : ℝ) := mul_nonneg hg0 (Nat.cast_nonneg _)
    have n0 := Nat.cast_nonneg (α := ℝ) (cdivN (hErr (tscI S cert i0) hs) (2 ^ cert.r))
    have n1 := Nat.cast_nonneg (α := ℝ) (cdivN (hErr (tscI S cert i1) hs) (2 ^ cert.r))
    have n2 := Nat.cast_nonneg (α := ℝ) (cdivN (hErr (tscI S cert i2) hs) (2 ^ cert.r))
    linarith [hsumdiv, hA, hgn, n0, n1, n2]
  · -- the block `0`
    have hstep : ∀ k ∈ Finset.range cert.d, mwsum k i0 i1 i2 *
          ((mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) / 2 ^ (4 * S)) / 2 ^ cert.r ≤
        ((((pWB cert).getD k 0 + (wsI cert i0).getD k 0 + (wsI cert i1).getD k 0 + (wsI cert i2).getD k 0 : ℕ) : ℝ) *
          ((pPeM N S B W cert A2).getD k 0 : ℝ)) / 2 ^ (4 * S + cert.r) := by
      intro k hk
      refine le_trans (hterm k hk) (div_le_div_of_nonneg_right ?_ hE.le)
      rw [hpe k hk]
      have hw0 : (0 : ℝ) ≤ (((pWB cert).getD k 0 + (wsI cert i0).getD k 0 + (wsI cert i1).getD k 0 +
          (wsI cert i2).getD k 0 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hl0 : (0 : ℝ) ≤ ((cert.ms.getD k mspec0).gath.length : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hw0 (hmpe0 k), mul_nonneg (mul_nonneg hw0 (hmpe0 k)) hl0]
    have hs := Finset.sum_le_sum hstep
    rw [← Finset.sum_div, ← Finset.sum_div, htotR] at hs
    rw [add_div, add_div, add_div, hem]
    have hgn : (0 : ℝ) ≤ (cert.g : ℝ) * (cert.es.length : ℝ) := mul_nonneg hg0 (Nat.cast_nonneg _)
    linarith [hs, hsumdiv, e0, e1, e2, hgn]

end hyp

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowM =====================
section


/-!
# Version 2: the rows of the system

* `pointFin_spec`: the row of a point of the system is the residue of the difference of the row of the point and
  the row of the origin, with the errors of the point in its slots (`SysRow`);
* `rowsGo_spec`: the loop that compares the rows with the literals.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

set_option maxRecDepth 100000

variable {W : ℕ}

/-- the value of a row is below the modulus of its slots -/
theorem abs_flat_eval_lt {g n : ℕ} (hW : 1 ≤ W) {F : ℕ → Polynomial ℤ} {Bd : ℕ} (hF : Bnd g n F Bd)
    (hB : Bd < 2 ^ (W - 1)) : |(flat g n F).eval ((2 : ℤ) ^ W)| < 2 ^ (W * (g * n)) := by
  have hin := hF.inR hW hB
  have h1 := enc_cast (by omega : 0 < W) (2 ^ (W - 1)) (g * n) (flat g n F).coeff (fun i hi => (hin i hi).1)
  rw [(Deg.flat hF.deg).eval] at h1
  have h2 := enc_lt (by omega : 0 < W) hin
  have h3 : (ones W (g * n) : ℤ) * 2 ^ (W - 1) < 2 ^ (W * (g * n)) := by
    have := ones_mul_half_lt (W := W) (m := g * n) hW
    have h' : ((2 ^ (W - 1) * ones W (g * n) : ℕ) : ℤ) < ((2 ^ (W * (g * n)) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have h4 : ((enc W (2 ^ (W - 1)) (g * n) (flat g n F).coeff : ℕ) : ℤ) < 2 ^ (W * (g * n)) := by exact_mod_cast h2
  have h5 : (0 : ℤ) ≤ ((enc W (2 ^ (W - 1)) (g * n) (flat g n F).coeff : ℕ) : ℤ) := Int.natCast_nonneg _
  have h6 : (0 : ℤ) ≤ (ones W (g * n) : ℤ) * 2 ^ (W - 1) := by positivity
  rw [abs_lt]
  constructor <;> linarith [h1, h3, h4, h5, h6]

/-- the row `l` of the system: a residue of the blocks `Δ` (differences with the origin) and of the errors `eM`,
`eR` of the point in its slots -/
structure SysRow (W g g0 nd npt nC KT rbB eB : ℕ) (l row : ℕ) (Δ : ℕ → Polynomial ℤ) (eM eR : ℕ) : Prop where
  lt : row < 2 ^ KT
  cong : (row : ℤ) ≡ (flat g (nd + 1) Δ).eval (2 ^ W) + (eM : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * l)) +
    (eR : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * npt + nC * l)) [ZMOD 2 ^ KT]
  bnd : Bnd g0 (nd + 1) Δ (2 * rbB)
  eMb : eM ≤ eB
  eRb : eR ≤ eB

/-- **The row of a point of the system.** -/
theorem pointFin_spec {g g0 nd npt nC : ℕ} (hW : 2 ≤ W) (hg0 : g0 ≤ g) (hnC : 0 < nC) (r o : PN × ℕ × ℕ × ℕ × Bool)
    (F Fo : ℕ → Polynomial ℤ) (hr : r.1.val = (flat g (nd + 1) F).eval (2 ^ W))
    (ho : o.1.val = (flat g (nd + 1) Fo).eval (2 ^ W))
    (hF : Bnd g0 (nd + 1) F r.2.2.2.1) (hFo : Bnd g0 (nd + 1) Fo o.2.2.2.1)
    (rbB eB : ℕ) (hrb : rbB < 2 ^ (W - 2)) (heB : eB < 2 ^ W) (horb : o.2.2.2.1 ≤ rbB) (l : ℕ) (hl : l < npt)
    (hfl : (pointFin o.1 o.2.1 o.2.2.1 (W * g * (nd + 1)) (W * nC * npt) (W * nC)
      (2 ^ (W * ((nd + 1) * g + 2 * nC * npt + 1))) eB rbB r l).2 = true) :
    SysRow W g g0 nd npt nC (W * ((nd + 1) * g + 2 * nC * npt + 1)) rbB eB l
      (pointFin o.1 o.2.1 o.2.2.1 (W * g * (nd + 1)) (W * nC * npt) (W * nC)
        (2 ^ (W * ((nd + 1) * g + 2 * nC * npt + 1))) eB rbB r l).1
      (fun b => F b - Fo b) (r.2.1 + o.2.1) (r.2.2.1 + o.2.2.1) := by
  have hfl' : (Nat.ble (Nat.add r.2.1 o.2.1) eB && Nat.ble (Nat.add r.2.2.1 o.2.2.1) eB &&
      Nat.ble r.2.2.2.1 rbB && r.2.2.2.2) = true := hfl
  simp only [Bool.and_eq_true] at hfl'
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, _⟩ := hfl'
  have f1' : r.2.1 + o.2.1 ≤ eB := (ble_true_iff _ _).mp f1
  have f2' : r.2.2.1 + o.2.2.1 ≤ eB := (ble_true_iff _ _).mp f2
  have f3' : r.2.2.2.1 ≤ rbB := (ble_true_iff _ _).mp f3
  have hp2 := (pow_sub2_lt hW).1
  have hW1 : 1 ≤ W := by omega
  -- the bounds of the two rows
  have hbF : Bnd g (nd + 1) F rbB := ⟨fun k hk => (hF.deg k hk).mono hg0, fun k hk t => le_trans (hF.coef k hk t) f3'⟩
  have hbFo : Bnd g (nd + 1) Fo rbB :=
    ⟨fun k hk => (hFo.deg k hk).mono hg0, fun k hk t => le_trans (hFo.coef k hk t) horb⟩
  have a1 := abs_flat_eval_lt hW1 hbF (lt_trans hrb hp2)
  have a2 := abs_flat_eval_lt hW1 hbFo (lt_trans hrb hp2)
  set KT := W * ((nd + 1) * g + 2 * nC * npt + 1) with hKT
  -- the signed number
  set PNv : PN := ⟨Nat.add (Nat.add r.1.p o.1.n)
      (Nat.add (Nat.shiftLeft (Nat.add r.2.1 o.2.1) (Nat.add (W * g * (nd + 1)) (Nat.mul (W * nC) l)))
        (Nat.shiftLeft (Nat.add r.2.2.1 o.2.2.1) (Nat.add (Nat.add (W * g * (nd + 1)) (Nat.mul (W * nC) l)) (W * nC * npt)))),
    Nat.add r.1.n o.1.p⟩ with hPN
  have hval : PNv.val = (flat g (nd + 1) (fun b => F b - Fo b)).eval (2 ^ W) +
      ((r.2.1 + o.2.1 : ℕ) : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * l)) +
      ((r.2.2.1 + o.2.2.1 : ℕ) : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * npt + nC * l)) := by
    rw [flat_sub, eval_sub, ← hr, ← ho]
    show (((r.1.p + o.1.n + ((r.2.1 + o.2.1) <<< (W * g * (nd + 1) + W * nC * l) +
        (r.2.2.1 + o.2.2.1) <<< (W * g * (nd + 1) + W * nC * l + W * nC * npt)) : ℕ)) : ℤ) -
      ((r.1.n + o.1.p : ℕ) : ℤ) = ((r.1.p : ℤ) - (r.1.n : ℤ)) - ((o.1.p : ℤ) - (o.1.n : ℤ)) + _ + _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      show W * g * (nd + 1) + W * nC * l = W * ((nd + 1) * g + nC * l) by ring,
      show W * ((nd + 1) * g + nC * l) + W * nC * npt = W * ((nd + 1) * g + nC * npt + nC * l) by ring]
    push_cast
    ring
  -- the bound of the signed number
  have hl1 : nC * l + nC ≤ nC * npt := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
  have h2n : 2 * nC * npt = nC * npt + nC * npt := by ring
  have hposA : (nd + 1) * g + nC * l + 1 ≤ (nd + 1) * g + 2 * nC * npt := by omega
  have hposB : (nd + 1) * g + nC * npt + nC * l + 1 ≤ (nd + 1) * g + 2 * nC * npt := by omega
  have hpw : ∀ (a : ℕ), a + 1 ≤ (nd + 1) * g + 2 * nC * npt → ∀ (e : ℕ), e ≤ eB →
      (e : ℤ) * 2 ^ (W * a) < 2 ^ (W * ((nd + 1) * g + 2 * nC * npt)) := by
    intro a ha e he
    have h1 : (e : ℤ) < 2 ^ W := by exact_mod_cast lt_of_le_of_lt he heB
    have h2 : (2 : ℤ) ^ W * 2 ^ (W * a) ≤ 2 ^ (W * ((nd + 1) * g + 2 * nC * npt)) := by
      rw [← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have := Nat.mul_le_mul_left W ha
      rw [Nat.mul_succ] at this
      omega
    have h3 : (0 : ℤ) < 2 ^ (W * a) := by positivity
    calc (e : ℤ) * 2 ^ (W * a) < 2 ^ W * 2 ^ (W * a) := mul_lt_mul_of_pos_right h1 h3
      _ ≤ _ := h2
  have e1 := hpw _ hposA _ f1'
  have e2 := hpw _ hposB _ f2'
  have hbig : (2 : ℤ) ^ (W * (g * (nd + 1))) ≤ 2 ^ (W * ((nd + 1) * g + 2 * nC * npt)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left W (by rw [Nat.mul_comm g]; exact Nat.le_add_right _ _))
  have h4 : (4 : ℤ) * 2 ^ (W * ((nd + 1) * g + 2 * nC * npt)) ≤ 2 ^ KT := by
    have eK : (2 : ℤ) ^ KT = 2 ^ (W * ((nd + 1) * g + 2 * nC * npt)) * 2 ^ W := by
      rw [hKT, show W * ((nd + 1) * g + 2 * nC * npt + 1) = W * ((nd + 1) * g + 2 * nC * npt) + W by ring, pow_add]
    rw [eK]
    have : (4 : ℤ) ≤ 2 ^ W := by
      calc (4 : ℤ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
    have h0 : (0 : ℤ) < 2 ^ (W * ((nd + 1) * g + 2 * nC * npt)) := by positivity
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left this h0.le
  have hn1 : (0 : ℤ) ≤ ((r.2.1 + o.2.1 : ℕ) : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * l)) := by positivity
  have hn2 : (0 : ℤ) ≤ ((r.2.2.1 + o.2.2.1 : ℕ) : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * npt + nC * l)) := by positivity
  have habs : |PNv.norm.val| < ((2 ^ KT : ℕ) : ℤ) := by
    have hc : (((2 ^ KT : ℕ)) : ℤ) = 2 ^ KT := by push_cast; rfl
    rw [PN.norm_val, hval, flat_sub, eval_sub, hc]
    rw [abs_lt] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  obtain ⟨r1, r2⟩ := resOf_spec (2 ^ KT) PNv.norm habs (PN.norm_pos PNv)
  have r2' : ((resOf (2 ^ KT) PNv.norm : ℕ) : ℤ) ≡ PNv.val [ZMOD 2 ^ KT] := by
    have : (((2 ^ KT : ℕ)) : ℤ) = 2 ^ KT := by push_cast; rfl
    rw [this, PN.norm_val] at r2
    exact r2
  rw [hval] at r2'
  exact ⟨r1, r2', ⟨fun k hk => (hF.deg k hk).sub (hFo.deg k hk), fun k hk t => by
    rw [coeff_sub]
    have := Int.natAbs_sub_le ((F k).coeff t) ((Fo k).coeff t)
    have := hF.coef k hk t
    have := hFo.coef k hk t
    omega⟩, f1', f2'⟩

/-- the rows of the points `ys` (indices `i, i + 1, …`) are the given rows, and their flags hold -/
theorem rowsGo_spec (P : Prep) (o : PN) (oM oR wpos wlen stp twoK eB rbB : ℕ) :
    ∀ (ys : List (ℕ × ℕ × ℕ)) (rows : List ℕ) (i : ℕ), rowsGo P o oM oR wpos wlen stp twoK eB rbB ys rows i = true →
      ys.length = rows.length ∧ ∀ j, j < ys.length →
        rows.getD j 0 = (pointFin o oM oR wpos wlen stp twoK eB rbB
          (pointRow P (ys.getD j (0, 0, 0)).1 (ys.getD j (0, 0, 0)).2.1 (ys.getD j (0, 0, 0)).2.2) (i + j)).1 ∧
        (pointFin o oM oR wpos wlen stp twoK eB rbB
          (pointRow P (ys.getD j (0, 0, 0)).1 (ys.getD j (0, 0, 0)).2.1 (ys.getD j (0, 0, 0)).2.2) (i + j)).2 = true
  | [], [], _, _ => ⟨rfl, fun j hj => by simp at hj⟩
  | [], _ :: _, _, h => by simp [rowsGo] at h
  | _ :: _, [], _, h => by simp [rowsGo] at h
  | y :: ys, row :: rows, i, h => by
    have h' : (Nat.beq (pointFin o oM oR wpos wlen stp twoK eB rbB (pointRow P y.1 y.2.1 y.2.2) i).1 row &&
        (pointFin o oM oR wpos wlen stp twoK eB rbB (pointRow P y.1 y.2.1 y.2.2) i).2 &&
        rowsGo P o oM oR wpos wlen stp twoK eB rbB ys rows (i + 1)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    obtain ⟨g1, g2⟩ := rowsGo_spec P o oM oR wpos wlen stp twoK eB rbB ys rows (i + 1) h3
    refine ⟨by rw [List.length_cons, List.length_cons, g1], fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨(Nat.eq_of_beq_eq_true h1).symm, h2⟩
    | succ j =>
      have := g2 j (by simpa using hj)
      rw [show i + 1 + j = i + (j + 1) by ring] at this
      exact this

end Direct8.V2
end
end

-- ===================== Direct8.V2.RowN =====================
section


/-!
# Version 2: the row of a point of the system, all directions (real numbers)

* `dlens`: the numbers of the directions of the blocks (moment blocks, then scalar blocks); `dvAll`: the values of
  all directions at a point (`1536 ·` the value of the Gram polynomial of the direction, without the constant of
  the moment blocks), `dv0`: the value of the block `0`;
* `row_real`: the blocks of the row of a point approximate `2^(2 S1 - r) ·` these values, with the errors of the
  checker;
* `sys_row`: the row of a point of the system (`SysRow`) with the real statements for the differences with the
  origin.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-- the numbers of the directions of the blocks: the moment blocks, then the scalar blocks -/
def dlens (cert : Cert2) : List ℕ :=
  cert.ms.map (fun S => S.gath.length) ++ cert.ss.map (fun S => S.gath.length)

theorem dlens_length (cert : Cert2) : (dlens cert).length = cert.ms.length + cert.ss.length := by
  unfold dlens
  rw [List.length_append, List.length_map, List.length_map]

theorem dlens_sum (cert : Cert2) :
    (dlens cert).sum + 1 = nMom cert.ms + sumN (cert.ss.map (fun S => S.gath.length)) := by
  unfold dlens
  rw [List.sum_append, nMom_eq, sumN_eq, sumN_eq]
  ring

theorem dlens_getD_m (cert : Cert2) (k : ℕ) (hk : k < cert.ms.length) :
    (dlens cert).getD k 0 = (cert.ms.getD k mspec0).gath.length := by
  unfold dlens
  rw [List.getD_append _ _ _ _ (by rw [List.length_map]; exact hk)]
  exact getD_map' _ _ k mspec0 0 hk

theorem dlens_getD_s (cert : Cert2) (q : ℕ) (hq : q < cert.ss.length) :
    (dlens cert).getD (cert.ms.length + q) 0 = (cert.ss.getD q sspec0).gath.length := by
  unfold dlens
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map, Nat.add_sub_cancel_left]
  exact getD_map' _ _ q sspec0 0 hq

theorem dlens_off_m (cert : Cert2) (k : ℕ) (hk : k ≤ cert.ms.length) : offL (dlens cert) k = mOff cert.ms k := by
  unfold dlens
  rw [offL_append_left _ _ k (by rw [List.length_map]; exact hk), mOff_eq]
  simp

theorem dlens_off_s (cert : Cert2) (q : ℕ) :
    offL (dlens cert) (cert.ms.length + q) + 1 = nMom cert.ms + sOff cert.ss q := by
  unfold dlens sOff
  have h := offL_append_right (cert.ms.map (fun S => S.gath.length)) (cert.ss.map (fun S => S.gath.length)) q
  rw [List.length_map] at h
  rw [h, nMom_eq, sumN_eq]
  ring

/-- the value of the direction `e` of the moment block `k` at the point of the grid with the indices `i0, i1, i2`
(times `1536`, without the constant of the block) -/
def dvM (N W : ℕ) (cert : Cert2) (d : ℕ) (af : ℝ → ℝ) (i0 i1 i2 : ℕ) (x : ℝ) (k e : ℕ) : ℝ :=
  if h : k < d then
    1536 * mval k (momentKernelMatrix (af x) d (cPiv cert.mpiv d) ⟨k, h⟩ *
        mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k mspec0) d ⟨k, h⟩ (cPiv cert.mpiv d ⟨k, h⟩).val x)
      (dirM (d - k) ((cert.ms.getD k mspec0).gath.getD e (0, false)).1)
      ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)
  else 0

/-- the value of the direction `e` of the scalar block `q` at a point of the grid (times `1536`) -/
def dvS (N W : ℕ) (cert : Cert2) (d : ℕ) (af : ℝ → ℝ) (bq : ℕ → ScalarBlockName) (i0 i1 i2 : ℕ) (x : ℝ) (q e : ℕ) : ℝ :=
  1536 * sVal W (N + 1) cert.cb cert.S1 (cert.ss.getD q sspec0) d (bq q) (af x) x
    ![(((i0 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8]
    (sDir (cert.ss.getD q sspec0) (scalarBlockDimension (bq q) d) e)

/-- the values of all directions at a point of the grid -/
def dvAll (N W : ℕ) (cert : Cert2) (d : ℕ) (af : ℝ → ℝ) (bq : ℕ → ScalarBlockName) (i0 i1 i2 : ℕ) (x : ℝ) : ℕ → ℝ :=
  tile 0 (dlens cert) (fun kb e => if kb < cert.ms.length then dvM N W cert d af i0 i1 i2 x kb e
    else dvS N W cert d af bq i0 i1 i2 x (kb - cert.ms.length) e)

/-- the value of the block `0` at a point of the grid: the target minus the Gram polynomial of the factors -/
def dv0 (N W : ℕ) (cert : Cert2) (d : ℕ) (af : ℝ → ℝ) (hf : ℕ → ℝ → ℝ) (bq : ℕ → ScalarBlockName) (i0 i1 i2 : ℕ)
    (x : ℝ) : ℝ :=
  1024 * (tgS hf (2 * cert.d) x i0 + tgS hf (2 * cert.d) x i1 + tgS hf (2 * cert.d) x i2) -
    1536 * (∑ k : Fin d, mval k.val
      (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k *
        mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x)
      ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ))
      ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)) -
    ∑ q ∈ Finset.range cert.ss.length,
      1536 * sVal W (N + 1) cert.cb cert.S1 (cert.ss.getD q sspec0) d (bq q) (af x) x
        ![(((i0 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8]
        (dirT (scalarBlockDimension (bq q) d) ((cert.ss.getD q sspec0).n - 1))

/-- the errors of the row of a point -/
theorem pointRowPt_errs (A2 : TM) (hs : List TM) (cert : Cert2) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 18) (h1 : i1 ≤ 18)
    (h2 : i2 ≤ 18) (pt : PtC) :
    (pointRowPt (prepare2 (mkCtx N S B W) A2 hs cert) i0 i1 i2 pt).2.1 =
      emOf N S B W A2 hs cert i0 i1 i2 + ∑ q ∈ Finset.range cert.ss.length, (cert.ss.getD q sspec0).gath.length *
        (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) pt).2.2 ∧
    (pointRowPt (prepare2 (mkCtx N S B W) A2 hs cert) i0 i1 i2 pt).2.2.1 =
      emOf N S B W A2 hs cert i0 i1 i2 + ∑ q ∈ Finset.range cert.ss.length,
        (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) pt).2.2 := by
  have key := fun p : ℕ => (scalGo_prep (N := N) (S := S) (B := B) (W := W) A2 hs cert pt p 0 0 0).2.2
  have hem : (prepare2 (mkCtx N S B W) A2 hs cert).errConst +
      ((prepare2 (mkCtx N S B W) A2 hs cert).errE.getD i0 0 + (prepare2 (mkCtx N S B W) A2 hs cert).errE.getD i1 0 +
        (prepare2 (mkCtx N S B W) A2 hs cert).errE.getD i2 0) = emOf N S B W A2 hs cert i0 i1 i2 := by
    rw [prep_errConst, prep_errE A2 hs cert i0 h0, prep_errE A2 hs cert i1 h1, prep_errE A2 hs cert i2 h2]
    rfl
  constructor
  · show (prepare2 (mkCtx N S B W) A2 hs cert).errConst +
        ((prepare2 (mkCtx N S B W) A2 hs cert).errE.getD i0 0 + (prepare2 (mkCtx N S B W) A2 hs cert).errE.getD i1 0 +
          (prepare2 (mkCtx N S B W) A2 hs cert).errE.getD i2 0) +
        (scalGo (mkShp W cert.g cert.r) pt (prepare2 (mkCtx N S B W) A2 hs cert).sbs _ 0 0 0).2.1 = _
    rw [(key _).1, hem, Nat.zero_add]
  · show (prepare2 (mkCtx N S B W) A2 hs cert).errConst +
        ((prepare2 (mkCtx N S B W) A2 hs cert).errE.getD i0 0 + (prepare2 (mkCtx N S B W) A2 hs cert).errE.getD i1 0 +
          (prepare2 (mkCtx N S B W) A2 hs cert).errE.getD i2 0) +
        (scalGo (mkShp W cert.g cert.r) pt (prepare2 (mkCtx N S B W) A2 hs cert).sbs _ 0 0 0).2.2 = _
    rw [(key _).2, hem, Nat.zero_add]

section hyp
variable {A2 : TM} {hs : List TM} {cert : Cert2} {d : ℕ} {af : ℝ → ℝ} {hf : ℕ → ℝ → ℝ} {Fq : ℕ → Polynomial ℤ}
  (H : RowHyp N S B W A2 hs cert d af hf Fq)

include H in
/-- **The row of a point on the reals**: the blocks of the directions and the block `0`. -/
theorem row_real (bq : ℕ → ScalarBlockName) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube) (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube)
    (R : ℕ → ℕ → Polynomial ℤ) (RT : ℕ → Polynomial ℤ) (err : ℕ → ℕ)
    (hRe : ∀ q, q < cert.ss.length → SRe N W cert d (bq q) (cert.ss.getD q sspec0) af
      ![(((i0 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8] (err q) (R q) (RT q))
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ j ∈ Finset.range cert.es.length,
        |evR (ptF N S W cert Fq i0 i1 i2 R RT (j + 1)) x -
          2 ^ (2 * cert.S1 - cert.r) * dvAll N W cert d af bq i0 i1 i2 x j| ≤
      (emOf N S B W A2 hs cert i0 i1 i2 : ℝ) +
        ∑ q ∈ Finset.range cert.ss.length, ((cert.ss.getD q sspec0).gath.length : ℝ) * (err q : ℝ)) ∧
    |evR (ptF N S W cert Fq i0 i1 i2 R RT 0) x - 2 ^ (2 * cert.S1 - cert.r) * dv0 N W cert d af hf bq i0 i1 i2 x| ≤
      (emOf N S B W A2 hs cert i0 i1 i2 : ℝ) + ∑ q ∈ Finset.range cert.ss.length, (err q : ℝ) := by
  have hd := H.hd
  subst hd
  have hpar := H.par
  have hem := em_bounds H i0 i1 i2 h0 h1 h2
  constructor
  · have hnd : cert.es.length = (dlens cert).sum := by
      have h := H.pok.tot
      have h' := dlens_sum cert
      omega
    rw [hnd, sum_tile (dlens cert), dlens_length, Finset.sum_range_add]
    refine add_le_add ?_ ?_
    · -- the moment blocks
      refine le_trans ?_ hem.1
      rw [hpar.ms]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hkd : k < cert.d := Finset.mem_range.mp hk
      have hkm : k < cert.ms.length := by rw [hpar.ms]; exact hkd
      rw [dlens_getD_m cert k hkm]
      calc _ ≤ ∑ _e ∈ Finset.range (cert.ms.getD k mspec0).gath.length, (4 * (cert.g : ℝ) + mwsum k i0 i1 i2 *
              ((mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) / 2 ^ (4 * S)) / 2 ^ cert.r) := by
            refine Finset.sum_le_sum (fun e he => ?_)
            have he' := Finset.mem_range.mp he
            have e1 : offL (dlens cert) k + e + 1 = 1 + mOff cert.ms k + e := by
              rw [dlens_off_m cert k hkm.le]; ring
            have e2 : dvAll N W cert cert.d af bq i0 i1 i2 x (offL (dlens cert) k + e) =
                dvM N W cert cert.d af i0 i1 i2 x k e :=
              (tile_at 0 (dlens cert) _ k e (by rw [dlens_length]; omega)
                (by rw [dlens_getD_m cert k hkm]; exact he')).trans (if_pos hkm)
            rw [e1, e2]
            unfold dvM
            rw [dif_pos hkd]
            exact row_mom H i0 i1 i2 h0 h1 h2 R RT ⟨k, hkd⟩ e he' x hx
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · -- the scalar blocks
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hq' := Finset.mem_range.mp hq
      rw [dlens_getD_s cert q hq']
      calc _ ≤ ∑ _e ∈ Finset.range (cert.ss.getD q sspec0).gath.length, (err q : ℝ) := by
            refine Finset.sum_le_sum (fun e he => ?_)
            have he' := Finset.mem_range.mp he
            have e1 : offL (dlens cert) (cert.ms.length + q) + e + 1 = nMom cert.ms + sOff cert.ss q + e := by
              have := dlens_off_s cert q
              omega
            have e2 : dvAll N W cert cert.d af bq i0 i1 i2 x (offL (dlens cert) (cert.ms.length + q) + e) =
                dvS N W cert cert.d af bq i0 i1 i2 x q e := by
              refine (tile_at 0 (dlens cert) _ (cert.ms.length + q) e (by rw [dlens_length]; omega)
                (by rw [dlens_getD_s cert q hq']; exact he')).trans ?_
              show (if cert.ms.length + q < cert.ms.length then _ else
                dvS N W cert cert.d af bq i0 i1 i2 x (cert.ms.length + q - cert.ms.length) e) = _
              rw [if_neg (by omega), Nat.add_sub_cancel_left]
            rw [e1, e2, row_scal_block H i0 i1 i2 R RT q e hq' he']
            exact (hRe q hq').dir x hx e he'
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · -- the block `0`
    have hz := row_zero H i0 i1 i2 h0 h1 h2 R RT x hx
      (fun q => 1536 * sVal W (N + 1) cert.cb cert.S1 (cert.ss.getD q sspec0) cert.d (bq q) (af x) x
        ![(((i0 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8]
        (dirT (scalarBlockDimension (bq q) cert.d) ((cert.ss.getD q sspec0).n - 1)))
      (fun q => (err q : ℝ)) (fun q hq => (hRe q hq).t0 x hx)
    rw [Fin.sum_univ_eq_sum_range (fun k => mwsum k i0 i1 i2 *
      ((mpe S (pMB N S B W cert A2 k).eps (pMB N S B W cert A2 k).sphi : ℝ) / 2 ^ (4 * S))) cert.d] at hz
    have h2' := hem.2
    unfold dv0
    refine le_trans hz ?_
    have e : ∀ iu : ℕ, hErr (targetSc ((iu : ℤ) - 8) (2 * cert.S1 - (S + 6 * cert.d)) (2 * cert.d) (2 * cert.d) 1
        (scI ((iu : ℤ) - 8))) hs = hErr (tscI S cert iu) hs := fun _ => rfl
    rw [e i0, e i1, e i2]
    linarith

variable {bq : ℕ → ScalarBlockName} {Fam : ℕ → Fam2} (hLay : LayAll N S B W A2 cert d bq Fam)

include H hLay in
/-- **The row of a point of the system**, with the real statements for the differences with the origin. -/
theorem sys_row (npt l : ℕ) (hl : l < npt) (i0 i1 i2 : ℕ) (hrb : cert.rbB < 2 ^ (W - 2)) (heB : cert.eB < 2 ^ W)
    (horb : (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.2.2.1 ≤ cert.rbB)
    (hfl : (pointFin (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).1
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.1 (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.2.1
      (W * cert.g * (cert.es.length + 1)) (W * cert.nC * npt) (W * cert.nC)
      (2 ^ (W * ((cert.es.length + 1) * cert.g + 2 * cert.nC * npt + 1))) cert.eB cert.rbB
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) i0 i1 i2) l).2 = true) :
    ∃ (Δ : ℕ → Polynomial ℤ) (eM eR : ℕ),
      SysRow W cert.g (2 * (N + 1) - 1) cert.es.length npt cert.nC
        (W * ((cert.es.length + 1) * cert.g + 2 * cert.nC * npt + 1)) cert.rbB cert.eB l
        (pointFin (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).1
          (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.1
          (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.2.1
          (W * cert.g * (cert.es.length + 1)) (W * cert.nC * npt) (W * cert.nC)
          (2 ^ (W * ((cert.es.length + 1) * cert.g + 2 * cert.nC * npt + 1))) cert.eB cert.rbB
          (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) i0 i1 i2) l).1 Δ eM eR ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (∑ j ∈ Finset.range cert.es.length, |evR (Δ (j + 1)) x - 2 ^ (2 * cert.S1 - cert.r) *
          (dvAll N W cert d af bq i0 i1 i2 x j - dvAll N W cert d af bq 8 8 8 x j)| ≤ (eM : ℝ)) ∧
        |evR (Δ 0) x - 2 ^ (2 * cert.S1 - cert.r) *
          (dv0 N W cert d af hf bq i0 i1 i2 x - dv0 N W cert d af hf bq 8 8 8 x)| ≤ (eR : ℝ) := by
  have hpar := H.par
  have hd9 : cert.d ≤ 9 := by rw [H.hd]; exact H.d9
  have hd1 : 1 ≤ cert.d := by rw [H.hd]; have := H.d6; omega
  -- the flags
  have hfl' : (Nat.ble (Nat.add (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) i0 i1 i2).2.1
        (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.1) cert.eB &&
      Nat.ble (Nat.add (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) i0 i1 i2).2.2.1
        (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.2.1) cert.eB &&
      Nat.ble (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) i0 i1 i2).2.2.2.1 cert.rbB &&
      (inCube (8 + cert.cube) i0 && inCube (8 + cert.cube) i1 && inCube (8 + cert.cube) i2)) = true := hfl
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hfl'
  have h0 : i0 ≤ 8 + cert.cube := (ble_true_iff _ _).mp hfl'.2.1.1
  have h1 : i1 ≤ 8 + cert.cube := (ble_true_iff _ _).mp hfl'.2.1.2
  have h2 : i2 ≤ 8 + cert.cube := (ble_true_iff _ _).mp hfl'.2.2
  have h10 := hpar.c10
  have ho : 8 ≤ 8 + cert.cube := Nat.le_add_right 8 _
  obtain ⟨R, RT, hR, hRz⟩ := scal_exists H hLay i0 i1 i2 h0 h1 h2
  obtain ⟨Ro, RTo, hRo, hRoz⟩ := scal_exists H hLay 8 8 8 ho ho ho
  have hri := row_int H.pok hd9 hd1 H.r2 Fq H.Fd H.Fv H.Fn i0 i1 i2 h0 h1 h2 (mkPt i0 i1 i2) R RT
    (fun q hq => (hR q hq).1) hRz
  have hro := row_int H.pok hd9 hd1 H.r2 Fq H.Fd H.Fv H.Fn 8 8 8 ho ho ho
    (mkPt 8 8 8) Ro RTo (fun q hq => (hRo q hq).1) hRoz
  have hei := pointRowPt_errs (N := N) (S := S) (B := B) (W := W) A2 hs cert i0 i1 i2 (by omega) (by omega) (by omega) (mkPt i0 i1 i2)
  have heo := pointRowPt_errs (N := N) (S := S) (B := B) (W := W) A2 hs cert 8 8 8 (by norm_num) (by norm_num)
    (by norm_num) (mkPt 8 8 8)
  rw [← pointRow_pt] at hri hro hei heo
  have hsys := pointFin_spec (W := W) (g := cert.g) (g0 := 2 * (N + 1) - 1) (nd := cert.es.length) (npt := npt)
    (nC := cert.nC) (by have := hpar.w66; omega) (by have := H.g2; omega) hpar.nC
    (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) i0 i1 i2) (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8)
    _ _ hri.1 hro.1 hri.2 hro.2 cert.rbB cert.eB hrb heB horb l hl hfl
  refine ⟨_, _, _, hsys, fun x hx => ?_⟩
  obtain ⟨a1, a2⟩ := row_real H bq i0 i1 i2 h0 h1 h2 R RT
    (fun q => (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) (mkPt i0 i1 i2)).2.2) (fun q hq => (hR q hq).2) x hx
  obtain ⟨b1, b2⟩ := row_real H bq 8 8 8 (by norm_num) (by norm_num) (by norm_num) Ro RTo
    (fun q => (evalS (mkShp W cert.g cert.r) (pSB N S B W cert A2 q) (mkPt 8 8 8)).2.2) (fun q hq => (hRo q hq).2) x hx
  constructor
  · calc _ ≤ ∑ j ∈ Finset.range cert.es.length,
          (|evR (ptF N S W cert Fq i0 i1 i2 R RT (j + 1)) x -
              2 ^ (2 * cert.S1 - cert.r) * dvAll N W cert d af bq i0 i1 i2 x j| +
            |evR (ptF N S W cert Fq 8 8 8 Ro RTo (j + 1)) x -
              2 ^ (2 * cert.S1 - cert.r) * dvAll N W cert d af bq 8 8 8 x j|) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have e : evR (ptF N S W cert Fq i0 i1 i2 R RT (j + 1) - ptF N S W cert Fq 8 8 8 Ro RTo (j + 1)) x -
                2 ^ (2 * cert.S1 - cert.r) * (dvAll N W cert d af bq i0 i1 i2 x j - dvAll N W cert d af bq 8 8 8 x j) =
              (evR (ptF N S W cert Fq i0 i1 i2 R RT (j + 1)) x -
                2 ^ (2 * cert.S1 - cert.r) * dvAll N W cert d af bq i0 i1 i2 x j) -
              (evR (ptF N S W cert Fq 8 8 8 Ro RTo (j + 1)) x -
                2 ^ (2 * cert.S1 - cert.r) * dvAll N W cert d af bq 8 8 8 x j) := by
            rw [evR_sub]; ring
          exact le_of_eq_of_le (congrArg abs e) (abs_sub _ _)
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := by
          rw [hei.1, heo.1]
          push_cast
          linarith
  · have e : evR (ptF N S W cert Fq i0 i1 i2 R RT 0 - ptF N S W cert Fq 8 8 8 Ro RTo 0) x -
          2 ^ (2 * cert.S1 - cert.r) * (dv0 N W cert d af hf bq i0 i1 i2 x - dv0 N W cert d af hf bq 8 8 8 x) =
        (evR (ptF N S W cert Fq i0 i1 i2 R RT 0) x - 2 ^ (2 * cert.S1 - cert.r) * dv0 N W cert d af hf bq i0 i1 i2 x) -
        (evR (ptF N S W cert Fq 8 8 8 Ro RTo 0) x - 2 ^ (2 * cert.S1 - cert.r) * dv0 N W cert d af hf bq 8 8 8 x) := by
      rw [evR_sub]; ring
    refine le_trans (le_of_eq_of_le (congrArg abs e) (abs_sub _ _)) ?_
    rw [hei.2, heo.2]
    push_cast
    linarith

end hyp

end Direct8.V2
end
end

-- ===================== Direct8.V2.LayG =====================
section


/-!
# Version 2: the scalar blocks of the certificate are the scalar blocks of the Lean proof

`layAll_of_layoutOk`: from the layout check (`layoutOk`), names `bq q` of the scalar blocks of the certificate
with `LayAll`; the names are different, and every scalar block of the Lean proof is one of them or has the
dimension `0`. `qb` is the inverse map.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson

set_option maxRecDepth 100000

/-- the scalar block with the index `i` -/
def bOf : ℕ → ScalarBlockName
  | 0 => .m0Plus
  | 1 => .m0Sign
  | 2 => .m0Standard
  | 3 => .m1Even
  | 4 => .m1Odd
  | 5 => .mdetPlus
  | 6 => .mdetSign
  | _ => .mdetStandard

theorem bIdx_bOf (i : ℕ) (hi : i < 8) : bIdx (bOf i) = i := by
  interval_cases i <;> rfl

theorem bOf_bIdx (b : ScalarBlockName) : bOf (bIdx b) = b := by cases b <;> rfl

theorem bIdx_lt (b : ScalarBlockName) : bIdx b < 8 := by cases b <;> decide

/-- the loop of the layout check: the indices of the blocks -/
theorem layGo_spec (d : ℕ) (fams : List Fam2) : ∀ (n bi : ℕ) (ss : List SSpec), layGo d fams n bi ss = true →
    ∃ bqi : ℕ → ℕ, (∀ q, q < ss.length → bi ≤ bqi q ∧ bqi q < bi + n ∧
        layOne (bqi q) (freeTab d (bqi q)) (ss.getD q sspec0)
          (fams.getD (ss.getD q sspec0).fam ⟨false, [], [], []⟩) = true) ∧
      (∀ q q', q < q' → q' < ss.length → bqi q < bqi q') ∧
      (∀ b, bi ≤ b → b < bi + n → (∃ q, q < ss.length ∧ bqi q = b) ∨ freeTab d b = [])
  | 0, bi, ss, h => by
    have hss : ss = [] := by
      cases ss with
      | nil => rfl
      | cons a as => exact absurd h (by simp [layGo])
    subst hss
    exact ⟨fun _ => 0, fun q hq => by simp at hq, fun q q' _ hq' => by simp at hq', fun b h1 h2 => by omega⟩
  | n + 1, bi, ss, h => by
    cases hft : freeTab d bi with
    | nil =>
      have h' : layGo d fams n (bi + 1) ss = true := by
        rw [layGo, hft] at h
        exact h
      obtain ⟨bqi, h1, h2, h3⟩ := layGo_spec d fams n (bi + 1) ss h'
      refine ⟨bqi, fun q hq => ⟨by have := (h1 q hq).1; omega, by have := (h1 q hq).2.1; omega, (h1 q hq).2.2⟩, h2,
        fun b hb1 hb2 => ?_⟩
      by_cases hb : b = bi
      · right
        rw [hb]
        exact hft
      · exact h3 b (by omega) (by omega)
    | cons f fr =>
      cases ss with
      | nil =>
        rw [layGo, hft] at h
        exact absurd h (by simp)
      | cons Sp rest =>
        have h' : (layOne bi (f :: fr) Sp (fams.getD Sp.fam ⟨false, [], [], []⟩) &&
            layGo d fams n (bi + 1) rest) = true := by
          rw [layGo, hft] at h
          exact h
        rw [Bool.and_eq_true] at h'
        obtain ⟨bqi, h1, h2, h3⟩ := layGo_spec d fams n (bi + 1) rest h'.2
        refine ⟨fun q => match q with
          | 0 => bi
          | q + 1 => bqi q, ?_, ?_, ?_⟩
        · intro q hq
          cases q with
          | zero =>
            show bi ≤ bi ∧ bi < bi + (n + 1) ∧
              layOne bi (freeTab d bi) Sp (fams.getD Sp.fam ⟨false, [], [], []⟩) = true
            refine ⟨le_rfl, by omega, ?_⟩
            rw [hft]
            exact h'.1
          | succ q =>
            have hq' : q < rest.length := by simpa using hq
            show bi ≤ bqi q ∧ bqi q < bi + (n + 1) ∧
              layOne (bqi q) (freeTab d (bqi q)) (rest.getD q sspec0)
                (fams.getD (rest.getD q sspec0).fam ⟨false, [], [], []⟩) = true
            exact ⟨by have := (h1 q hq').1; omega, by have := (h1 q hq').2.1; omega, (h1 q hq').2.2⟩
        · intro q q' hqq hq'
          cases q' with
          | zero => omega
          | succ q' =>
            have hq'' : q' < rest.length := by simpa using hq'
            cases q with
            | zero =>
              show bi < bqi q'
              have := (h1 q' hq'').1
              omega
            | succ q => exact h2 q q' (by omega) hq''
        · intro b hb1 hb2
          by_cases hb : b = bi
          · left
            exact ⟨0, by simp, hb.symm⟩
          · rcases h3 b (by omega) (by omega) with ⟨q, hq, hqb⟩ | h0
            · left
              exact ⟨q + 1, by simpa using hq, hqb⟩
            · right
              exact h0

theorem pivB_ne_nil (b : ScalarBlockName) : pivB b ≠ [] := by
  cases b <;> simp [pivB, Layout.famTags_0, Layout.famTags_1, Layout.famTags_2, Layout.famTags_3, Layout.famTags_4]

variable {N S B W : ℕ}

/-- **The scalar blocks of the certificate.** -/
theorem layAll_of_layoutOk (A2 : TM) (cert : Cert2) (d : ℕ) (hd : cert.d = d) (hd' : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9)
    (h : layoutOk cert = true) :
    ∃ (bq : ℕ → ScalarBlockName) (qb : ScalarBlockName → ℕ),
      LayAll N S B W A2 cert d bq (fun q => cert.fams.getD (cert.ss.getD q sspec0).fam ⟨false, [], [], []⟩) ∧
      (∀ q, q < cert.ss.length → qb (bq q) = q) ∧
      (∀ b, (qb b < cert.ss.length ∧ bq (qb b) = b) ∨ (cert.ss.length ≤ qb b ∧ scalarBlockDimension b d = 0)) := by
  subst hd
  obtain ⟨bqi, h1, h2, h3⟩ := layGo_spec cert.d cert.fams 8 0 cert.ss h
  have hinj : ∀ q q', q < cert.ss.length → q' < cert.ss.length → bqi q = bqi q' → q = q' := by
    intro q q' hq hq' he
    rcases Nat.lt_trichotomy q q' with hl | hl | hl
    · have := h2 q q' hl hq'
      omega
    · exact hl
    · have := h2 q' q hl hq
      omega
  classical
  refine ⟨fun q => bOf (bqi q),
    fun b => if hb : ∃ q, q < cert.ss.length ∧ bqi q = bIdx b then Classical.choose hb else cert.ss.length, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨_, hlt, hlay⟩ := h1 q hq
    have hlt' : bqi q < 8 := by omega
    have hL : LayB cert.d (bOf (bqi q)) (cert.ss.getD q sspec0)
        (cert.fams.getD (cert.ss.getD q sspec0).fam ⟨false, [], [], []⟩) := by
      refine layOne_spec cert.d hd' _ _ _ ?_
      rw [bIdx_bOf _ hlt']
      exact hlay
    refine ⟨hL, ?_⟩
    have hfam : (cert.ss.getD q sspec0).fam < cert.fams.length := by
      by_contra hc
      have h0 := hL.ftags
      rw [List.getD_eq_default _ _ (by omega)] at h0
      exact pivB_ne_nil _ h0.symm
    exact getD_map' _ cert.fams _ ⟨false, [], [], []⟩ _ hfam
  · intro q hq
    have hlt' : bqi q < 8 := by have := (h1 q hq).2.1; omega
    have hex : ∃ q', q' < cert.ss.length ∧ bqi q' = bIdx (bOf (bqi q)) := ⟨q, hq, (bIdx_bOf _ hlt').symm⟩
    show (if hb : ∃ q', q' < cert.ss.length ∧ bqi q' = bIdx (bOf (bqi q)) then Classical.choose hb
      else cert.ss.length) = q
    rw [dif_pos hex]
    have hc := Classical.choose_spec hex
    exact hinj _ _ hc.1 hq (hc.2.trans (bIdx_bOf _ hlt'))
  · intro b
    show ((if hb : ∃ q, q < cert.ss.length ∧ bqi q = bIdx b then Classical.choose hb else cert.ss.length) <
        cert.ss.length ∧ bOf (bqi (if hb : ∃ q, q < cert.ss.length ∧ bqi q = bIdx b then Classical.choose hb
          else cert.ss.length)) = b) ∨
      (cert.ss.length ≤ (if hb : ∃ q, q < cert.ss.length ∧ bqi q = bIdx b then Classical.choose hb
          else cert.ss.length) ∧ scalarBlockDimension b cert.d = 0)
    by_cases hex : ∃ q, q < cert.ss.length ∧ bqi q = bIdx b
    · left
      rw [dif_pos hex]
      have hc := Classical.choose_spec hex
      exact ⟨hc.1, by rw [hc.2, bOf_bIdx]⟩
    · right
      rw [dif_neg hex]
      refine ⟨le_rfl, ?_⟩
      rcases h3 (bIdx b) (Nat.zero_le _) (by have := bIdx_lt b; omega) with hq | h0
      · exact absurd hq hex
      · rw [dim_eq, freeL_tab cert.d hd' b, h0]
        rfl

end Direct8.V2
end
end

-- ===================== Direct8.V2.Bits =====================
section


/-!
# Version 2: numbers with slots, masks of slots

`numW W n a`: the number with the digits `a t` in the slots `t < n` of `W` bits.

* `numW_land`: the mask of a set of slots selects the digits of these slots;
* `numW_shl`, `numW_shr`: shifts by one slot; `numW_div`: by `k` slots;
* `numW_mod`: the sum of the digits by casting out `2^W - 1`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8

/-- the number with the digits `a t` in the slots `t < n` -/
def numW (W n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ t ∈ Finset.range n, a t * 2 ^ (W * t)

theorem numW_zero (W : ℕ) (a : ℕ → ℕ) : numW W 0 a = 0 := by simp [numW]

theorem numW_succ (W n : ℕ) (a : ℕ → ℕ) : numW W (n + 1) a = a 0 + 2 ^ W * numW W n (fun t => a (t + 1)) := by
  unfold numW
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [Nat.mul_zero, pow_zero, mul_one]
  congr 1
  exact Finset.sum_congr rfl (fun t _ => by rw [Nat.mul_succ, pow_add]; ring)

theorem numW_congr {W n : ℕ} {a b : ℕ → ℕ} (h : ∀ t, t < n → a t = b t) : numW W n a = numW W n b :=
  Finset.sum_congr rfl (fun t ht => by rw [h t (Finset.mem_range.mp ht)])

theorem numW_add (W n : ℕ) (a b : ℕ → ℕ) : numW W n (fun t => a t + b t) = numW W n a + numW W n b := by
  unfold numW
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun t _ => by ring)

theorem numW_le {W n : ℕ} {a b : ℕ → ℕ} (h : ∀ t, t < n → a t ≤ b t) : numW W n a ≤ numW W n b :=
  Finset.sum_le_sum (fun t ht => Nat.mul_le_mul_right _ (h t (Finset.mem_range.mp ht)))

theorem numW_sub (W n : ℕ) (a b : ℕ → ℕ) (h : ∀ t, t < n → b t ≤ a t) :
    numW W n (fun t => a t - b t) = numW W n a - numW W n b := by
  have h1 : numW W n a = numW W n (fun t => (a t - b t) + b t) :=
    numW_congr (fun t ht => by have := h t ht; omega)
  rw [h1, numW_add]
  omega

theorem numW_lt {W : ℕ} : ∀ (n : ℕ) (a : ℕ → ℕ), (∀ t, t < n → a t < 2 ^ W) → numW W n a < 2 ^ (W * n)
  | 0, a, _ => by simp [numW]
  | n + 1, a, h => by
    rw [numW_succ, Nat.mul_succ, pow_add]
    have h1 := numW_lt n (fun t => a (t + 1)) (fun t ht => h (t + 1) (by omega))
    have h2 := h 0 (by omega)
    have h3 : 2 ^ W * (numW W n (fun t => a (t + 1)) + 1) ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_comm (2 ^ (W * n))]
    nlinarith

/-- the zero extension -/
theorem numW_ext (W : ℕ) {n n' : ℕ} (h : n ≤ n') (a : ℕ → ℕ) (hz : ∀ t, n ≤ t → t < n' → a t = 0) :
    numW W n' a = numW W n a := by
  unfold numW
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range m, a (n + x) * 2 ^ (W * (n + x)) = 0 :=
    Finset.sum_eq_zero (fun x hx => by
      rw [hz (n + x) (by omega) (by have := Finset.mem_range.mp hx; omega), zero_mul])
  rw [this, add_zero]

/-! ## Bits -/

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

/-- **The mask of a set of slots selects the digits of these slots.** -/
theorem numW_land {W : ℕ} : ∀ (n : ℕ) (a : ℕ → ℕ) (sel : ℕ → Prop) [DecidablePred sel], (∀ t, t < n → a t < 2 ^ W) →
    numW W n a &&& numW W n (fun t => if sel t then 2 ^ W - 1 else 0) = numW W n (fun t => if sel t then a t else 0)
  | 0, a, sel, _, _ => by simp [numW]
  | n + 1, a, sel, inst, h => by
    rw [numW_succ, numW_succ, numW_succ]
    have h0 := h 0 (by omega)
    have hm : (if sel 0 then 2 ^ W - 1 else 0) < 2 ^ W := by
      have := Nat.two_pow_pos W
      split_ifs <;> omega
    rw [land_split _ _ _ _ h0 hm]
    have ih := numW_land n (fun t => a (t + 1)) (fun t => sel (t + 1)) (fun t ht => h (t + 1) (by omega))
    rw [ih]
    congr 1
    by_cases hs : sel 0
    · rw [if_pos hs, if_pos hs, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h0]
    · rw [if_neg hs, if_neg hs]
      simp

/-! ## Shifts -/

theorem numW_shl (W n : ℕ) (a : ℕ → ℕ) :
    numW W n a <<< W = numW W (n + 1) (fun t => if t = 0 then 0 else a (t - 1)) := by
  rw [numW_succ, Nat.shiftLeft_eq, if_pos rfl, Nat.zero_add, Nat.mul_comm]
  congr 1

theorem numW_shr (W n : ℕ) (a : ℕ → ℕ) (h0 : a 0 < 2 ^ W) :
    numW W (n + 1) a >>> W = numW W n (fun t => a (t + 1)) := by
  rw [numW_succ, Nat.shiftRight_eq_div_pow, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos W),
    Nat.div_eq_of_lt h0, Nat.add_zero]

/-- the digits `k, k + 1, …` -/
theorem numW_div {W : ℕ} : ∀ (k n : ℕ) (a : ℕ → ℕ), (∀ t, t < k → a t < 2 ^ W) →
    numW W (k + n) a / 2 ^ (W * k) = numW W n (fun t => a (k + t))
  | 0, n, a, _ => by simp
  | k + 1, n, a, h => by
    rw [show k + 1 + n = (k + n) + 1 by ring, numW_succ, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (W * k)),
      ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos W),
      Nat.div_eq_of_lt (h 0 (by omega)), Nat.add_zero,
      numW_div k n (fun t => a (t + 1)) (fun t ht => h (t + 1) (by omega))]
    exact numW_congr (fun t _ => by rw [show k + t + 1 = k + 1 + t by ring])

/-! ## The sum of the digits -/

theorem numW_ofDigits (W n : ℕ) (a : ℕ → ℕ) : Nat.ofDigits (2 ^ W) ((List.range n).map a) = numW W n a := by
  rw [ofDigits_range]
  exact Finset.sum_congr rfl (fun t _ => by rw [← pow_mul])

theorem numW_mod {W : ℕ} (hW : 2 ≤ W) (n : ℕ) (a : ℕ → ℕ) (hs : ∑ t ∈ Finset.range n, a t < 2 ^ W - 1) :
    numW W n a % (2 ^ W - 1) = ∑ t ∈ Finset.range n, a t := by
  rw [← numW_ofDigits]
  exact ofDigits_sum_mod hW n a hs

/-- the sum of the digits of a set of slots (`dsum` with the mask of the slots) -/
theorem dsum_sel {W : ℕ} (hW : 2 ≤ W) (n : ℕ) (a : ℕ → ℕ) (sel : ℕ → Prop) [DecidablePred sel]
    (ha : ∀ t, t < n → a t < 2 ^ W) (hs : ∑ t ∈ Finset.range n, (if sel t then a t else 0) < 2 ^ W - 1) :
    dsum (2 ^ W - 1) (numW W n a) (numW W n (fun t => if sel t then 2 ^ W - 1 else 0)) =
      ∑ t ∈ Finset.range n, (if sel t then a t else 0) := by
  show Nat.mod (Nat.land _ _) _ = _
  have := numW_land n a sel ha
  show (numW W n a &&& numW W n (fun t => if sel t then 2 ^ W - 1 else 0)) % (2 ^ W - 1) = _
  rw [this]
  exact numW_mod hW n _ hs

end Direct8.V2
end
end

-- ===================== Direct8.V2.ChebB =====================
section


/-!
# Version 2, stage C: the Horner scheme of the Chebyshev coefficients on packed rows

A row with `nb` blocks of `g` slots; `chebStep` does one step of the scheme on all blocks at once
(`chebStep_num`), `chebCoef` takes the coefficient `k` of all blocks (`chebCoef_num`), and `cheb` computes the
slots `aS g` (`cheb_num`), which are in every block the coefficients `chT` of `ChebA` (`aS_block`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8

set_option maxRecDepth 100000

/-- one step of the Horner scheme on the slots of all blocks -/
def stepG (g : ℕ) (a c : ℕ → ℕ) (t : ℕ) : ℕ :=
  (if t % g = 0 then c (t / g) else a (t - 1) * (if t % g = 1 then 2 else 1)) +
    (if (t + 1) % g = 0 then 0 else a (t + 1))

/-- the slots after `m` steps for the coefficients `x` -/
def aS (g : ℕ) (x : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | m + 1 => stepG g (aS g x m) (fun b => x (g * b + (g - 1 - m)) * 2 ^ m)

/-! ## Residues of the slot indices -/

theorem blk_mod {g : ℕ} (b j : ℕ) (hj : j < g) : (g * b + j) % g = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem blk_div {g : ℕ} (b j : ℕ) (hj : j < g) : (g * b + j) / g = b := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]

theorem pred_mod {g t : ℕ} (ht : t % g ≠ 0) : (t - 1) % g = t % g - 1 := by
  rcases Nat.eq_zero_or_pos g with h | hg
  · subst h; simp
  have h1 := Nat.div_add_mod t g
  have h2 := Nat.mod_lt t hg
  have e : t - 1 = g * (t / g) + (t % g - 1) := by omega
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem succ_mod_zero {g t : ℕ} (hg : 0 < g) : (t + 1) % g = 0 ↔ t % g = g - 1 := by
  have h1 := Nat.div_add_mod t g
  have h2 := Nat.mod_lt t hg
  constructor
  · intro h
    by_contra hne
    have e : t + 1 = g * (t / g) + (t % g + 1) := by omega
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro h
    have e : t + 1 = g * (t / g + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.mul_mod_right]

/-! ## The mask of the slots `0` of the blocks -/

theorem m0_eq {W g : ℕ} (hW : 0 < W) (hg : 0 < g) (nb : ℕ) :
    (2 ^ W - 1) * ones (W * g) nb = numW W (g * nb) (fun t => if t % g = 0 then 2 ^ W - 1 else 0) := by
  unfold numW
  rw [ones_sum (Nat.mul_pos hW hg) nb, sum_range_mul g, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single 0]
  · beta_reduce
    simp only [Nat.add_zero, Nat.mul_mod_right, if_true]
    rw [← pow_mul, Nat.mul_assoc]
  · intro j hj hj0
    beta_reduce
    rw [blk_mod b j (Finset.mem_range.mp hj), if_neg hj0, Nat.zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr hg) h

/-- a number with entries only in the slots `0` of the blocks -/
theorem numW_blocks0 {W g : ℕ} (hg : 0 < g) (nb : ℕ) (c : ℕ → ℕ) :
    numW W (g * nb) (fun t => if t % g = 0 then c (t / g) else 0) = ∑ b ∈ Finset.range nb, c b * 2 ^ (W * (g * b)) := by
  unfold numW
  rw [sum_range_mul g]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single 0]
  · beta_reduce
    simp only [Nat.add_zero, Nat.mul_mod_right, if_true]
    rw [Nat.mul_div_cancel_left _ hg]
  · intro j hj hj0
    beta_reduce
    rw [blk_mod b j (Finset.mem_range.mp hj), if_neg hj0, Nat.zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr hg) h

/-! ## One step -/

/-- **One step of the scheme on a packed row.** -/
theorem chebStep_num {W g nb : ℕ} (hg : 2 ≤ g) (hW : 0 < W) (a c : ℕ → ℕ) (ha : ∀ t, t < g * nb → a t < 2 ^ W)
    (hinv : ∀ t, t < g * nb → (t + 1) % g = 0 → a t = 0) :
    chebStep W ((2 ^ W - 1) * ones (W * g) nb) (numW W (g * nb) a)
        (numW W (g * nb) (fun t => if t % g = 0 then c (t / g) else 0)) =
      numW W (g * nb) (stepG g a c) := by
  rcases Nat.eq_zero_or_pos nb with rfl | hnb
  · simp [chebStep, numW]
  have hg0 : 0 < g := by omega
  obtain ⟨n', hn'⟩ : ∃ n', g * nb = n' + 1 := ⟨g * nb - 1, by have := Nat.mul_pos hg0 hnb; omega⟩
  have hland := numW_land (g * nb) a (fun t => t % g = 0) ha
  rw [← m0_eq hW hg0 nb] at hland
  show Nat.add (Nat.add (Nat.shiftLeft (Nat.add (numW W (g * nb) a)
      (Nat.land (numW W (g * nb) a) ((2 ^ W - 1) * ones (W * g) nb))) W)
    (Nat.shiftRight (Nat.sub (numW W (g * nb) a) (Nat.land (numW W (g * nb) a) ((2 ^ W - 1) * ones (W * g) nb))) W)) _ = _
  have hl : Nat.land (numW W (g * nb) a) ((2 ^ W - 1) * ones (W * g) nb) =
      numW W (g * nb) (fun t => if t % g = 0 then a t else 0) := hland
  rw [hl]
  -- the sum, shifted up
  have e1 : Nat.shiftLeft (Nat.add (numW W (g * nb) a) (numW W (g * nb) (fun t => if t % g = 0 then a t else 0))) W =
      numW W (g * nb) (fun t => if t = 0 then 0 else a (t - 1) + (if (t - 1) % g = 0 then a (t - 1) else 0)) := by
    show (numW W (g * nb) a + numW W (g * nb) (fun t => if t % g = 0 then a t else 0)) <<< W = _
    rw [← numW_add, numW_shl]
    refine numW_ext W (Nat.le_succ _) _ (fun t h1 h2 => ?_)
    have ht : t = g * nb := by omega
    have hz : a (t - 1) = 0 := hinv (t - 1) (by omega) (by
      rw [show t - 1 + 1 = g * nb by omega, Nat.mul_mod_right])
    rw [if_neg (by omega), hz]
    simp
  -- the difference, shifted down
  have e2 : Nat.shiftRight (Nat.sub (numW W (g * nb) a) (numW W (g * nb) (fun t => if t % g = 0 then a t else 0))) W =
      numW W (g * nb) (fun t => if (t + 1) % g = 0 then 0 else a (t + 1)) := by
    show (numW W (g * nb) a - numW W (g * nb) (fun t => if t % g = 0 then a t else 0)) >>> W = _
    rw [← numW_sub W _ a _ (fun t _ => by split_ifs <;> omega)]
    have h1 : numW W (g * nb) (fun t => a t - (if t % g = 0 then a t else 0)) =
        numW W (n' + 1) (fun t => if t % g = 0 then 0 else a t) := by
      rw [hn']
      exact numW_congr (fun t _ => by split_ifs <;> omega)
    rw [h1, numW_shr W n' _ (by simp)]
    beta_reduce
    rw [hn']
    refine (numW_ext W (Nat.le_succ n') _ (fun t h1 h2 => ?_)).symm
    have ht : t + 1 = g * nb := by omega
    rw [if_pos (by rw [ht, Nat.mul_mod_right])]
  rw [e1, e2]
  show numW W (g * nb) _ + numW W (g * nb) _ + numW W (g * nb) _ = _
  rw [← numW_add, ← numW_add]
  refine numW_congr (fun t ht => ?_)
  unfold stepG
  by_cases h0 : t % g = 0
  · rw [if_pos h0, if_pos h0]
    by_cases ht0 : t = 0
    · rw [if_pos ht0]; ring
    · rw [if_neg ht0]
      have hz : a (t - 1) = 0 := hinv (t - 1) (by omega) (by rw [show t - 1 + 1 = t by omega]; exact h0)
      rw [hz]
      simp
      ring
  · have ht0 : t ≠ 0 := by
      intro h; subst h; simp at h0
    have hp := pred_mod h0
    rw [if_neg ht0, if_neg h0, if_neg h0]
    by_cases h1 : t % g = 1
    · rw [if_pos (by rw [hp, h1]), if_pos h1]; ring
    · rw [if_neg (by rw [hp]; omega), if_neg h1]; ring

/-- **The coefficient `k` of all blocks.** -/
theorem chebCoef_num {W g nb : ℕ} (hg : 2 ≤ g) (hW : 0 < W) (x : ℕ → ℕ) (hx : ∀ t, t < g * nb → x t < 2 ^ W)
    (k : ℕ) (hk : k < g) :
    chebCoef W g ((2 ^ W - 1) * ones (W * g) nb) (numW W (g * nb) x) k =
      numW W (g * nb) (fun t => if t % g = 0 then (fun b => x (g * b + k) * 2 ^ (g - 1 - k)) (t / g) else 0) := by
  have hg0 : 0 < g := by omega
  rcases Nat.eq_zero_or_pos nb with rfl | hnb
  · simp [chebCoef, numW]
  have hkn : k ≤ g * nb := by
    have : g * 1 ≤ g * nb := Nat.mul_le_mul_left g hnb
    omega
  show Nat.shiftLeft (Nat.land (Nat.shiftRight (numW W (g * nb) x) (Nat.mul W k)) ((2 ^ W - 1) * ones (W * g) nb))
    (Nat.sub (Nat.sub g 1) k) = _
  have e1 : Nat.shiftRight (numW W (g * nb) x) (Nat.mul W k) =
      numW W (g * nb) (fun t => if t < g * nb - k then x (k + t) else 0) := by
    show numW W (g * nb) x >>> (W * k) = _
    rw [Nat.shiftRight_eq_div_pow]
    have h := numW_div (W := W) k (g * nb - k) x (fun t ht => hx t (by omega))
    rw [show k + (g * nb - k) = g * nb by omega] at h
    rw [h]
    symm
    rw [numW_ext W (n := g * nb - k) (n' := g * nb) (Nat.sub_le _ _) _ (fun t h1 _ => by rw [if_neg (by omega)])]
    exact numW_congr (fun t ht => by rw [if_pos ht])
  rw [e1]
  have hland := numW_land (g * nb) (fun t => if t < g * nb - k then x (k + t) else 0) (fun t => t % g = 0)
    (fun t ht => by
      show (if t < g * nb - k then x (k + t) else 0) < 2 ^ W
      split_ifs with h
      · exact hx _ (by omega)
      · exact Nat.two_pow_pos W)
  rw [← m0_eq hW hg0 nb] at hland
  have hl : Nat.land (numW W (g * nb) (fun t => if t < g * nb - k then x (k + t) else 0)) ((2 ^ W - 1) * ones (W * g) nb) =
      numW W (g * nb) (fun t => if t % g = 0 then (if t < g * nb - k then x (k + t) else 0) else 0) := hland
  rw [hl]
  show numW W (g * nb) _ <<< (g - 1 - k) = _
  rw [Nat.shiftLeft_eq]
  unfold numW
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have ht' := Finset.mem_range.mp ht
  beta_reduce
  by_cases h0 : t % g = 0
  · rw [if_pos h0, if_pos h0]
    -- `t` is the slot `0` of a block, so `t + g ≤ g nb`
    have hd := Nat.div_add_mod t g
    rw [h0, Nat.add_zero] at hd
    have hb : t / g < nb := by
      by_contra hcon
      have : g * nb ≤ g * (t / g) := Nat.mul_le_mul_left g (by omega)
      omega
    have hle : g * (t / g + 1) ≤ g * nb := Nat.mul_le_mul_left g hb
    rw [Nat.mul_add, Nat.mul_one] at hle
    rw [if_pos (by omega)]
    show x (k + t) * 2 ^ (W * t) * 2 ^ (g - 1 - k) = x (g * (t / g) + k) * 2 ^ (g - 1 - k) * 2 ^ (W * t)
    rw [hd, Nat.add_comm t k]
    ring
  · rw [if_neg h0, if_neg h0]
    simp

/-! ## The scheme -/

theorem chebGoR_eq (W g m0 X : ℕ) : ∀ (k A : ℕ), chebGoR W g m0 X k A = chebGo W g m0 X k A
  | 0, _ => rfl
  | k + 1, A => by
    show chebGoR W g m0 X k (chebStep W m0 A (chebCoef W g m0 X k)) = _
    rw [chebGoR_eq W g m0 X k]
    rfl

/-- the slots of the block `b` after `m` steps are the coefficients `chT` of the block -/
theorem aS_block {g : ℕ} (hg : 2 ≤ g) (x : ℕ → ℕ) (b : ℕ) : ∀ (m : ℕ), m ≤ g → ∀ j, j < g →
    ((aS g x m (g * b + j) : ℕ) : ℤ) = chT g (fun k => (x (g * b + k) : ℤ)) m j
  | 0, _, _, _ => by simp [aS, chT]
  | m + 1, hm, j, hj => by
    have ih := aS_block hg x b m (by omega)
    have hsupp := chT_supp g (fun k => (x (g * b + k) : ℤ)) m
    show ((stepG g (aS g x m) (fun b => x (g * b + (g - 1 - m)) * 2 ^ m) (g * b + j) : ℕ) : ℤ) =
      chS (chT g (fun k => (x (g * b + k) : ℤ)) m) ((x (g * b + (g - 1 - m)) : ℤ) * 2 ^ m) j
    have hchS : ∀ (p : ℕ → ℤ) (c : ℤ), chS p c j =
        (if j = 0 then c else p (j - 1) * (if j = 1 then 2 else 1)) + p (j + 1) := by
      intro p c
      unfold chS
      by_cases h0 : j = 0
      · rw [if_pos h0, if_pos h0]
        subst h0; rfl
      · by_cases h1 : j = 1
        · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]
          subst h1; ring
        · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]; ring
    rw [hchS]
    unfold stepG
    rw [blk_mod b j hj, blk_div b j hj]
    have hnext : (if (g * b + j + 1) % g = 0 then 0 else aS g x m (g * b + j + 1) : ℕ) =
        (if j + 1 = g then 0 else aS g x m (g * b + (j + 1))) := by
      by_cases hjg : j + 1 = g
      · rw [if_pos hjg, if_pos (by
          rw [show g * b + j + 1 = g * (b + 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_mod_right])]
      · rw [if_neg hjg, if_neg (by
          rw [show g * b + j + 1 = g * b + (j + 1) by ring, blk_mod b (j + 1) (by omega)]; omega)]
        rfl
    rw [hnext]
    push_cast
    congr 1
    · by_cases h0 : j = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0]
        have hjm := ih (j - 1) (by omega)
        rw [show g * b + (j - 1) = g * b + j - 1 by omega] at hjm
        rw [hjm]
    · by_cases hjg : j + 1 = g
      · rw [if_pos hjg, hsupp (j + 1) (by omega)]
      · rw [if_neg hjg, ih (j + 1) (by omega)]

/-- the slot of the last coefficient of a block is zero before the last step -/
theorem aS_last {g : ℕ} (hg : 2 ≤ g) (x : ℕ → ℕ) (m : ℕ) (hm : m < g) (t : ℕ) (ht : (t + 1) % g = 0) :
    aS g x m t = 0 := by
  have hg0 : 0 < g := by omega
  have h1 := (succ_mod_zero hg0).mp ht
  have hd := Nat.div_add_mod t g
  have hb := aS_block hg x (t / g) m (by omega) (g - 1) (by omega)
  rw [← h1, hd, chT_supp g _ m (t % g) (by omega)] at hb
  exact_mod_cast hb

/-- the size of the slots -/
theorem aS_le {g : ℕ} (hg : 2 ≤ g) (x : ℕ → ℕ) (xmax : ℕ) (hx : ∀ t, x t ≤ xmax) (m : ℕ) (hm : m ≤ g) (t : ℕ) :
    aS g x m t ≤ 2 ^ (g - 1) * (g * xmax) := by
  have hg0 : 0 < g := by omega
  have hd := Nat.div_add_mod t g
  have hj := Nat.mod_lt t hg0
  have hb := aS_block hg x (t / g) m hm (t % g) hj
  rw [hd] at hb
  have h1 : aS g x m t = (chT g (fun k => (x (g * (t / g) + k) : ℤ)) m (t % g)).natAbs := by
    rw [← hb]; simp
  rw [h1]
  by_cases hjm : t % g < m
  · have h2 := chT_sum g (fun k => (x (g * (t / g) + k) : ℤ)) m hm
    have h3 := Finset.single_le_sum (f := fun j => (chT g (fun k => (x (g * (t / g) + k) : ℤ)) m j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hjm)
    have h4 : ∑ i ∈ Finset.range m, ((fun k => (x (g * (t / g) + k) : ℤ)) (g - 1 - i)).natAbs ≤ m * xmax := by
      calc _ ≤ ∑ _i ∈ Finset.range m, xmax := Finset.sum_le_sum (fun i _ => by simpa using hx _)
        _ = m * xmax := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h5 : 2 ^ (m - 1) ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc _ ≤ 2 ^ (m - 1) * ∑ i ∈ Finset.range m, ((fun k => (x (g * (t / g) + k) : ℤ)) (g - 1 - i)).natAbs := le_trans h3 h2
      _ ≤ 2 ^ (g - 1) * (g * xmax) := Nat.mul_le_mul h5 (le_trans h4 (Nat.mul_le_mul_right _ hm))
  · rw [chT_supp g _ m (t % g) (by omega)]
    simp

/-- **The Chebyshev coefficients of a packed row.** -/
theorem cheb_num {W g nb : ℕ} (hg : 2 ≤ g) (hW : 0 < W) (x : ℕ → ℕ) (xmax : ℕ) (hx : ∀ t, x t ≤ xmax)
    (hbig : 2 ^ (g - 1) * (g * xmax) < 2 ^ W) :
    cheb W g ((2 ^ W - 1) * ones (W * g) nb) (numW W (g * nb) x) = numW W (g * nb) (aS g x g) := by
  have hxW : ∀ t, x t < 2 ^ W := by
    intro t
    have h1 := hx t
    have h2 : xmax ≤ 2 ^ (g - 1) * (g * xmax) := by
      have : 1 ≤ 2 ^ (g - 1) * g := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      calc xmax = 1 * xmax := (Nat.one_mul _).symm
        _ ≤ 2 ^ (g - 1) * g * xmax := Nat.mul_le_mul_right _ this
        _ = _ := Nat.mul_assoc _ _ _
    omega
  have key : ∀ k, k ≤ g → chebGo W g ((2 ^ W - 1) * ones (W * g) nb) (numW W (g * nb) x) k
      (numW W (g * nb) (aS g x (g - k))) = numW W (g * nb) (aS g x g) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      show chebGo W g _ _ k (chebStep W _ (numW W (g * nb) (aS g x (g - (k + 1))))
        (chebCoef W g _ (numW W (g * nb) x) k)) = _
      rw [chebCoef_num hg hW x (fun t _ => hxW t) k (by omega),
        chebStep_num hg hW (aS g x (g - (k + 1))) (fun b => x (g * b + k) * 2 ^ (g - 1 - k))
          (fun t _ => lt_of_le_of_lt (aS_le hg x xmax hx (g - (k + 1)) (by omega) t) hbig)
          (fun t _ ht => aS_last hg x (g - (k + 1)) (by omega) t ht)]
      have e : stepG g (aS g x (g - (k + 1))) (fun b => x (g * b + k) * 2 ^ (g - 1 - k)) = aS g x (g - k) := by
        have h1 : g - k = (g - (k + 1)) + 1 := by omega
        rw [h1]
        show _ = stepG g (aS g x (g - (k + 1))) (fun b => x (g * b + (g - 1 - (g - (k + 1)))) * 2 ^ (g - (k + 1)))
        rw [show g - 1 - (g - (k + 1)) = k by omega, show g - (k + 1) = g - 1 - k by omega]
      rw [e]
      exact ih (by omega)
  have h := key g (le_refl _)
  rw [Nat.sub_self] at h
  show chebGoR W g _ _ g 0 = _
  rw [chebGoR_eq]
  have h0 : numW W (g * nb) (aS g x 0) = 0 := by
    unfold numW aS
    simp
  rw [h0] at h
  exact h

end Direct8.V2
end
end

-- ===================== Direct8.V2.TestA =====================
section


/-!
# Version 2, stage C: the packed magnitudes of a test row

A test row with the small bias `s = 2^sbit` is `enc W s nsl τ`. Its blocks of the right-hand side and of the
directions (the slots `t < g nb`) are replaced by their Chebyshev coefficients, the slots of the errors are kept,
and the packed magnitudes are taken (`testRow_num`): the result has the digits `|chC τ t|`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8

set_option maxRecDepth 100000

/-- the coefficients of a test row after the transformation: Chebyshev coefficients (times `2^(g-1)`) in the
blocks below `nlo`, the plain coefficients above -/
def chC (g nlo : ℕ) (τ : ℕ → ℤ) (t : ℕ) : ℤ :=
  if t < nlo then chT g (fun k => τ (g * (t / g) + k)) g (t % g) else τ t

theorem numW_const {W : ℕ} (hW : 0 < W) (n c : ℕ) : numW W n (fun _ => c) = c * ones W n := by
  unfold numW
  rw [ones_sum hW n, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t _ => by rw [← pow_mul])

/-- the mask of the slots below `n0` -/
theorem maskLo_eq {W : ℕ} (hW : 0 < W) {n0 nsl : ℕ} (h : n0 ≤ nsl) :
    2 ^ (W * n0) - 1 = numW W nsl (fun t => if t < n0 then 2 ^ W - 1 else 0) := by
  rw [← ones_lt hW, ← numW_const hW]
  symm
  rw [numW_ext W h _ (fun t h1 _ => by rw [if_neg (by omega)])]
  exact numW_congr (fun t ht => by rw [if_pos ht])

theorem numW_enc {W : ℕ} (h : ℤ) (n : ℕ) (c : ℕ → ℤ) : enc W h n c = numW W n (fun t => (c t + h).toNat) :=
  numW_ofDigits W n _

/-- the bound of the Chebyshev coefficients of a block -/
theorem chT_abs_le (g : ℕ) (c : ℕ → ℤ) (cmax : ℕ) (hc : ∀ k, (c k).natAbs ≤ cmax) (j : ℕ) :
    (chT g c g j).natAbs ≤ 2 ^ (g - 1) * (g * cmax) := by
  by_cases hj : j < g
  · have h2 := chT_sum g c g (le_refl _)
    have h3 := Finset.single_le_sum (f := fun j => (chT g c g j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hj)
    have h4 : ∑ i ∈ Finset.range g, (c (g - 1 - i)).natAbs ≤ g * cmax := by
      calc _ ≤ ∑ _i ∈ Finset.range g, cmax := Finset.sum_le_sum (fun i _ => hc _)
        _ = g * cmax := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_trans h3 (le_trans h2 (Nat.mul_le_mul_left _ h4))
  · rw [chT_supp g c g j (by omega)]
    simp

/-- **The packed magnitudes of a test row.** -/
theorem testRow_num {W g nb nsl : ℕ} (hg : 2 ≤ g) (hg256 : g ≤ 256) (hgW : g + 9 ≤ W) (hn : g * nb ≤ nsl)
    (τ : ℕ → ℤ) (τmax : ℕ) (hτ : ∀ t, (τ t).natAbs ≤ τmax) (hmax : τmax < 2 ^ (W - (g + 9))) :
    pabsB W (biasOf W nsl) (2 ^ (W * nsl) - 1)
      (Nat.add (Nat.add (cheb W g ((2 ^ W - 1) * ones (W * g) nb)
            (Nat.land (enc W (2 ^ (W - (g + 9))) nsl τ) (2 ^ (W * (g * nb)) - 1)))
          (Nat.sub (enc W (2 ^ (W - (g + 9))) nsl τ)
            (Nat.land (enc W (2 ^ (W - (g + 9))) nsl τ) (2 ^ (W * (g * nb)) - 1))))
        (Nat.sub (Nat.sub (biasOf W nsl) (cheb W g ((2 ^ W - 1) * ones (W * g) nb) (2 ^ (W - (g + 9)) * ones W (g * nb))))
          (Nat.sub (2 ^ (W - (g + 9)) * ones W nsl) (2 ^ (W - (g + 9)) * ones W (g * nb))))) =
      numW W nsl (fun t => (chC g (g * nb) τ t).natAbs) := by
  have hW : 0 < W := by omega
  set sb := W - (g + 9) with hsb
  set s := 2 ^ sb with hs
  set n0 := g * nb with hn0
  have hspos : 0 < s := Nat.two_pow_pos _
  -- powers of two
  have hsh : 2 ^ (g - 1) * (g * (2 * s)) < 2 ^ W := by
    have e1 : 2 ^ (g - 1) * (2 * s) = 2 ^ (W - 9) := by
      rw [hs, ← pow_succ', ← pow_add]
      congr 1
      omega
    have e2 : 2 ^ W = 512 * 2 ^ (W - 9) := by
      rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_add]
      congr 1
      omega
    have : 2 ^ (g - 1) * (g * (2 * s)) = g * 2 ^ (W - 9) := by
      rw [← e1]; ring
    rw [this, e2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  have hhalf : 2 ^ (g - 1) * (g * (2 * s)) ≤ 2 ^ (W - 1) := by
    have e1 : 2 ^ (g - 1) * (2 * s) = 2 ^ (W - 9) := by
      rw [hs, ← pow_succ', ← pow_add]
      congr 1
      omega
    have e2 : 2 ^ (W - 1) = 256 * 2 ^ (W - 9) := by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]
      congr 1
      omega
    have : 2 ^ (g - 1) * (g * (2 * s)) = g * 2 ^ (W - 9) := by
      rw [← e1]; ring
    rw [this, e2]
    exact Nat.mul_le_mul_right _ hg256
  have hsW : 2 * s ≤ 2 ^ (W - 1) := by
    have h1 : 1 ≤ 2 ^ (g - 1) * g := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    calc 2 * s = 1 * (2 * s) := (Nat.one_mul _).symm
      _ ≤ 2 ^ (g - 1) * g * (2 * s) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (g - 1) * (g * (2 * s)) := Nat.mul_assoc _ _ _
      _ ≤ _ := hhalf
  have hWp : 2 ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- the digits of the row
  let xall : ℕ → ℕ := fun t => (τ t + (s : ℤ)).toNat
  have hxz : ∀ t, ((xall t : ℕ) : ℤ) = τ t + s := by
    intro t
    have h1 := hτ t
    have h2 : -((τ t).natAbs : ℤ) ≤ τ t := by rw [← Int.abs_eq_natAbs]; exact neg_abs_le _
    exact Int.toNat_of_nonneg (by omega)
  have hxle : ∀ t, xall t ≤ 2 * s := by
    intro t
    have h1 := hτ t
    have h2 : τ t ≤ ((τ t).natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact le_abs_self _
    have := hxz t
    omega
  have hxW : ∀ t, xall t < 2 ^ W := fun t => by have := hxle t; omega
  have hX : enc W ((2 ^ sb : ℕ) : ℤ) nsl τ = numW W nsl xall := numW_enc _ _ _
  have hXe : enc W (2 ^ sb) nsl τ = numW W nsl xall := by
    rw [← hX]; push_cast; rfl
  rw [hXe]
  -- the low part and the high part
  have hlo : Nat.land (numW W nsl xall) (2 ^ (W * n0) - 1) = numW W n0 xall := by
    rw [maskLo_eq hW hn]
    have := numW_land nsl xall (fun t => t < n0) (fun t _ => hxW t)
    show numW W nsl xall &&& _ = _
    rw [this, numW_ext W hn _ (fun t h1 _ => by rw [if_neg (by omega)])]
    exact numW_congr (fun t ht => by rw [if_pos ht])
  have hlo' : numW W n0 xall = numW W nsl (fun t => if t < n0 then xall t else 0) := by
    symm
    rw [numW_ext W hn _ (fun t h1 _ => by rw [if_neg (by omega)])]
    exact numW_congr (fun t ht => by rw [if_pos ht])
  have hhi : Nat.sub (numW W nsl xall) (numW W n0 xall) = numW W nsl (fun t => if t < n0 then 0 else xall t) := by
    show numW W nsl xall - numW W n0 xall = _
    rw [hlo', ← numW_sub W nsl xall _ (fun t _ => by split_ifs <;> omega)]
    exact numW_congr (fun t _ => by split_ifs <;> omega)
  -- the Chebyshev coefficients
  have hch := cheb_num (W := W) (g := g) (nb := nb) hg hW xall (2 * s) hxle hsh
  have hchS := cheb_num (W := W) (g := g) (nb := nb) hg hW (fun _ => s) (2 * s) (fun _ => by omega) hsh
  have hsLo : s * ones W n0 = numW W n0 (fun _ => s) := (numW_const hW n0 s).symm
  rw [hlo, hch, hhi, hsLo, hchS]
  -- the digits of the transformed bias
  have hσle : ∀ t, aS g (fun _ => s) g t ≤ 2 ^ (W - 1) :=
    fun t => le_trans (aS_le hg (fun _ => s) (2 * s) (fun _ => by omega) g (le_refl _) t) hhalf
  have hbias : biasOf W nsl = numW W nsl (fun _ => 2 ^ (W - 1)) := (numW_const hW nsl _).symm
  have hσ : numW W n0 (aS g (fun _ => s) g) = numW W nsl (fun t => if t < n0 then aS g (fun _ => s) g t else 0) := by
    symm
    rw [numW_ext W hn _ (fun t h1 _ => by rw [if_neg (by omega)])]
    exact numW_congr (fun t ht => by rw [if_pos ht])
  have hsS : Nat.sub (s * ones W nsl) (numW W n0 (fun _ => s)) = numW W nsl (fun t => if t < n0 then 0 else s) := by
    show s * ones W nsl - numW W n0 (fun _ => s) = _
    have h1 : numW W n0 (fun _ => s) = numW W nsl (fun t => if t < n0 then s else 0) := by
      symm
      rw [numW_ext W hn _ (fun t h1 _ => by rw [if_neg (by omega)])]
      exact numW_congr (fun t ht => by rw [if_pos ht])
    rw [← numW_const hW nsl s, h1, ← numW_sub W nsl _ _ (fun t _ => by split_ifs <;> omega)]
    exact numW_congr (fun t _ => by split_ifs <;> omega)
  have hcB : Nat.sub (Nat.sub (biasOf W nsl) (numW W n0 (aS g (fun _ => s) g))) (numW W nsl (fun t => if t < n0 then 0 else s)) =
      numW W nsl (fun t => (2 ^ (W - 1) - (if t < n0 then aS g (fun _ => s) g t else 0)) - (if t < n0 then 0 else s)) := by
    show biasOf W nsl - numW W n0 (aS g (fun _ => s) g) - numW W nsl (fun t => if t < n0 then 0 else s) = _
    rw [hbias, hσ, ← numW_sub W nsl _ _ (fun t _ => by
      split_ifs
      · exact hσle t
      · exact Nat.zero_le _),
      ← numW_sub W nsl _ _ (fun t _ => by
        split_ifs <;> omega)]
  rw [hsS, hcB]
  have hchx : numW W n0 (aS g xall g) = numW W nsl (fun t => if t < n0 then aS g xall g t else 0) := by
    symm
    rw [numW_ext W hn _ (fun t h1 _ => by rw [if_neg (by omega)])]
    exact numW_congr (fun t ht => by rw [if_pos ht])
  rw [hchx]
  show pabsB W (biasOf W nsl) (2 ^ (W * nsl) - 1) (numW W nsl _ + numW W nsl _ + numW W nsl _) = _
  rw [← numW_add, ← numW_add]
  -- the digits of the sum
  have hblock : ∀ t, t < n0 → ((aS g xall g t : ℕ) : ℤ) =
      chT g (fun k => τ (g * (t / g) + k)) g (t % g) + ((aS g (fun _ => s) g t : ℕ) : ℤ) := by
    intro t _
    have hg0 : 0 < g := by omega
    have hd := Nat.div_add_mod t g
    have hj := Nat.mod_lt t hg0
    have b1 := aS_block hg xall (t / g) g (le_refl _) (t % g) hj
    have b2 := aS_block hg (fun _ => s) (t / g) g (le_refl _) (t % g) hj
    rw [hd] at b1 b2
    rw [b1, b2]
    have e : (fun k => ((xall (g * (t / g) + k) : ℕ) : ℤ)) = fun k => τ (g * (t / g) + k) + (s : ℤ) :=
      funext (fun k => hxz _)
    rw [e, chT_add]
  have hκ : ∀ t, (chC g n0 τ t).natAbs < 2 ^ (W - 1) := by
    intro t
    unfold chC
    split_ifs with ht
    · have h1 := chT_abs_le g (fun k => τ (g * (t / g) + k)) τmax (fun k => hτ _) (t % g)
      have h2 : 2 ^ (g - 1) * (g * τmax) < 2 ^ (g - 1) * (g * (2 * s)) := by
        refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.two_pow_pos _)
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    · have := hτ t
      omega
  have hdig : ∀ t, t < nsl →
      ((if t < n0 then aS g xall g t else 0) + (if t < n0 then 0 else xall t) +
        ((2 ^ (W - 1) - (if t < n0 then aS g (fun _ => s) g t else 0)) - (if t < n0 then 0 else s))) =
      (chC g n0 τ t + ((2 ^ (W - 1) : ℕ) : ℤ)).toNat := by
    intro t _
    have hk := hκ t
    have hk2 : -((chC g n0 τ t).natAbs : ℤ) ≤ chC g n0 τ t := by rw [← Int.abs_eq_natAbs]; exact neg_abs_le _
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by omega)]
    by_cases ht : t < n0
    · have hb := hblock t ht
      have hσ' := hσle t
      simp only [if_pos ht]
      unfold chC
      rw [if_pos ht]
      omega
    · have hx := hxz t
      simp only [if_neg ht]
      unfold chC
      rw [if_neg ht]
      have hs2 : s ≤ 2 ^ (W - 1) := by omega
      omega
  rw [numW_congr hdig]
  have henc : numW W nsl (fun t => (chC g n0 τ t + ((2 ^ (W - 1) : ℕ) : ℤ)).toNat) =
      enc W (2 ^ (W - 1)) nsl (chC g n0 τ) := by
    rw [numW_enc]
    push_cast
    rfl
  rw [henc]
  have hin : InR W (2 ^ (W - 1)) nsl (chC g n0 τ) := by
    intro t _
    have hk := hκ t
    have hk1 : -((chC g n0 τ t).natAbs : ℤ) ≤ chC g n0 τ t := by rw [← Int.abs_eq_natAbs]; exact neg_abs_le _
    have hk2 : chC g n0 τ t ≤ ((chC g n0 τ t).natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact le_abs_self _
    have hkz : ((chC g n0 τ t).natAbs : ℤ) < (2 : ℤ) ^ (W - 1) := by exact_mod_cast hk
    have hc2 : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by exact_mod_cast hWp
    have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
    constructor <;> linarith [hk1, hk2, hkz, hc2, hpos]
  have hp := enc_pabs (by omega : 1 ≤ W) hin
  rw [numW_ofDigits] at hp
  exact hp

end Direct8.V2
end
end

-- ===================== Direct8.V2.TestB =====================
section


/-!
# Version 2, stage C: the masks of the test and the sums of the magnitudes

* `mask_range`: a mask of consecutive slots; `dsum_range`: the sum of the digits of consecutive slots;
* `maskE_eq`: the mask of the blocks of the directions with a given exponent is a mask of slots;
* `wsum_eq`: the weighted sum over the exponents is `∑ⱼ 2^(emax - eⱼ) Nⱼ` (`Nⱼ` the sum of the digits of the block
  of the direction `j`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8

set_option maxRecDepth 100000

theorem div_eq_iff_range {g : ℕ} (hg : 0 < g) (t b : ℕ) : t / g = b ↔ g * b ≤ t ∧ t < g * b + g := by
  constructor
  · intro h
    subst h
    have h1 := Nat.div_add_mod t g
    have h2 := Nat.mod_lt t hg
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have e : t = g * b + (t - g * b) := by omega
    rw [e, Nat.mul_add_div hg, Nat.div_eq_of_lt (by omega), Nat.add_zero]

/-- a mask of the slots `a, …, a + len - 1` -/
theorem mask_range {W : ℕ} (hW : 0 < W) (nsl a len : ℕ) (h : a + len ≤ nsl) :
    (2 ^ (W * len) - 1) <<< (W * a) = numW W nsl (fun t => if a ≤ t ∧ t < a + len then 2 ^ W - 1 else 0) := by
  rw [Nat.shiftLeft_eq, ← ones_lt hW, ← numW_const hW]
  unfold numW
  rw [Finset.sum_mul]
  have h1 : ∑ i ∈ Finset.range len, (2 ^ W - 1) * 2 ^ (W * i) * 2 ^ (W * a) =
      ∑ u ∈ Finset.range len, (2 ^ W - 1) * 2 ^ (W * (a + u)) :=
    Finset.sum_congr rfl (fun u _ => by rw [Nat.mul_add, pow_add]; ring)
  have h2 : ∑ t ∈ Finset.range nsl, (if a ≤ t ∧ t < a + len then 2 ^ W - 1 else 0) * 2 ^ (W * t) =
      ∑ t ∈ Finset.range nsl, win a len (fun u => (2 ^ W - 1) * 2 ^ (W * (a + u))) t := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    unfold win
    split_ifs with ht
    · show (2 ^ W - 1) * 2 ^ (W * t) = (2 ^ W - 1) * 2 ^ (W * (a + (t - a)))
      rw [show a + (t - a) = t by omega]
    · rw [Nat.zero_mul]
  exact h1.trans ((sum_window _ a len nsl h).symm.trans h2.symm)

/-- the sum of the digits of the slots `a, …, a + len - 1` -/
theorem dsum_range {W : ℕ} (hW : 2 ≤ W) (nsl a len : ℕ) (h : a + len ≤ nsl) (d : ℕ → ℕ)
    (hd : ∀ t, t < nsl → d t < 2 ^ W) (hs : ∑ t ∈ Finset.range nsl, d t < 2 ^ W - 1) :
    dsum (2 ^ W - 1) (numW W nsl d) ((2 ^ (W * len) - 1) <<< (W * a)) = ∑ u ∈ Finset.range len, d (a + u) := by
  rw [mask_range (by omega) nsl a len h, dsum_sel hW nsl d (fun t => a ≤ t ∧ t < a + len) hd
    (lt_of_le_of_lt (Finset.sum_le_sum (fun t _ => by split_ifs <;> omega)) hs),
    ← sum_window (fun u => d (a + u)) a len nsl h]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  unfold win
  split_ifs with ht
  · show d t = d (a + (t - a))
    rw [show a + (t - a) = t by omega]
  · rfl

/-! ## The masks of the exponents -/

/-- the mask of the blocks `j0 + 1, j0 + 2, …` whose exponents (the list) are `e` -/
theorem maskE_eq {W g r : ℕ} (hW : 0 < W) (hg : 0 < g) (nsl e : ℕ) : ∀ (es : List ℕ) (j0 : ℕ),
    g * (j0 + 1 + es.length) ≤ nsl →
    maskE (mkShp W g r) e es j0 = numW W nsl (fun t => if j0 + 1 ≤ t / g ∧ es.getD (t / g - (j0 + 1)) (e + 1) = e
      then 2 ^ W - 1 else 0)
  | [], j0, _ => by
    show 0 = _
    symm
    unfold numW
    refine Finset.sum_eq_zero (fun t _ => ?_)
    beta_reduce
    rw [if_neg (by
      rintro ⟨_, h⟩
      simp at h), Nat.zero_mul]
  | x :: xs, j0, hn => by
    have hdef : maskE (mkShp W g r) e (x :: xs) j0 =
        Nat.add (cond (Nat.beq x e) (Nat.shiftLeft (mkShp W g r).maskG (Nat.mul (mkShp W g r).G (j0 + 1))) 0)
          (maskE (mkShp W g r) e xs (j0 + 1)) := rfl
    rw [List.length_cons] at hn
    have ih := maskE_eq (r := r) hW hg nsl e xs (j0 + 1) (by
      have : g * (j0 + 1 + 1 + xs.length) = g * (j0 + 1 + (xs.length + 1)) := by ring_nf
      omega)
    have hblk : Nat.shiftLeft (mkShp W g r).maskG (Nat.mul (mkShp W g r).G (j0 + 1)) =
        numW W nsl (fun t => if t / g = j0 + 1 then 2 ^ W - 1 else 0) := by
      show (2 ^ (W * g) - 1) <<< (W * g * (j0 + 1)) = _
      rw [Nat.mul_assoc, mask_range hW nsl (g * (j0 + 1)) g (by
        have : g * (j0 + 1 + (xs.length + 1)) = g * (j0 + 1) + g * (xs.length + 1) := by ring
        have : g ≤ g * (xs.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega)]
      refine numW_congr (fun t _ => ?_)
      have := div_eq_iff_range hg t (j0 + 1)
      by_cases h : t / g = j0 + 1
      · rw [if_pos h, if_pos (this.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]
    rw [hdef, ih, hblk]
    have hcond : (cond (Nat.beq x e) (numW W nsl (fun t => if t / g = j0 + 1 then 2 ^ W - 1 else 0)) 0 : ℕ) =
        numW W nsl (fun t => if x = e ∧ t / g = j0 + 1 then 2 ^ W - 1 else 0) := by
      by_cases hx : x = e
      · rw [(nbeq_iff x e).mpr hx]
        exact numW_congr (fun t _ => by simp [hx])
      · have : Nat.beq x e = false := by
          rw [Bool.eq_false_iff]; intro h; exact hx ((nbeq_iff _ _).mp h)
        rw [this]
        show 0 = _
        symm
        unfold numW
        exact Finset.sum_eq_zero (fun t _ => by beta_reduce; rw [if_neg (fun h => hx h.1), Nat.zero_mul])
    rw [hcond]
    show numW W nsl _ + numW W nsl _ = _
    rw [← numW_add]
    refine numW_congr (fun t _ => ?_)
    by_cases h1 : t / g = j0 + 1
    · have e0 : t / g - (j0 + 1) = 0 := by omega
      by_cases hx : x = e
      · rw [if_pos ⟨hx, h1⟩, if_neg (by omega), if_pos ⟨by omega, by rw [e0]; exact hx⟩, Nat.add_zero]
      · rw [if_neg (fun h => hx h.1), if_neg (by omega), if_neg (by
          rintro ⟨_, h⟩
          rw [e0] at h
          exact hx h)]
    · by_cases h2 : j0 + 1 + 1 ≤ t / g
      · have e1 : t / g - (j0 + 1) = (t / g - (j0 + 1 + 1)) + 1 := by omega
        rw [if_neg (fun h => h1 h.2)]
        simp only [Nat.zero_add]
        rw [e1, List.getD_cons_succ]
        by_cases h3 : xs.getD (t / g - (j0 + 1 + 1)) (e + 1) = e
        · rw [if_pos ⟨h2, h3⟩, if_pos ⟨by omega, h3⟩]
        · rw [if_neg (fun h => h3 h.2), if_neg (fun h => h3 h.2)]
      · rw [if_neg (fun h => h1 h.2), if_neg (fun h => h2 h.1), if_neg (by
          rintro ⟨h, _⟩
          omega)]

/-- the sum of the digits of the blocks of the directions with the exponent `e` -/
theorem dsum_maskE {W g r : ℕ} (hW : 2 ≤ W) (hg : 0 < g) (nsl e : ℕ) (es : List ℕ) (hn : g * (1 + es.length) ≤ nsl)
    (d : ℕ → ℕ) (hd : ∀ t, t < nsl → d t < 2 ^ W) (hs : ∑ t ∈ Finset.range nsl, d t < 2 ^ W - 1) :
    dsum (2 ^ W - 1) (numW W nsl d) (maskE (mkShp W g r) e es 0) =
      ∑ j ∈ Finset.range es.length, (if es.getD j (e + 1) = e then ∑ u ∈ Finset.range g, d (g * (j + 1) + u) else 0) := by
  rw [maskE_eq (by omega) hg nsl e es 0 (by rw [Nat.zero_add]; exact hn),
    dsum_sel hW nsl d (fun t => 0 + 1 ≤ t / g ∧ es.getD (t / g - (0 + 1)) (e + 1) = e) hd
      (lt_of_le_of_lt (Finset.sum_le_sum (fun t _ => by split_ifs <;> omega)) hs)]
  -- the slots above the blocks do not count
  have hcut : ∑ t ∈ Finset.range nsl, (if 0 + 1 ≤ t / g ∧ es.getD (t / g - (0 + 1)) (e + 1) = e then d t else 0) =
      ∑ t ∈ Finset.range (g * (1 + es.length)),
        (if 0 + 1 ≤ t / g ∧ es.getD (t / g - (0 + 1)) (e + 1) = e then d t else 0) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, Finset.sum_range_add]
    have : ∑ x ∈ Finset.range m, (if 0 + 1 ≤ (g * (1 + es.length) + x) / g ∧
        es.getD ((g * (1 + es.length) + x) / g - (0 + 1)) (e + 1) = e then d (g * (1 + es.length) + x) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [if_neg]
      rintro ⟨_, h⟩
      have hq : 1 + es.length ≤ (g * (1 + es.length) + x) / g := by
        rw [Nat.le_div_iff_mul_le hg, Nat.mul_comm]
        omega
      rw [List.getD_eq_default _ _ (by omega)] at h
      omega
    rw [this, add_zero]
  rw [hcut, sum_range_mul g, Nat.add_comm 1 es.length, Finset.sum_range_succ']
  have h0 : ∑ u ∈ Finset.range g, (if 0 + 1 ≤ (g * 0 + u) / g ∧ es.getD ((g * 0 + u) / g - (0 + 1)) (e + 1) = e
      then d (g * 0 + u) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun u hu => ?_)
    rw [if_neg]
    rintro ⟨h, _⟩
    rw [blk_div 0 u (Finset.mem_range.mp hu)] at h
    omega
  rw [h0, add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : es.getD j (e + 1) = e
  · rw [if_pos hj]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [blk_div (j + 1) u (Finset.mem_range.mp hu), if_pos ⟨by omega, by rw [show j + 1 - (0 + 1) = j by omega]; exact hj⟩]
  · rw [if_neg hj]
    refine Finset.sum_eq_zero (fun u hu => ?_)
    rw [blk_div (j + 1) u (Finset.mem_range.mp hu), if_neg (by
      rintro ⟨_, h⟩
      rw [show j + 1 - (0 + 1) = j by omega] at h
      exact hj h)]

/-! ## The weighted sum over the exponents -/

theorem wsum_masks (modW A : ℕ) (sh : Shp) (es : List ℕ) : ∀ (n e0 E : ℕ),
    wsum modW A (masksE sh es n e0) E = ∑ i ∈ Finset.range n, dsum modW A (maskE sh (e0 + i) es 0) * 2 ^ (E - i)
  | 0, _, _ => rfl
  | n + 1, e0, E => by
    show Nat.add (Nat.shiftLeft (dsum modW A (maskE sh e0 es 0)) E) (wsum modW A (masksE sh es n (e0 + 1)) (Nat.sub E 1)) = _
    rw [wsum_masks modW A sh es n (e0 + 1) (Nat.sub E 1), Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.sub_zero]
    have e1 : Nat.shiftLeft (dsum modW A (maskE sh e0 es 0)) E = dsum modW A (maskE sh e0 es 0) * 2 ^ E :=
      Nat.shiftLeft_eq _ _
    rw [e1]
    show dsum modW A (maskE sh e0 es 0) * 2 ^ E +
      ∑ i ∈ Finset.range n, dsum modW A (maskE sh (e0 + 1 + i) es 0) * 2 ^ (E - 1 - i) = _
    rw [Nat.add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show e0 + 1 + i = e0 + (i + 1) by ring, show E - 1 - i = E - (i + 1) by omega]

/-- **The weighted sum of the blocks of the directions**: `∑ⱼ Nⱼ 2^(emax - eⱼ)`. -/
theorem wsum_eq {W g r : ℕ} (hW : 2 ≤ W) (hg : 0 < g) (nsl emax : ℕ) (es : List ℕ) (hn : g * (1 + es.length) ≤ nsl)
    (hemax : ∀ j, j < es.length → es.getD j 0 ≤ emax)
    (d : ℕ → ℕ) (hd : ∀ t, t < nsl → d t < 2 ^ W) (hs : ∑ t ∈ Finset.range nsl, d t < 2 ^ W - 1) :
    wsum (2 ^ W - 1) (numW W nsl d) (masksE (mkShp W g r) es (emax + 1) 0) emax =
      ∑ j ∈ Finset.range es.length, (∑ u ∈ Finset.range g, d (g * (j + 1) + u)) * 2 ^ (emax - es.getD j 0) := by
  rw [wsum_masks]
  have h1 : ∀ i ∈ Finset.range (emax + 1), dsum (2 ^ W - 1) (numW W nsl d) (maskE (mkShp W g r) (0 + i) es 0) * 2 ^ (emax - i) =
      ∑ j ∈ Finset.range es.length, (if es.getD j 0 = i then (∑ u ∈ Finset.range g, d (g * (j + 1) + u)) * 2 ^ (emax - i) else 0) := by
    intro i _
    rw [Nat.zero_add, dsum_maskE hW hg nsl i es hn d hd hs, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjl := Finset.mem_range.mp hj
    have hget : es.getD j (i + 1) = es.getD j 0 := by
      rw [List.getD_eq_getElem _ _ hjl, List.getD_eq_getElem _ _ hjl]
    rw [hget]
    split_ifs
    · rfl
    · rw [Nat.zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjl := Finset.mem_range.mp hj
  rw [Finset.sum_eq_single (es.getD j 0)]
  · rw [if_pos rfl]
  · intro i _ hne
    rw [if_neg (fun h => hne h.symm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by have := hemax j hjl; omega)) h

end Direct8.V2
end
end

-- ===================== Direct8.V2.TestC =====================
section


/-!
# Version 2, stage C: a row of the test as a number

* `witP`: the polynomial of a literal of the witness (the digits minus `2^cbC`); `witP_spec`;
* `testX_core`: the row `i` of the test with the small bias is `enc W s nsl τ` for the coefficients `τ` of
  `∑ C_l · Row_l - sub`, when the rows are residues of the `Row_l`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

set_option maxRecDepth 100000

/-- the polynomial of a literal of the witness: its digits minus `2^cbC` -/
def witP (W nC cbC : ℕ) (b : ℕ) : Polynomial ℤ :=
  ∑ u ∈ Finset.range nC, C (((b / 2 ^ (W * u) % 2 ^ W : ℕ) : ℤ) - 2 ^ cbC) * X ^ u

theorem witP_coeff (W nC cbC b u : ℕ) :
    (witP W nC cbC b).coeff u = if u < nC then ((b / 2 ^ (W * u) % 2 ^ W : ℕ) : ℤ) - 2 ^ cbC else 0 := by
  unfold witP
  rw [finsetSum_coeff]
  by_cases hu : u < nC
  · rw [if_pos hu, Finset.sum_eq_single u]
    · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
    · intro v _ hv
      rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hv h.symm), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr hu) h
  · rw [if_neg hu]
    refine Finset.sum_eq_zero (fun v hv => ?_)
    rw [coeff_C_mul, coeff_X_pow, if_neg (by have := Finset.mem_range.mp hv; omega), mul_zero]

theorem witP_deg (W nC cbC b : ℕ) : Deg nC (witP W nC cbC b) := fun u hu => by
  rw [witP_coeff, if_neg (by omega)]

/-- **A literal of the witness**: its value, and the bound of the coefficients of its polynomial. -/
theorem witP_spec {W nC cbC : ℕ} (hW : 0 < W) (hcb : cbC + 1 ≤ W) (b : ℕ)
    (hhi : Nat.beq (Nat.land b (Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 (Nat.add cbC 1))) (ones W nC))) 0 = true)
    (hlim : Nat.blt b (Nat.pow 2 (Nat.mul W nC)) = true) :
    ((b : ℕ) : ℤ) = (witP W nC cbC b).eval (2 ^ W) + ((2 ^ cbC * ones W nC : ℕ) : ℤ) ∧
      ∀ u, ((witP W nC cbC b).coeff u).natAbs ≤ 2 ^ cbC := by
  have hb : b < 2 ^ (W * nC) := (blt_true_iff _ _).mp hlim
  have hz : b &&& (2 ^ W - 2 ^ (cbC + 1)) * ones W nC = 0 := Nat.eq_of_beq_eq_true hhi
  have hdig := digits_lt_of_land hW hcb hb hz
  have hd : ∀ u, u < nC → b / 2 ^ (W * u) % 2 ^ W < 2 ^ (cbC + 1) := by
    intro u hu
    refine hdig _ ?_
    unfold digitsN
    exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
  have hsum : b = numW W nC (fun u => b / 2 ^ (W * u) % 2 ^ W) := by
    have := ofDigits_digitsN (W := W) nC b hb
    unfold digitsN at this
    rw [numW_ofDigits] at this
    exact this.symm
  constructor
  · rw [← (witP_deg W nC cbC b).eval (2 ^ W), ← numW_const hW nC (2 ^ cbC)]
    conv_lhs => rw [hsum]
    unfold numW
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [witP_coeff, if_pos (Finset.mem_range.mp hu), ← pow_mul]
    push_cast
    ring
  · intro u
    rw [witP_coeff]
    split_ifs with hu
    · have h1 := hd u hu
      have h2 : (2 : ℕ) ^ (cbC + 1) = 2 * 2 ^ cbC := by rw [pow_succ]; ring
      have h3 : (((b / 2 ^ (W * u) % 2 ^ W : ℕ) : ℤ) - 2 ^ cbC).natAbs ≤ 2 ^ cbC := by
        have h4 : ((2 ^ cbC : ℕ) : ℤ) = 2 ^ cbC := by push_cast; rfl
        rw [← h4]
        omega
      exact h3
    · simp

/-- **The row of the test with the small bias.** -/
theorem testX_core {W K nsl : ℕ} (hW : 0 < W) (hK : W * nsl ≤ K) (s : ℕ) (rows ci : List ℕ)
    (hlen : ci.length = rows.length) (om : ℕ) (Cl RX : ℕ → ℤ)
    (hrow : ∀ l, l < rows.length → ((rows.getD l 0 : ℕ) : ℤ) ≡ RX l [ZMOD 2 ^ K])
    (hci : ∀ l, l < rows.length → ((ci.getD l 0 : ℕ) : ℤ) = Cl l + om)
    (sub : ℕ) (hsub : sub ≤ 2 ^ K) (τ : ℕ → ℤ) (hin : InR W (s : ℤ) nsl τ)
    (hval : (∑ l ∈ Finset.range rows.length, Cl l * RX l) - (sub : ℤ) = ∑ t ∈ Finset.range nsl, τ t * (2 ^ W) ^ t) :
    Nat.land (Nat.sub (Nat.add (dotGoR ci rows 0) (Nat.add (Nat.add (s * ones W nsl) (2 ^ K))
        (Nat.sub (2 ^ K) (Nat.land (Nat.mul om (sumN rows)) (2 ^ K - 1))))) sub) (2 ^ K - 1) =
      enc W s nsl τ := by
  have hL := land_mask_lt K (om * sumN rows)
  have hLm := land_mask_modEq K (om * sumN rows)
  set L := (om * sumN rows) &&& (2 ^ K - 1) with hLdef
  have hdot : dotGoR ci rows 0 = ∑ l ∈ Finset.range rows.length, rows.getD l 0 * ci.getD l 0 := by
    rw [dotGoR_eq, dotGo_sum ci rows 0 hlen, Nat.zero_add, hlen]
  have hsumN : sumN rows = ∑ l ∈ Finset.range rows.length, rows.getD l 0 := list_sum_getD rows
  show ((dotGoR ci rows 0 + (s * ones W nsl + 2 ^ K + (2 ^ K - L)) - sub) &&& (2 ^ K - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  refine enc_of_modEq hW hK s τ hin _ ?_
  have e : ((dotGoR ci rows 0 + (s * ones W nsl + 2 ^ K + (2 ^ K - L)) - sub : ℕ) : ℤ) =
      (dotGoR ci rows 0 : ℤ) + (s : ℤ) * (ones W nsl : ℤ) + 2 ^ K + (2 ^ K - (L : ℤ)) - (sub : ℤ) := by
    have h1 : sub ≤ dotGoR ci rows 0 + (s * ones W nsl + 2 ^ K + (2 ^ K - L)) := by omega
    have h2 : L ≤ 2 ^ K := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    ring
  rw [e, ← hval]
  have h2K : (2 : ℤ) ^ K ≡ 0 [ZMOD 2 ^ K] := Int.emod_self
  -- the dot product minus the offsets of the literals
  have hd : (dotGoR ci rows 0 : ℤ) - ((om * sumN rows : ℕ) : ℤ) =
      ∑ l ∈ Finset.range rows.length, ((rows.getD l 0 : ℕ) : ℤ) * Cl l := by
    rw [hdot, hsumN]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [hci l (Finset.mem_range.mp hl)]
    ring
  have hcong : ∑ l ∈ Finset.range rows.length, ((rows.getD l 0 : ℕ) : ℤ) * Cl l ≡
      ∑ l ∈ Finset.range rows.length, Cl l * RX l [ZMOD 2 ^ K] := by
    refine Int.ModEq.sum (fun l hl => ?_)
    rw [mul_comm]
    exact (hrow l (Finset.mem_range.mp hl)).mul_left _
  have e2 : (dotGoR ci rows 0 : ℤ) + (s : ℤ) * (ones W nsl : ℤ) + 2 ^ K + (2 ^ K - (L : ℤ)) - (sub : ℤ) =
      ((dotGoR ci rows 0 : ℤ) - (L : ℤ)) + (2 ^ K + 2 ^ K) + ((s : ℤ) * (ones W nsl : ℤ) - (sub : ℤ)) := by ring
  rw [e2]
  have e3 : (∑ l ∈ Finset.range rows.length, Cl l * RX l) - (sub : ℤ) + (s : ℤ) * (ones W nsl : ℤ) =
      (∑ l ∈ Finset.range rows.length, Cl l * RX l) + 0 + ((s : ℤ) * (ones W nsl : ℤ) - (sub : ℤ)) := by ring
  rw [e3]
  refine Int.ModEq.add (Int.ModEq.add ?_ (by simpa using h2K.add h2K)) (Int.ModEq.refl _)
  have h3 : (dotGoR ci rows 0 : ℤ) - (L : ℤ) ≡ (dotGoR ci rows 0 : ℤ) - ((om * sumN rows : ℕ) : ℤ) [ZMOD 2 ^ K] :=
    (Int.ModEq.refl _).sub hLm
  rw [hd] at h3
  exact h3.trans hcong

end Direct8.V2
end
end

-- ===================== Direct8.V2.TestD =====================
section


/-!
# Version 2, stage C: the coefficients of a row of the test

For the rows of the system (`SysRow`) and the literals of the row `i` of the witness, the row of the test with
the small bias is `enc W s nsl τ` (`TRow.testX_enc`), where `τ = tTau` has in the block `b` the coefficients of
`tB b = ∑ C_l · Δ_l b - [b = i + 1] one 2^e` and in the slots of the errors of the point `l` the coefficients of
`eM_l C_l` and `eR_l C_l`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

set_option maxRecDepth 100000

theorem chT_congr (g : ℕ) (c c' : ℕ → ℤ) (h : ∀ k, k < g → c k = c' k) : ∀ (m : ℕ), m ≤ g → chT g c m = chT g c' m
  | 0, _ => rfl
  | m + 1, hm => by
    show chS (chT g c m) (c (g - 1 - m) * 2 ^ m) = chS (chT g c' m) (c' (g - 1 - m) * 2 ^ m)
    rw [chT_congr g c c' h m (by omega), h (g - 1 - m) (by omega)]

/-- a block of the test: the blocks of the rows times the witness, minus the unit in the block of the row -/
def tB (W nC cbC npt : ℕ) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ) (i oneE : ℕ) (b : ℕ) : Polynomial ℤ :=
  (∑ l ∈ Finset.range npt, witP W nC cbC (ci.getD l 0) * Δ l b) - (if b = i + 1 then C (oneE : ℤ) else 0)

/-- the polynomials of the slots of the errors of a row of the test -/
def tE (W nC cbC npt : ℕ) (ci : List ℕ) (eM eR : ℕ → ℕ) (v : ℕ) : Polynomial ℤ :=
  if v < npt then C (eM v : ℤ) * witP W nC cbC (ci.getD v 0) else C (eR (v - npt) : ℤ) * witP W nC cbC (ci.getD (v - npt) 0)

/-- the coefficients of a row of the test -/
def tTau (W g nd nC cbC npt : ℕ) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ) (eM eR : ℕ → ℕ) (i oneE : ℕ) (t : ℕ) : ℤ :=
  if t < g * (nd + 1) then (tB W nC cbC npt ci Δ i oneE (t / g)).coeff (t % g)
  else if t < g * (nd + 1) + nC * (2 * npt) then
    (tE W nC cbC npt ci eM eR ((t - g * (nd + 1)) / nC)).coeff ((t - g * (nd + 1)) % nC)
  else 0

/-- the polynomial of a row of the test -/
def tX (W g nd nC cbC npt : ℕ) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ) (eM eR : ℕ → ℕ) (i oneE : ℕ) : Polynomial ℤ :=
  flat g (nd + 1) (tB W nC cbC npt ci Δ i oneE) + X ^ (g * (nd + 1)) * flat nC (2 * npt) (tE W nC cbC npt ci eM eR)

/-- the sum of the absolute values of the Chebyshev coefficients (times `2^(g-1)`) of a polynomial -/
def tN (g : ℕ) (P : Polynomial ℤ) : ℕ := ∑ u ∈ Finset.range g, (chT g (fun k => P.coeff k) g u).natAbs

/-- the facts of the rows of the system and of the literals of a row of the witness -/
structure TRow (W g g0 nd npt nC cbC KT rbB eB : ℕ) (rows ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ) (eM eR : ℕ → ℕ) :
    Prop where
  hg : 2 ≤ g
  hdeg : g0 + nC ≤ g + 1
  hnC : 0 < nC
  hcb : cbC + 1 ≤ W
  hlen : rows.length = npt
  hci : ci.length = npt
  hrows : ∀ l, l < npt → SysRow W g g0 nd npt nC KT rbB eB l (rows.getD l 0) (Δ l) (eM l) (eR l)
  hlit : ∀ l, l < npt →
    Nat.beq (Nat.land (ci.getD l 0) (Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 (Nat.add cbC 1))) (ones W nC))) 0 = true ∧
    Nat.blt (ci.getD l 0) (Nat.pow 2 (Nat.mul W nC)) = true

section row
variable {W g g0 nd npt nC cbC KT rbB eB : ℕ} {rows ci : List ℕ} {Δ : ℕ → ℕ → Polynomial ℤ} {eM eR : ℕ → ℕ}

theorem TRow.wit (H : TRow W g g0 nd npt nC cbC KT rbB eB rows ci Δ eM eR) (l : ℕ) (hl : l < npt) :
    ((ci.getD l 0 : ℕ) : ℤ) = (witP W nC cbC (ci.getD l 0)).eval (2 ^ W) + ((2 ^ cbC * ones W nC : ℕ) : ℤ) ∧
      ∀ u, ((witP W nC cbC (ci.getD l 0)).coeff u).natAbs ≤ 2 ^ cbC :=
  witP_spec (by have := H.hcb; omega) H.hcb (ci.getD l 0) (H.hlit l hl).1 (H.hlit l hl).2

theorem TRow.nrm_wit (H : TRow W g g0 nd npt nC cbC KT rbB eB rows ci Δ eM eR) (l : ℕ) (hl : l < npt) :
    nrm nC (witP W nC cbC (ci.getD l 0)) ≤ nC * 2 ^ cbC := by
  unfold nrm
  calc _ ≤ ∑ _u ∈ Finset.range nC, 2 ^ cbC := Finset.sum_le_sum (fun u _ => (H.wit l hl).2 u)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- the degrees and the coefficients of the blocks of the test -/
theorem TRow.tB_bnd (H : TRow W g g0 nd npt nC cbC KT rbB eB rows ci Δ eM eR) (i oneE : ℕ) (b : ℕ) (hb : b < nd + 1) :
    Deg g (tB W nC cbC npt ci Δ i oneE b) ∧
      ∀ j, ((tB W nC cbC npt ci Δ i oneE b).coeff j).natAbs ≤ npt * (nC * (2 ^ cbC * (2 * rbB))) + oneE := by
  have hg := H.hg
  have hdeg := H.hdeg
  have hterm : ∀ l, l < npt → Deg g (witP W nC cbC (ci.getD l 0) * Δ l b) ∧
      ∀ j, ((witP W nC cbC (ci.getD l 0) * Δ l b).coeff j).natAbs ≤ nC * (2 ^ cbC * (2 * rbB)) := by
    intro l hl
    have hd := (H.hrows l hl).bnd.deg b hb
    have hc := (H.hrows l hl).bnd.coef b hb
    refine ⟨((witP_deg W nC cbC _).mul hd).mono (by omega), fun j => ?_⟩
    have h1 := natAbs_coeff_mul_le (witP_deg W nC cbC (ci.getD l 0)) (2 * rbB) hc j
    calc _ ≤ nrm nC (witP W nC cbC (ci.getD l 0)) * (2 * rbB) := h1
      _ ≤ nC * 2 ^ cbC * (2 * rbB) := Nat.mul_le_mul_right _ (H.nrm_wit l hl)
      _ = _ := by ring
  unfold tB
  constructor
  · refine Deg.sub (Deg.sum _ _ (fun l hl => (hterm l (Finset.mem_range.mp hl)).1)) ?_
    split_ifs
    · intro j hj
      rw [coeff_C, if_neg (by omega)]
    · exact Deg.zero _
  · intro j
    rw [coeff_sub]
    have h1 : ((∑ l ∈ Finset.range npt, witP W nC cbC (ci.getD l 0) * Δ l b).coeff j).natAbs ≤
        npt * (nC * (2 ^ cbC * (2 * rbB))) := by
      rw [finsetSum_coeff]
      calc _ ≤ ∑ l ∈ Finset.range npt, ((witP W nC cbC (ci.getD l 0) * Δ l b).coeff j).natAbs := Int.natAbs_sum_le _ _
        _ ≤ ∑ _l ∈ Finset.range npt, nC * (2 ^ cbC * (2 * rbB)) :=
          Finset.sum_le_sum (fun l hl => (hterm l (Finset.mem_range.mp hl)).2 j)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h2 : ((if b = i + 1 then C (oneE : ℤ) else 0 : Polynomial ℤ).coeff j).natAbs ≤ oneE := by
      split_ifs
      · rw [coeff_C]
        split_ifs <;> simp
      · simp
    have := Int.natAbs_sub_le ((∑ l ∈ Finset.range npt, witP W nC cbC (ci.getD l 0) * Δ l b).coeff j)
      ((if b = i + 1 then C (oneE : ℤ) else 0 : Polynomial ℤ).coeff j)
    omega

/-- the degrees and the coefficients of the slots of the errors -/
theorem TRow.tE_bnd (H : TRow W g g0 nd npt nC cbC KT rbB eB rows ci Δ eM eR) (v : ℕ) (hv : v < 2 * npt) :
    Deg nC (tE W nC cbC npt ci eM eR v) ∧ ∀ u, ((tE W nC cbC npt ci eM eR v).coeff u).natAbs ≤ eB * 2 ^ cbC := by
  have key : ∀ l, l < npt → ∀ (e : ℕ), e ≤ eB →
      Deg nC (C (e : ℤ) * witP W nC cbC (ci.getD l 0)) ∧
        ∀ u, ((C (e : ℤ) * witP W nC cbC (ci.getD l 0)).coeff u).natAbs ≤ eB * 2 ^ cbC := by
    intro l hl e he
    refine ⟨(witP_deg W nC cbC _).C_mul _, fun u => ?_⟩
    rw [coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul he ((H.wit l hl).2 u)
  unfold tE
  split_ifs with h
  · exact key v h _ (H.hrows v h).eMb
  · exact key (v - npt) (by omega) _ (H.hrows (v - npt) (by omega)).eRb

/-- the coefficients of the blocks -/
theorem tTau_block (W : ℕ) {g nd : ℕ} (nC cbC npt : ℕ) (hg : 0 < g) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ)
    (eM eR : ℕ → ℕ) (i oneE b k : ℕ) (hb : b < nd + 1) (hk : k < g) :
    tTau W g nd nC cbC npt ci Δ eM eR i oneE (g * b + k) = (tB W nC cbC npt ci Δ i oneE b).coeff k := by
  have h1 : g * (b + 1) ≤ g * (nd + 1) := Nat.mul_le_mul_left g (by omega)
  rw [Nat.mul_succ] at h1
  unfold tTau
  rw [if_pos (by omega), Nat.mul_add_div hg, Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

/-- the coefficients of the slots of the errors -/
theorem tTau_err (W g nd : ℕ) {nC : ℕ} (cbC : ℕ) {npt : ℕ} (hnC : 0 < nC) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ)
    (eM eR : ℕ → ℕ) (i oneE v j : ℕ) (hv : v < 2 * npt) (hj : j < nC) :
    tTau W g nd nC cbC npt ci Δ eM eR i oneE (g * (nd + 1) + (nC * v + j)) = (tE W nC cbC npt ci eM eR v).coeff j := by
  have h1 : nC * (v + 1) ≤ nC * (2 * npt) := Nat.mul_le_mul_left nC (by omega)
  rw [Nat.mul_succ] at h1
  unfold tTau
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, Nat.mul_add_div hnC, Nat.div_eq_of_lt hj,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem tTau_out (W g nd nC cbC npt : ℕ) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ) (eM eR : ℕ → ℕ) (i oneE t : ℕ)
    (ht : g * (nd + 1) + nC * (2 * npt) ≤ t) : tTau W g nd nC cbC npt ci Δ eM eR i oneE t = 0 := by
  unfold tTau
  rw [if_neg (by omega), if_neg (by omega)]

/-- the bound of the coefficients of a row of the test -/
theorem TRow.tTau_abs (H : TRow W g g0 nd npt nC cbC KT rbB eB rows ci Δ eM eR) (i oneE t : ℕ) :
    (tTau W g nd nC cbC npt ci Δ eM eR i oneE t).natAbs ≤ npt * (nC * (2 ^ cbC * (2 * rbB))) + oneE + eB * 2 ^ cbC := by
  have hg := H.hg
  have hnC := H.hnC
  unfold tTau
  split_ifs with h1 h2
  · have := (H.tB_bnd i oneE (t / g) ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact h1))).2 (t % g)
    omega
  · have := (H.tE_bnd ((t - g * (nd + 1)) / nC)
      ((Nat.div_lt_iff_lt_mul hnC).mpr (by rw [Nat.mul_comm (2 * npt) nC]; omega))).2 ((t - g * (nd + 1)) % nC)
    omega
  · simp

/-- the coefficients of the polynomial of a row of the test -/
theorem TRow.tX_coeff (H : TRow W g g0 nd npt nC cbC KT rbB eB rows ci Δ eM eR) (i oneE t : ℕ) :
    (tX W g nd nC cbC npt ci Δ eM eR i oneE).coeff t = tTau W g nd nC cbC npt ci Δ eM eR i oneE t := by
  have hg : 0 < g := by have := H.hg; omega
  have hnC := H.hnC
  have hB : ∀ b, b < nd + 1 → Deg g (tB W nC cbC npt ci Δ i oneE b) := fun b hb => (H.tB_bnd i oneE b hb).1
  have hE : ∀ v, v < 2 * npt → Deg nC (tE W nC cbC npt ci eM eR v) := fun v hv => (H.tE_bnd v hv).1
  unfold tX tTau
  rw [coeff_add, coeff_X_pow_mul']
  by_cases h1 : t < g * (nd + 1)
  · rw [if_pos h1, if_neg (by omega), add_zero]
    have e : t = g * (t / g) + t % g := (Nat.div_add_mod t g).symm
    conv_lhs => rw [e]
    rw [coeff_flat hB (t / g) (t % g) (Nat.mod_lt _ hg), if_pos]
    exact (Nat.div_lt_iff_lt_mul hg).mpr (by rw [Nat.mul_comm]; exact h1)
  · rw [if_neg h1, if_pos (by omega), (Deg.flat hB) t (by omega), zero_add]
    have e : t - g * (nd + 1) = nC * ((t - g * (nd + 1)) / nC) + (t - g * (nd + 1)) % nC := (Nat.div_add_mod _ nC).symm
    conv_lhs => rw [e]
    rw [coeff_flat hE _ _ (Nat.mod_lt _ hnC)]
    by_cases h2 : t < g * (nd + 1) + nC * (2 * npt)
    · rw [if_pos h2, if_pos]
      exact (Nat.div_lt_iff_lt_mul hnC).mpr (by rw [Nat.mul_comm (2 * npt) nC]; omega)
    · rw [if_neg h2, if_neg]
      intro h3
      have h4 := (Nat.div_lt_iff_lt_mul hnC).mp h3
      rw [Nat.mul_comm (2 * npt) nC] at h4
      omega

/-- the value of the polynomial of a row of the test -/
theorem tX_eval (W g : ℕ) {nd : ℕ} (nC cbC npt : ℕ) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ) (eM eR : ℕ → ℕ)
    (i oneE : ℕ) (hi : i < nd) :
    (tX W g nd nC cbC npt ci Δ eM eR i oneE).eval (2 ^ W) =
      (∑ l ∈ Finset.range npt, (witP W nC cbC (ci.getD l 0)).eval (2 ^ W) *
        ((flat g (nd + 1) (Δ l)).eval (2 ^ W) + (eM l : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * l)) +
          (eR l : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * npt + nC * l)))) - (oneE : ℤ) * 2 ^ (W * g * (i + 1)) := by
  unfold tX
  rw [eval_add, eval_mul, eval_pow, eval_X]
  have h1 : (flat g (nd + 1) (tB W nC cbC npt ci Δ i oneE)).eval (2 ^ W) =
      (∑ l ∈ Finset.range npt, (witP W nC cbC (ci.getD l 0)).eval (2 ^ W) * (flat g (nd + 1) (Δ l)).eval (2 ^ W)) -
        (oneE : ℤ) * 2 ^ (W * g * (i + 1)) := by
    have e : tB W nC cbC npt ci Δ i oneE = fun b => (∑ l ∈ Finset.range npt, witP W nC cbC (ci.getD l 0) * Δ l b) -
        (if b = i + 1 then C (oneE : ℤ) else 0) := rfl
    rw [e, flat_sub, eval_sub, eval_flat_unit W g (nd + 1) (i + 1) (by omega), ← flat_sum_mul, eval_finsetSum]
    simp only [eval_mul]
  have h2 : (flat nC (2 * npt) (tE W nC cbC npt ci eM eR)).eval (2 ^ W) =
      (∑ l ∈ Finset.range npt, (eM l : ℤ) * (witP W nC cbC (ci.getD l 0)).eval (2 ^ W) * (2 ^ (W * nC)) ^ l) +
      ∑ l ∈ Finset.range npt, (eR l : ℤ) * (witP W nC cbC (ci.getD l 0)).eval (2 ^ W) * (2 ^ (W * nC)) ^ (npt + l) := by
    rw [eval_flat, two_mul, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl (fun l hl => ?_)
      unfold tE
      rw [if_pos (Finset.mem_range.mp hl), eval_mul, eval_C]
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      unfold tE
      rw [if_neg (by omega), Nat.add_sub_cancel_left, eval_mul, eval_C]
  have p1 : ∀ l : ℕ, ((2 : ℤ) ^ W) ^ (g * (nd + 1)) * (2 ^ (W * nC)) ^ l = 2 ^ (W * ((nd + 1) * g + nC * l)) := by
    intro l
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have p2 : ∀ l : ℕ, ((2 : ℤ) ^ W) ^ (g * (nd + 1)) * (2 ^ (W * nC)) ^ (npt + l) =
      2 ^ (W * ((nd + 1) * g + nC * npt + nC * l)) := by
    intro l
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have e3 : ∀ l ∈ Finset.range npt, (witP W nC cbC (ci.getD l 0)).eval (2 ^ W) *
      ((flat g (nd + 1) (Δ l)).eval (2 ^ W) + (eM l : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * l)) +
        (eR l : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * npt + nC * l))) =
      (witP W nC cbC (ci.getD l 0)).eval (2 ^ W) * (flat g (nd + 1) (Δ l)).eval (2 ^ W) +
        ((2 : ℤ) ^ W) ^ (g * (nd + 1)) * ((eM l : ℤ) * (witP W nC cbC (ci.getD l 0)).eval (2 ^ W) * (2 ^ (W * nC)) ^ l) +
        ((2 : ℤ) ^ W) ^ (g * (nd + 1)) *
          ((eR l : ℤ) * (witP W nC cbC (ci.getD l 0)).eval (2 ^ W) * (2 ^ (W * nC)) ^ (npt + l)) := by
    intro l _
    rw [← p1 l, ← p2 l]
    ring
  rw [h1, h2, Finset.sum_congr rfl e3, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-- **The row of the test with the small bias** is the number of the coefficients `tTau`. -/
theorem TRow.testX_enc (H : TRow W g g0 nd npt nC cbC KT rbB eB rows ci Δ eM eR) (hgW : g + 9 ≤ W) (nsl : ℕ)
    (hnsl : nsl = g * (nd + 1) + nC * (2 * npt)) (hKT : W * (nsl + 1) ≤ KT) (i one e : ℕ) (hi : i < nd)
    (hdig : npt * (nC * (2 ^ cbC * (2 * rbB))) + one * 2 ^ e + eB * 2 ^ cbC < 2 ^ (W - (g + 9))) :
    Nat.land (Nat.sub (Nat.add (dotGoR ci rows 0)
        (Nat.add (Nat.add (2 ^ (W - (g + 9)) * ones W nsl) (2 ^ KT))
          (Nat.sub (2 ^ KT) (Nat.land (Nat.mul (2 ^ cbC * ones W nC) (sumN rows)) (2 ^ KT - 1)))))
        (Nat.shiftLeft (Nat.shiftLeft one e) (Nat.mul (W * g) (i + 1)))) (2 ^ KT - 1) =
      enc W (2 ^ (W - (g + 9))) nsl (tTau W g nd nC cbC npt ci Δ eM eR i (one * 2 ^ e)) := by
  have hg := H.hg
  have hW : 0 < W := by omega
  have habs := H.tTau_abs i (one * 2 ^ e)
  have hp : (2 : ℕ) ^ (W - (g + 9)) + 2 ^ (W - (g + 9)) ≤ 2 ^ W := by
    calc (2 : ℕ) ^ (W - (g + 9)) + 2 ^ (W - (g + 9)) = 2 ^ (W - (g + 9) + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpZ : (((2 : ℕ) ^ (W - (g + 9)) : ℕ) : ℤ) + ((2 : ℕ) ^ (W - (g + 9)) : ℕ) ≤ (2 : ℤ) ^ W := by exact_mod_cast hp
  have hin : InR W (((2 : ℕ) ^ (W - (g + 9)) : ℕ) : ℤ) nsl (tTau W g nd nC cbC npt ci Δ eM eR i (one * 2 ^ e)) := by
    intro t _
    have h1 := habs t
    constructor <;> omega
  have hsub : Nat.shiftLeft (Nat.shiftLeft one e) (Nat.mul (W * g) (i + 1)) = one * 2 ^ e * 2 ^ (W * g * (i + 1)) := by
    show (one <<< e) <<< (W * g * (i + 1)) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have hsub2 : one * 2 ^ e * 2 ^ (W * g * (i + 1)) ≤ 2 ^ KT := by
    have h1 : one * 2 ^ e ≤ 2 ^ W := by omega
    have h2 : W * g * (i + 1) + W ≤ KT := by
      have h3 : g * (i + 1) ≤ g * (nd + 1) := Nat.mul_le_mul_left g (by omega)
      have h4 : W * (g * (i + 1)) ≤ W * nsl := Nat.mul_le_mul_left W (by omega)
      rw [Nat.mul_succ] at hKT
      rw [Nat.mul_assoc]
      omega
    calc one * 2 ^ e * 2 ^ (W * g * (i + 1)) ≤ 2 ^ W * 2 ^ (W * g * (i + 1)) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (W * g * (i + 1) + W) := by rw [← pow_add, Nat.add_comm]
      _ ≤ 2 ^ KT := Nat.pow_le_pow_right (by norm_num) h2
  have hval : (∑ l ∈ Finset.range rows.length, (witP W nC cbC (ci.getD l 0)).eval (2 ^ W) *
        ((flat g (nd + 1) (Δ l)).eval (2 ^ W) + (eM l : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * l)) +
          (eR l : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * npt + nC * l)))) -
        ((one * 2 ^ e * 2 ^ (W * g * (i + 1)) : ℕ) : ℤ) =
      ∑ t ∈ Finset.range nsl, tTau W g nd nC cbC npt ci Δ eM eR i (one * 2 ^ e) t * (2 ^ W) ^ t := by
    have hdegX : Deg nsl (tX W g nd nC cbC npt ci Δ eM eR i (one * 2 ^ e)) := fun t ht => by
      rw [H.tX_coeff, tTau_out _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
    have h1 := hdegX.eval (2 ^ W)
    rw [Finset.sum_congr rfl (fun t _ => by rw [H.tX_coeff]), tX_eval W g nC cbC npt ci Δ eM eR i (one * 2 ^ e) hi] at h1
    rw [h1, H.hlen]
    push_cast
    ring
  rw [hsub]
  have key := testX_core hW (by rw [Nat.mul_succ] at hKT; omega : W * nsl ≤ KT) (2 ^ (W - (g + 9))) rows ci
    (H.hci.trans H.hlen.symm) (2 ^ cbC * ones W nC)
    (fun l => (witP W nC cbC (ci.getD l 0)).eval (2 ^ W))
    (fun l => (flat g (nd + 1) (Δ l)).eval (2 ^ W) + (eM l : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * l)) +
      (eR l : ℤ) * 2 ^ (W * ((nd + 1) * g + nC * npt + nC * l)))
    (fun l hl => (H.hrows l (by rw [← H.hlen]; exact hl)).cong)
    (fun l hl => (H.wit l (by rw [← H.hlen]; exact hl)).1)
    (one * 2 ^ e * 2 ^ (W * g * (i + 1))) hsub2 (tTau W g nd nC cbC npt ci Δ eM eR i (one * 2 ^ e)) hin hval
  have e2 : (((2 : ℕ) ^ (W - (g + 9)) : ℕ) : ℤ) = (2 : ℤ) ^ (W - (g + 9)) := by push_cast; rfl
  rw [e2] at key
  exact key

end row

end Direct8.V2
end
end

-- ===================== Direct8.V2.TestE =====================
section


/-!
# Version 2, stage C: the sums of a row of the test

The sums `qOf`, `eOf` of the checker for a row of the test are sums of the absolute values of the Chebyshev
coefficients of the blocks of the row (`tN`) and of the errors of the points times the norms of the witness
(`TRow.test_spec`); `testGo_spec`: the facts of the rows of the test.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

set_option maxRecDepth 100000

theorem chC_abs_le {g : ℕ} (hg : 1 ≤ g) (nlo : ℕ) (τ : ℕ → ℤ) (τmax : ℕ) (hτ : ∀ t, (τ t).natAbs ≤ τmax) (t : ℕ) :
    (chC g nlo τ t).natAbs ≤ 2 ^ (g - 1) * (g * τmax) := by
  unfold chC
  split_ifs
  · exact chT_abs_le g _ τmax (fun k => hτ _) _
  · calc (τ t).natAbs ≤ τmax := hτ t
      _ = 1 * (1 * τmax) := by ring
      _ ≤ 2 ^ (g - 1) * (g * τmax) := Nat.mul_le_mul Nat.one_le_two_pow (Nat.mul_le_mul_right _ hg)

/-- the digits of the transformed rows are small -/
theorem digits_small {W g : ℕ} (hg : 1 ≤ g) (hg256 : g ≤ 256) (hgW : g + 9 ≤ W) (nsl τmax : ℕ)
    (h : nsl * τmax < 2 ^ (W - (g + 9))) : nsl * (2 ^ (g - 1) * (g * τmax)) < 2 ^ W - 1 := by
  have h1 : 2 ^ (g - 1) * 256 * 2 ^ (W - (g + 9)) = 2 ^ (W - 2) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add, ← pow_add]
    congr 1
    omega
  have h2 := (pow_sub2_lt (by omega : 2 ≤ W)).2
  have h3 : nsl * (2 ^ (g - 1) * (g * τmax)) ≤ 2 ^ (g - 1) * 256 * (nsl * τmax) := by
    calc nsl * (2 ^ (g - 1) * (g * τmax)) = 2 ^ (g - 1) * g * (nsl * τmax) := by ring
      _ ≤ 2 ^ (g - 1) * 256 * (nsl * τmax) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg256)
  have h4 : 2 ^ (g - 1) * 256 * (nsl * τmax + 1) ≤ 2 ^ (g - 1) * 256 * 2 ^ (W - (g + 9)) := Nat.mul_le_mul_left _ h
  have h5 : 0 < 2 ^ (g - 1) * 256 := by positivity
  rw [Nat.mul_add, Nat.mul_one, h1] at h4
  omega

/-- the digits of the transformed row of the test -/
def tD (W g nd nC cbC npt : ℕ) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ) (eM eR : ℕ → ℕ) (i oneE : ℕ) (t : ℕ) : ℕ :=
  (chC g (g * (nd + 1)) (tTau W g nd nC cbC npt ci Δ eM eR i oneE) t).natAbs

theorem tD_block (W : ℕ) {g nd : ℕ} (nC cbC npt : ℕ) (hg : 0 < g) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ)
    (eM eR : ℕ → ℕ) (i oneE b u : ℕ) (hb : b < nd + 1) (hu : u < g) :
    tD W g nd nC cbC npt ci Δ eM eR i oneE (g * b + u) =
      (chT g (fun k => (tB W nC cbC npt ci Δ i oneE b).coeff k) g u).natAbs := by
  have h1 : g * (b + 1) ≤ g * (nd + 1) := Nat.mul_le_mul_left g (by omega)
  rw [Nat.mul_succ] at h1
  unfold tD chC
  rw [if_pos (by omega), Nat.mul_add_div hg, Nat.div_eq_of_lt hu, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hu,
    chT_congr g _ (fun k => (tB W nC cbC npt ci Δ i oneE b).coeff k)
      (fun k hk => tTau_block W nC cbC npt hg ci Δ eM eR i oneE b k hb hk) g le_rfl]

theorem tD_errM (W g nd : ℕ) {nC : ℕ} (cbC : ℕ) {npt : ℕ} (hnC : 0 < nC) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ)
    (eM eR : ℕ → ℕ) (i oneE v j : ℕ) (hv : v < npt) (hj : j < nC) :
    tD W g nd nC cbC npt ci Δ eM eR i oneE (g * (nd + 1) + (nC * v + j)) =
      eM v * ((witP W nC cbC (ci.getD v 0)).coeff j).natAbs := by
  unfold tD chC
  rw [if_neg (by omega), tTau_err W g nd cbC hnC ci Δ eM eR i oneE v j (by omega) hj]
  unfold tE
  rw [if_pos hv, coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]

theorem tD_errR (W g nd : ℕ) {nC : ℕ} (cbC : ℕ) {npt : ℕ} (hnC : 0 < nC) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ)
    (eM eR : ℕ → ℕ) (i oneE v j : ℕ) (hv : v < npt) (hj : j < nC) :
    tD W g nd nC cbC npt ci Δ eM eR i oneE (g * (nd + 1) + nC * npt + (nC * v + j)) =
      eR v * ((witP W nC cbC (ci.getD v 0)).coeff j).natAbs := by
  have e : g * (nd + 1) + nC * npt + (nC * v + j) = g * (nd + 1) + (nC * (npt + v) + j) := by ring
  rw [e]
  unfold tD chC
  rw [if_neg (by omega), tTau_err W g nd cbC hnC ci Δ eM eR i oneE (npt + v) j (by omega) hj]
  unfold tE
  rw [if_neg (by omega), Nat.add_sub_cancel_left, coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]

theorem sum_tD_block (W : ℕ) {g nd : ℕ} (nC cbC npt : ℕ) (hg : 0 < g) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ)
    (eM eR : ℕ → ℕ) (i oneE b : ℕ) (hb : b < nd + 1) :
    ∑ u ∈ Finset.range g, tD W g nd nC cbC npt ci Δ eM eR i oneE (g * b + u) = tN g (tB W nC cbC npt ci Δ i oneE b) :=
  Finset.sum_congr rfl (fun u hu => tD_block W nC cbC npt hg ci Δ eM eR i oneE b u hb (Finset.mem_range.mp hu))

theorem sum_tD_errM (W g nd : ℕ) {nC : ℕ} (cbC : ℕ) {npt : ℕ} (hnC : 0 < nC) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ)
    (eM eR : ℕ → ℕ) (i oneE : ℕ) :
    ∑ u ∈ Finset.range (nC * npt), tD W g nd nC cbC npt ci Δ eM eR i oneE (g * (nd + 1) + u) =
      ∑ l ∈ Finset.range npt, eM l * nrm nC (witP W nC cbC (ci.getD l 0)) := by
  rw [sum_range_mul nC (fun u => tD W g nd nC cbC npt ci Δ eM eR i oneE (g * (nd + 1) + u)) npt]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  unfold nrm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j hj =>
    tD_errM W g nd cbC hnC ci Δ eM eR i oneE v j (Finset.mem_range.mp hv) (Finset.mem_range.mp hj))

theorem sum_tD_errR (W g nd : ℕ) {nC : ℕ} (cbC : ℕ) {npt : ℕ} (hnC : 0 < nC) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ)
    (eM eR : ℕ → ℕ) (i oneE : ℕ) :
    ∑ u ∈ Finset.range (nC * npt), tD W g nd nC cbC npt ci Δ eM eR i oneE (g * (nd + 1) + nC * npt + u) =
      ∑ l ∈ Finset.range npt, eR l * nrm nC (witP W nC cbC (ci.getD l 0)) := by
  rw [sum_range_mul nC (fun u => tD W g nd nC cbC npt ci Δ eM eR i oneE (g * (nd + 1) + nC * npt + u)) npt]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  unfold nrm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j hj =>
    tD_errR W g nd cbC hnC ci Δ eM eR i oneE v j (Finset.mem_range.mp hv) (Finset.mem_range.mp hj))

/-- the sum `qOf` of the checker for a number with small digits -/
theorem qOf_num {W g r : ℕ} (cert : Cert2) (rows : List ℕ) (npt nsl KT : ℕ) (hW : 2 ≤ W) (hg : 0 < g)
    (hnsl : nsl = g * (cert.es.length + 1) + cert.nC * (2 * npt))
    (hemax : ∀ j, j < cert.es.length → cert.es.getD j 0 ≤ cert.emax)
    (d : ℕ → ℕ) (hd : ∀ t, t < nsl → d t < 2 ^ W) (hs : ∑ t ∈ Finset.range nsl, d t < 2 ^ W - 1) :
    qOf (mkTestC (mkShp W g r) cert rows cert.es.length nsl (W * (g * (cert.es.length + 1))) (W * (cert.nC * npt)) KT)
        (numW W nsl d) =
      ∑ j ∈ Finset.range cert.es.length, (∑ u ∈ Finset.range g, d (g * (j + 1) + u)) * 2 ^ (cert.emax - cert.es.getD j 0) +
        (∑ u ∈ Finset.range (cert.nC * npt), d (g * (cert.es.length + 1) + u)) * 2 ^ (cert.emax + (g - 1)) := by
  have hn : g * (1 + cert.es.length) ≤ nsl := by rw [hnsl, Nat.add_comm 1]; exact Nat.le_add_right _ _
  have h2 : cert.nC * npt ≤ cert.nC * (2 * npt) := Nat.mul_le_mul_left _ (by omega)
  have hw := wsum_eq (r := r) hW hg nsl cert.emax cert.es hn hemax d hd hs
  have hM := dsum_range hW nsl (g * (cert.es.length + 1)) (cert.nC * npt) (by omega) d hd hs
  show wsum (2 ^ W - 1) (numW W nsl d) (masksE (mkShp W g r) cert.es (cert.emax + 1) 0) cert.emax +
    (dsum (2 ^ W - 1) (numW W nsl d) ((2 ^ (W * (cert.nC * npt)) - 1) <<< (W * (g * (cert.es.length + 1))))) <<<
      (cert.emax + (g - 1)) = _
  rw [hw, hM, Nat.shiftLeft_eq]

/-- the sum `eOf` of the checker for a number with small digits -/
theorem eOf_num {W g r : ℕ} (cert : Cert2) (rows : List ℕ) (npt nsl KT : ℕ) (hW : 2 ≤ W)
    (hnsl : nsl = g * (cert.es.length + 1) + cert.nC * (2 * npt))
    (d : ℕ → ℕ) (hd : ∀ t, t < nsl → d t < 2 ^ W) (hs : ∑ t ∈ Finset.range nsl, d t < 2 ^ W - 1) :
    eOf (mkTestC (mkShp W g r) cert rows cert.es.length nsl (W * (g * (cert.es.length + 1))) (W * (cert.nC * npt)) KT)
        (numW W nsl d) =
      ∑ u ∈ Finset.range g, d u +
        (∑ u ∈ Finset.range (cert.nC * npt), d (g * (cert.es.length + 1) + cert.nC * npt + u)) * 2 ^ (g - 1) := by
  have h2 : cert.nC * (2 * npt) = cert.nC * npt + cert.nC * npt := by ring
  have h3 : g * 1 ≤ g * (cert.es.length + 1) := Nat.mul_le_mul_left g (by omega)
  rw [Nat.mul_one] at h3
  have hR := dsum_range hW nsl (g * (cert.es.length + 1) + cert.nC * npt) (cert.nC * npt) (by omega) d hd hs
  have h0 := dsum_range hW nsl 0 g (by omega) d hd hs
  rw [Nat.mul_zero, Nat.shiftLeft_zero] at h0
  show dsum (2 ^ W - 1) (numW W nsl d) (2 ^ (W * g) - 1) +
    (dsum (2 ^ W - 1) (numW W nsl d)
      ((2 ^ (W * (cert.nC * npt)) - 1) <<< (W * (g * (cert.es.length + 1)) + W * (cert.nC * npt)))) <<< (g - 1) = _
  rw [← Nat.mul_add, hR, h0, Nat.shiftLeft_eq]
  congr 1
  exact Finset.sum_congr rfl (fun u _ => by rw [Nat.zero_add])

section row
variable {W g g0 npt KT rbB eB : ℕ} {cert : Cert2} {rows ci : List ℕ} {Δ : ℕ → ℕ → Polynomial ℤ} {eM eR : ℕ → ℕ}

/-- **The sums of a row of the test.** -/
theorem TRow.test_spec (H : TRow W g g0 cert.es.length npt cert.nC cert.cbC KT rbB eB rows ci Δ eM eR)
    (hg256 : g ≤ 256) (hgW : g + 9 ≤ W) (r : ℕ)
    (hemax : ∀ j, j < cert.es.length → cert.es.getD j 0 ≤ cert.emax)
    (nsl wpos wlen : ℕ) (hnsl : nsl = g * (cert.es.length + 1) + cert.nC * (2 * npt))
    (hwpos : wpos = W * (g * (cert.es.length + 1))) (hwlen : wlen = W * (cert.nC * npt)) (hKT : W * (nsl + 1) ≤ KT)
    (i e : ℕ) (hi : i < cert.es.length)
    (hdig : nsl * (npt * (cert.nC * (2 ^ cert.cbC * (2 * rbB))) + 2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e +
      eB * 2 ^ cert.cbC) < 2 ^ (W - (g + 9))) :
    qOf (mkTestC (mkShp W g r) cert rows cert.es.length nsl wpos wlen KT)
        (testRow (mkTestC (mkShp W g r) cert rows cert.es.length nsl wpos wlen KT) ci e i) =
      ∑ j ∈ Finset.range cert.es.length,
          tN g (tB W cert.nC cert.cbC npt ci Δ i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) (j + 1)) *
            2 ^ (cert.emax - cert.es.getD j 0) +
        (∑ l ∈ Finset.range npt, eM l * nrm cert.nC (witP W cert.nC cert.cbC (ci.getD l 0))) * 2 ^ (cert.emax + (g - 1)) ∧
    eOf (mkTestC (mkShp W g r) cert rows cert.es.length nsl wpos wlen KT)
        (testRow (mkTestC (mkShp W g r) cert rows cert.es.length nsl wpos wlen KT) ci e i) =
      tN g (tB W cert.nC cert.cbC npt ci Δ i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) 0) +
        (∑ l ∈ Finset.range npt, eR l * nrm cert.nC (witP W cert.nC cert.cbC (ci.getD l 0))) * 2 ^ (g - 1) := by
  subst hwpos hwlen
  have hg := H.hg
  have hnC := H.hnC
  have hW2 : 2 ≤ W := by omega
  have hg0 : 0 < g := by omega
  have hpos : 0 < nsl := by
    have : 0 < g * (cert.es.length + 1) := Nat.mul_pos hg0 (Nat.succ_pos _)
    omega
  have hτ := H.tTau_abs i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e)
  have hmax := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hpos) hdig
  have hX := H.testX_enc hgW nsl hnsl hKT i (2 ^ (2 * cert.S1 - r + cert.SC)) e hi hmax
  have hnum := testRow_num (W := W) (nb := cert.es.length + 1) (nsl := nsl) hg hg256 hgW
    (by rw [hnsl]; exact Nat.le_add_right _ _) _ _ hτ hmax
  -- the row of the test is the number of the digits `tD`
  have hrow : testRow (mkTestC (mkShp W g r) cert rows cert.es.length nsl (W * (g * (cert.es.length + 1)))
        (W * (cert.nC * npt)) KT) ci e i =
      numW W nsl (tD W g cert.es.length cert.nC cert.cbC npt ci Δ eM eR i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e)) := by
    have hT : testRow (mkTestC (mkShp W g r) cert rows cert.es.length nsl (W * (g * (cert.es.length + 1)))
        (W * (cert.nC * npt)) KT) ci e i =
      pabsB W (biasOf W nsl) (2 ^ (W * nsl) - 1)
        (Nat.add (Nat.add (cheb W g ((2 ^ W - 1) * ones (W * g) (cert.es.length + 1))
            (Nat.land (testX (mkTestC (mkShp W g r) cert rows cert.es.length nsl (W * (g * (cert.es.length + 1)))
              (W * (cert.nC * npt)) KT) ci e i) (2 ^ (W * (g * (cert.es.length + 1))) - 1)))
          (Nat.sub (testX (mkTestC (mkShp W g r) cert rows cert.es.length nsl (W * (g * (cert.es.length + 1)))
              (W * (cert.nC * npt)) KT) ci e i)
            (Nat.land (testX (mkTestC (mkShp W g r) cert rows cert.es.length nsl (W * (g * (cert.es.length + 1)))
              (W * (cert.nC * npt)) KT) ci e i) (2 ^ (W * (g * (cert.es.length + 1))) - 1))))
          (Nat.sub (Nat.sub (biasOf W nsl) (cheb W g ((2 ^ W - 1) * ones (W * g) (cert.es.length + 1))
              (2 ^ (W - (g + 9)) * ones W ((cert.es.length + 1) * g))))
            (Nat.sub (2 ^ (W - (g + 9)) * ones W nsl) (2 ^ (W - (g + 9)) * ones W ((cert.es.length + 1) * g))))) := rfl
    have hX' : testX (mkTestC (mkShp W g r) cert rows cert.es.length nsl (W * (g * (cert.es.length + 1)))
        (W * (cert.nC * npt)) KT) ci e i =
      enc W (2 ^ (W - (g + 9))) nsl
        (tTau W g cert.es.length cert.nC cert.cbC npt ci Δ eM eR i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e)) := hX
    rw [hT, hX', Nat.mul_comm (cert.es.length + 1) g]
    exact hnum
  -- the digits
  have hdle : ∀ t, tD W g cert.es.length cert.nC cert.cbC npt ci Δ eM eR i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) t ≤
      2 ^ (g - 1) * (g * (npt * (cert.nC * (2 ^ cert.cbC * (2 * rbB))) + 2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e +
        eB * 2 ^ cert.cbC)) := fun t => chC_abs_le (by omega) _ _ _ hτ t
  have hsmall := digits_small (by omega : 1 ≤ g) hg256 hgW _ _ hdig
  have hs : ∑ t ∈ Finset.range nsl,
      tD W g cert.es.length cert.nC cert.cbC npt ci Δ eM eR i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) t < 2 ^ W - 1 := by
    calc _ ≤ ∑ _t ∈ Finset.range nsl, 2 ^ (g - 1) * (g * (npt * (cert.nC * (2 ^ cert.cbC * (2 * rbB))) +
          2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e + eB * 2 ^ cert.cbC)) := Finset.sum_le_sum (fun t _ => hdle t)
      _ = nsl * (2 ^ (g - 1) * (g * (npt * (cert.nC * (2 ^ cert.cbC * (2 * rbB))) +
          2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e + eB * 2 ^ cert.cbC))) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ < 2 ^ W - 1 := hsmall
  have hd : ∀ t, t < nsl →
      tD W g cert.es.length cert.nC cert.cbC npt ci Δ eM eR i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) t < 2 ^ W := by
    intro t ht
    have h1 := Finset.single_le_sum
      (f := fun t => tD W g cert.es.length cert.nC cert.cbC npt ci Δ eM eR i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
    beta_reduce at h1
    omega
  rw [hrow]
  constructor
  · rw [qOf_num cert rows npt nsl KT hW2 hg0 hnsl hemax _ hd hs, sum_tD_errM W g cert.es.length cert.cbC hnC]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by
      rw [sum_tD_block W cert.nC cert.cbC npt hg0 ci Δ eM eR i _ (j + 1) (by have := Finset.mem_range.mp hj; omega)])
  · rw [eOf_num cert rows npt nsl KT hW2 hnsl _ hd hs, sum_tD_errR W g cert.es.length cert.cbC hnC]
    congr 1
    have h0 := sum_tD_block (nd := cert.es.length) W cert.nC cert.cbC npt hg0 ci Δ eM eR i
      (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) 0 (Nat.succ_pos _)
    rw [← h0]
    exact Finset.sum_congr rfl (fun u _ => by rw [Nat.mul_zero, Nat.zero_add])

end row

/-- the facts of the rows of the test -/
theorem testGo_spec (T : TestC) (qB eT : ℕ) : ∀ (cs : List (List ℕ)) (es : List ℕ) (i : ℕ),
    testGo T qB eT cs es i = true → cs.length = es.length ∧ ∀ j, j < cs.length →
      qOf T (testRow T (cs.getD j []) (es.getD j 0) (i + j)) ≤ qB ∧
      eOf T (testRow T (cs.getD j []) (es.getD j 0) (i + j)) ≤ eT ∧
      litsOkR T.hiC T.limC (cs.getD j []) = true ∧ (cs.getD j []).length = T.rows.length
  | [], [], _, _ => ⟨rfl, fun j hj => by simp at hj⟩
  | [], _ :: _, _, h => by simp [testGo] at h
  | _ :: _, [], _, h => by simp [testGo] at h
  | ci :: cs, e :: es, i, h => by
    have h' : (Nat.ble (qOf T (testRow T ci e i)) qB && Nat.ble (eOf T (testRow T ci e i)) eT &&
        litsOkR T.hiC T.limC ci && Nat.beq ci.length T.rows.length && testGo T qB eT cs es (i + 1)) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
    obtain ⟨g1, g2⟩ := testGo_spec T qB eT cs es (i + 1) h5
    refine ⟨by rw [List.length_cons, List.length_cons, g1], fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨(ble_true_iff _ _).mp h1, (ble_true_iff _ _).mp h2, h3, Nat.eq_of_beq_eq_true h4⟩
    | succ j =>
      have := g2 j (by simpa using hj)
      rw [show i + 1 + j = i + (j + 1) by ring] at this
      exact this

/-- the literals of a row of the witness -/
theorem litsOkR_spec (hi lim : ℕ) : ∀ (ci : List ℕ), litsOkR hi lim ci = true →
    ∀ l, l < ci.length → Nat.beq (Nat.land (ci.getD l 0) hi) 0 = true ∧ Nat.blt (ci.getD l 0) lim = true
  | [], _, l, hl => by simp at hl
  | b :: bs, h, l, hl => by
    have h' : (Nat.beq (Nat.land b hi) 0 && Nat.blt b lim && litsOkR hi lim bs) = true := h
    simp only [Bool.and_eq_true] at h'
    cases l with
    | zero => exact ⟨h'.1.1, h'.1.2⟩
    | succ l =>
      have := litsOkR_spec hi lim bs h'.2 l (by simpa using hl)
      simpa using this

end Direct8.V2
end
end

-- ===================== Direct8.V2.TestF =====================
section


/-!
# Version 2, stage C: a row of the test on the reals

For `|x| ≤ 1` the value of a block of a row of the test is bounded by the sum of the absolute values of its
Chebyshev coefficients (`abs_evR_tN`). With the errors of the rows of the points this gives the two inequalities
of a row of the system of the corrections (`TRow.test_final`): for real numbers `TV l j`, `T0 l` that the blocks
of the rows approximate,

* `∑ⱼ 2^(emax - eⱼ) |∑ₗ cₗ TV l j - [j = i] one 2^e| ≤ qB / 2^(g-1)`,
* `|∑ₗ cₗ T0 l| ≤ eT / 2^(g-1)`,

`cₗ` the values of the polynomials of the witness.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

set_option maxRecDepth 100000

theorem evR_tB (W nC cbC npt : ℕ) (ci : List ℕ) (Δ : ℕ → ℕ → Polynomial ℤ) (i oneE b : ℕ) (x : ℝ) :
    evR (tB W nC cbC npt ci Δ i oneE b) x =
      (∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * evR (Δ l b) x) -
        (if b = i + 1 then (oneE : ℝ) else 0) := by
  unfold tB
  rw [evR_sub, evR_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun l _ => evR_mul _ _ _)
  · split_ifs
    · rw [evR_C, Int.cast_natCast]
    · exact evR_zero x

/-- the bound of a polynomial on `[-1, 1]` by its Chebyshev coefficients -/
theorem abs_evR_tN {g : ℕ} (hg : 1 ≤ g) {P : Polynomial ℤ} (hP : Deg g P) {x : ℝ} (hx : |x| ≤ 1) :
    |evR P x| ≤ (tN g P : ℝ) / 2 ^ (g - 1) := by
  rw [evR_eq_sum hP]
  have h := cheb_bound g hg (fun k => P.coeff k) x hx
  unfold tN
  rw [Nat.cast_sum]
  exact h

section row
variable {W g g0 nd npt nC cbC KT rbB eB : ℕ} {rows ci : List ℕ} {Δ : ℕ → ℕ → Polynomial ℤ} {eM eR : ℕ → ℕ}

/-- **A row of the test on the reals.** -/
theorem TRow.test_real (H : TRow W g g0 nd npt nC cbC KT rbB eB rows ci Δ eM eR) (i oneE : ℕ) (x : ℝ) (hx : |x| ≤ 1)
    (TV : ℕ → ℕ → ℝ) (T0 : ℕ → ℝ)
    (hM : ∀ l, l < npt → ∑ j ∈ Finset.range nd, |evR (Δ l (j + 1)) x - TV l j| ≤ eM l)
    (hR : ∀ l, l < npt → |evR (Δ l 0) x - T0 l| ≤ eR l)
    (wt : ℕ → ℕ) (wmax : ℕ) (hwt : ∀ j, j < nd → wt j ≤ wmax) :
    (∑ j ∈ Finset.range nd, (wt j : ℝ) *
        |(∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * TV l j) - (if j = i then (oneE : ℝ) else 0)| ≤
      (∑ j ∈ Finset.range nd, (tN g (tB W nC cbC npt ci Δ i oneE (j + 1)) : ℝ) * wt j) / 2 ^ (g - 1) +
        (∑ l ∈ Finset.range npt, (eM l : ℝ) * nrm nC (witP W nC cbC (ci.getD l 0))) * wmax) ∧
    |∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * T0 l| ≤
      (tN g (tB W nC cbC npt ci Δ i oneE 0) : ℝ) / 2 ^ (g - 1) +
        ∑ l ∈ Finset.range npt, (eR l : ℝ) * nrm nC (witP W nC cbC (ci.getD l 0)) := by
  have hg1 : 1 ≤ g := by have := H.hg; omega
  have hcb : ∀ l, |evR (witP W nC cbC (ci.getD l 0)) x| ≤ (nrm nC (witP W nC cbC (ci.getD l 0)) : ℝ) :=
    fun l => abs_evR_le (witP_deg W nC cbC _) hx
  have hTB : ∀ b, b < nd + 1 →
      |evR (tB W nC cbC npt ci Δ i oneE b) x| ≤ (tN g (tB W nC cbC npt ci Δ i oneE b) : ℝ) / 2 ^ (g - 1) :=
    fun b hb => abs_evR_tN hg1 (H.tB_bnd i oneE b hb).1 hx
  constructor
  · -- one direction
    have hj : ∀ j, j < nd →
        |(∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * TV l j) - (if j = i then (oneE : ℝ) else 0)| ≤
          (tN g (tB W nC cbC npt ci Δ i oneE (j + 1)) : ℝ) / 2 ^ (g - 1) +
            ∑ l ∈ Finset.range npt, |evR (witP W nC cbC (ci.getD l 0)) x| * |evR (Δ l (j + 1)) x - TV l j| := by
      intro j hj
      have e1 : (∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * TV l j) -
            (if j = i then (oneE : ℝ) else 0) =
          evR (tB W nC cbC npt ci Δ i oneE (j + 1)) x -
            ∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * (evR (Δ l (j + 1)) x - TV l j) := by
        rw [evR_tB]
        have e2 : (if j + 1 = i + 1 then (oneE : ℝ) else 0) = if j = i then (oneE : ℝ) else 0 := by
          by_cases h : j = i
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        rw [e2]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [e1]
      calc _ ≤ |evR (tB W nC cbC npt ci Δ i oneE (j + 1)) x| +
            |∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * (evR (Δ l (j + 1)) x - TV l j)| := abs_sub _ _
        _ ≤ _ := add_le_add (hTB (j + 1) (by omega))
            ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun l _ => abs_mul _ _))))
    have hsum2 : ∑ j ∈ Finset.range nd, ∑ l ∈ Finset.range npt,
          |evR (witP W nC cbC (ci.getD l 0)) x| * |evR (Δ l (j + 1)) x - TV l j| ≤
        ∑ l ∈ Finset.range npt, (eM l : ℝ) * nrm nC (witP W nC cbC (ci.getD l 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun l hl => ?_)
      rw [← Finset.mul_sum, mul_comm |evR (witP W nC cbC (ci.getD l 0)) x| _]
      exact mul_le_mul (hM l (Finset.mem_range.mp hl)) (hcb l) (abs_nonneg _) (Nat.cast_nonneg _)
    have hw : (0 : ℝ) ≤ wmax := Nat.cast_nonneg _
    calc ∑ j ∈ Finset.range nd, (wt j : ℝ) *
          |(∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * TV l j) - (if j = i then (oneE : ℝ) else 0)|
        ≤ ∑ j ∈ Finset.range nd, ((tN g (tB W nC cbC npt ci Δ i oneE (j + 1)) : ℝ) * wt j / 2 ^ (g - 1) +
            (wmax : ℝ) * ∑ l ∈ Finset.range npt,
              |evR (witP W nC cbC (ci.getD l 0)) x| * |evR (Δ l (j + 1)) x - TV l j|) := by
          refine Finset.sum_le_sum (fun j hjm => ?_)
          have hj' := Finset.mem_range.mp hjm
          have h1 := hj j hj'
          have hw0 : (0 : ℝ) ≤ wt j := Nat.cast_nonneg _
          have hw1 : (wt j : ℝ) ≤ wmax := by exact_mod_cast hwt j hj'
          have hS : 0 ≤ ∑ l ∈ Finset.range npt,
              |evR (witP W nC cbC (ci.getD l 0)) x| * |evR (Δ l (j + 1)) x - TV l j| :=
            Finset.sum_nonneg (fun l _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
          have h2 := mul_le_mul_of_nonneg_left h1 hw0
          have h3 := mul_le_mul_of_nonneg_right hw1 hS
          have e : (wt j : ℝ) * ((tN g (tB W nC cbC npt ci Δ i oneE (j + 1)) : ℝ) / 2 ^ (g - 1) +
                ∑ l ∈ Finset.range npt, |evR (witP W nC cbC (ci.getD l 0)) x| * |evR (Δ l (j + 1)) x - TV l j|) =
              (tN g (tB W nC cbC npt ci Δ i oneE (j + 1)) : ℝ) * wt j / 2 ^ (g - 1) +
                (wt j : ℝ) * ∑ l ∈ Finset.range npt,
                  |evR (witP W nC cbC (ci.getD l 0)) x| * |evR (Δ l (j + 1)) x - TV l j| := by ring
          rw [e] at h2
          linarith
      _ = (∑ j ∈ Finset.range nd, (tN g (tB W nC cbC npt ci Δ i oneE (j + 1)) : ℝ) * wt j) / 2 ^ (g - 1) +
            (wmax : ℝ) * ∑ j ∈ Finset.range nd, ∑ l ∈ Finset.range npt,
              |evR (witP W nC cbC (ci.getD l 0)) x| * |evR (Δ l (j + 1)) x - TV l j| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hsum2 hw
          linarith
  · -- the right-hand side
    have e1 : ∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * T0 l =
        evR (tB W nC cbC npt ci Δ i oneE 0) x -
          ∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * (evR (Δ l 0) x - T0 l) := by
      rw [evR_tB, if_neg (by omega)]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e1]
    calc _ ≤ |evR (tB W nC cbC npt ci Δ i oneE 0) x| +
          |∑ l ∈ Finset.range npt, evR (witP W nC cbC (ci.getD l 0)) x * (evR (Δ l 0) x - T0 l)| := abs_sub _ _
      _ ≤ _ := add_le_add (hTB 0 (Nat.succ_pos _)) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun l hl => by
            rw [abs_mul, mul_comm]
            exact mul_le_mul (hR l (Finset.mem_range.mp hl)) (hcb l) (abs_nonneg _) (Nat.cast_nonneg _))))

end row

section final
variable {W g g0 npt KT rbB eB : ℕ} {cert : Cert2} {rows ci : List ℕ} {Δ : ℕ → ℕ → Polynomial ℤ} {eM eR : ℕ → ℕ}

/-- **A row of the test**: the two inequalities of the row `i` of the system of the corrections. -/
theorem TRow.test_final (H : TRow W g g0 cert.es.length npt cert.nC cert.cbC KT rbB eB rows ci Δ eM eR)
    (hg256 : g ≤ 256) (hgW : g + 9 ≤ W) (r : ℕ)
    (hemax : ∀ j, j < cert.es.length → cert.es.getD j 0 ≤ cert.emax)
    (nsl wpos wlen : ℕ) (hnsl : nsl = g * (cert.es.length + 1) + cert.nC * (2 * npt))
    (hwpos : wpos = W * (g * (cert.es.length + 1))) (hwlen : wlen = W * (cert.nC * npt)) (hKT : W * (nsl + 1) ≤ KT)
    (i e : ℕ) (hi : i < cert.es.length)
    (hdig : nsl * (npt * (cert.nC * (2 ^ cert.cbC * (2 * rbB))) + 2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e +
      eB * 2 ^ cert.cbC) < 2 ^ (W - (g + 9)))
    (qB eT : ℕ)
    (hq : qOf (mkTestC (mkShp W g r) cert rows cert.es.length nsl wpos wlen KT)
      (testRow (mkTestC (mkShp W g r) cert rows cert.es.length nsl wpos wlen KT) ci e i) ≤ qB)
    (he : eOf (mkTestC (mkShp W g r) cert rows cert.es.length nsl wpos wlen KT)
      (testRow (mkTestC (mkShp W g r) cert rows cert.es.length nsl wpos wlen KT) ci e i) ≤ eT)
    (x : ℝ) (hx : |x| ≤ 1) (TV : ℕ → ℕ → ℝ) (T0 : ℕ → ℝ)
    (hM : ∀ l, l < npt → ∑ j ∈ Finset.range cert.es.length, |evR (Δ l (j + 1)) x - TV l j| ≤ eM l)
    (hR : ∀ l, l < npt → |evR (Δ l 0) x - T0 l| ≤ eR l) :
    (∑ j ∈ Finset.range cert.es.length, (2 : ℝ) ^ (cert.emax - cert.es.getD j 0) *
        |(∑ l ∈ Finset.range npt, evR (witP W cert.nC cert.cbC (ci.getD l 0)) x * TV l j) -
          (if j = i then (2 : ℝ) ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e else 0)| ≤ (qB : ℝ) / 2 ^ (g - 1)) ∧
    |∑ l ∈ Finset.range npt, evR (witP W cert.nC cert.cbC (ci.getD l 0)) x * T0 l| ≤ (eT : ℝ) / 2 ^ (g - 1) := by
  obtain ⟨hqe, hee⟩ := H.test_spec hg256 hgW r hemax nsl wpos wlen hnsl hwpos hwlen hKT i e hi hdig (Δ := Δ)
  rw [hqe] at hq
  rw [hee] at he
  obtain ⟨ha, hb⟩ := H.test_real i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) x hx TV T0 hM hR
    (fun j => 2 ^ (cert.emax - cert.es.getD j 0)) (2 ^ cert.emax)
    (fun j _ => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hp : (0 : ℝ) < 2 ^ (g - 1) := by positivity
  have hqR : ((∑ j ∈ Finset.range cert.es.length,
        tN g (tB W cert.nC cert.cbC npt ci Δ i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) (j + 1)) *
          2 ^ (cert.emax - cert.es.getD j 0) +
      (∑ l ∈ Finset.range npt, eM l * nrm cert.nC (witP W cert.nC cert.cbC (ci.getD l 0))) * 2 ^ (cert.emax + (g - 1)) : ℕ) : ℝ) ≤
      qB := by exact_mod_cast hq
  have heR : ((tN g (tB W cert.nC cert.cbC npt ci Δ i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) 0) +
      (∑ l ∈ Finset.range npt, eR l * nrm cert.nC (witP W cert.nC cert.cbC (ci.getD l 0))) * 2 ^ (g - 1) : ℕ) : ℝ) ≤
      eT := by exact_mod_cast he
  push_cast at ha hb hqR heR
  constructor
  · rw [le_div_iff₀ hp]
    rw [pow_add (2 : ℝ) cert.emax (g - 1)] at hqR
    have h1 := mul_le_mul_of_nonneg_right ha hp.le
    have e : ((∑ j ∈ Finset.range cert.es.length,
          (tN g (tB W cert.nC cert.cbC npt ci Δ i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) (j + 1)) : ℝ) *
            2 ^ (cert.emax - cert.es.getD j 0)) / 2 ^ (g - 1) +
        (∑ l ∈ Finset.range npt, (eM l : ℝ) * nrm cert.nC (witP W cert.nC cert.cbC (ci.getD l 0))) * 2 ^ cert.emax) *
          2 ^ (g - 1) =
        (∑ j ∈ Finset.range cert.es.length,
          (tN g (tB W cert.nC cert.cbC npt ci Δ i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) (j + 1)) : ℝ) *
            2 ^ (cert.emax - cert.es.getD j 0)) +
        (∑ l ∈ Finset.range npt, (eM l : ℝ) * nrm cert.nC (witP W cert.nC cert.cbC (ci.getD l 0))) *
          (2 ^ cert.emax * 2 ^ (g - 1)) := by
      field_simp
    rw [e] at h1
    linarith
  · rw [le_div_iff₀ hp]
    have h1 := mul_le_mul_of_nonneg_right hb hp.le
    have e : ((tN g (tB W cert.nC cert.cbC npt ci Δ i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) 0) : ℝ) / 2 ^ (g - 1) +
        ∑ l ∈ Finset.range npt, (eR l : ℝ) * nrm cert.nC (witP W cert.nC cert.cbC (ci.getD l 0))) * 2 ^ (g - 1) =
        (tN g (tB W cert.nC cert.cbC npt ci Δ i (2 ^ (2 * cert.S1 - r + cert.SC) * 2 ^ e) 0) : ℝ) +
        (∑ l ∈ Finset.range npt, (eR l : ℝ) * nrm cert.nC (witP W cert.nC cert.cbC (ci.getD l 0))) * 2 ^ (g - 1) := by
      field_simp
    rw [e] at h1
    linarith

end final

end Direct8.V2
end
end

-- ===================== Direct8.V2.ConvA =====================
section


/-!
# Version 2: the models of a cell on a part of the cell (`convA`)

`convA_sound`: for a model `A` of the context of the cell that encloses `f`, the model `convA c c2 t p A` of the
short context encloses `y ↦ f ((p + y) / 2^t)` when its flag is set (and `B + S2 + 2 ≤ S + W2`, a condition on
the two contexts).

The steps: the coefficients of the polynomial of `A` (`coefSN`), the Horner scheme of the substitution on the
rows (`subGo`, exact), the rounding to the scale of the short context (`roundGo`) and the error (`tailGo`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

set_option maxRecDepth 100000

/-! ## The coefficients of a biased row -/

theorem enc_digit {W : ℕ} (hW : 0 < W) {h : ℤ} {m : ℕ} {c : ℕ → ℤ} (hr : InR W h m c) (k : ℕ) (hk : k < m) :
    Nat.land (Nat.shiftRight (enc W h m c) (Nat.mul W k)) (Nat.sub (Nat.pow 2 W) 1) = (c k + h).toNat := by
  show (enc W h m c >>> (W * k)) &&& (2 ^ W - 1) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have h1 := enc_block hW hr k 1 (by omega)
  rw [Nat.mul_one] at h1
  rw [h1]
  simp [enc]

theorem unbias_enc (bias : ℕ) (z : ℤ) (hz : 0 ≤ z + bias) :
    (unbias bias (z + bias).toNat).m = z.natAbs ∧ ((unbias bias (z + bias).toNat).ng = true ↔ z < 0) := by
  have hD : (((z + bias).toNat : ℕ) : ℤ) = z + bias := Int.toNat_of_nonneg hz
  by_cases h : 0 ≤ z
  · have hb : Nat.ble bias (z + bias).toNat = true := (ble_true_iff _ _).mpr (by omega)
    have e : unbias bias (z + bias).toNat = ⟨false, (z + bias).toNat - bias⟩ := by
      show cond (Nat.ble bias (z + bias).toNat) (⟨false, (z + bias).toNat - bias⟩ : SN) ⟨true, bias - (z + bias).toNat⟩ = _
      rw [hb]; rfl
    rw [e]
    exact ⟨by show (z + bias).toNat - bias = z.natAbs; omega,
      ⟨fun hc => by exact absurd hc (by simp), fun hc => by omega⟩⟩
  · have hb : Nat.ble bias (z + bias).toNat = false := (ble_false_iff _ _).mpr (by omega)
    have e : unbias bias (z + bias).toNat = ⟨true, bias - (z + bias).toNat⟩ := by
      show cond (Nat.ble bias (z + bias).toNat) (⟨false, (z + bias).toNat - bias⟩ : SN) ⟨true, bias - (z + bias).toNat⟩ = _
      rw [hb]; rfl
    rw [e]
    exact ⟨by show bias - (z + bias).toNat = z.natAbs; omega, ⟨fun _ => by omega, fun _ => rfl⟩⟩

/-- **A coefficient of a biased row**, as sign and magnitude. -/
theorem coefSN_spec {W : ℕ} (hW : 1 ≤ W) {m : ℕ} {c : ℕ → ℤ} (hr : InR W (2 ^ (W - 1)) m c) (k : ℕ) (hk : k < m)
    (e : ℕ) :
    (coefSN W (enc W (2 ^ (W - 1)) m c) k e).m = (c k).natAbs * 2 ^ e ∧
      ((coefSN W (enc W (2 ^ (W - 1)) m c) k e).ng = true ↔ c k < 0) := by
  have hd := enc_digit (by omega) hr k hk
  have hb : (((2 ^ (W - 1) : ℕ) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
  have hz : 0 ≤ c k + ((2 ^ (W - 1) : ℕ) : ℤ) := by rw [hb]; exact (hr k hk).1
  have hu := unbias_enc (2 ^ (W - 1)) (c k) hz
  rw [hb] at hu
  have e1 : coefSN W (enc W (2 ^ (W - 1)) m c) k e =
      ⟨(unbias (2 ^ (W - 1)) (c k + 2 ^ (W - 1)).toNat).ng, (unbias (2 ^ (W - 1)) (c k + 2 ^ (W - 1)).toNat).m <<< e⟩ := by
    show (⟨(unbias (Nat.pow 2 (Nat.sub W 1)) (Nat.land (Nat.shiftRight (enc W (2 ^ (W - 1)) m c) (Nat.mul W k))
        (Nat.sub (Nat.pow 2 W) 1))).ng,
      Nat.shiftLeft (unbias (Nat.pow 2 (Nat.sub W 1)) (Nat.land (Nat.shiftRight (enc W (2 ^ (W - 1)) m c) (Nat.mul W k))
        (Nat.sub (Nat.pow 2 W) 1))).m e⟩ : SN) = _
    rw [hd]
    rfl
  rw [e1]
  exact ⟨by show (unbias (2 ^ (W - 1)) (c k + 2 ^ (W - 1)).toNat).m <<< e = _; rw [hu.1, Nat.shiftLeft_eq], hu.2⟩

theorem coefSN_val {W : ℕ} (hW : 1 ≤ W) {m : ℕ} {c : ℕ → ℤ} (hr : InR W (2 ^ (W - 1)) m c) (k : ℕ) (hk : k < m)
    (e : ℕ) : (coefSN W (enc W (2 ^ (W - 1)) m c) k e).val = c k * 2 ^ e := by
  obtain ⟨h1, h2⟩ := coefSN_spec hW hr k hk e
  unfold SN.val
  by_cases h : c k < 0
  · rw [if_pos (h2.mpr h), h1]
    have : ((c k).natAbs : ℤ) = -c k := by omega
    rw [Nat.cast_mul, this, Nat.cast_pow]
    push_cast
    ring
  · rw [if_neg (fun hn => h (h2.mp hn)), h1]
    have : ((c k).natAbs : ℤ) = c k := by omega
    rw [Nat.cast_mul, this, Nat.cast_pow]
    push_cast
    ring

/-! ## The Horner scheme of the substitution -/

theorem subStep_val (W : ℕ) (p : Sc) (Q : PN) (d : SN) :
    (subStep W p Q d).val = Q.val * (2 ^ W + scVal p) + d.val := by
  unfold subStep
  rw [addS_val]
  rcases p with ⟨pg, q⟩
  cases pg
  · show (((Q.p <<< W + Q.p * q : ℕ) : ℤ) - ((Q.n <<< W + Q.n * q : ℕ) : ℤ)) + (if d.ng then -(d.m : ℤ) else d.m) =
      ((Q.p : ℤ) - Q.n) * (2 ^ W + (q : ℤ)) + (if d.ng then -(d.m : ℤ) else d.m)
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    push_cast
    ring
  · show (((Q.p <<< W + Q.n * q : ℕ) : ℤ) - ((Q.n <<< W + Q.p * q : ℕ) : ℤ)) + (if d.ng then -(d.m : ℤ) else d.m) =
      ((Q.p : ℤ) - Q.n) * (2 ^ W + -(q : ℤ)) + (if d.ng then -(d.m : ℤ) else d.m)
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    push_cast
    ring

/-- the Horner scheme of the substitution on polynomials -/
def subP (p : ℤ) (c : ℕ → ℤ) (N t : ℕ) : ℕ → Polynomial ℤ → Polynomial ℤ
  | 0, Q => Q
  | k + 1, Q => subP p c N t k (Q * (X + C p) + C (c k * 2 ^ (t * (N - k))))

theorem subGo_val {W : ℕ} (hW : 1 ≤ W) {m : ℕ} {c : ℕ → ℤ} (hr : InR W (2 ^ (W - 1)) m c) (N t : ℕ) (p : Sc) :
    ∀ (k : ℕ), k ≤ m → ∀ (Q : PN) (Qp : Polynomial ℤ), Q.val = Qp.eval (2 ^ W) →
      (subGo W N t p (enc W (2 ^ (W - 1)) m c) k Q).val = (subP (scVal p) c N t k Qp).eval (2 ^ W)
  | 0, _, _, _, h => h
  | k + 1, hk, Q, Qp, h => by
    show (subGo W N t p (enc W (2 ^ (W - 1)) m c) k
      (subStep W p Q (coefSN W (enc W (2 ^ (W - 1)) m c) k (Nat.mul t (Nat.sub N k))))).val = _
    refine subGo_val hW hr N t p k (by omega) _ _ ?_
    rw [subStep_val, coefSN_val hW hr k (by omega), h, eval_add, eval_mul, eval_add, eval_X, eval_C, eval_C]
    rfl

theorem subP_eq (p : ℤ) (c : ℕ → ℤ) (N t : ℕ) : ∀ (k : ℕ) (Q : Polynomial ℤ),
    subP p c N t k Q = Q * (X + C p) ^ k + ∑ j ∈ Finset.range k, C (c j * 2 ^ (t * (N - j))) * (X + C p) ^ j
  | 0, Q => by simp [subP]
  | k + 1, Q => by
    show subP p c N t k (Q * (X + C p) + C (c k * 2 ^ (t * (N - k)))) = _
    rw [subP_eq p c N t k, Finset.sum_range_succ]
    ring

/-- the polynomial `2^(t N) F ((p + y) / 2^t)` for `F = ∑ cⱼ xʲ` of the order `N` -/
def subR (p : ℤ) (c : ℕ → ℤ) (N t : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (N + 1), C (c j * 2 ^ (t * (N - j))) * (X + C p) ^ j

theorem subP_zero (p : ℤ) (c : ℕ → ℤ) (N t : ℕ) : subP p c N t (N + 1) 0 = subR p c N t := by
  rw [subP_eq, zero_mul, zero_add]
  rfl

theorem lin_pow (p : ℤ) : ∀ j : ℕ, Deg (j + 1) ((X + C p : Polynomial ℤ) ^ j) ∧
    nrm (j + 1) ((X + C p : Polynomial ℤ) ^ j) ≤ (1 + p.natAbs) ^ j
  | 0 => ⟨fun i hi => by rw [pow_zero, coeff_one, if_neg (by omega)], by simp [nrm]⟩
  | j + 1 => by
    obtain ⟨hd, hn⟩ := lin_pow p j
    have h1 : Deg 2 (X + C p : Polynomial ℤ) := fun i hi => by
      rw [coeff_add, coeff_X, coeff_C, if_neg (by omega), if_neg (by omega), add_zero]
    have h2 : nrm 2 (X + C p : Polynomial ℤ) ≤ 1 + p.natAbs := by
      have e0 : (X + C p : Polynomial ℤ).coeff 0 = p := by rw [coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
      have e1 : (X + C p : Polynomial ℤ).coeff 1 = 1 := by
        rw [coeff_add, coeff_X_one, coeff_C, if_neg (by norm_num), add_zero]
      unfold nrm
      rw [Finset.sum_range_succ, Finset.sum_range_one, e0, e1, Int.natAbs_one]
      omega
    rw [pow_succ]
    refine ⟨(hd.mul h1).mono (by omega), ?_⟩
    calc nrm (j + 1 + 1) ((X + C p : Polynomial ℤ) ^ j * (X + C p)) ≤
          nrm (j + 1) ((X + C p : Polynomial ℤ) ^ j) * nrm 2 (X + C p : Polynomial ℤ) := nrm_mul_le hd h1
      _ ≤ (1 + p.natAbs) ^ j * (1 + p.natAbs) := Nat.mul_le_mul hn h2
      _ = _ := (pow_succ _ _).symm

theorem subR_bnd (p : ℤ) (c : ℕ → ℤ) (N t : ℕ) (hp : p.natAbs + 1 ≤ 2 ^ t) :
    Deg (N + 1) (subR p c N t) ∧
      nrm (N + 1) (subR p c N t) ≤ 2 ^ (t * N) * ∑ j ∈ Finset.range (N + 1), (c j).natAbs := by
  constructor
  · exact Deg.sum _ _ (fun j hj => (((lin_pow p j).1).mono (by have := Finset.mem_range.mp hj; omega)).C_mul _)
  · unfold subR
    refine (nrm_sum_le _ _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    have e : ((c j * 2 ^ (t * (N - j)) : ℤ)).natAbs = (c j).natAbs * 2 ^ (t * (N - j)) := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      rfl
    rw [nrm_C_mul, nrm_eq_of_deg (lin_pow p j).1 (by omega : j + 1 ≤ N + 1), e]
    have h1 : nrm (j + 1) ((X + C p : Polynomial ℤ) ^ j) ≤ (2 ^ t) ^ j :=
      (lin_pow p j).2.trans (Nat.pow_le_pow_left (by omega) j)
    have h2 : (2 : ℕ) ^ (t * (N - j)) * (2 ^ t) ^ j = 2 ^ (t * N) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      rw [← Nat.mul_add]
      congr 1
      omega
    calc _ ≤ (c j).natAbs * 2 ^ (t * (N - j)) * (2 ^ t) ^ j := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (t * N) * (c j).natAbs := by rw [Nat.mul_assoc, h2, Nat.mul_comm]

theorem evR_pow (P : Polynomial ℤ) (n : ℕ) (x : ℝ) : evR (P ^ n) x = evR P x ^ n := by simp [evR]

theorem evR_X (x : ℝ) : evR (X : Polynomial ℤ) x = x := by simp [evR]

theorem evR_subR (p : ℤ) (c : ℕ → ℤ) (N t : ℕ) (y : ℝ) :
    evR (subR p c N t) y = 2 ^ (t * N) * ∑ j ∈ Finset.range (N + 1), (c j : ℝ) * (((p : ℝ) + y) / 2 ^ t) ^ j := by
  unfold subR
  rw [evR_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  have e1 : evR (C (c j * 2 ^ (t * (N - j))) * (X + C p) ^ j) y = (c j : ℝ) * 2 ^ (t * (N - j)) * (y + p) ^ j := by
    rw [evR_mul, evR_C, evR_pow, evR_add, evR_X, evR_C]
    push_cast
    ring
  rw [e1]
  have e2 : (2 : ℝ) ^ (t * N) = 2 ^ (t * (N - j)) * (2 ^ t) ^ j := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [e2, div_pow]
  field_simp
  ring

/-! ## The rounding -/

/-- the positive and the negative part of a rounded coefficient -/
def rdP (c : ℕ → ℤ) (sh : ℕ) (k : ℕ) : ℕ := if c k < 0 then 0 else Nat.shiftRight (c k).natAbs sh
def rdN (c : ℕ → ℤ) (sh : ℕ) (k : ℕ) : ℕ := if c k < 0 then cdiv sh (c k).natAbs else 0

theorem cdiv_eq (sh x : ℕ) : cdiv sh x = (x + (2 ^ sh - 1)) / 2 ^ sh := by
  show (x + (2 ^ sh - 1)) >>> sh = _
  rw [Nat.shiftRight_eq_div_pow]

theorem cdiv_ge (sh x : ℕ) : (x : ℝ) / 2 ^ sh ≤ (cdiv sh x : ℝ) := by
  have hD : (0 : ℝ) < 2 ^ sh := by positivity
  rw [div_le_iff₀ hD, cdiv_eq]
  have h1 := Nat.lt_div_mul_add (a := x + (2 ^ sh - 1)) (Nat.two_pow_pos sh)
  have h2 : x ≤ (x + (2 ^ sh - 1)) / 2 ^ sh * 2 ^ sh := by have := Nat.two_pow_pos sh; omega
  exact_mod_cast h2

theorem rd_bounds (c : ℕ → ℤ) (sh k : ℕ) :
    rdP c sh k ≤ (c k).natAbs / 2 ^ sh ∧ rdN c sh k ≤ (c k).natAbs / 2 ^ sh + 1 := by
  unfold rdP rdN
  have hD := Nat.two_pow_pos sh
  split_ifs
  · refine ⟨Nat.zero_le _, ?_⟩
    rw [cdiv_eq]
    have h1 : ((c k).natAbs + (2 ^ sh - 1)) / 2 ^ sh ≤ ((c k).natAbs + 2 ^ sh) / 2 ^ sh :=
      Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ hD] at h1
    exact h1
  · refine ⟨?_, Nat.zero_le _⟩
    show (c k).natAbs >>> sh ≤ _
    rw [Nat.shiftRight_eq_div_pow]

theorem rd_err (c : ℕ → ℤ) (sh k : ℕ) :
    |(c k : ℝ) / 2 ^ sh - ((rdP c sh k : ℝ) - (rdN c sh k : ℝ))| ≤ 1 := by
  have hD : (0 : ℝ) < 2 ^ sh := by positivity
  have hDn := Nat.two_pow_pos sh
  have h3 : (((c k).natAbs : ℤ) : ℝ) = ((c k).natAbs : ℝ) := Int.cast_natCast _
  unfold rdP rdN
  by_cases h : c k < 0
  · rw [if_pos h, if_pos h, cdiv_eq]
    have ha : (c k : ℝ) = -((c k).natAbs : ℝ) := by
      have : ((c k).natAbs : ℤ) = -c k := by omega
      have h2 : (((c k).natAbs : ℤ) : ℝ) = -(c k : ℝ) := by rw [this]; push_cast; rfl
      linarith
    have h1 := Nat.lt_div_mul_add (a := (c k).natAbs + (2 ^ sh - 1)) hDn
    have h2 := Nat.div_mul_le_self ((c k).natAbs + (2 ^ sh - 1)) (2 ^ sh)
    have h4 : (c k).natAbs ≤ ((c k).natAbs + (2 ^ sh - 1)) / 2 ^ sh * 2 ^ sh := by omega
    have h5 : ((c k).natAbs + (2 ^ sh - 1)) / 2 ^ sh * 2 ^ sh ≤ (c k).natAbs + 2 ^ sh := by omega
    have h4' : ((c k).natAbs : ℝ) ≤ (((c k).natAbs + (2 ^ sh - 1)) / 2 ^ sh : ℕ) * 2 ^ sh := by exact_mod_cast h4
    have h5' : ((((c k).natAbs + (2 ^ sh - 1)) / 2 ^ sh : ℕ) : ℝ) * 2 ^ sh ≤ ((c k).natAbs : ℝ) + 2 ^ sh := by
      exact_mod_cast h5
    have hA1 : ((c k).natAbs : ℝ) / 2 ^ sh ≤ (((c k).natAbs + (2 ^ sh - 1)) / 2 ^ sh : ℕ) := (div_le_iff₀ hD).mpr h4'
    have hA2 : ((((c k).natAbs + (2 ^ sh - 1)) / 2 ^ sh : ℕ) : ℝ) ≤ ((c k).natAbs : ℝ) / 2 ^ sh + 1 := by
      have := (le_div_iff₀ hD).mpr h5'
      rw [add_div, div_self hD.ne'] at this
      exact this
    rw [ha, neg_div, abs_le, Nat.cast_zero]
    constructor <;> linarith
  · rw [if_neg h, if_neg h]
    have ha : (c k : ℝ) = ((c k).natAbs : ℝ) := by
      have : ((c k).natAbs : ℤ) = c k := by omega
      have h2 : (((c k).natAbs : ℤ) : ℝ) = (c k : ℝ) := by rw [this]
      linarith
    have e : Nat.shiftRight (c k).natAbs sh = (c k).natAbs / 2 ^ sh := by
      show (c k).natAbs >>> sh = _
      rw [Nat.shiftRight_eq_div_pow]
    rw [e]
    have h1 := Nat.lt_div_mul_add (a := (c k).natAbs) hDn
    have h2 := Nat.div_mul_le_self (c k).natAbs (2 ^ sh)
    have h1' : ((c k).natAbs : ℝ) ≤ ((((c k).natAbs / 2 ^ sh : ℕ) : ℝ) + 1) * 2 ^ sh := by
      have : (c k).natAbs ≤ ((c k).natAbs / 2 ^ sh + 1) * 2 ^ sh := by rw [Nat.add_mul, Nat.one_mul]; exact h1.le
      exact_mod_cast this
    have h2' : ((((c k).natAbs / 2 ^ sh : ℕ) : ℝ)) * 2 ^ sh ≤ ((c k).natAbs : ℝ) := by exact_mod_cast h2
    have hA1 : ((((c k).natAbs / 2 ^ sh : ℕ) : ℝ)) ≤ ((c k).natAbs : ℝ) / 2 ^ sh := (le_div_iff₀ hD).mpr h2'
    have hA2 : ((c k).natAbs : ℝ) / 2 ^ sh ≤ (((c k).natAbs / 2 ^ sh : ℕ) : ℝ) + 1 := (div_le_iff₀ hD).mpr h1'
    rw [ha, abs_le, Nat.cast_zero, sub_zero]
    constructor <;> linarith

/-- **The rounded rows**: the numbers of the positive and of the negative parts. -/
theorem roundGo_spec {W : ℕ} (hW : 1 ≤ W) {m : ℕ} {c : ℕ → ℤ} (hr : InR W (2 ^ (W - 1)) m c) (W2 sh : ℕ) :
    ∀ n, n ≤ m → roundGo W W2 sh (enc W (2 ^ (W - 1)) m c) n = (numW W2 n (rdP c sh), numW W2 n (rdN c sh))
  | 0, _ => by simp [roundGo, numW]
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := coefSN_spec hW hr n (by omega) 0
    rw [pow_zero, Nat.mul_one] at h1
    have ih := roundGo_spec hW hr W2 sh n (by omega)
    have e0 : roundGo W W2 sh (enc W (2 ^ (W - 1)) m c) (n + 1) =
        ((roundGo W W2 sh (enc W (2 ^ (W - 1)) m c) n).1 +
          (cond (coefSN W (enc W (2 ^ (W - 1)) m c) n 0).ng 0
            (((coefSN W (enc W (2 ^ (W - 1)) m c) n 0).m >>> sh) <<< (W2 * n))),
         (roundGo W W2 sh (enc W (2 ^ (W - 1)) m c) n).2 +
          (cond (coefSN W (enc W (2 ^ (W - 1)) m c) n 0).ng
            ((cdiv sh (coefSN W (enc W (2 ^ (W - 1)) m c) n 0).m) <<< (W2 * n)) 0)) := rfl
    have hs : ∀ a : ℕ → ℕ, numW W2 (n + 1) a = numW W2 n a + a n * 2 ^ (W2 * n) := fun a => by
      unfold numW
      rw [Finset.sum_range_succ]
    rw [e0, ih, h1, hs, hs]
    by_cases hc : c n < 0
    · have e1 : rdP c sh n = 0 := if_pos hc
      have e2 : rdN c sh n = cdiv sh (c n).natAbs := if_pos hc
      rw [h2.mpr hc, e1, e2]
      show (numW W2 n (rdP c sh) + 0, numW W2 n (rdN c sh) + cdiv sh (c n).natAbs <<< (W2 * n)) =
        (numW W2 n (rdP c sh) + 0 * 2 ^ (W2 * n), numW W2 n (rdN c sh) + cdiv sh (c n).natAbs * 2 ^ (W2 * n))
      rw [Nat.shiftLeft_eq, Nat.zero_mul]
    · have hng : (coefSN W (enc W (2 ^ (W - 1)) m c) n 0).ng = false := by
        rw [Bool.eq_false_iff]
        exact fun h => hc (h2.mp h)
      have e1 : rdP c sh n = (c n).natAbs >>> sh := if_neg hc
      have e2 : rdN c sh n = 0 := if_neg hc
      rw [hng, e1, e2]
      show (numW W2 n (rdP c sh) + (c n).natAbs >>> sh <<< (W2 * n), numW W2 n (rdN c sh) + 0) =
        (numW W2 n (rdP c sh) + (c n).natAbs >>> sh * 2 ^ (W2 * n), numW W2 n (rdN c sh) + 0 * 2 ^ (W2 * n))
      rw [Nat.shiftLeft_eq, Nat.zero_mul]

theorem tailGo_spec {W : ℕ} (hW : 1 ≤ W) {m : ℕ} {c : ℕ → ℤ} (hr : InR W (2 ^ (W - 1)) m c) :
    ∀ (n k : ℕ), k + n ≤ m → tailGo W (enc W (2 ^ (W - 1)) m c) n k = ∑ j ∈ Finset.range n, (c (k + j)).natAbs
  | 0, _, _ => rfl
  | n + 1, k, h => by
    obtain ⟨h1, _⟩ := coefSN_spec hW hr k (by omega) 0
    rw [pow_zero, Nat.mul_one] at h1
    show (coefSN W (enc W (2 ^ (W - 1)) m c) k 0).m + tailGo W (enc W (2 ^ (W - 1)) m c) n (k + 1) = _
    rw [h1, tailGo_spec hW hr n (k + 1) (by omega), Finset.sum_range_succ']
    rw [Nat.add_zero, Nat.add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [show k + 1 + j = k + (j + 1) by ring])

/-! ## The coefficients of the rounded model -/

theorem numW_digit {W : ℕ} (n : ℕ) (a : ℕ → ℕ) (ha : ∀ t, t < n → a t < 2 ^ W) (k : ℕ) :
    numW W n a / 2 ^ (W * k) % 2 ^ W = if k < n then a k else 0 := by
  by_cases hk : k < n
  · rw [if_pos hk]
    obtain ⟨r, rfl⟩ : ∃ r, n = k + (r + 1) := ⟨n - k - 1, by omega⟩
    rw [numW_div k (r + 1) a (fun t ht => ha t (by omega)), numW_succ, Nat.add_mul_mod_self_left]
    show a (k + 0) % 2 ^ W = a k
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt (ha k (by omega))
  · rw [if_neg hk]
    have h1 : numW W n a < 2 ^ (W * n) := numW_lt n a ha
    have h2 : 2 ^ (W * n) ≤ 2 ^ (W * k) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left W (by omega))
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]

theorem pq_getD {W : ℕ} (m n : ℕ) (hn : n ≤ m) (a b : ℕ → ℕ) (ha : ∀ t, t < n → a t < 2 ^ W)
    (hb : ∀ t, t < n → b t < 2 ^ W) (k : ℕ) :
    (pqCoeffs W m (numW W n a) (numW W n b)).getD k 0 = if k < n then (a k : ℤ) - (b k : ℤ) else 0 := by
  unfold pqCoeffs digitsN
  by_cases hk : k < m
  · rw [List.getD_eq_getElem _ _ (by simp; exact hk), List.getElem_zipWith, List.getElem_map, List.getElem_map,
      List.getElem_range, numW_digit n a ha k, numW_digit n b hb k]
    split_ifs <;> simp
  · rw [List.getD_eq_default _ _ (by simp; omega), if_neg (by omega)]

theorem pq_length (W m P Q : ℕ) : (pqCoeffs W m P Q).length = m := by
  simp [pqCoeffs, length_digitsN]

/-- the error of a rounded and truncated polynomial -/
theorem round_poly_err (Rc : ℕ → ℤ) (m n : ℕ) (hn : n ≤ m) (c' : ℕ → ℝ) (D : ℝ) (hD : 0 < D)
    (hc : ∀ k, k < n → |(Rc k : ℝ) / D - c' k| ≤ 1) (y : ℝ) (hy : |y| ≤ 1) :
    |(∑ k ∈ Finset.range m, (Rc k : ℝ) * y ^ k) / D - ∑ k ∈ Finset.range n, c' k * y ^ k| ≤
      n + (∑ j ∈ Finset.range (m - n), ((Rc (n + j)).natAbs : ℝ)) / D := by
  obtain ⟨r, rfl⟩ : ∃ r, m = n + r := ⟨m - n, by omega⟩
  rw [Finset.sum_range_add, Nat.add_sub_cancel_left, add_div, Finset.sum_div]
  have hpow : ∀ k : ℕ, |y ^ k| ≤ 1 := fun k => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy
  have e : ∑ k ∈ Finset.range n, (Rc k : ℝ) * y ^ k / D +
        (∑ j ∈ Finset.range r, (Rc (n + j) : ℝ) * y ^ (n + j)) / D - ∑ k ∈ Finset.range n, c' k * y ^ k =
      ∑ k ∈ Finset.range n, ((Rc k : ℝ) / D - c' k) * y ^ k +
        (∑ j ∈ Finset.range r, (Rc (n + j) : ℝ) * y ^ (n + j)) / D := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ ∑ k ∈ Finset.range n, |((Rc k : ℝ) / D - c' k) * y ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum (fun k hk => by
          rw [abs_mul]
          exact mul_le_one₀ (hc k (Finset.mem_range.mp hk)) (abs_nonneg _) (hpow k))
      _ = n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [abs_div, abs_of_pos hD]
    refine div_le_div_of_nonneg_right ?_ hD.le
    calc _ ≤ ∑ j ∈ Finset.range r, |(Rc (n + j) : ℝ) * y ^ (n + j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hpow _))

end Direct8.V2
end
end

-- ===================== Direct8.V2.ConvB =====================
section


/-!
# Version 2: the models of a cell on a part of the cell, soundness of `convA`

`convA_sound`: for `Encl c A f` the model `convA c c2 t p A` encloses `y ↦ f ((p + y) / 2^t)` when its flag is
set, under the condition `B + S2 + 2 ≤ S + W2` on the two contexts (the rounded coefficients are digits of the
short context).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

set_option maxRecDepth 100000

/-- the substituted row of a model -/
def cXr (c : Ctx) (t : ℕ) (p : Sc) (A : TM) : ℕ :=
  biased (biasOf c.W c.m) (subGo c.W c.N t p (biased (biasOf c.W c.m)
    ⟨cond (tmSN c A).ng 0 (tmSN c A).m, cond (tmSN c A).ng (tmSN c A).m 0⟩) c.m ⟨0, 0⟩)

/-- the shift of the rounding -/
def cSh (c c2 : Ctx) (t : ℕ) : ℕ := Nat.sub (Nat.add c.S (Nat.mul t c.N)) c2.S

def cR (c c2 : Ctx) (t : ℕ) (p : Sc) (A : TM) : ℕ × ℕ :=
  roundGo c.W c2.W (cSh c c2 t) (cXr c t p A) (Nat.min c2.m c.m)

def cE (c c2 : Ctx) (t : ℕ) (p : Sc) (A : TM) : ℕ :=
  Nat.add (cdiv (cSh c c2 t) (Nat.add (Nat.shiftLeft A.e (Nat.mul t c.N))
    (tailGo c.W (cXr c t p A) (Nat.sub c.m c2.m) c2.m))) c2.m

theorem convA_eq (c c2 : Ctx) (t : ℕ) (p : Sc) (A : TM) :
    convA c c2 t p A =
      ⟨(ofPQ c2 (cR c c2 t p A).1 (cR c c2 t p A).2 (cE c c2 t p A)).v,
       (ofPQ c2 (cR c c2 t p A).1 (cR c c2 t p A).2 (cE c c2 t p A)).a,
       (ofPQ c2 (cR c c2 t p A).1 (cR c c2 t p A).2 (cE c c2 t p A)).s,
       (ofPQ c2 (cR c c2 t p A).1 (cR c c2 t p A).2 (cE c c2 t p A)).e,
       (ofPQ c2 (cR c c2 t p A).1 (cR c c2 t p A).2 (cE c c2 t p A)).ok && A.ok && Nat.ble c2.S c.S &&
         Nat.blt p.2 (Nat.pow 2 t) && Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.add t 1) c.N) c.B) 2) c.W⟩ := rfl

/-- **The substituted row of a model**: the row of `2^(t N) F ((p + y) / 2^t)` for the polynomial `F` of the
model. -/
theorem cXr_spec {N S B W : ℕ} (hg : Good N S B W) (hN : 1 ≤ N) (t : ℕ) (p : Sc) (hp : p.2 < 2 ^ t)
    (hW : (t + 1) * N + B + 2 ≤ W) {A : TM} {f : ℝ → ℝ} (hA : Encl (mkCtx N S B W) A f) :
    ∃ F : Polynomial ℤ, Deg (N + 1) F ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - evR F x / 2 ^ S| ≤ (A.e : ℝ) / 2 ^ S) ∧
      Deg (N + 1) (subR (scVal p) F.coeff N t) ∧
      (∀ k, ((subR (scVal p) F.coeff N t).coeff k).natAbs < 2 ^ (t * N + B)) ∧
      InR W (2 ^ (W - 1)) (N + 1) (subR (scVal p) F.coeff N t).coeff ∧
      cXr (mkCtx N S B W) t p A = enc W (2 ^ (W - 1)) (N + 1) (subR (scVal p) F.coeff N t).coeff := by
  have hsB : A.s < 2 ^ B := by
    obtain ⟨cs, al, hR, _⟩ := hA
    exact hR.sB
  obtain ⟨F, hFd, hFv, hFn, hFe⟩ := tm_poly hg hN hA
  have hW1 : 1 ≤ W := by omega
  have hnF : nrm (N + 1) F < 2 ^ B := lt_of_le_of_lt hFn hsB
  have hH : (2 : ℤ) ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega]
    rw [pow_succ]
    ring
  -- a bound of coefficients gives digits
  have hin : ∀ (c : ℕ → ℤ) (e : ℕ), e ≤ W - 1 → (∀ k, (c k).natAbs < 2 ^ e) → InR W (2 ^ (W - 1)) (N + 1) c := by
    intro c e he hc i _
    have h1 := hc i
    have h2 : (2 : ℕ) ^ e ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) he
    have h3 : (((c i).natAbs : ℕ) : ℤ) < 2 ^ (W - 1) := by exact_mod_cast lt_of_lt_of_le h1 h2
    constructor <;> omega
  have hFc : ∀ k, (F.coeff k).natAbs < 2 ^ B := by
    intro k
    by_cases hk : k < N + 1
    · exact lt_of_le_of_lt (natAbs_coeff_le_nrm F hk) hnF
    · rw [hFd k (by omega)]
      exact Nat.two_pow_pos B
  have hinF : InR W (2 ^ (W - 1)) (N + 1) F.coeff := hin F.coeff B (by omega) hFc
  -- the row of the model
  have hpn : (⟨cond (tmSN (mkCtx N S B W) A).ng 0 (tmSN (mkCtx N S B W) A).m,
      cond (tmSN (mkCtx N S B W) A).ng (tmSN (mkCtx N S B W) A).m 0⟩ : PN).val = F.eval (2 ^ W) := by
    rw [← hFv]
    generalize tmSN (mkCtx N S B W) A = a
    rcases a with ⟨ng, m⟩
    cases ng <;> simp [PN.val, SN.val]
  have hX := biased_eq_enc (by omega : 0 < W) (N + 1) F.coeff (fun i hi => (hinF i hi).1) _
    (hpn.trans (hFd.eval _).symm)
  -- the substitution
  have hsub := subGo_val hW1 hinF N t p (N + 1) le_rfl ⟨0, 0⟩ 0 (by simp [PN.val])
  rw [subP_zero] at hsub
  obtain ⟨hRd, hRn⟩ := subR_bnd (scVal p) F.coeff N t (by rw [scVal_natAbs]; omega)
  have hRc : ∀ k, ((subR (scVal p) F.coeff N t).coeff k).natAbs < 2 ^ (t * N + B) := by
    intro k
    by_cases hk : k < N + 1
    · have h1 := natAbs_coeff_le_nrm (subR (scVal p) F.coeff N t) hk
      have h2 : 2 ^ (t * N) * ∑ j ∈ Finset.range (N + 1), (F.coeff j).natAbs < 2 ^ (t * N) * 2 ^ B :=
        Nat.mul_lt_mul_of_pos_left hnF (Nat.two_pow_pos _)
      rw [pow_add]
      exact lt_of_le_of_lt (h1.trans hRn) h2
    · rw [hRd k (by omega)]
      exact Nat.two_pow_pos _
  have hinR : InR W (2 ^ (W - 1)) (N + 1) (subR (scVal p) F.coeff N t).coeff :=
    hin _ (t * N + B) (by rw [Nat.add_mul, Nat.one_mul] at hW; omega) hRc
  refine ⟨F, hFd, hFe, hRd, hRc, hinR, ?_⟩
  show biased (biasOf W (N + 1)) (subGo W N t p (biased (biasOf W (N + 1))
    ⟨cond (tmSN (mkCtx N S B W) A).ng 0 (tmSN (mkCtx N S B W) A).m,
      cond (tmSN (mkCtx N S B W) A).ng (tmSN (mkCtx N S B W) A).m 0⟩) (N + 1) ⟨0, 0⟩) = _
  rw [hX]
  exact biased_eq_enc (by omega) (N + 1) _ (fun i hi => (hinR i hi).1) _ (hsub.trans (hRd.eval _).symm)

/-- the value of the polynomial of sign-split numbers -/
theorem evalZ_pq {W : ℕ} (m n : ℕ) (hn : n ≤ m) (a b : ℕ → ℕ) (ha : ∀ t, t < n → a t < 2 ^ W)
    (hb : ∀ t, t < n → b t < 2 ^ W) (y : ℝ) :
    evalZ (pqCoeffs W m (numW W n a) (numW W n b)) y = ∑ k ∈ Finset.range n, ((a k : ℝ) - (b k : ℝ)) * y ^ k := by
  rw [← evR_polyL, evR_eq_sum (Deg_polyL _), pq_length]
  obtain ⟨r, rfl⟩ : ∃ r, m = n + r := ⟨m - n, by omega⟩
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range r, ((polyL (pqCoeffs W (n + r) (numW W n a) (numW W n b))).coeff (n + x) : ℝ) *
      y ^ (n + x) = 0 :=
    Finset.sum_eq_zero (fun x _ => by
      rw [coeff_polyL, pq_getD (n + r) n hn a b ha hb, if_neg (by omega), Int.cast_zero, zero_mul])
  rw [h1, add_zero]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [coeff_polyL, pq_getD (n + r) n hn a b ha hb, if_pos (Finset.mem_range.mp hk), Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast]

/-- **The model of a part of the cell.** -/
theorem convA_sound {N S B W N2 S2 B2 W2 : ℕ} (hg : Good N S B W) (hg2 : Good N2 S2 B2 W2) (hN : 1 ≤ N)
    (hBS : B + S2 + 2 ≤ S + W2) (t : ℕ) (p : Sc) {A : TM} {f : ℝ → ℝ} (hA : Encl (mkCtx N S B W) A f) :
    EOK (mkCtx N2 S2 B2 W2) (convA (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A)
      (fun y => f ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t)) := by
  intro hok
  rw [convA_eq] at hok ⊢
  have hok' : ((ofPQ (mkCtx N2 S2 B2 W2) (cR (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A).1
      (cR (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A).2 (cE (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A)).ok && A.ok &&
      Nat.ble S2 S && Nat.blt p.2 (Nat.pow 2 t) && Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.add t 1) N) B) 2) W) = true := hok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨hT, _⟩, hS⟩, hp⟩, hW⟩ := hok'
  have hS' : S2 ≤ S := (ble_true_iff _ _).mp hS
  have hp' : p.2 < 2 ^ t := (blt_true_iff _ _).mp hp
  have hW' : (t + 1) * N + B + 2 ≤ W := (ble_true_iff _ _).mp hW
  have hW1 : 1 ≤ W := by omega
  obtain ⟨F, hFd, hFe, hRd, hRc, hinR, hX⟩ := cXr_spec hg hN t p hp' hW' hA
  -- the rounded numbers
  obtain ⟨sh, hsh⟩ : ∃ sh : ℕ, sh = S + t * N - S2 := ⟨_, rfl⟩
  have hshE : cSh (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t = sh := hsh.symm
  have hn : Nat.min (N2 + 1) (N + 1) ≤ N + 1 := Nat.min_le_right _ _
  have hn2 : Nat.min (N2 + 1) (N + 1) ≤ N2 + 1 := Nat.min_le_left _ _
  have hcR : cR (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A =
      (numW W2 (Nat.min (N2 + 1) (N + 1)) (rdP (subR (scVal p) F.coeff N t).coeff sh),
        numW W2 (Nat.min (N2 + 1) (N + 1)) (rdN (subR (scVal p) F.coeff N t).coeff sh)) := by
    show roundGo W W2 (cSh (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t) (cXr (mkCtx N S B W) t p A)
      (Nat.min (N2 + 1) (N + 1)) = _
    rw [hX, hshE]
    exact roundGo_spec hW1 hinR W2 sh _ hn
  have hdig : ∀ k, rdP (subR (scVal p) F.coeff N t).coeff sh k < 2 ^ W2 ∧
      rdN (subR (scVal p) F.coeff N t).coeff sh k < 2 ^ W2 := by
    intro k
    obtain ⟨b1, b2⟩ := rd_bounds (subR (scVal p) F.coeff N t).coeff sh k
    have h1 : ((subR (scVal p) F.coeff N t).coeff k).natAbs / 2 ^ sh < 2 ^ (B + S2 - S) := by
      apply Nat.div_lt_of_lt_mul
      calc ((subR (scVal p) F.coeff N t).coeff k).natAbs < 2 ^ (t * N + B) := hRc k
        _ ≤ 2 ^ (sh + (B + S2 - S)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ sh * 2 ^ (B + S2 - S) := pow_add _ _ _
    have h2 : 2 ^ (B + S2 - S) ≤ 2 ^ (W2 - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 := (pow_sub2_lt (by have := hg2.BW; omega : 2 ≤ W2)).2
    constructor <;> omega
  -- the representation
  have hT0 : (ofPQ (mkCtx N2 S2 B2 W2) (cR (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A).1
      (cR (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A).2 0).ok = true := hT
  obtain ⟨cs, al, hRep, h0⟩ := ofPQ_sound hg2 _ _ 0 hT0
  refine ⟨cs, al, ⟨hRep.lcs, hRep.lal, hRep.hv, hRep.ha, hRep.dom, hRep.hs, hRep.sB⟩, fun y hy => ?_⟩
  have hS2 : (0 : ℝ) < 2 ^ S2 := by positivity
  have hyabs : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
  have hcs : evalZ cs y = ∑ k ∈ Finset.range (Nat.min (N2 + 1) (N + 1)),
      ((rdP (subR (scVal p) F.coeff N t).coeff sh k : ℝ) - (rdN (subR (scVal p) F.coeff N t).coeff sh k : ℝ)) * y ^ k := by
    have h := h0 y hy
    have he : ((ofPQ (mkCtx N2 S2 B2 W2) (cR (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A).1
        (cR (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A).2 0).e : ℝ) = 0 := by
      show ((0 : ℕ) : ℝ) = 0
      exact Nat.cast_zero
    rw [he, zero_div] at h
    have h1 := sub_eq_zero.mp (abs_nonpos_iff.mp h)
    have h2 : evalZ (pqCoeffs W2 (N2 + 1) (cR (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A).1
        (cR (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A).2) y = evalZ cs y := (div_left_inj' hS2.ne').mp h1
    rw [← h2, hcR]
    exact evalZ_pq (N2 + 1) _ hn2 _ _ (fun k _ => (hdig k).1) (fun k _ => (hdig k).2) y
  -- the point of the part
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  have hP : |((scVal p : ℤ) : ℝ)| ≤ 2 ^ t - 1 := by
    have h1 : ((scVal p).natAbs : ℝ) ≤ 2 ^ t - 1 := by
      rw [scVal_natAbs]
      have : p.2 + 1 ≤ 2 ^ t := hp'
      have h2 : ((p.2 + 1 : ℕ) : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      linarith
    rw [Nat.cast_natAbs, Int.cast_abs] at h1
    exact h1
  have hxabs : |(((scVal p : ℤ) : ℝ) + y) / 2 ^ t| ≤ 1 := by
    rw [abs_div, abs_of_pos h2t, div_le_one h2t]
    calc |((scVal p : ℤ) : ℝ) + y| ≤ |((scVal p : ℤ) : ℝ)| + |y| := abs_add_le _ _
      _ ≤ (2 ^ t - 1) + 1 := add_le_add hP hyabs
      _ = 2 ^ t := by ring
  have hfx := hFe _ (abs_le.mp hxabs)
  have hev : evR (subR (scVal p) F.coeff N t) y = 2 ^ (t * N) * evR F ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t) := by
    rw [evR_subR, evR_eq_sum hFd]
  have hpow : (2 : ℝ) ^ S * 2 ^ (t * N) = 2 ^ S2 * 2 ^ sh := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  -- the tail and the error of the rounding
  obtain ⟨tl, htl⟩ : ∃ tl : ℕ, tl = ∑ j ∈ Finset.range (N + 1 - Nat.min (N2 + 1) (N + 1)),
      ((subR (scVal p) F.coeff N t).coeff (Nat.min (N2 + 1) (N + 1) + j)).natAbs := ⟨_, rfl⟩
  have htail : tailGo W (cXr (mkCtx N S B W) t p A) (N + 1 - (N2 + 1)) (N2 + 1) = tl := by
    rw [hX, htl]
    rcases Nat.le_total (N2 + 1) (N + 1) with h | h
    · rw [show Nat.min (N2 + 1) (N + 1) = N2 + 1 from Nat.min_eq_left h]
      exact tailGo_spec hW1 hinR _ _ (by omega)
    · rw [show Nat.min (N2 + 1) (N + 1) = N + 1 from Nat.min_eq_right h, Nat.sub_eq_zero_of_le h, Nat.sub_self]
      rfl
  have hpe := round_poly_err (subR (scVal p) F.coeff N t).coeff (N + 1) (Nat.min (N2 + 1) (N + 1)) hn
    (fun k => (rdP (subR (scVal p) F.coeff N t).coeff sh k : ℝ) - (rdN (subR (scVal p) F.coeff N t).coeff sh k : ℝ))
    (2 ^ sh) (by positivity) (fun k _ => rd_err _ sh k) y hyabs
  rw [← evR_eq_sum hRd, ← Nat.cast_sum, ← htl] at hpe
  have hE : (A.e : ℝ) * 2 ^ (t * N) / 2 ^ sh + (((Nat.min (N2 + 1) (N + 1) : ℕ) : ℝ) + (tl : ℝ) / 2 ^ sh) ≤
      ((cE (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A : ℕ) : ℝ) := by
    have e : cE (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A = cdiv sh (A.e * 2 ^ (t * N) + tl) + (N2 + 1) := by
      show cdiv (cSh (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t) (A.e <<< (t * N) +
        tailGo W (cXr (mkCtx N S B W) t p A) (N + 1 - (N2 + 1)) (N2 + 1)) + (N2 + 1) = _
      rw [htail, hshE, Nat.shiftLeft_eq]
    have h1 := cdiv_ge sh (A.e * 2 ^ (t * N) + tl)
    have h2 : ((Nat.min (N2 + 1) (N + 1) : ℕ) : ℝ) ≤ ((N2 + 1 : ℕ) : ℝ) := by exact_mod_cast hn2
    rw [e]
    push_cast at h1 h2 ⊢
    rw [add_div] at h1
    linarith
  -- the estimate
  have hF1 : evR F ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t) / 2 ^ S =
      evR (subR (scVal p) F.coeff N t) y / 2 ^ sh / 2 ^ S2 := by
    rw [hev, div_div, mul_comm ((2 : ℝ) ^ sh) ((2 : ℝ) ^ S2), ← hpow, mul_comm ((2 : ℝ) ^ S) ((2 : ℝ) ^ (t * N)),
      mul_div_mul_left _ _ (by positivity)]
  have hAe : (A.e : ℝ) / 2 ^ S = (A.e : ℝ) * 2 ^ (t * N) / 2 ^ sh / 2 ^ S2 := by
    rw [div_div, mul_comm ((2 : ℝ) ^ sh) ((2 : ℝ) ^ S2), ← hpow, mul_div_mul_right _ _ (by positivity)]
  show |f ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t) - evalZ cs y / 2 ^ S2| ≤
    ((cE (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A : ℕ) : ℝ) / 2 ^ S2
  rw [hcs]
  have e : f ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t) - (∑ k ∈ Finset.range (Nat.min (N2 + 1) (N + 1)),
        ((rdP (subR (scVal p) F.coeff N t).coeff sh k : ℝ) - (rdN (subR (scVal p) F.coeff N t).coeff sh k : ℝ)) * y ^ k) /
        2 ^ S2 =
      (f ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t) - evR F ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t) / 2 ^ S) +
      (evR (subR (scVal p) F.coeff N t) y / 2 ^ sh - ∑ k ∈ Finset.range (Nat.min (N2 + 1) (N + 1)),
        ((rdP (subR (scVal p) F.coeff N t).coeff sh k : ℝ) - (rdN (subR (scVal p) F.coeff N t).coeff sh k : ℝ)) * y ^ k) /
        2 ^ S2 := by
    rw [hF1]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 : |(evR (subR (scVal p) F.coeff N t) y / 2 ^ sh - ∑ k ∈ Finset.range (Nat.min (N2 + 1) (N + 1)),
        ((rdP (subR (scVal p) F.coeff N t).coeff sh k : ℝ) - (rdN (subR (scVal p) F.coeff N t).coeff sh k : ℝ)) * y ^ k) /
        2 ^ S2| ≤ (((Nat.min (N2 + 1) (N + 1) : ℕ) : ℝ) + (tl : ℝ) / 2 ^ sh) / 2 ^ S2 := by
    rw [abs_div, abs_of_pos hS2]
    exact div_le_div_of_nonneg_right hpe hS2.le
  calc _ ≤ (A.e : ℝ) / 2 ^ S + (((Nat.min (N2 + 1) (N + 1) : ℕ) : ℝ) + (tl : ℝ) / 2 ^ sh) / 2 ^ S2 := add_le_add hfx h3
    _ = ((A.e : ℝ) * 2 ^ (t * N) / 2 ^ sh + (((Nat.min (N2 + 1) (N + 1) : ℕ) : ℝ) + (tl : ℝ) / 2 ^ sh)) / 2 ^ S2 := by
        rw [hAe]
        ring
    _ ≤ _ := div_le_div_of_nonneg_right hE hS2.le

end Direct8.V2
end
end

-- ===================== Direct8.V2.CompA =====================
section


/-!
# Version 2, the composition: the directions of the certificate and their Gram values

* `oneBlock`: a family of matrices with one nonzero block; `dirAll`: the directions of the certificate, in the
  order of the blocks of the rows (`tile` over `dlens`);
* `Lc`: the factors of the certificate (`mL` for the moment blocks, `sL` for the scalar blocks);
* `gval`: the value at a point of the Gram polynomial of `L V Lᵀ`;
* `dir_value`: `1536 ·` the difference of the Gram values of a direction at a point of the grid and at the origin
  is the difference of the values `dvAll` of the rows.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson

set_option maxRecDepth 100000

/-- a relation of three tiled functions holds if it holds for the functions of the blocks -/
theorem tile_rel {α β γ : Type} (R : α → β → γ → Prop) (da : α) (db : β) (dc : γ) (hd : R da db dc) :
    ∀ (lens : List ℕ) (f : ℕ → ℕ → α) (f' : ℕ → ℕ → β) (f'' : ℕ → ℕ → γ),
      (∀ k e, k < lens.length → e < lens.getD k 0 → R (f k e) (f' k e) (f'' k e)) →
      ∀ t, R (tile da lens f t) (tile db lens f' t) (tile dc lens f'' t)
  | [], _, _, _, _, _ => hd
  | l :: ls, f, f', f'', h, t => by
    show R (if t < l then f 0 t else tile da ls (fun k e => f (k + 1) e) (t - l))
      (if t < l then f' 0 t else tile db ls (fun k e => f' (k + 1) e) (t - l))
      (if t < l then f'' 0 t else tile dc ls (fun k e => f'' (k + 1) e) (t - l))
    by_cases ht : t < l
    · rw [if_pos ht, if_pos ht, if_pos ht]
      exact h 0 t (by simp) ht
    · rw [if_neg ht, if_neg ht, if_neg ht]
      exact tile_rel R da db dc hd ls _ _ _ (fun k e hk he => h (k + 1) e (by simpa using hk) he) _

/-! ## One block -/

open Classical in
/-- the family of matrices with the matrix `M` in the block `b0` and zero in the other blocks -/
def oneBlock {d : ℕ} (b0 : GramBlock d)
    (M : Matrix (Fin (gramBlockDimension d b0)) (Fin (gramBlockDimension d b0)) ℝ) : GramMatrices d :=
  Function.update (0 : GramMatrices d) b0 M

theorem oneBlock_same {d : ℕ} (b0 : GramBlock d)
    (M : Matrix (Fin (gramBlockDimension d b0)) (Fin (gramBlockDimension d b0)) ℝ) : oneBlock b0 M b0 = M := by
  unfold oneBlock
  exact Function.update_self _ _ _

theorem oneBlock_ne {d : ℕ} (b0 : GramBlock d)
    (M : Matrix (Fin (gramBlockDimension d b0)) (Fin (gramBlockDimension d b0)) ℝ) (b : GramBlock d) (h : b ≠ b0) :
    oneBlock b0 M b = 0 := by
  unfold oneBlock
  rw [Function.update_of_ne h]
  rfl

theorem conj_oneBlock {d : ℕ} (L : GramMatrices d) (b0 : GramBlock d)
    (M : Matrix (Fin (gramBlockDimension d b0)) (Fin (gramBlockDimension d b0)) ℝ) :
    conj L (oneBlock b0 M) = oneBlock b0 (L b0 * M * (L b0).transpose) := by
  funext b
  by_cases h : b = b0
  · subst h
    show L b * oneBlock b M b * (L b).transpose = _
    rw [oneBlock_same, oneBlock_same]
  · show L b * oneBlock b0 M b * (L b).transpose = _
    rw [oneBlock_ne _ _ _ h, oneBlock_ne _ _ _ h, Matrix.mul_zero, Matrix.zero_mul]

theorem gram_oneBlock (a : ℝ) (d : ℕ) (p : MomentPivots d) (b0 : GramBlock d)
    (M : Matrix (Fin (gramBlockDimension d b0)) (Fin (gramBlockDimension d b0)) ℝ) :
    gramPolyM a d p (oneBlock b0 M) = ∑ i, ∑ j, MvPolynomial.C (M i j) * gramKernel a d p b0 i j := by
  unfold gramPolyM
  rw [Finset.sum_eq_single b0]
  · rw [oneBlock_same]
  · intro b _ hb
    rw [oneBlock_ne _ _ _ hb]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem oneBlock_symm {d : ℕ} (b0 : GramBlock d)
    (M : Matrix (Fin (gramBlockDimension d b0)) (Fin (gramBlockDimension d b0)) ℝ) (hM : M.IsSymm) (b : GramBlock d) :
    (oneBlock b0 M b).IsSymm := by
  by_cases h : b = b0
  · subst h
    rw [oneBlock_same]
    exact hM
  · rw [oneBlock_ne _ _ _ h]
    exact Matrix.isSymm_zero

theorem oneBlock_rows {d : ℕ} (b0 : GramBlock d)
    (M : Matrix (Fin (gramBlockDimension d b0)) (Fin (gramBlockDimension d b0)) ℝ) (hM : ∀ i, ∑ k, |M i k| ≤ 2)
    (b : GramBlock d) (i : Fin (gramBlockDimension d b)) : ∑ k, |oneBlock b0 M b i k| ≤ 2 := by
  by_cases h : b = b0
  · subst h
    rw [oneBlock_same]
    exact hM i
  · rw [oneBlock_ne _ _ _ h]
    simp

/-! ## The values of the Gram polynomial -/

/-- the value at the point `y` of the Gram polynomial of `L V Lᵀ` -/
def gval (a : ℝ) (d : ℕ) (p : MomentPivots d) (L : GramMatrices d) (y : Fin 3 → ℝ) (V : GramMatrices d) : ℝ :=
  MvPolynomial.eval y (gramPolyM a d p (conj L V))

theorem conj_zero {d : ℕ} (L : GramMatrices d) : conj L 0 = 0 := by
  funext b
  show L b * (0 : GramMatrices d) b * (L b).transpose = 0
  rw [Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul]

theorem gval_zero (a : ℝ) (d : ℕ) (p : MomentPivots d) (L : GramMatrices d) (y : Fin 3 → ℝ) :
    gval a d p L y 0 = 0 := by
  unfold gval
  rw [conj_zero]
  simp [gramPolyM]

/-- a moment block and a scalar block of a family of matrices, with their dimensions -/
def blkM {d : ℕ} (L : GramMatrices d) (k : Fin d) : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ := L (.inl k)

def blkS {d : ℕ} (L : GramMatrices d) (b : ScalarBlockName) :
    Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ := L (.inr b)

/-- the families with one nonzero moment block, one nonzero scalar block -/
def oneM {d : ℕ} (k : Fin d) (M : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ) : GramMatrices d :=
  oneBlock (.inl k) M

def oneS {d : ℕ} (b : ScalarBlockName)
    (M : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) : GramMatrices d :=
  oneBlock (.inr b) M

theorem conj_oneM {d : ℕ} (L : GramMatrices d) (k : Fin d) (M : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ) :
    conj L (oneM k M) = oneM k (blkM L k * M * (blkM L k).transpose) := conj_oneBlock L (.inl k) M

theorem conj_oneS {d : ℕ} (L : GramMatrices d) (b : ScalarBlockName)
    (M : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) :
    conj L (oneS b M) = oneS b (blkS L b * M * (blkS L b).transpose) := conj_oneBlock L (.inr b) M

theorem gram_oneM (a : ℝ) (d : ℕ) (p : MomentPivots d) (k : Fin d)
    (M : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ) :
    gramPolyM a d p (oneM k M) = ∑ i, ∑ j, MvPolynomial.C (M i j) * momentBilinearKernel a d p k i j :=
  gram_oneBlock a d p (.inl k) M

theorem gram_oneS (a : ℝ) (d : ℕ) (p : MomentPivots d) (b : ScalarBlockName)
    (M : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) :
    gramPolyM a d p (oneS b M) = ∑ i, ∑ j, MvPolynomial.C (M i j) * scalarBilinearKernel b a d i j :=
  gram_oneBlock a d p (.inr b) M

theorem gval_mom (a : ℝ) (d : ℕ) (p : MomentPivots d) (L : GramMatrices d) (k : Fin d)
    (M : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ) (hM : M.IsSymm) (y : Fin 3 → ℝ) :
    gval a d p L y (oneM k M) =
      mval k.val (momentKernelMatrix a d p k * blkM L k) M (y 0) (y 1) (y 2) +
      (if k.val = 0 then 1 else 0) / 7 * ∑ r, ∑ c, ((momentKernelMatrix a d p k * blkM L k) * M *
        (momentKernelMatrix a d p k * blkM L k).transpose) r c := by
  unfold gval
  rw [conj_oneM, gram_oneM]
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  exact moment_block_mval a d p k (blkM L k) M hM y

/-- the difference of the values of a moment block at two points: the constant of the block cancels -/
theorem gdiff_mom (a : ℝ) (d : ℕ) (p : MomentPivots d) (L : GramMatrices d) (k : Fin d)
    (M : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ) (hM : M.IsSymm) (y y' : Fin 3 → ℝ) :
    gval a d p L y (oneM k M) - gval a d p L y' (oneM k M) =
      mval k.val (momentKernelMatrix a d p k * blkM L k) M (y 0) (y 1) (y 2) -
      mval k.val (momentKernelMatrix a d p k * blkM L k) M (y' 0) (y' 1) (y' 2) := by
  rw [gval_mom a d p L k M hM y, gval_mom a d p L k M hM y', add_sub_add_right_eq_sub]

theorem gval_scal (a : ℝ) (d : ℕ) (p : MomentPivots d) (L : GramMatrices d) (b : ScalarBlockName)
    (M : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) (y : Fin 3 → ℝ) :
    gval a d p L y (oneS b M) =
      ∑ i, ∑ j, (blkS L b * M * (blkS L b).transpose) i j *
        MvPolynomial.eval y (scalarBilinearKernel b a d i j) := by
  unfold gval
  rw [conj_oneS, gram_oneS]
  simp only [map_sum, map_mul, MvPolynomial.eval_C]

/-! ## The factors and the directions of the certificate -/

/-- the point of the grid with the indices `i0, i1, i2` -/
def gpt (i0 i1 i2 : ℕ) : Fin 3 → ℝ :=
  ![(((i0 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8]

theorem gpt_0 (i0 i1 i2 : ℕ) : gpt i0 i1 i2 0 = (((i0 : ℤ) - 8 : ℤ) : ℝ) / 8 := rfl
theorem gpt_1 (i0 i1 i2 : ℕ) : gpt i0 i1 i2 1 = (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8 := rfl
theorem gpt_2 (i0 i1 i2 : ℕ) : gpt i0 i1 i2 2 = (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8 := rfl

/-- the factors of the certificate at the point `x` of the part: `qb` the block of the certificate of a scalar
block -/
def Lc (N W : ℕ) (cert : Cert2) (d : ℕ) (qb : ScalarBlockName → ℕ) (x : ℝ) : GramMatrices d := fun b =>
  match b with
  | .inl k => mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x
  | .inr b => if qb b < cert.ss.length then sL W (N + 1) cert.cb cert.S1 (cert.ss.getD (qb b) sspec0) d b x else 1

/-- the directions of the certificate, in the order of the blocks of the rows -/
def dirAll (cert : Cert2) (d : ℕ) (bq : ℕ → ScalarBlockName) : ℕ → GramMatrices d :=
  tile 0 (dlens cert) (fun kb e =>
    if h : kb < d then oneM ⟨kb, h⟩ (dirM (d - kb) ((cert.ms.getD kb mspec0).gath.getD e (0, false)).1)
    else oneS (bq (kb - cert.ms.length))
      (sDir (cert.ss.getD (kb - cert.ms.length) sspec0) (scalarBlockDimension (bq (kb - cert.ms.length)) d) e))

theorem dirAll_symm (cert : Cert2) (d : ℕ) (bq : ℕ → ScalarBlockName) (j : ℕ) (b : GramBlock d) :
    (dirAll cert d bq j b).IsSymm := by
  refine tile_prop (0 : GramMatrices d) (fun V => (V b).IsSymm) Matrix.isSymm_zero (dlens cert) _ (fun kb e => ?_) j
  split_ifs with h
  · exact oneBlock_symm (.inl ⟨kb, h⟩) _ (dirM_symm _ _) b
  · exact oneBlock_symm (.inr _) _ (sDir_symm _ _ _) b

theorem dirAll_rows (cert : Cert2) (d : ℕ) (bq : ℕ → ScalarBlockName) (j : ℕ) (b : GramBlock d)
    (i : Fin (gramBlockDimension d b)) : ∑ k, |dirAll cert d bq j b i k| ≤ 2 := by
  refine tile_prop (0 : GramMatrices d) (fun V => ∑ k, |V b i k| ≤ 2) (by simp) (dlens cert) _ (fun kb e => ?_) j
  split_ifs with h
  · exact oneBlock_rows (.inl ⟨kb, h⟩) _ (dirM_rows _ _) b i
  · exact oneBlock_rows (.inr _) _ (sDir_rows _ _ _) b i

theorem Lc_inl (N W : ℕ) (cert : Cert2) (d : ℕ) (qb : ScalarBlockName → ℕ) (x : ℝ) (k : Fin d) :
    blkM (Lc N W cert d qb x) k =
      mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x := rfl

theorem Lc_inr (N W : ℕ) (cert : Cert2) (d : ℕ) (qb : ScalarBlockName → ℕ) (x : ℝ) (b : ScalarBlockName)
    (h : qb b < cert.ss.length) :
    blkS (Lc N W cert d qb x) b = sL W (N + 1) cert.cb cert.S1 (cert.ss.getD (qb b) sspec0) d b x := by
  show (if qb b < cert.ss.length then sL W (N + 1) cert.cb cert.S1 (cert.ss.getD (qb b) sspec0) d b x else 1) = _
  rw [if_pos h]

/-- the value of a scalar block of the certificate -/
theorem gval_sVal (N W : ℕ) (cert : Cert2) (d : ℕ) (qb : ScalarBlockName → ℕ) (x a : ℝ) (p : MomentPivots d)
    (b : ScalarBlockName) (h : qb b < cert.ss.length)
    (M : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) (y : Fin 3 → ℝ) :
    gval a d p (Lc N W cert d qb x) y (oneS b M) =
      sVal W (N + 1) cert.cb cert.S1 (cert.ss.getD (qb b) sspec0) d b a x y M := by
  rw [gval_scal, Lc_inr N W cert d qb x b h]
  rfl

theorem dvM_pos (N W : ℕ) (cert : Cert2) (d : ℕ) (af : ℝ → ℝ) (i0 i1 i2 : ℕ) (x : ℝ) (k e : ℕ) (h : k < d) :
    dvM N W cert d af i0 i1 i2 x k e =
      1536 * mval k (momentKernelMatrix (af x) d (cPiv cert.mpiv d) ⟨k, h⟩ *
          mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k mspec0) d ⟨k, h⟩ (cPiv cert.mpiv d ⟨k, h⟩).val x)
        (dirM (d - k) ((cert.ms.getD k mspec0).gath.getD e (0, false)).1)
        (gpt i0 i1 i2 0) (gpt i0 i1 i2 1) (gpt i0 i1 i2 2) := by
  unfold dvM
  rw [dif_pos h]
  rfl

theorem dvS_eq (N W : ℕ) (cert : Cert2) (d : ℕ) (af : ℝ → ℝ) (bq : ℕ → ScalarBlockName) (i0 i1 i2 : ℕ) (x : ℝ)
    (q e : ℕ) :
    dvS N W cert d af bq i0 i1 i2 x q e =
      1536 * sVal W (N + 1) cert.cb cert.S1 (cert.ss.getD q sspec0) d (bq q) (af x) x (gpt i0 i1 i2)
        (sDir (cert.ss.getD q sspec0) (scalarBlockDimension (bq q) d) e) := rfl

/-- **The Gram values of the directions**: the differences of the values at a point of the grid and at the
origin are the differences of the values of the rows. -/
theorem dir_value (N W : ℕ) (cert : Cert2) (d : ℕ) (hmlen : cert.ms.length = d) (af : ℝ → ℝ)
    (bq : ℕ → ScalarBlockName) (qb : ScalarBlockName → ℕ) (hqb : ∀ q, q < cert.ss.length → qb (bq q) = q)
    (i0 i1 i2 : ℕ) (x : ℝ) (j : ℕ) :
    1536 * (gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) (gpt i0 i1 i2) (dirAll cert d bq j) -
      gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) (gpt 8 8 8) (dirAll cert d bq j)) =
    dvAll N W cert d af bq i0 i1 i2 x j - dvAll N W cert d af bq 8 8 8 x j := by
  refine tile_rel (fun (V : GramMatrices d) (u v : ℝ) =>
      1536 * (gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) (gpt i0 i1 i2) V -
        gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) (gpt 8 8 8) V) = u - v) 0 0 0
    (by rw [gval_zero, gval_zero]; ring) (dlens cert) _ _ _ (fun kb e hkb he => ?_) j
  rw [dlens_length] at hkb
  by_cases hk : kb < cert.ms.length
  · have hkd : kb < d := by omega
    have e1 : (if h : kb < d then oneM ⟨kb, h⟩
          (dirM (d - kb) ((cert.ms.getD kb mspec0).gath.getD e (0, false)).1)
        else oneS (bq (kb - cert.ms.length))
          (sDir (cert.ss.getD (kb - cert.ms.length) sspec0) (scalarBlockDimension (bq (kb - cert.ms.length)) d) e) :
          GramMatrices d) =
        oneM ⟨kb, hkd⟩ (dirM (d - kb) ((cert.ms.getD kb mspec0).gath.getD e (0, false)).1) := dif_pos hkd
    have e2 : ∀ a0 a1 a2 : ℕ, (if kb < cert.ms.length then dvM N W cert d af a0 a1 a2 x kb e
        else dvS N W cert d af bq a0 a1 a2 x (kb - cert.ms.length) e) = dvM N W cert d af a0 a1 a2 x kb e :=
      fun _ _ _ => if_pos hk
    show 1536 * (gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) (gpt i0 i1 i2) _ -
      gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) (gpt 8 8 8) _) = _ - _
    rw [e1, e2, e2, gdiff_mom _ _ _ _ ⟨kb, hkd⟩ _ (dirM_symm _ _), Lc_inl, dvM_pos _ _ _ _ _ _ _ _ _ _ _ hkd,
      dvM_pos _ _ _ _ _ _ _ _ _ _ _ hkd]
    exact mul_sub _ _ _
  · have hkd : ¬ kb < d := by omega
    have hq : kb - cert.ms.length < cert.ss.length := by omega
    have hq' : qb (bq (kb - cert.ms.length)) < cert.ss.length := by rw [hqb _ hq]; exact hq
    have e1 : (if h : kb < d then oneM ⟨kb, h⟩
          (dirM (d - kb) ((cert.ms.getD kb mspec0).gath.getD e (0, false)).1)
        else oneS (bq (kb - cert.ms.length))
          (sDir (cert.ss.getD (kb - cert.ms.length) sspec0) (scalarBlockDimension (bq (kb - cert.ms.length)) d) e) :
          GramMatrices d) =
        oneS (bq (kb - cert.ms.length))
          (sDir (cert.ss.getD (kb - cert.ms.length) sspec0) (scalarBlockDimension (bq (kb - cert.ms.length)) d) e) :=
      dif_neg hkd
    have e2 : ∀ a0 a1 a2 : ℕ, (if kb < cert.ms.length then dvM N W cert d af a0 a1 a2 x kb e
        else dvS N W cert d af bq a0 a1 a2 x (kb - cert.ms.length) e) =
        dvS N W cert d af bq a0 a1 a2 x (kb - cert.ms.length) e := fun _ _ _ => if_neg hk
    show 1536 * (gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) (gpt i0 i1 i2) _ -
      gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) (gpt 8 8 8) _) = _ - _
    rw [e1, e2, e2, gval_sVal N W cert d qb x _ _ _ hq', gval_sVal N W cert d qb x _ _ _ hq', hqb _ hq, dvS_eq, dvS_eq]
    exact mul_sub _ _ _

end Direct8.V2
end
end

-- ===================== Direct8.V2.CompB =====================
section


/-!
# Version 2, the composition: the block `0`, the functionals and the factors

* `zero_value`: `3072 ·` the difference of the values of `target - Gram polynomial of L Lᵀ` at a point of the grid
  and at the origin is the difference of the values `dv0` of the rows;
* `lamP`: the functional of a point of the grid; `Lc_isUnit`: the factors are invertible.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson

set_option maxRecDepth 100000

/-! ## Linearity in the direction -/

theorem quad_smul {n : ℕ} (c : ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    quad (c • V) u v = c * quad V u v := by
  unfold quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring)

theorem mval_smul {m n : ℕ} (k : ℕ) (ν : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (u v t : ℝ) : mval k ν (c • V) u v t = c * mval k ν V u v t := by
  unfold mval momSingle momB
  simp only [quad_smul]
  ring

theorem sVal_smul (W hs cb S1 : ℕ) (Sp : SSpec) (d : ℕ) (b : ScalarBlockName) (a y : ℝ) (pt : Fin 3 → ℝ) (c : ℝ)
    (D : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) :
    sVal W hs cb S1 Sp d b a y pt (c • D) = c * sVal W hs cb S1 Sp d b a y pt D := by
  unfold sVal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

theorem dirT_diag (n : ℕ) : dirT n (n - 1) = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i k
  simp only [dirT, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = k
  · subst h
    rw [if_pos (by omega), if_pos rfl]
    norm_num
  · have h1 : ¬ (i.val + (n - 1) = n - 1 + k.val) := fun hc => h (Fin.ext (by omega))
    have h2 : ¬ (k.val + (n - 1) = n - 1 + i.val) := fun hc => h (Fin.ext (by omega))
    rw [if_neg h1, if_neg h2, if_neg h]
    norm_num

/-! ## The Gram polynomial of the factors -/

theorem gval_sum (a : ℝ) (d : ℕ) (p : MomentPivots d) (L : GramMatrices d) (y : Fin 3 → ℝ) {ι : Type}
    (s : Finset ι) (V : ι → GramMatrices d) : gval a d p L y (∑ i ∈ s, V i) = ∑ i ∈ s, gval a d p L y (V i) := by
  unfold gval
  rw [conj_sum, gramPolyM_sum, map_sum]

theorem one_eq_sum (d : ℕ) : (1 : GramMatrices d) = ∑ b : GramBlock d, oneBlock b 1 := by
  funext b
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · rw [oneBlock_same]
    rfl
  · intro b' _ hb'
    exact oneBlock_ne _ _ _ (Ne.symm hb')
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem gval_one (a : ℝ) (d : ℕ) (p : MomentPivots d) (L : GramMatrices d) (y : Fin 3 → ℝ) :
    gval a d p L y 1 = (∑ k : Fin d, gval a d p L y (oneM k 1)) + ∑ b : ScalarBlockName, gval a d p L y (oneS b 1) := by
  rw [one_eq_sum, gval_sum, Fintype.sum_sum_type]
  rfl

/-- a sum over the scalar blocks is the sum over the blocks of the certificate -/
theorem sum_blocks (bq : ℕ → ScalarBlockName) (qb : ScalarBlockName → ℕ) (len : ℕ)
    (hqb : ∀ q, q < len → qb (bq q) = q) (hcov : ∀ b, qb b < len → bq (qb b) = b) (G : ScalarBlockName → ℝ)
    (hG : ∀ b, len ≤ qb b → G b = 0) : ∑ b : ScalarBlockName, G b = ∑ q ∈ Finset.range len, G (bq q) := by
  rw [← Finset.sum_image (s := Finset.range len) (g := bq) (f := G) (by
    intro q hq q' hq' h
    have h1 := hqb q (Finset.mem_range.mp hq)
    have h2 := hqb q' (Finset.mem_range.mp hq')
    rw [← h1, ← h2, h])]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => ?_)
  apply hG
  by_contra hlt
  exact hb (Finset.mem_image.mpr ⟨qb b, Finset.mem_range.mpr (by omega), hcov b (by omega)⟩)

/-- the value of a scalar block of dimension `0` -/
theorem gval_scal_empty (a : ℝ) (d : ℕ) (p : MomentPivots d) (L : GramMatrices d) (b : ScalarBlockName)
    (h : scalarBlockDimension b d = 0)
    (M : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) (y : Fin 3 → ℝ) :
    gval a d p L y (oneS b M) = 0 := by
  rw [gval_scal]
  have : IsEmpty (Fin (scalarBlockDimension b d)) := by
    rw [h]
    infer_instance
  exact Finset.sum_of_isEmpty _

/-- the value of the target of a coordinate -/
theorem tgS_eq (hf : ℕ → ℝ → ℝ) (D : ℕ) (x : ℝ) (iu : ℕ) (Hp : Polynomial ℝ) (hdeg : Hp.natDegree < D + 1)
    (hhf : ∀ j, j < D → hf j x = Hp.coeff (j + 1)) :
    tgS hf D x iu = Hp.eval ((((iu : ℤ) - 8 : ℤ) : ℝ) / 8) - Hp.coeff 0 := by
  unfold tgS
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl (fun j hj => by rw [hhf j (Finset.mem_range.mp hj)])

/-- **The block `0`**: the differences of the values of `target - Gram polynomial of L Lᵀ` at a point of the grid
and at the origin. -/
theorem zero_value (N W : ℕ) (cert : Cert2) (d : ℕ) (af : ℝ → ℝ) (hf : ℕ → ℝ → ℝ)
    (bq : ℕ → ScalarBlockName) (qb : ScalarBlockName → ℕ) (hqb : ∀ q, q < cert.ss.length → qb (bq q) = q)
    (hcov : ∀ b, (qb b < cert.ss.length ∧ bq (qb b) = b) ∨
      (cert.ss.length ≤ qb b ∧ scalarBlockDimension b d = 0))
    (hn : ∀ q, q < cert.ss.length → (cert.ss.getD q sspec0).n = scalarBlockDimension (bq q) d)
    (s β : ℝ) (m : Fin 5 → ℕ) (x : ℝ)
    (hdeg : (hermitePolynomial s (af x) m).natDegree < 2 * cert.d + 1)
    (hhf : ∀ j, j < 2 * cert.d → hf j x = β * (hermitePolynomial s (af x) m).coeff (j + 1)) (i0 i1 i2 : ℕ) :
    3072 * ((MvPolynomial.eval (gpt i0 i1 i2) (normalizedTarget s (af x) β m) -
        gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) (gpt i0 i1 i2) 1) -
      (MvPolynomial.eval (gpt 8 8 8) (normalizedTarget s (af x) β m) -
        gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) (gpt 8 8 8) 1)) =
    dv0 N W cert d af hf bq i0 i1 i2 x - dv0 N W cert d af hf bq 8 8 8 x := by
  -- the scalar blocks of the Gram polynomial of the factors
  have hsc : ∀ y : Fin 3 → ℝ, ∑ b : ScalarBlockName,
      gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) y (oneS b 1) =
      ∑ q ∈ Finset.range cert.ss.length,
        sVal W (N + 1) cert.cb cert.S1 (cert.ss.getD q sspec0) d (bq q) (af x) x y 1 := by
    intro y
    rw [sum_blocks bq qb cert.ss.length hqb (fun b hb => by
      rcases hcov b with h | h
      · exact h.2
      · omega) _ (fun b hb => by
      rcases hcov b with h | h
      · omega
      · exact gval_scal_empty _ _ _ _ b h.2 _ y)]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq' := Finset.mem_range.mp hq
    rw [gval_sVal N W cert d qb x (af x) _ (bq q) (by rw [hqb q hq']; exact hq') 1 y, hqb q hq']
  -- the moment blocks
  have hmo : ∀ y : Fin 3 → ℝ, ∑ k : Fin d, gval (af x) d (cPiv cert.mpiv d) (Lc N W cert d qb x) y (oneM k 1) =
      (∑ k : Fin d, mval k.val (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k *
        mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x) 1 (y 0) (y 1) (y 2)) +
      ∑ k : Fin d, (if k.val = 0 then 1 else 0) / 7 * ∑ r, ∑ c,
        ((momentKernelMatrix (af x) d (cPiv cert.mpiv d) k * blkM (Lc N W cert d qb x) k) *
          (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ) *
          (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k * blkM (Lc N W cert d qb x) k).transpose) r c := by
    intro y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [gval_mom _ _ _ _ k 1 Matrix.isSymm_one y, Lc_inl]
  -- the values `dv0`
  have hdegB : (Polynomial.C β * hermitePolynomial s (af x) m).natDegree < 2 * cert.d + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hdeg
  have hhfB : ∀ j, j < 2 * cert.d → hf j x = (Polynomial.C β * hermitePolynomial s (af x) m).coeff (j + 1) :=
    fun j hj => by rw [Polynomial.coeff_C_mul]; exact hhf j hj
  have hd0 : ∀ a0 a1 a2 : ℕ, dv0 N W cert d af hf bq a0 a1 a2 x =
      1024 * (β * (hermitePolynomial s (af x) m).eval (gpt a0 a1 a2 0) + β * (hermitePolynomial s (af x) m).eval (gpt a0 a1 a2 1) +
        β * (hermitePolynomial s (af x) m).eval (gpt a0 a1 a2 2) - 3 * (β * (hermitePolynomial s (af x) m).coeff 0)) -
      3072 * (∑ k : Fin d, mval k.val (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k *
        mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x) 1
          (gpt a0 a1 a2 0) (gpt a0 a1 a2 1) (gpt a0 a1 a2 2)) -
      3072 * ∑ q ∈ Finset.range cert.ss.length,
        sVal W (N + 1) cert.cb cert.S1 (cert.ss.getD q sspec0) d (bq q) (af x) x (gpt a0 a1 a2) 1 := by
    intro a0 a1 a2
    unfold dv0
    rw [tgS_eq hf (2 * cert.d) x a0 _ hdegB hhfB, tgS_eq hf (2 * cert.d) x a1 _ hdegB hhfB,
      tgS_eq hf (2 * cert.d) x a2 _ hdegB hhfB]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coeff_C_mul]
    have e1 : ∀ k : Fin d, mval k.val (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k *
          mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x)
          ((2 : ℝ) • (1 : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ))
          ((((a0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((a1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((a2 : ℤ) - 8 : ℤ) : ℝ) / 8) =
        2 * mval k.val (momentKernelMatrix (af x) d (cPiv cert.mpiv d) k *
          mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x) 1
          (gpt a0 a1 a2 0) (gpt a0 a1 a2 1) (gpt a0 a1 a2 2) := fun k => mval_smul _ _ _ _ _ _ _
    have e2 : ∀ q ∈ Finset.range cert.ss.length,
        1536 * sVal W (N + 1) cert.cb cert.S1 (cert.ss.getD q sspec0) d (bq q) (af x) x
          ![(((a0 : ℤ) - 8 : ℤ) : ℝ) / 8, (((a1 : ℤ) - 8 : ℤ) : ℝ) / 8, (((a2 : ℤ) - 8 : ℤ) : ℝ) / 8]
          (dirT (scalarBlockDimension (bq q) d) ((cert.ss.getD q sspec0).n - 1)) =
        3072 * sVal W (N + 1) cert.cb cert.S1 (cert.ss.getD q sspec0) d (bq q) (af x) x (gpt a0 a1 a2) 1 := by
      intro q hq
      rw [hn q (Finset.mem_range.mp hq), dirT_diag, sVal_smul]
      show 1536 * (2 * sVal W (N + 1) cert.cb cert.S1 (cert.ss.getD q sspec0) d (bq q) (af x) x (gpt a0 a1 a2) 1) = _
      ring
    rw [Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_congr rfl e2, ← Finset.mul_sum, ← Finset.mul_sum,
      gpt_0, gpt_1, gpt_2]
    ring
  rw [hd0 i0 i1 i2, hd0 8 8 8, eval_normalizedTarget, eval_normalizedTarget, gval_one, gval_one, hsc, hsc, hmo, hmo]
  ring

/-! ## The functionals and the factors -/

/-- the functional of the point of the grid with the indices `i0, i1, i2`: the value at the point minus the
value at the origin of the grid -/
def lamP (i0 i1 i2 : ℕ) : Poly3 →ₗ[ℝ] ℝ :=
  (MvPolynomial.aeval (gpt i0 i1 i2) : Poly3 →ₐ[ℝ] ℝ).toLinearMap -
    (MvPolynomial.aeval (gpt 8 8 8) : Poly3 →ₐ[ℝ] ℝ).toLinearMap

theorem lamP_apply (i0 i1 i2 : ℕ) (f : Poly3) :
    lamP i0 i1 i2 f = MvPolynomial.eval (gpt i0 i1 i2) f - MvPolynomial.eval (gpt 8 8 8) f := by
  simp [lamP, MvPolynomial.aeval_eq_eval]

variable {N S B W : ℕ}

/-- **The factors of the certificate are invertible.** -/
theorem Lc_isUnit {A2 : TM} {hs : List TM} {cert : Cert2} {d : ℕ} {af : ℝ → ℝ} {hf : ℕ → ℝ → ℝ}
    {Fq : ℕ → Polynomial ℤ} (H : RowHyp N S B W A2 hs cert d af hf Fq) {bq : ℕ → ScalarBlockName} {Fam : ℕ → Fam2}
    (hLay : LayAll N S B W A2 cert d bq Fam) (qb : ScalarBlockName → ℕ)
    (hcov : ∀ b, (qb b < cert.ss.length ∧ bq (qb b) = b) ∨
      (cert.ss.length ≤ qb b ∧ scalarBlockDimension b d = 0))
    (x : ℝ) (hx : |x| ≤ 1) (b : GramBlock d) : IsUnit (Lc N W cert d qb x b) := by
  have hpar := H.par
  have hcb : cert.cb + 2 ≤ W := by have := hpar.cb; omega
  rcases b with k | b
  · show IsUnit (mL W (N + 1) cert.cb cert.S1 (cert.ms.getD k.val mspec0) d k (cPiv cert.mpiv d k).val x)
    rw [H.piv k]
    exact mL_isUnit cert hcb d k _ H.hd (H.mset.ok k.val (by rw [H.mlen]; exact k.isLt)) x hx
  · show IsUnit (if qb b < cert.ss.length then
      sL W (N + 1) cert.cb cert.S1 (cert.ss.getD (qb b) sspec0) d b x else 1)
    rcases hcov b with h | h
    · rw [if_pos h.1]
      have hL := (hLay (qb b) h.1).1
      rw [h.2] at hL
      exact sL_isUnit cert hcb b _ _ d hL.free_len (sok_of_pok H.pok (qb b) h.1) x hx
    · rw [if_neg (by omega)]
      exact isUnit_one

end Direct8.V2
end
end

-- ===================== Direct8.V2.CompC =====================
section


/-!
# Version 2, the composition: the certificate from the inequalities of the rows of the test

`cert_of_rows`: the scaled inequalities of the rows of the test (as `TRow.test_final` gives them, with the
scale `one` of the witness and the weights `2^(emax - eⱼ)`) give the certificate, by `certificate_of_system`
with the witness `Ch i l = c_{i l} · 1536 σ / one`, the weights `dⱼ = 2^(-eⱼ)`,
`q = qB / (one 2^emax 2^(g-1))` and `E = eT / (2 one 2^(g-1))`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson

set_option maxRecDepth 100000

theorem cert_of_rows (s : ℝ) (hs0 : 0 ≤ s) (d : ℕ) (hd6 : 6 ≤ d) (hd9 : d ≤ 9) (hact : ActiveDegree (2 * d))
    (m : Fin 5 → ℕ) (hm : Profile.Valid (2 * d) m) (p : MomentPivots d) (hp : ValidMomentPivots p)
    (L : GramMatrices d) (hL : ∀ b, IsUnit (L b)) (n : ℕ) (hn : Fintype.card (RetainedIndex (2 * d)) = n)
    (D : ℕ → GramMatrices d) (hDs : ∀ j b, (D j b).IsSymm) (hDr : ∀ j b i, ∑ k, |D j b i k| ≤ 2)
    (lam : ℕ → (Poly3 →ₗ[ℝ] ℝ)) (cw : ℕ → ℕ → ℝ) (es : ℕ → ℕ) (emax : ℕ) (hes : ∀ j, j < n → es j ≤ emax)
    (one σ : ℝ) (hone : 0 < one) (gm1 : ℕ) (qB eT : ℕ) (β : ℝ) (hβ : 0 < β)
    (hG : ∀ i, i < n → ∑ j ∈ Finset.range n, (2 : ℝ) ^ (emax - es j) *
      |(∑ l ∈ Finset.range n, cw i l * (σ * (1536 * lam l (gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L (D j)))))) -
        (if j = i then one * 2 ^ es i else 0)| ≤ (qB : ℝ) / 2 ^ gm1)
    (hE : ∀ i, i < n → |∑ l ∈ Finset.range n, cw i l *
      (σ * (3072 * lam l (normalizedTarget s (Blueprint.Thomson.Finite.aS s) β m - gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L 1))))| ≤ (eT : ℝ) / 2 ^ gm1)
    (hfin : (qB : ℝ) + n * 2 ^ emax * eT < one * 2 ^ emax * 2 ^ gm1) :
    Certificate s (Blueprint.Thomson.Finite.aS s) (2 * d) m := by
  have h2e : (0 : ℝ) < 2 ^ emax := by positivity
  have h2g : (0 : ℝ) < 2 ^ gm1 := by positivity
  refine certificate_of_system s hs0 d hd6 hd9 hact m hm p hp β hβ L hL n hn (fun j => D j.val)
    (fun j b => hDs j.val b) (fun j b i => hDr j.val b i) (fun l => lam l.val)
    (fun i l => cw i.val l.val * (σ * 1536 / one)) (fun j => 1 / 2 ^ es j.val) (fun j => by positivity)
    (fun j => by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num))
    ((qB : ℝ) / (one * 2 ^ emax * 2 ^ gm1)) ((eT : ℝ) / (2 * one * 2 ^ gm1)) ?_ ?_ ?_
  · -- the directions
    intro i
    have key : ∀ j : Fin n, 1 / 2 ^ es j.val *
        |∑ l : Fin n, cw i.val l.val * (σ * 1536 / one) * lam l.val (gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L (D j.val))) -
          (if i = j then (1 / (2 : ℝ) ^ es i.val)⁻¹ else 0)| =
        (2 : ℝ) ^ (emax - es j.val) *
          |(∑ l ∈ Finset.range n, cw i.val l * (σ * (1536 * lam l (gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L (D j.val)))))) -
            (if j.val = i.val then one * 2 ^ es i.val else 0)| / (one * 2 ^ emax) := by
      intro j
      have h1 : ∑ l : Fin n, cw i.val l.val * (σ * 1536 / one) *
            lam l.val (gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L (D j.val))) =
          (∑ l ∈ Finset.range n, cw i.val l * (σ * (1536 * lam l (gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L (D j.val)))))) / one := by
        rw [Fin.sum_univ_eq_sum_range (fun l => cw i.val l * (σ * 1536 / one) *
          lam l (gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L (D j.val)))) n, Finset.sum_div]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      have h2 : (if i = j then (1 / (2 : ℝ) ^ es i.val)⁻¹ else 0) =
          (if j.val = i.val then one * 2 ^ es i.val else 0) / one := by
        by_cases hij : i = j
        · rw [if_pos hij, if_pos (by rw [hij]), one_div, inv_inv, mul_div_cancel_left₀ _ hone.ne']
        · rw [if_neg hij, if_neg (fun h => hij (Fin.ext h.symm)), zero_div]
      have h3 : (1 : ℝ) / 2 ^ es j.val = 2 ^ (emax - es j.val) / 2 ^ emax := by
        have he := hes j.val j.isLt
        rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
        congr 1
        omega
      rw [h1, h2, ← sub_div, abs_div, abs_of_pos hone, h3, div_mul_div_comm, mul_comm ((2 : ℝ) ^ emax) one]
    rw [Finset.sum_congr rfl (fun j _ => key j),
      Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ (emax - es j) *
        |(∑ l ∈ Finset.range n, cw i.val l * (σ * (1536 * lam l (gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L (D j)))))) -
          (if j = i.val then one * 2 ^ es i.val else 0)| / (one * 2 ^ emax)) n, ← Finset.sum_div]
    have h := hG i.val i.isLt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h' := (le_div_iff₀ h2g).mp h
    nlinarith [mul_le_mul_of_nonneg_right h' (by positivity : (0 : ℝ) ≤ one * 2 ^ emax)]
  · -- the right-hand side
    intro i
    have h1 : ∑ l : Fin n, cw i.val l.val * (σ * 1536 / one) *
          lam l.val (normalizedTarget s (Blueprint.Thomson.Finite.aS s) β m - gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L 1)) =
        (∑ l ∈ Finset.range n, cw i.val l *
          (σ * (3072 * lam l (normalizedTarget s (Blueprint.Thomson.Finite.aS s) β m - gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L 1))))) / (2 * one) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => cw i.val l * (σ * 1536 / one) *
        lam l (normalizedTarget s (Blueprint.Thomson.Finite.aS s) β m - gramPolyM (Blueprint.Thomson.Finite.aS s) d p (conj L 1))) n, Finset.sum_div]
      exact Finset.sum_congr rfl (fun l _ => by field_simp; ring)
    rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * one)]
    have h := hE i.val i.isLt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h' := (le_div_iff₀ h2g).mp h
    nlinarith [mul_le_mul_of_nonneg_right h' (by positivity : (0 : ℝ) ≤ 2 * one)]
  · -- the final inequality
    have e : (qB : ℝ) / (one * 2 ^ emax * 2 ^ gm1) + 2 * n * ((eT : ℝ) / (2 * one * 2 ^ gm1)) =
        ((qB : ℝ) + n * 2 ^ emax * eT) / (one * 2 ^ emax * 2 ^ gm1) := by
      field_simp
    rw [e, div_lt_one (by positivity)]
    exact hfin

end Direct8.V2
end
end

-- ===================== Direct8.V2.CompD =====================
section


/-!
# Version 2, the composition: the certificate on a part of a cell

`part_certificate`: for the models of a cell (height and coefficients of the target, enclosures of the existing
proof) and a part `x = (p + y) / 2^t` of the cell, the facts of the three parts of the check (`PartChk`: the rows
of the points, the rows of the test, the conditions that do not depend on the rows) give
`Certificate (s x) (aS (s x)) (2 d) m` for all `y ∈ [-1, 1]`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson

set_option maxRecDepth 100000

theorem allOk_getD : ∀ (L : List TM), allOk L = true → ∀ j, j < L.length → (L.getD j zeroTM).ok = true
  | [], _, j, hj => by simp at hj
  | T :: L, h, j, hj => by
    have h' : (T.ok && allOk L) = true := h
    rw [Bool.and_eq_true] at h'
    cases j with
    | zero => exact h'.1
    | succ j => exact allOk_getD L h'.2 j (by simpa using hj)

theorem convA_part {c c2 : Ctx} {t : ℕ} {p : Sc} {A : TM} (h : (convA c c2 t p A).ok = true) : p.2 < 2 ^ t := by
  rw [convA_eq] at h
  have h' : ((ofPQ c2 (cR c c2 t p A).1 (cR c c2 t p A).2 (cE c c2 t p A)).ok && A.ok && Nat.ble c2.S c.S &&
      Nat.blt p.2 (Nat.pow 2 t) && Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.add t 1) c.N) c.B) 2) c.W) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h'
  exact (blt_true_iff _ _).mp h'.1.2

theorem part_mem (p : Sc) (t : ℕ) (hp : p.2 < 2 ^ t) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (((scVal p : ℤ) : ℝ) + y) / 2 ^ t ∈ Set.Icc (-1 : ℝ) 1 := by
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  have hP : |((scVal p : ℤ) : ℝ)| ≤ 2 ^ t - 1 := by
    rw [scVal_abs]
    have h1 : p.2 + 1 ≤ 2 ^ t := hp
    have h2 : ((p.2 + 1 : ℕ) : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have h3 : |(((scVal p : ℤ) : ℝ) + y) / 2 ^ t| ≤ 1 := by
    rw [abs_div, abs_of_pos h2t, div_le_one h2t]
    calc |((scVal p : ℤ) : ℝ) + y| ≤ |((scVal p : ℤ) : ℝ)| + |y| := abs_add_le _ _
      _ ≤ (2 ^ t - 1) + 1 := add_le_add hP (abs_le.mpr ⟨hy.1, hy.2⟩)
      _ = 2 ^ t := by ring
  exact abs_le.mp h3

theorem dig_le (npt nC c rb eb o o' : ℕ) (h1 : 1 ≤ npt) (h2 : 1 ≤ nC) (ho : o ≤ o') :
    npt * (nC * (c * (2 * rb))) + o + eb * c ≤ npt * nC * (2 * c) * (2 * (rb + eb)) + o' := by
  have hK : 1 ≤ npt * nC := Nat.mul_le_mul h1 h2
  have h3 : eb * c ≤ npt * nC * (eb * c) := Nat.le_mul_of_pos_left _ hK
  nlinarith [h3, Nat.zero_le (npt * nC * (c * rb)), Nat.zero_le (npt * nC * (eb * c))]

/-- the conditions of the check that do not depend on the rows -/
theorem checkF_spec {N S B W : ℕ} {cert : Cert2} {nrows : ℕ} (h : checkF (mkCtx N S B W) cert nrows = true) :
    layoutOk cert = true ∧ cert.es.length = cert.pts.length ∧ cert.C.length = cert.es.length ∧
    nrows = cert.es.length ∧ natMax cert.es ≤ cert.emax ∧
    ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length) *
      (cert.pts.length * cert.nC * 2 ^ (cert.cbC + 1) * (2 * (cert.rbB + cert.eB)) +
        2 ^ (2 * cert.S1 - cert.r + cert.SC) * 2 ^ cert.emax) < 2 ^ (W - (cert.g + 9)) ∧
    cert.qB + cert.es.length * 2 ^ cert.emax * cert.eT <
      2 ^ (2 * cert.S1 - cert.r + cert.SC) * 2 ^ cert.emax * 2 ^ (cert.g - 1) := by
  have h' : (layoutOk cert && Nat.beq cert.es.length cert.pts.length && Nat.beq cert.C.length cert.es.length &&
      Nat.beq nrows cert.es.length && Nat.ble (natMax cert.es) cert.emax &&
      Nat.blt (((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length) *
        (cert.pts.length * cert.nC * 2 ^ (cert.cbC + 1) * (2 * (cert.rbB + cert.eB)) +
          (2 ^ (2 * cert.S1 - cert.r + cert.SC)) <<< cert.emax)) (2 ^ (W - (cert.g + 9))) &&
      Nat.blt (cert.qB + cert.es.length * 2 ^ cert.emax * cert.eT)
        (((2 ^ (2 * cert.S1 - cert.r + cert.SC)) <<< cert.emax) <<< (cert.g - 1))) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h'
  have h6' := (blt_true_iff _ _).mp h6
  have h7' := (blt_true_iff _ _).mp h7
  rw [Nat.shiftLeft_eq] at h6'
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq] at h7'
  exact ⟨h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, (ble_true_iff _ _).mp h5,
    h6', h7'⟩

/-- **The facts of the parts of the check** for the models `A2`, `hs` of the short context: the prepared data,
the rows of the points, the rows of the test, the conditions that do not depend on the rows. -/
structure PartChk (N S B W : ℕ) (A2 : TM) (hs : List TM) (cert : Cert2) (rows : List ℕ) : Prop where
  ok : (prepare2 (mkCtx N S B W) A2 hs cert).ok = true
  orb : (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.2.2.1 ≤ cert.rbB
  rowsB : ∀ l, l < cert.pts.length →
    rows.getD l 0 = (pointFin (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).1
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.1
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.2.1
      (W * cert.g * (cert.es.length + 1)) (W * cert.nC * cert.pts.length) (W * cert.nC)
      (2 ^ (W * ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length + 1))) cert.eB cert.rbB
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1
        (cert.pts.getD l (0, 0, 0)).2.2) l).1 ∧
    (pointFin (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).1
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.1
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.2.1
      (W * cert.g * (cert.es.length + 1)) (W * cert.nC * cert.pts.length) (W * cert.nC)
      (2 ^ (W * ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length + 1))) cert.eB cert.rbB
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1
        (cert.pts.getD l (0, 0, 0)).2.2) l).2 = true
  rowsC : ∀ i, i < cert.es.length →
    qOf (testOf (mkCtx N S B W) cert rows)
      (testRow (testOf (mkCtx N S B W) cert rows) (cert.C.getD i []) (cert.es.getD i 0) i) ≤ cert.qB ∧
    eOf (testOf (mkCtx N S B W) cert rows)
      (testRow (testOf (mkCtx N S B W) cert rows) (cert.C.getD i []) (cert.es.getD i 0) i) ≤ cert.eT ∧
    litsOkR (testOf (mkCtx N S B W) cert rows).hiC (testOf (mkCtx N S B W) cert rows).limC (cert.C.getD i []) = true ∧
    (cert.C.getD i []).length = rows.length
  fin : checkF (mkCtx N S B W) cert rows.length = true

/-- the height and the coefficients of the target on the part `x = (p + y) / 2^t` -/
def partA (expo : ℝ → ℝ) (p : Sc) (t : ℕ) (y : ℝ) : ℝ := Finite.aS (expo ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t))

def partH (expo β : ℝ → ℝ) (m : Fin 5 → ℕ) (p : Sc) (t : ℕ) (j : ℕ) (y : ℝ) : ℝ :=
  β ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t) * (hermitePolynomial (expo ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t))
    (Finite.aS (expo ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t))) m).coeff (j + 1)

/-- **The certificate on a part of a cell.** -/
theorem part_certificate {N S B W N2 S2 B2 W2 : ℕ} (hg : Good N S B W) (hg2 : Good N2 S2 B2 W2) (hN : 1 ≤ N)
    (hN2 : 1 ≤ N2) (hBS : B + S2 + 2 ≤ S + W2) (t : ℕ) (p : Sc) (hsC : List TM) (A : TM) (cert : Cert2)
    (rows : List ℕ)
    (hchk : PartChk N2 S2 B2 W2 (convA (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A)
      (hsC.map (convA (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p)) cert rows)
    (expo β : ℝ → ℝ) (m : Fin 5 → ℕ) (d : ℕ) (hs0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ expo x)
    (hβ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < β x)
    (hA : Encl (mkCtx N S B W) A (fun x => Finite.aS (expo x)))
    (hH : ∀ j, j < 2 * d → Encl (mkCtx N S B W) (hsC.getD j zeroTM)
      (fun x => β x * (hermitePolynomial (expo x) (Finite.aS (expo x)) m).coeff (j + 1)))
    (hm : Profile.Valid (2 * d) m) (hact : ActiveDegree (2 * d)) (hd : cert.d = d) (hd6 : 6 ≤ d) (hd9 : d ≤ 9)
    (hr2 : cert.r + 2 ≤ W2) (hg2' : 2 * (N2 + 1) ≤ cert.g) (hpiv : ValidMomentPivots (cPiv cert.mpiv d))
    (hcard : Fintype.card (RetainedIndex (2 * d)) = cert.es.length)
    (hrbB : cert.rbB < 2 ^ (W2 - 2)) (heB : cert.eB < 2 ^ W2) :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Certificate (expo ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t))
        (Finite.aS (expo ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t))) (2 * d) m := by
  intro y hy
  have hyabs : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = convA (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p A := ⟨_, rfl⟩
  obtain ⟨hs, hhs⟩ : ∃ hs, hs = hsC.map (convA (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p) := ⟨_, rfl⟩
  rw [← hA2, ← hhs] at hchk
  have hP := prep_pok A2 hs cert hchk.ok
  have hpt : p.2 < 2 ^ t := convA_part (by rw [← hA2]; exact hP.a2)
  have hpart := part_mem p t hpt
  have hlenC : hsC.length = 2 * cert.d := by rw [← hP.hlen, hhs, List.length_map]
  -- the polynomials of the coefficients of the target
  have hex : ∀ j, ∃ F : Polynomial ℤ, Deg (N2 + 1) F ∧ (j < 2 * cert.d →
      (tmSN (mkCtx N2 S2 B2 W2) (hs.getD j zeroTM)).val = F.eval (2 ^ W2) ∧
      nrm (N2 + 1) F ≤ (hs.getD j zeroTM).s ∧
      ∀ t' ∈ Set.Icc (-1 : ℝ) 1, |partH expo β m p t j t' - evR F t' / 2 ^ S2| ≤ ((hs.getD j zeroTM).e : ℝ) / 2 ^ S2) := by
    intro j
    by_cases hj : j < 2 * cert.d
    · have hok : (hs.getD j zeroTM).ok = true := allOk_getD hs hP.hsok j (by rw [hP.hlen]; exact hj)
      have hget : hs.getD j zeroTM = convA (mkCtx N S B W) (mkCtx N2 S2 B2 W2) t p (hsC.getD j zeroTM) := by
        rw [hhs]
        exact getD_map' _ hsC j zeroTM zeroTM (by rw [hlenC]; exact hj)
      have henc : Encl (mkCtx N2 S2 B2 W2) (hs.getD j zeroTM) (partH expo β m p t j) := by
        rw [hget] at hok ⊢
        exact convA_sound hg hg2 hN hBS t p (hH j (by rw [← hd]; exact hj)) hok
      obtain ⟨F, h1, h2, h3, h4⟩ := tm_poly hg2 hN2 henc
      exact ⟨F, h1, fun _ => ⟨h2, h3, h4⟩⟩
    · exact ⟨0, Deg.zero _, fun h => absurd h hj⟩
  choose Fq hFq using hex
  have H : RowHyp N2 S2 B2 W2 A2 hs cert d (partA expo p t) (partH expo β m p t) Fq :=
    { good := hg2, N1 := hN2, pok := hP, hd := hd, d6 := hd6, d9 := hd9, r2 := hr2, g2 := hg2'
      encA := by rw [hA2]; exact convA_sound hg hg2 hN hBS t p hA
      phys := fun y' hy' => aS_physical _ (hs0 _ (hpart y' hy'))
      Fd := fun j => (hFq j).1
      Fv := fun j hj => ((hFq j).2 hj).1
      Fn := fun j hj => ((hFq j).2 hj).2.1
      Fe := fun j hj => ((hFq j).2 hj).2.2 }
  have hpar := H.par
  obtain ⟨hlay, hnpt, hCl, hrl, hemaxL, hdigF, hfinF⟩ := checkF_spec hchk.fin
  obtain ⟨bq, qb, hLay, hqb, hcov⟩ := layAll_of_layoutOk (N := N2) (S := S2) (B := B2) (W := W2) A2 cert d hd
    (by omega) hlay
  -- the rows of the points
  have hrowsEx : ∀ l, ∃ (Δ : ℕ → Polynomial ℤ) (eM eR : ℕ), l < cert.pts.length →
      SysRow W2 cert.g (2 * (N2 + 1) - 1) cert.es.length cert.pts.length cert.nC
        (W2 * ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length + 1)) cert.rbB cert.eB l
        (rows.getD l 0) Δ eM eR ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (∑ j ∈ Finset.range cert.es.length, |evR (Δ (j + 1)) x - 2 ^ (2 * cert.S1 - cert.r) *
          (dvAll N2 W2 cert d (partA expo p t) bq (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1
              (cert.pts.getD l (0, 0, 0)).2.2 x j -
            dvAll N2 W2 cert d (partA expo p t) bq 8 8 8 x j)| ≤ (eM : ℝ)) ∧
        |evR (Δ 0) x - 2 ^ (2 * cert.S1 - cert.r) *
          (dv0 N2 W2 cert d (partA expo p t) (partH expo β m p t) bq (cert.pts.getD l (0, 0, 0)).1
              (cert.pts.getD l (0, 0, 0)).2.1 (cert.pts.getD l (0, 0, 0)).2.2 x -
            dv0 N2 W2 cert d (partA expo p t) (partH expo β m p t) bq 8 8 8 x)| ≤ (eR : ℝ) := by
    intro l
    by_cases hl : l < cert.pts.length
    · obtain ⟨Δ, eM, eR, h1, h2⟩ := sys_row H hLay cert.pts.length l hl _ _ _ hrbB heB hchk.orb (hchk.rowsB l hl).2
      exact ⟨Δ, eM, eR, fun _ => ⟨by rw [(hchk.rowsB l hl).1]; exact h1, h2⟩⟩
    · exact ⟨fun _ => 0, 0, 0, fun h => absurd h hl⟩
  choose Δ eM eR hrow using hrowsEx
  have hrowsLen : rows.length = cert.pts.length := by rw [hrl, hnpt]
  have hT : ∀ i, i < cert.es.length →
      TRow W2 cert.g (2 * (N2 + 1) - 1) cert.es.length cert.pts.length cert.nC cert.cbC
        (W2 * ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length + 1)) cert.rbB cert.eB rows
        (cert.C.getD i []) Δ eM eR := by
    intro i hi
    obtain ⟨_, _, hlit, hlen⟩ := hchk.rowsC i hi
    exact { hg := by omega, hdeg := by have := hpar.gm; omega, hnC := hpar.nC, hcb := by have := hpar.cbC; omega,
            hlen := hrowsLen, hci := by rw [hlen, hrowsLen],
            hrows := fun l hl => (hrow l hl).1,
            hlit := fun l hl => litsOkR_spec _ _ _ hlit l (by rw [hlen, hrowsLen]; exact hl) }
  have hemaxJ : ∀ j, j < cert.es.length → cert.es.getD j 0 ≤ cert.emax := fun j hj =>
    le_trans (natMax_ge _ _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)) hemaxL
  -- the Gram values
  have keyD : ∀ l j : ℕ, (2 : ℝ) ^ (2 * cert.S1 - cert.r) * (1536 *
        lamP (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1 (cert.pts.getD l (0, 0, 0)).2.2
          (gramPolyM (partA expo p t y) d (cPiv cert.mpiv d) (conj (Lc N2 W2 cert d qb y) (dirAll cert d bq j)))) =
      2 ^ (2 * cert.S1 - cert.r) *
        (dvAll N2 W2 cert d (partA expo p t) bq (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1
            (cert.pts.getD l (0, 0, 0)).2.2 y j -
          dvAll N2 W2 cert d (partA expo p t) bq 8 8 8 y j) := by
    intro l j
    rw [lamP_apply]
    exact congrArg (fun z => (2 : ℝ) ^ (2 * cert.S1 - cert.r) * z)
      (dir_value N2 W2 cert d H.mlen (partA expo p t) bq qb hqb _ _ _ y j)
  have hdeg : (hermitePolynomial (expo ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t)) (partA expo p t y) m).natDegree <
      2 * cert.d + 1 := by
    have h1 := hermitePolynomial_degree (expo ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t)) (partA expo p t y) m
    rw [hm.1, ← hd] at h1
    by_cases h0 : hermitePolynomial (expo ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t)) (partA expo p t y) m = 0
    · rw [h0, Polynomial.natDegree_zero]
      omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr h1
  have hnq : ∀ q, q < cert.ss.length → (cert.ss.getD q sspec0).n = scalarBlockDimension (bq q) d := fun q hq => by
    rw [← (sok_of_pok H.pok q hq).flen]
    exact (hLay q hq).1.free_len
  have keyZ : ∀ l : ℕ, (2 : ℝ) ^ (2 * cert.S1 - cert.r) * (3072 *
        lamP (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1 (cert.pts.getD l (0, 0, 0)).2.2
          (normalizedTarget (expo ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t)) (partA expo p t y)
            (β ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t)) m -
            gramPolyM (partA expo p t y) d (cPiv cert.mpiv d) (conj (Lc N2 W2 cert d qb y) 1))) =
      2 ^ (2 * cert.S1 - cert.r) *
        (dv0 N2 W2 cert d (partA expo p t) (partH expo β m p t) bq (cert.pts.getD l (0, 0, 0)).1
            (cert.pts.getD l (0, 0, 0)).2.1 (cert.pts.getD l (0, 0, 0)).2.2 y -
          dv0 N2 W2 cert d (partA expo p t) (partH expo β m p t) bq 8 8 8 y) := by
    intro l
    rw [lamP_apply, map_sub, map_sub]
    exact congrArg (fun z => (2 : ℝ) ^ (2 * cert.S1 - cert.r) * z)
      (zero_value N2 W2 cert d (partA expo p t) (partH expo β m p t) bq qb hqb hcov hnq _ _ m y hdeg (fun _ _ => rfl) _ _ _)
  -- the rows of the test
  have hfin : ∀ i, i < cert.es.length →
      (∑ j ∈ Finset.range cert.es.length, (2 : ℝ) ^ (cert.emax - cert.es.getD j 0) *
        |(∑ l ∈ Finset.range cert.pts.length, evR (witP W2 cert.nC cert.cbC ((cert.C.getD i []).getD l 0)) y *
          ((2 : ℝ) ^ (2 * cert.S1 - cert.r) * (1536 *
            lamP (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1 (cert.pts.getD l (0, 0, 0)).2.2
              (gramPolyM (partA expo p t y) d (cPiv cert.mpiv d)
                (conj (Lc N2 W2 cert d qb y) (dirAll cert d bq j)))))) -
          (if j = i then (2 : ℝ) ^ (2 * cert.S1 - cert.r + cert.SC) * 2 ^ cert.es.getD i 0 else 0)| ≤
        (cert.qB : ℝ) / 2 ^ (cert.g - 1)) ∧
      |∑ l ∈ Finset.range cert.pts.length, evR (witP W2 cert.nC cert.cbC ((cert.C.getD i []).getD l 0)) y *
        ((2 : ℝ) ^ (2 * cert.S1 - cert.r) * (3072 *
          lamP (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1 (cert.pts.getD l (0, 0, 0)).2.2
            (normalizedTarget (expo ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t)) (partA expo p t y)
            (β ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t)) m -
              gramPolyM (partA expo p t y) d (cPiv cert.mpiv d) (conj (Lc N2 W2 cert d qb y) 1))))| ≤
        (cert.eT : ℝ) / 2 ^ (cert.g - 1) := by
    intro i hi
    have h1npt : 1 ≤ cert.pts.length := by omega
    have hdig : ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length) *
        (cert.pts.length * (cert.nC * (2 ^ cert.cbC * (2 * cert.rbB))) +
          2 ^ (2 * cert.S1 - cert.r + cert.SC) * 2 ^ cert.es.getD i 0 + cert.eB * 2 ^ cert.cbC) <
        2 ^ (W2 - (cert.g + 9)) := by
      have h1 := dig_le cert.pts.length cert.nC (2 ^ cert.cbC) cert.rbB cert.eB
        (2 ^ (2 * cert.S1 - cert.r + cert.SC) * 2 ^ cert.es.getD i 0)
        (2 ^ (2 * cert.S1 - cert.r + cert.SC) * 2 ^ cert.emax) h1npt hpar.nC
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hemaxJ i hi)))
      rw [← pow_succ'] at h1
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h1) hdigF
    exact (hT i hi).test_final hpar.g256 hpar.gW cert.r hemaxJ
      ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length) (W2 * cert.g * (cert.es.length + 1))
      (W2 * cert.nC * cert.pts.length) (by ring) (Nat.mul_assoc _ _ _) (Nat.mul_assoc _ _ _) le_rfl i
      (cert.es.getD i 0) hi hdig cert.qB cert.eT (hchk.rowsC i hi).1 (hchk.rowsC i hi).2.1 y hyabs _ _
      (fun l hl => le_of_eq_of_le (Finset.sum_congr rfl (fun j _ => by rw [keyD l j])) ((hrow l hl).2 y hy).1)
      (fun l hl => le_of_eq_of_le (by rw [keyZ l]) ((hrow l hl).2 y hy).2)
  -- the certificate
  refine cert_of_rows _ (hs0 _ (hpart y hy)) d hd6 hd9 hact m hm (cPiv cert.mpiv d) hpiv
    (Lc N2 W2 cert d qb y) (Lc_isUnit H hLay qb hcov y hyabs) cert.es.length hcard (dirAll cert d bq)
    (dirAll_symm cert d bq) (dirAll_rows cert d bq)
    (fun l => lamP (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1 (cert.pts.getD l (0, 0, 0)).2.2)
    (fun i l => evR (witP W2 cert.nC cert.cbC ((cert.C.getD i []).getD l 0)) y)
    (fun j => cert.es.getD j 0) cert.emax hemaxJ (2 ^ (2 * cert.S1 - cert.r + cert.SC)) (2 ^ (2 * cert.S1 - cert.r))
    (by positivity) (cert.g - 1) cert.qB cert.eT (β ((((scVal p : ℤ) : ℝ) + y) / 2 ^ t)) (hβ _ (hpart y hy)) ?_ ?_ ?_
  · intro i hi
    have h := (hfin i hi).1
    rw [← hnpt] at h
    exact h
  · intro i hi
    have h := (hfin i hi).2
    rw [← hnpt] at h
    exact h
  · exact_mod_cast hfinF

end Direct8.V2
end
end

-- ===================== Direct8.V2.Glue =====================
section


/-!
# Version 2: from the parts of the check to the certificate of a part

The kernel evaluates the check in parts (`checkB` for groups of points, `checkC` for groups of rows of the test,
`checkF`). `RowsOK` and `TestOK` collect the facts of the groups (`rowsOK_first`, `RowsOK.step`, `testOK_zero`,
`TestOK.step`); `partChk_of` gives `PartChk`. `part_at`: a point of a part.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson

set_option maxRecDepth 100000

theorem getD_take_drop {α : Type} (L : List α) (lo cnt j : ℕ) (hj : j < cnt) (d : α) :
    ((L.drop lo).take cnt).getD j d = L.getD (lo + j) d := by
  simp [List.getD_eq_getElem?_getD, hj, List.getElem?_drop]

theorem length_take_drop {α : Type} (L : List α) (lo cnt : ℕ) (h : lo + cnt ≤ L.length) :
    ((L.drop lo).take cnt).length = cnt := by
  rw [List.length_take, List.length_drop]
  omega

theorem getD_drop_one {α : Type} (L : List α) (j : ℕ) (d : α) : (L.drop 1).getD j d = L.getD (j + 1) d := by
  cases L with
  | nil => simp
  | cons a L => simp

variable {N S B W : ℕ}

/-- **A group of rows of the points.** -/
theorem checkB_spec (c : Ctx) (t : ℕ) (p : Sc) (hsC : List TM) (A : TM) (cert : Cert2) (lo cnt : ℕ) (rowsK : List ℕ)
    (h : checkB c (mkCtx N S B W) t p hsC A cert lo cnt rowsK = true) (hlc : lo + cnt ≤ cert.pts.length) :
    (prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert).ok = true ∧
    (pointRow (prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert)
      8 8 8).2.2.2.1 ≤ cert.rbB ∧ rowsK.length = cnt ∧
    ∀ j, j < cnt →
      rowsK.getD j 0 = (pointFin
        (pointRow (prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert)
          8 8 8).1
        (pointRow (prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert)
          8 8 8).2.1
        (pointRow (prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert)
          8 8 8).2.2.1
        (W * cert.g * (cert.es.length + 1)) (W * cert.nC * cert.pts.length) (W * cert.nC)
        (2 ^ (W * ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length + 1))) cert.eB cert.rbB
        (pointRow (prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert)
          (cert.pts.getD (lo + j) (0, 0, 0)).1 (cert.pts.getD (lo + j) (0, 0, 0)).2.1 (cert.pts.getD (lo + j) (0, 0, 0)).2.2)
        (lo + j)).1 ∧
      (pointFin
        (pointRow (prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert)
          8 8 8).1
        (pointRow (prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert)
          8 8 8).2.1
        (pointRow (prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert)
          8 8 8).2.2.1
        (W * cert.g * (cert.es.length + 1)) (W * cert.nC * cert.pts.length) (W * cert.nC)
        (2 ^ (W * ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length + 1))) cert.eB cert.rbB
        (pointRow (prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert)
          (cert.pts.getD (lo + j) (0, 0, 0)).1 (cert.pts.getD (lo + j) (0, 0, 0)).2.1 (cert.pts.getD (lo + j) (0, 0, 0)).2.2)
        (lo + j)).2 = true := by
  obtain ⟨P, hP⟩ : ∃ P, P = prepare2 (mkCtx N S B W) (convA c (mkCtx N S B W) t p A)
    (hsC.map (convA c (mkCtx N S B W) t p)) cert := ⟨_, rfl⟩
  rw [← hP]
  have h' : (P.ok && (pointRow P 8 8 8).2.2.2.2 && Nat.ble (pointRow P 8 8 8).2.2.2.1 cert.rbB &&
      rowsGo P (pointRow P 8 8 8).1 (pointRow P 8 8 8).2.1 (pointRow P 8 8 8).2.2.1
        (W * cert.g * (cert.es.length + 1)) (W * cert.nC * cert.pts.length) (W * cert.nC)
        (2 ^ (W * ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length + 1))) cert.eB cert.rbB
        ((cert.pts.drop lo).take cnt) rowsK lo) = true := by
    rw [hP]
    exact h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := h'
  obtain ⟨g1, g2⟩ := rowsGo_spec P _ _ _ _ _ _ _ _ _ _ _ _ h4
  rw [length_take_drop _ _ _ hlc] at g1 g2
  refine ⟨h1, (ble_true_iff _ _).mp h3, g1.symm, fun j hj => ?_⟩
  have := g2 j hj
  rw [getD_take_drop _ _ _ _ hj] at this
  exact this

/-- the rows of the points `l < n` are the given rows, and their flags hold -/
structure RowsOK (N S B W : ℕ) (A2 : TM) (hs : List TM) (cert : Cert2) (n : ℕ) (rows : List ℕ) : Prop where
  len : rows.length = n
  ok : (prepare2 (mkCtx N S B W) A2 hs cert).ok = true
  orb : (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.2.2.1 ≤ cert.rbB
  rowsB : ∀ l, l < n →
    rows.getD l 0 = (pointFin (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).1
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.1
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.2.1
      (W * cert.g * (cert.es.length + 1)) (W * cert.nC * cert.pts.length) (W * cert.nC)
      (2 ^ (W * ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length + 1))) cert.eB cert.rbB
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1
        (cert.pts.getD l (0, 0, 0)).2.2) l).1 ∧
    (pointFin (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).1
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.1
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) 8 8 8).2.2.1
      (W * cert.g * (cert.es.length + 1)) (W * cert.nC * cert.pts.length) (W * cert.nC)
      (2 ^ (W * ((cert.es.length + 1) * cert.g + 2 * cert.nC * cert.pts.length + 1))) cert.eB cert.rbB
      (pointRow (prepare2 (mkCtx N S B W) A2 hs cert) (cert.pts.getD l (0, 0, 0)).1 (cert.pts.getD l (0, 0, 0)).2.1
        (cert.pts.getD l (0, 0, 0)).2.2) l).2 = true

theorem rowsOK_first {c : Ctx} {t : ℕ} {p : Sc} {hsC : List TM} {A : TM} {cert : Cert2} {cnt : ℕ} {rows0 : List ℕ}
    (h : checkB c (mkCtx N S B W) t p hsC A cert 0 cnt rows0 = true) (hc : cnt ≤ cert.pts.length) :
    RowsOK N S B W (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert cnt rows0 := by
  obtain ⟨h1, h2, h3, h4⟩ := checkB_spec c t p hsC A cert 0 cnt rows0 h (by omega)
  refine ⟨h3, h1, h2, fun l hl => ?_⟩
  have := h4 l hl
  rw [Nat.zero_add] at this
  exact this

theorem RowsOK.step {c : Ctx} {t : ℕ} {p : Sc} {hsC : List TM} {A : TM} {cert : Cert2} {lo cnt : ℕ}
    {rows rowsK : List ℕ}
    (H : RowsOK N S B W (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert lo rows)
    (h : checkB c (mkCtx N S B W) t p hsC A cert lo cnt rowsK = true) (hc : lo + cnt ≤ cert.pts.length) :
    RowsOK N S B W (convA c (mkCtx N S B W) t p A) (hsC.map (convA c (mkCtx N S B W) t p)) cert (lo + cnt)
      (rows ++ rowsK) := by
  obtain ⟨_, _, h3, h4⟩ := checkB_spec c t p hsC A cert lo cnt rowsK h hc
  refine ⟨by rw [List.length_append, H.len, h3], H.ok, H.orb, fun l hl => ?_⟩
  by_cases hll : l < lo
  · rw [List.getD_append _ _ _ _ (by rw [H.len]; exact hll)]
    exact H.rowsB l hll
  · rw [List.getD_append_right _ _ _ _ (by rw [H.len]; omega), H.len]
    have := h4 (l - lo) (by omega)
    rw [show lo + (l - lo) = l by omega] at this
    exact this

/-- the rows `i < n` of the test are checked -/
def TestOK (N S B W : ℕ) (cert : Cert2) (rows : List ℕ) (n : ℕ) : Prop :=
  ∀ i, i < n →
    qOf (testOf (mkCtx N S B W) cert rows)
      (testRow (testOf (mkCtx N S B W) cert rows) (cert.C.getD i []) (cert.es.getD i 0) i) ≤ cert.qB ∧
    eOf (testOf (mkCtx N S B W) cert rows)
      (testRow (testOf (mkCtx N S B W) cert rows) (cert.C.getD i []) (cert.es.getD i 0) i) ≤ cert.eT ∧
    litsOkR (testOf (mkCtx N S B W) cert rows).hiC (testOf (mkCtx N S B W) cert rows).limC (cert.C.getD i []) = true ∧
    (cert.C.getD i []).length = rows.length

theorem testOK_zero (cert : Cert2) (rows : List ℕ) : TestOK N S B W cert rows 0 :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem TestOK.step {cert : Cert2} {rows : List ℕ} {lo cnt : ℕ} (H : TestOK N S B W cert rows lo)
    (h : checkC (mkCtx N S B W) cert rows lo cnt = true) (hc : lo + cnt ≤ cert.C.length) :
    TestOK N S B W cert rows (lo + cnt) := by
  have h' : testGo (testOf (mkCtx N S B W) cert rows) cert.qB cert.eT ((cert.C.drop lo).take cnt)
      ((cert.es.drop lo).take cnt) lo = true := h
  obtain ⟨_, g2⟩ := testGo_spec _ _ _ _ _ _ h'
  rw [length_take_drop _ _ _ hc] at g2
  intro i hi
  by_cases hil : i < lo
  · exact H i hil
  · have := g2 (i - lo) (by omega)
    rw [getD_take_drop _ _ _ _ (by omega), getD_take_drop _ _ _ _ (by omega), show lo + (i - lo) = i by omega] at this
    exact this

theorem partChk_of {A2 : TM} {hs : List TM} {cert : Cert2} {rows : List ℕ}
    (hB : RowsOK N S B W A2 hs cert cert.pts.length rows) (hC : TestOK N S B W cert rows cert.es.length)
    (hF : checkF (mkCtx N S B W) cert rows.length = true) : PartChk N S B W A2 hs cert rows :=
  ⟨hB.ok, hB.orb, hB.rowsB, hC, hF⟩

/-- a point of the part with the centre `p / 2^t` -/
theorem part_at (p : Sc) (t : ℕ) (x : ℝ) (h1 : ((scVal p : ℤ) : ℝ) - 1 ≤ 2 ^ t * x)
    (h2 : 2 ^ t * x ≤ ((scVal p : ℤ) : ℝ) + 1) :
    ∃ y ∈ Set.Icc (-1 : ℝ) 1, (((scVal p : ℤ) : ℝ) + y) / 2 ^ t = x :=
  ⟨2 ^ t * x - ((scVal p : ℤ) : ℝ), ⟨by linarith, by linarith⟩, by field_simp; ring⟩

/-- a point of the part with the centre `p / 2^t`, between the bounds `lo`, `hi` -/
theorem part_at' (p : Sc) (t : ℕ) (x lo hi : ℝ) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h1 : ((scVal p : ℤ) : ℝ) - 1 ≤ 2 ^ t * lo) (h2 : 2 ^ t * hi ≤ ((scVal p : ℤ) : ℝ) + 1) :
    ∃ y ∈ Set.Icc (-1 : ℝ) 1, (((scVal p : ℤ) : ℝ) + y) / 2 ^ t = x :=
  part_at p t x (le_trans h1 (mul_le_mul_of_nonneg_left hlo (by positivity)))
    (le_trans (mul_le_mul_of_nonneg_left hhi (by positivity)) h2)

theorem scVal_false (q : ℕ) : ((scVal (false, q) : ℤ) : ℝ) = (q : ℝ) := by
  show (((q : ℕ) : ℤ) : ℝ) = (q : ℝ)
  exact Int.cast_natCast q

theorem scVal_true (q : ℕ) : ((scVal (true, q) : ℤ) : ℝ) = -(q : ℝ) := by
  show ((-((q : ℕ) : ℤ) : ℤ) : ℝ) = -(q : ℝ)
  rw [Int.cast_neg, Int.cast_natCast]

end Direct8.V2
end
end
