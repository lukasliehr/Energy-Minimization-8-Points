import Direct8.V2.All
import Direct8.LinSound
import Direct8.V2.Block
import Direct8.V2.Rows
import Direct8.V2.RowAlg
import Mathlib.LinearAlgebra.Matrix.Block
import Direct8.V2.LayoutChk
import Direct8.V2.Stage2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import AllS.Units.N_FI.N_compatibility.All

/-! Amalgamation (`tools/pilot/merge.py`) of 32 modules, in this order:
  Direct8.V2.TMI
  Direct8.V2.FamA
  Direct8.V2.FamB
  Direct8.V2.ScalA
  Direct8.V2.ScalC
  Direct8.V2.LayoutP
  Direct8.V2.ScalR
  Direct8.V2.ScalB
  Direct8.V2.ScalE
  Direct8.V2.ScalF
  Direct8.V2.ScalG
  Direct8.V2.ScalH
  Direct8.V2.ScalI
  Direct8.V2.ScalJ
  Direct8.V2.ScalK
  Direct8.V2.ScalL
  Direct8.V2.ScalM
  Direct8.V2.ScalN
  Direct8.V2.ScalO
  Direct8.V2.ScalP
  Direct8.V2.ScalQ
  Direct8.V2.ScalS
  Direct8.V2.ScalT
  Direct8.V2.MomA
  Direct8.V2.Mom
  Direct8.V2.MomB
  Direct8.V2.MomC
  Direct8.V2.MomD
  Direct8.V2.MomE
  Direct8.V2.MomF
  AllS.Units.N_FI.N_image_equality.N_vanishing_features
  AllS.Units.N_FI.N_image_equality.N_arbitrary_grams
-/

-- ===================== Direct8.V2.TMI =====================
section


/-!
# Version 2: the Taylor models of stage A

Enclosures (under the condition that the flag is set, `EOK` of the target library) of the contact values, of
the generators at a contact row and of the raw features of a family at a contact row.
-/

noncomputable section
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson

variable {N S B W : ℕ}

theorem rmul_eok (hg : Good N S B W) {A B' : TM} {f g : ℝ → ℝ} (hA : EOK (mkCtx N S B W) A f)
    (hB : EOK (mkCtx N S B W) B' g) : EOK (mkCtx N S B W) (rmul (mkCtx N S B W) A B') (fun t => f t * g t) :=
  refresh_eok hg (mul_eok hg hA hB)

theorem tsub_eok {A B' : TM} {f g : ℝ → ℝ} (hA : EOK (mkCtx N S B W) A f) (hB : EOK (mkCtx N S B W) B' g) :
    EOK (mkCtx N S B W) (tsub (mkCtx N S B W) A B') (fun t => f t - g t) :=
  (add_eok hA (neg_eok hB rfl) rfl).congr (fun t _ => by ring)

theorem one_unit : ((2 ^ S : ℕ) : ℝ) / 2 ^ S = 1 := by
  push_cast; exact div_self (by positivity)

theorem tone_eok (hg : Good N S B W) : EOK (mkCtx N S B W) (tone (mkCtx N S B W)) (fun _ => 1) :=
  const_eok hg false (2 ^ S) 0 1 (by simp)

theorem tthird_eok (hg : Good N S B W) {A : TM} {f : ℝ → ℝ} (hA : EOK (mkCtx N S B W) A f) :
    EOK (mkCtx N S B W) (tthird (mkCtx N S B W) A) (fun t => f t / 3) := by
  have h := ratMag_err (N := N) (S := S) (B := B) (W := W) (false, 1, 3)
  have h' : |(1 / 3 : ℝ) - (if false = true then -((ratMag (mkCtx N S B W) 1 3 : ℕ) : ℝ) else
      ((ratMag (mkCtx N S B W) 1 3 : ℕ) : ℝ)) / 2 ^ S| ≤ ((1 : ℕ) : ℝ) / 2 ^ S := by
    simpa [qval] using h
  exact (smul_eok hg hA false (ratMag (mkCtx N S B W) 1 3) 1 (1 / 3) h').congr (fun t _ => by ring)

/-! ## The contact values -/

/-- the contact values `a, 2a - 1, -a + (1 - a)/√2, -a - (1 - a)/√2` -/
def ctR (a : ℝ) (l : ℕ) : ℝ :=
  match l with
  | 0 => a
  | 1 => 2 * a - 1
  | 2 => -a + (1 - a) / Real.sqrt 2
  | _ => -a - (1 - a) / Real.sqrt 2

theorem ctR_eq (a : ℝ) (l : Fin 4) : contacts a l = ctR a l.val := by
  fin_cases l <;> simp [contacts, ctR]

theorem contactTMs_eok (hg : Good N S B W) {IR2 A : TM} {af : ℝ → ℝ}
    (hI : EOK (mkCtx N S B W) IR2 (fun _ => (Real.sqrt 2)⁻¹)) (hA : EOK (mkCtx N S B W) A af) (l : ℕ) (hl : l < 4) :
    EOK (mkCtx N S B W) ((contactTMs (mkCtx N S B W) IR2 A).getD l zeroTM) (fun x => ctR (af x) l) := by
  have hone : EOK (mkCtx N S B W) (oneSub (mkCtx N S B W) A) (fun x => -af x + 1) :=
    addC_eok hg (neg_eok hA rfl) false (2 ^ S) 0 1 (by simp)
  have hw : EOK (mkCtx N S B W) (mul (mkCtx N S B W) IR2 (oneSub (mkCtx N S B W) A))
      (fun x => (Real.sqrt 2)⁻¹ * (-af x + 1)) := mul_eok hg hI hone
  interval_cases l
  · exact refresh_eok hg hA
  · have h1 : EOK (mkCtx N S B W) (addC (mkCtx N S B W) true (2 ^ S) 0 (add (mkCtx N S B W) A A))
        (fun x => (af x + af x) + (-1)) :=
      addC_eok hg (add_eok hA hA rfl) true (2 ^ S) 0 (-1) (by simp)
    exact (refresh_eok hg h1).congr (fun x _ => by simp only [ctR]; ring)
  · have h1 := add_eok (neg_eok hA rfl) hw rfl
    exact (refresh_eok hg h1).congr (fun x _ => by simp only [ctR]; ring)
  · have h1 := neg_eok (add_eok hA hw rfl) rfl
    exact (refresh_eok hg h1).congr (fun x _ => by simp only [ctR]; ring)

/-! ## The generators at a contact row -/

/-- the contact triple of a row -/
def rowY (af : ℝ → ℝ) (r : ℕ × ℕ × ℕ × Bool) (x : ℝ) : Fin 3 → ℝ :=
  ![ctR (af x) r.1, ctR (af x) r.2.1, ctR (af x) r.2.2.1]

theorem genT_eok (hg : Good N S B W) {cts : List TM} {af : ℝ → ℝ}
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (par : Bool) (r : ℕ × ℕ × ℕ × Bool) (h0 : r.1 < 4) (h1 : r.2.1 < 4) (h2 : r.2.2.1 < 4) :
    EOK (mkCtx N S B W) (genT (mkCtx N S B W) cts par r).g (fun x => gR (if par then 4 else 0) (rowY af r x)) ∧
    EOK (mkCtx N S B W) (genT (mkCtx N S B W) cts par r).h (fun x => hR (if par then 4 else 0) (rowY af r x)) ∧
    EOK (mkCtx N S B W) (genT (mkCtx N S B W) cts par r).k (fun x => kR (if par then 4 else 0) (rowY af r x)) ∧
    ∀ kind, (if par = true then 4 ≤ kind ∧ kind ≤ 5 else kind ≤ 3) →
      EOK (mkCtx N S B W) ((genT (mkCtx N S B W) cts par r).st.getD kind zeroTM)
        (fun x => startR r.2.2.2 kind (rowY af r x)) := by
  obtain ⟨l0, l1, l2, comp⟩ := r
  simp only at h0 h1 h2
  have y0 := hcts l0 h0
  have y1 := hcts l1 h1
  have y2 := hcts l2 h2
  have hpm := refresh_eok hg (tsub_eok y1 y2)
  cases par
  · -- the invariant families
    have hs1 := refresh_eok hg (add_eok (add_eok y0 y1 rfl) y2 rfl)
    have hth := tthird_eok hg hs1
    have hp0 := refresh_eok hg (tsub_eok y0 hth)
    have hp1 := refresh_eok hg (tsub_eok y1 hth)
    have hp2 := refresh_eok hg (tsub_eok y2 hth)
    have hsq := add_eok (add_eok (rmul_eok hg hp0 hp0) (rmul_eok hg hp1 hp1) rfl) (rmul_eok hg hp2 hp2) rfl
    have hh := refresh_eok hg (add_eok (add_eok (rmul_eok hg y0 y1) (rmul_eok hg y0 y2) rfl) (rmul_eok hg y1 y2) rfl)
    have hk := rmul_eok hg (rmul_eok hg y0 y1) y2
    have hdl := rmul_eok hg (rmul_eok hg (tsub_eok y0 y1) (tsub_eok y0 y2)) hpm
    have hq0 := refresh_eok hg (tsub_eok (rmul_eok hg hp0 hp0) (tthird_eok hg hsq))
    have hqm := rmul_eok hg hpm (add_eok hp1 hp2 rfl)
    refine ⟨hs1.congr (fun x _ => by simp [gR, sgR, rowY]), hh.congr (fun x _ => by simp [hR, e2R, rowY]),
      hk.congr (fun x _ => by simp [kR, e3R, rowY]), ?_⟩
    intro kind hkind
    simp only [Bool.false_eq_true, if_false] at hkind
    interval_cases kind
    · exact (tone_eok hg).congr (fun x _ => by simp [startR])
    · exact hdl.congr (fun x _ => by simp [startR, dlR, rowY])
    · cases comp
      · exact hp0.congr (fun x _ => by simp [startR, pR, sgR, rowY])
      · exact hpm.congr (fun x _ => by simp [startR, pR, sgR, rowY])
    · cases comp
      · exact hq0.congr (fun x _ => by simp [startR, qR, pR, sgR, rowY]; ring)
      · exact hqm.congr (fun x _ => by simp [startR, qR, pR, sgR, rowY]; ring)
  · -- the parity families
    have hh := refresh_eok hg (add_eok y1 y2 rfl)
    have hk := rmul_eok hg y1 y2
    refine ⟨y0.congr (fun x _ => by simp [gR, rowY]), hh.congr (fun x _ => by simp [hR, rowY]),
      hk.congr (fun x _ => by simp [kR, rowY]), ?_⟩
    intro kind hkind
    simp only [if_true] at hkind
    obtain ⟨hk4, hk5⟩ := hkind
    interval_cases kind
    · exact (tone_eok hg).congr (fun x _ => by simp [startR])
    · exact hpm.congr (fun x _ => by simp [startR, rowY])

/-! ## The raw features of a family at a contact row -/

theorem gens_class (par : Bool) (kind : ℕ) (hcl : if par = true then 4 ≤ kind ∧ kind ≤ 5 else kind ≤ 3)
    (y : Fin 3 → ℝ) :
    gR (if par = true then 4 else 0) y = gR kind y ∧ hR (if par = true then 4 else 0) y = hR kind y ∧
      kR (if par = true then 4 else 0) y = kR kind y := by
  cases par
  · simp only [Bool.false_eq_true, if_false] at hcl ⊢
    simp [gR, hR, kR, hcl]
  · simp only [if_true] at hcl ⊢
    have : ¬ kind ≤ 3 := by omega
    simp [gR, hR, kR, this]

theorem forall₂_getD {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : List.Forall₂ R l1 l2)
    (d1 : α) (d2 : β) (m : ℕ) (hm : m < l2.length) : R (l1.getD m d1) (l2.getD m d2) := by
  have hl := h.length_eq
  rw [List.forall₂_iff_get] at h
  have := h.2 m (by omega) hm
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hm]
  exact this

theorem groupsT_eok (hg : Good N S B W) {cts : List TM} {af : ℝ → ℝ}
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (par : Bool) (r : ℕ × ℕ × ℕ × Bool) (h0 : r.1 < 4) (h1 : r.2.1 < 4) (h2 : r.2.2.1 < 4)
    (gs : List Grp) (hk : kindsOk par gs = true) (m : ℕ) (hm : m < (groupTags gs).length) :
    EOK (mkCtx N S B W) ((groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts par r) gs).getD m zeroTM)
      (fun x => MvPolynomial.eval (rowY af r x) (rawFt r.2.2.2 ((groupTags gs).getD m ft0))) := by
  obtain ⟨hgg, hgh, hgk, hst⟩ := genT_eok hg hcts par r h0 h1 h2
  rw [groupsT_eq]
  have hrel := gGroups_rel (α := TM) (β := ℝ → ℝ) (rmul (mkCtx N S B W)) (EOK (mkCtx N S B W))
    (fun x y a b hx hy => rmul_eok hg hx hy) hgg hgh hgk
    (fun kind => fun x => startR r.2.2.2 kind (rowY af r x)) (genT (mkCtx N S B W) cts par r).st zeroTM gs
    (fun gr hgr => hst gr.1 (kindsOk_mem gs hk gr hgr))
  have h3 := forall₂_getD hrel zeroTM (fun _ => 0) m (by rw [List.length_map]; exact hm)
  have hmem : (groupTags gs).getD m ft0 ∈ groupTags gs := by
    rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
  obtain ⟨gr, hgr, hkind⟩ := mem_groupTags gs _ hmem
  have hcl := kindsOk_mem gs hk gr hgr
  rw [← hkind] at hcl
  refine h3.congr (fun x _ => ?_)
  rw [getD_map_lt _ _ m ft0 _ hm, eval_rawFt]
  simp only [tagVal, Pi.mul_apply, Pi.pow_apply]
  have e := gens_class par _ hcl
  rw [(e _).1, (e _).2.1, (e _).2.2]

end Direct8.V2
end
end

-- ===================== Direct8.V2.FamA =====================
section


/-!
# Version 2, stage A: the contact families

`fam_sound`: if the flag of a family is set, the rows of the pivot features are determined by the values of
the transformed features at the contact rows of the family, with the bound of `contact_error`: for every
solution `δ` of `V δ = -φ` (`V` the scaled contact matrix) with `|φ| ≤ Φ`: `|δ_v| ≤ Φ · cuL_v / 2^SU`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

variable {N S B W : ℕ}

/-! ## Lists of scalars of Taylor models -/

theorem length_tmScalars (c : Ctx) : ∀ (Ts : List TM) (ks : List ℕ), Ts.length = ks.length →
    (tmScalars c Ts ks).length = ks.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | T :: Ts, k :: ks, h => by
    show (((tmSN c T).ng, Nat.mul (tmSN c T).m k) :: tmScalars c Ts ks).length = _
    rw [List.length_cons, length_tmScalars c Ts ks (by simpa using h), List.length_cons]

theorem scVal_tmScalars (c : Ctx) : ∀ (Ts : List TM) (ks : List ℕ) (v : ℕ), v < Ts.length → v < ks.length →
    scVal ((tmScalars c Ts ks).getD v (false, 0)) = (ks.getD v 0 : ℤ) * (tmSN c (Ts.getD v zeroTM)).val
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | T :: Ts, k :: ks, 0, _, _ => by
    show scVal ((tmSN c T).ng, Nat.mul (tmSN c T).m k) = (k : ℤ) * (tmSN c T).val
    unfold scVal SN.val
    simp only [Nat.mul_eq]
    split_ifs <;> push_cast <;> ring
  | T :: Ts, k :: ks, v + 1, h1, h2 => by
    show scVal ((((tmSN c T).ng, Nat.mul (tmSN c T).m k) :: tmScalars c Ts ks).getD (v + 1) (false, 0)) = _
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact scVal_tmScalars c Ts ks v (by simpa using h1) (by simpa using h2)

theorem tmErr_eq : ∀ (Ts : List TM) (ks : List ℕ), Ts.length = ks.length →
    tmErr Ts ks = ∑ v ∈ Finset.range ks.length, ks.getD v 0 * (Ts.getD v zeroTM).e
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | T :: Ts, k :: ks, h => by
    show Nat.add (Nat.mul k T.e) (tmErr Ts ks) = _
    rw [tmErr_eq Ts ks (by simpa using h), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq, Nat.mul_eq]
    ring

theorem tmBound_eq : ∀ (Ts : List TM) (ks : List ℕ), Ts.length = ks.length →
    sumN (tmBoundL Ts ks) = ∑ v ∈ Finset.range ks.length, ks.getD v 0 * (Ts.getD v zeroTM).s
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | T :: Ts, k :: ks, h => by
    show Nat.add (Nat.mul k T.s) (sumN (tmBoundL Ts ks)) = _
    rw [tmBound_eq Ts ks (by simpa using h), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq, Nat.mul_eq]
    ring

theorem tmOk_getD : ∀ (Ts : List TM), tmOk Ts = true → ∀ v, v < Ts.length → (Ts.getD v zeroTM).ok = true
  | [], _, _, h => by simp at h
  | T :: Ts, hok, v, hv => by
    have hok' : (T.ok && tmOk Ts) = true := hok
    rw [Bool.and_eq_true] at hok'
    cases v with
    | zero => simpa using hok'.1
    | succ v => rw [List.getD_cons_succ]; exact tmOk_getD Ts hok'.2 v (by simpa using hv)

theorem packSc_val (G : ℕ) : ∀ (scs : List Sc) (off p n : ℕ),
    (packSc G scs off p n).val = ((p : ℤ) - n) +
      ∑ v ∈ Finset.range scs.length, scVal (scs.getD v (false, 0)) * 2 ^ (off + G * v)
  | [], _, _, _ => by simp [packSc, PN.val]
  | s :: scs, off, p, n => by
    have e : ((Nat.shiftLeft s.2 off : ℕ) : ℤ) = (s.2 : ℤ) * 2 ^ off := by
      show ((s.2 <<< off : ℕ) : ℤ) = _
      rw [Nat.shiftLeft_eq]; push_cast; ring
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero]
    have hrec : ∀ p' n' : ℕ, (packSc G scs (Nat.add off G) p' n').val = ((p' : ℤ) - n') +
        ∑ v ∈ Finset.range scs.length, scVal (scs.getD v (false, 0)) * 2 ^ (off + G * (v + 1)) := by
      intro p' n'
      rw [packSc_val G scs (Nat.add off G) p' n']
      congr 1
      refine Finset.sum_congr rfl (fun v _ => ?_)
      congr 2
      show off + G + G * v = off + G * (v + 1)
      ring
    cases hs : s.1
    · show (cond s.1 (packSc G scs (Nat.add off G) p (Nat.add n (Nat.shiftLeft s.2 off)))
        (packSc G scs (Nat.add off G) (Nat.add p (Nat.shiftLeft s.2 off)) n)).val = _
      rw [hs]
      simp only [cond_false]
      rw [hrec]
      unfold scVal
      rw [hs]
      simp only [Bool.false_eq_true, if_false, Nat.add_eq]
      push_cast
      rw [e]; ring
    · show (cond s.1 (packSc G scs (Nat.add off G) p (Nat.add n (Nat.shiftLeft s.2 off)))
        (packSc G scs (Nat.add off G) (Nat.add p (Nat.shiftLeft s.2 off)) n)).val = _
      rw [hs]
      simp only [cond_true]
      rw [hrec]
      unfold scVal
      rw [hs]
      simp only [if_true, Nat.add_eq]
      push_cast
      rw [e]; ring

theorem scVal_litSc (b : ℕ) : scVal (litSc b) = litVal b := by
  unfold scVal litSc litVal
  have hsh : Nat.shiftRight b 1 = b / 2 := by
    show b >>> 1 = b / 2
    rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hpar : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hpar with hp | hp
  · have hb : Nat.beq (Nat.land b 1) 1 = false := by
      have : Nat.land b 1 = 0 := by show b &&& 1 = 0; rw [Nat.and_one_is_mod]; exact hp
      rw [this]; rfl
    simp only [hb, hsh, Bool.false_eq_true, if_false]
    rw [if_neg (by omega)]
  · have hb : Nat.beq (Nat.land b 1) 1 = true := by
      have : Nat.land b 1 = 1 := by show b &&& 1 = 1; rw [Nat.and_one_is_mod]; exact hp
      rw [this]; rfl
    simp only [hb, hsh, if_true]
    rw [if_pos hp]

theorem getD_map' {α β : Type} (f : α → β) (L : List α) (i : ℕ) (d : α) (d' : β) (h : i < L.length) :
    (L.map f).getD i d' = f (L.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map, List.getD_eq_getElem _ _ h]

/-! ## One row of `U V - I` -/

/-- the blocks of the row `j` of `U V - one`: `∑ᵣ Uᵣ κᵥ F r v - [v = j] one` -/
def famBlk (nR j one : ℕ) (κ : ℕ → ℕ) (U : ℕ → Polynomial ℤ) (Fp : ℕ → ℕ → Polynomial ℤ) (v : ℕ) : Polynomial ℤ :=
  (∑ r ∈ Finset.range nR, U r * (C (κ v : ℤ) * Fp r v)) - (if v = j then C (one : ℤ) else 0)

theorem nrm_famBlk_le {hs g nR j one : ℕ} (hg : 2 * hs ≤ g + 1) (hg1 : 1 ≤ g) (κ : ℕ → ℕ) (U : ℕ → Polynomial ℤ)
    (Fp : ℕ → ℕ → Polynomial ℤ) (hU : ∀ r, Deg hs (U r)) (hF : ∀ r v, Deg hs (Fp r v)) (v : ℕ) :
    Deg g (famBlk nR j one κ U Fp v) ∧
    nrm g (famBlk nR j one κ U Fp v) ≤
      (∑ r ∈ Finset.range nR, nrm hs (U r) * (κ v * nrm hs (Fp r v))) + (if v = j then one else 0) := by
  have hdeg : ∀ r, Deg g (U r * (C (κ v : ℤ) * Fp r v)) :=
    fun r => ((hU r).mul ((hF r v).C_mul _)).mono (by omega)
  have hone : Deg g (if v = j then C (one : ℤ) else 0) := by
    split_ifs
    · intro i hi; rw [coeff_C, if_neg (by omega)]
    · exact Deg.zero g
  refine ⟨(Deg.sum _ _ (fun r _ => hdeg r)).sub hone, ?_⟩
  unfold famBlk
  rw [sub_eq_add_neg]
  refine le_trans (nrm_add_le _ _ _) (Nat.add_le_add (le_trans (nrm_sum_le _ _ _) (Finset.sum_le_sum (fun r _ => ?_))) ?_)
  · have h1 := nrm_mul_le (hU r) ((hF r v).C_mul (κ v : ℤ))
    rw [nrm_C_mul, Int.natAbs_natCast] at h1
    exact le_trans (nrm_mono _ (by omega)) h1 |>.trans' (le_of_eq (nrm_eq_of_deg ((hU r).mul ((hF r v).C_mul _)) (by omega)))
  · rw [nrm_neg]
    split_ifs
    · unfold nrm
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; rw [coeff_C, if_neg hi]; rfl
      · intro h; exact absurd (Finset.mem_range.mpr hg1) h
    · simp [nrm]

theorem pow_sub2_lt {W : ℕ} (hW : 2 ≤ W) : 2 ^ (W - 2) < 2 ^ (W - 1) ∧ 2 ^ (W - 2) ≤ 2 ^ W - 1 := by
  have h1 : 2 ^ (W - 1) = 2 * 2 ^ (W - 2) := by
    conv_lhs => rw [show W - 1 = (W - 2) + 1 by omega]
    exact pow_succ' 2 _
  have h2 : 2 ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega]
    exact pow_succ' 2 _
  have := Nat.two_pow_pos (W - 2)
  omega

theorem flat_sub (g n : ℕ) (P Q : ℕ → Polynomial ℤ) :
    flat g n (fun v => P v - Q v) = flat g n P - flat g n Q := by
  unfold flat
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem eval_flat_unit (W g n j : ℕ) (hj : j < n) (one : ℤ) :
    (flat g n (fun v => if v = j then C one else 0)).eval ((2 : ℤ) ^ W) = one * 2 ^ (W * g * j) := by
  rw [eval_flat, Finset.sum_eq_single j]
  · rw [if_pos rfl, eval_C, ← pow_mul]
  · intro v _ hv; rw [if_neg hv, eval_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

/-- **One row of the check of a family**: the norm of the row of `U` and the norm of the row of `U V - I`. -/
theorem famRow {g nR hs cbU one tmax j : ℕ} (hW : cbU + 2 ≤ W) (hg : 2 * hs ≤ g + 1) (hs1 : 1 ≤ hs)
    (κ : ℕ → ℕ) (Fp : ℕ → ℕ → Polynomial ℤ) (hF : ∀ r v, Deg hs (Fp r v))
    (vcols : List SN) (hvl : vcols.length = nR)
    (hv : ∀ r, r < nR → (vcols.getD r ⟨false, 0⟩).val =
      (flat g nR (fun v => C (κ v : ℤ) * Fp r v)).eval (2 ^ W))
    (htm : ∀ r, r < nR → ∑ v ∈ Finset.range nR, κ v * nrm hs (Fp r v) ≤ tmax)
    (u : List ℕ) (hul : u.length = nR) (hud : ∀ b ∈ u, digitsOk (mkDigC W hs cbU) b = true)
    (hj : j < nR) (hsum : nR * hs * 2 ^ cbU < 2 ^ (W - 2))
    (hchk : normOf W (nR * g) (packGo (W * g) false u 0 0 0) * tmax + one < 2 ^ (W - 2)) :
    normOf W (nR * g) (packGo (W * g) false u 0 0 0) = ∑ r ∈ Finset.range nR, nrm hs (rowP W hs cbU u r) ∧
    normOf W (nR * g) ⟨(linGoR (u.map litSc) vcols 0 0).p,
        Nat.add (linGoR (u.map litSc) vcols 0 0).n (Nat.shiftLeft one (Nat.mul (W * g) j))⟩ =
      ∑ v ∈ Finset.range nR, nrm g (famBlk nR j one κ (rowP W hs cbU u) Fp v) := by
  have hW2 : 2 ≤ W := by omega
  have hg' : hs ≤ g := by omega
  have hg1 : 1 ≤ g := by omega
  obtain ⟨hp1, hp2⟩ := pow_sub2_lt hW2
  have hUdeg : ∀ r, Deg hs (rowP W hs cbU u r) := fun r => rowP_deg hW u hud r
  have hnr : ∀ r, nrm g (rowP W hs cbU u r) = nrm hs (rowP W hs cbU u r) := fun r => nrm_eq_of_deg (hUdeg r) hg'
  have hb := rowP_bnd (g := g) (n := nR) hW hg' u hud
  have hnle : ∀ r, nrm hs (rowP W hs cbU u r) ≤ hs * 2 ^ cbU := by
    intro r
    unfold nrm
    have hcoef : ∀ i, ((rowP W hs cbU u r).coeff i).natAbs ≤ 2 ^ cbU := by
      intro i
      unfold rowP
      split_ifs with h
      · have hmem : u.getD r 0 ∈ u := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
        exact (litPoly_spec hW (hud _ hmem)).2.1 i
      · simp
    calc ∑ i ∈ Finset.range hs, ((rowP W hs cbU u r).coeff i).natAbs ≤ ∑ _i ∈ Finset.range hs, 2 ^ cbU :=
          Finset.sum_le_sum (fun i _ => hcoef i)
      _ = hs * 2 ^ cbU := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hcb : 2 ^ cbU < 2 ^ (W - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- the norm of the row of `U`
  have ha : normOf W (nR * g) (packGo (W * g) false u 0 0 0) = ∑ r ∈ Finset.range nR, nrm hs (rowP W hs cbU u r) := by
    have hval := packGo_row (g := g) (n := nR) hW u (le_of_eq hul) hud
    have hs' : ∑ k ∈ Finset.range nR, nrm g (rowP W hs cbU u k) < 2 ^ W - 1 := by
      calc ∑ k ∈ Finset.range nR, nrm g (rowP W hs cbU u k) ≤ ∑ _k ∈ Finset.range nR, hs * 2 ^ cbU :=
            Finset.sum_le_sum (fun k _ => by rw [hnr]; exact hnle k)
        _ = nR * hs * 2 ^ cbU := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_assoc]
        _ < 2 ^ W - 1 := lt_of_lt_of_le hsum hp2
    have := normOf_row hW2 hb hcb hs' _ hval
    rw [Nat.mul_comm nR g, this]
    exact Finset.sum_congr rfl (fun r _ => hnr r)
  refine ⟨ha, ?_⟩
  -- the row of `U V - one`
  have hcol := lin_rows (W := W) (g := g) (n := nR) (u.map litSc) vcols (by rw [List.length_map, hul, hvl])
    (rowP W hs cbU u) (fun r v => C (κ v : ℤ) * Fp r v)
    (by
      intro m hm
      rw [List.length_map] at hm
      rw [getD_map' litSc u m 0 (false, 0) hm, scVal_litSc]
      have hmem : u.getD m 0 ∈ u := by rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem _
      rw [rowP, if_pos hm, (litPoly_spec hW (hud _ hmem)).2.2])
    (by intro m hm; rw [List.length_map, hul] at hm; exact hv m hm)
  rw [List.length_map, hul] at hcol
  have hval : (⟨(linGoR (u.map litSc) vcols 0 0).p,
      Nat.add (linGoR (u.map litSc) vcols 0 0).n (Nat.shiftLeft one (Nat.mul (W * g) j))⟩ : PN).val =
      (flat g nR (famBlk nR j one κ (rowP W hs cbU u) Fp)).eval (2 ^ W) := by
    have e1 : (⟨(linGoR (u.map litSc) vcols 0 0).p,
        Nat.add (linGoR (u.map litSc) vcols 0 0).n (Nat.shiftLeft one (Nat.mul (W * g) j))⟩ : PN).val =
        (linGoR (u.map litSc) vcols 0 0).val - (one : ℤ) * 2 ^ (W * g * j) := by
      show (((linGoR (u.map litSc) vcols 0 0).p : ℤ)) -
        (((linGoR (u.map litSc) vcols 0 0).n + one <<< (W * g * j) : ℕ) : ℤ) = _
      rw [Nat.shiftLeft_eq]
      unfold PN.val
      push_cast
      ring
    have e2 : famBlk nR j one κ (rowP W hs cbU u) Fp =
        fun v => (∑ r ∈ Finset.range nR, rowP W hs cbU u r * (C (κ v : ℤ) * Fp r v)) -
          (if v = j then C (one : ℤ) else 0) := rfl
    rw [e1, hcol, e2, flat_sub, eval_sub, eval_flat_unit W g nR j hj]
  -- the bound of the blocks
  have hblk := fun v => nrm_famBlk_le (nR := nR) (j := j) (one := one) hg hg1 κ (rowP W hs cbU u) Fp hUdeg hF v
  have hsumle : ∑ v ∈ Finset.range nR, nrm g (famBlk nR j one κ (rowP W hs cbU u) Fp v) ≤
      normOf W (nR * g) (packGo (W * g) false u 0 0 0) * tmax + one := by
    calc ∑ v ∈ Finset.range nR, nrm g (famBlk nR j one κ (rowP W hs cbU u) Fp v)
        ≤ ∑ v ∈ Finset.range nR, ((∑ r ∈ Finset.range nR, nrm hs (rowP W hs cbU u r) * (κ v * nrm hs (Fp r v))) +
            (if v = j then one else 0)) := Finset.sum_le_sum (fun v _ => (hblk v).2)
      _ = (∑ r ∈ Finset.range nR, nrm hs (rowP W hs cbU u r) * ∑ v ∈ Finset.range nR, κ v * nrm hs (Fp r v)) + one := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          · exact Finset.sum_congr rfl (fun r _ => by rw [Finset.mul_sum])
          · rw [Finset.sum_ite_eq' (Finset.range nR) j, if_pos (Finset.mem_range.mpr hj)]
      _ ≤ (∑ r ∈ Finset.range nR, nrm hs (rowP W hs cbU u r) * tmax) + one :=
          Nat.add_le_add_right (Finset.sum_le_sum (fun r hr =>
            Nat.mul_le_mul_left _ (htm r (Finset.mem_range.mp hr)))) _
      _ = normOf W (nR * g) (packGo (W * g) false u 0 0 0) * tmax + one := by rw [ha, Finset.sum_mul]
  have hbnd : Bnd g nR (famBlk nR j one κ (rowP W hs cbU u) Fp)
      (normOf W (nR * g) (packGo (W * g) false u 0 0 0) * tmax + one) := by
    refine ⟨fun v _ => (hblk v).1, fun v hv t => ?_⟩
    by_cases ht : t < g
    · exact le_trans (natAbs_coeff_le_nrm _ ht) (le_trans
        (Finset.single_le_sum (f := fun v => nrm g (famBlk nR j one κ (rowP W hs cbU u) Fp v))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hv)) hsumle)
    · rw [(hblk v).1 t (by omega)]; exact Nat.zero_le _
  have := normOf_row hW2 hbnd (lt_trans hchk hp1) (lt_of_le_of_lt hsumle (lt_of_lt_of_le hchk hp2)) _ hval
  rw [Nat.mul_comm nR g]
  exact this

/-! ## Small facts on lists -/

theorem allB_getD : ∀ (L : List Bool), allB L = true → ∀ i, i < L.length → L.getD i true = true
  | [], _, _, h => by simp at h
  | a :: L, hok, i, hi => by
    have hok' : (a && allB L) = true := hok
    rw [Bool.and_eq_true] at hok'
    cases i with
    | zero => simpa using hok'.1
    | succ i => rw [List.getD_cons_succ]; exact allB_getD L hok'.2 i (by simpa using hi)

theorem allB_mem : ∀ (L : List Bool), allB L = true → ∀ a ∈ L, a = true
  | [], _, _, h => by simp at h
  | a :: L, hok, b, hb => by
    have hok' : (a && allB L) = true := hok
    rw [Bool.and_eq_true] at hok'
    rcases List.mem_cons.mp hb with rfl | h
    · exact hok'.1
    · exact allB_mem L hok'.2 b h

theorem natMax_ge : ∀ (L : List ℕ) (a : ℕ), a ∈ L → a ≤ natMax L
  | [], _, h => by simp at h
  | b :: L, a, h => by
    show a ≤ Nat.max b (natMax L)
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_max_left _ _
    · exact le_trans (natMax_ge L a h') (Nat.le_max_right _ _)

theorem lblMem_mem : ∀ (L : List (ℕ × ℕ × ℕ)) (a b c : ℕ), lblMem a b c L = true → (a, b, c) ∈ L
  | [], _, _, _, h => by simp [lblMem] at h
  | t :: ts, a, b, c, h => by
    have h' : ((Nat.beq t.1 a && Nat.beq t.2.1 b && Nat.beq t.2.2 c) || lblMem a b c ts) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h1 | h1
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨e1, e2⟩, e3⟩ := h1
      rw [← Nat.eq_of_beq_eq_true e1, ← Nat.eq_of_beq_eq_true e2, ← Nat.eq_of_beq_eq_true e3]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lblMem_mem ts a b c h1)

theorem contactLabels_lt : ∀ t ∈ contactLabels, t.1 < 4 ∧ t.2.1 < 4 ∧ t.2.2 < 4 := by decide

theorem labelsOk_lt : ∀ (rows : List (ℕ × ℕ × ℕ × Bool)), labelsOk rows = true → ∀ r ∈ rows,
    (r.1, r.2.1, r.2.2.1) ∈ contactLabels
  | [], _, _, h => by simp at h
  | a :: rows, hok, r, hr => by
    have hok' : (lblMem a.1 a.2.1 a.2.2.1 contactLabels && labelsOk rows) = true := hok
    rw [Bool.and_eq_true] at hok'
    rcases List.mem_cons.mp hr with rfl | h
    · exact lblMem_mem _ _ _ _ hok'.1
    · exact labelsOk_lt rows hok'.2 r h

theorem length_groupsT (c : Ctx) (ge : GenT) (gs : List Grp) : (groupsT c ge gs).length = (groupTags gs).length := by
  rw [groupsT_eq]
  have h := gGroups_rel (α := TM) (β := Unit) (rmul c) (fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (g := ge.g) (h := ge.h) (k := ge.k) (γ := ()) (η := ()) (κ := ()) trivial trivial trivial (fun _ => ())
    ge.st zeroTM gs (fun _ _ => trivial)
  rw [h.length_eq, List.length_map]

/-! ## The loop over the rows of `U` -/

theorem famCols_spec (sh : Shp) (dU : DigC) (nR one emax tmax : ℕ) (vcols : List SN) :
    ∀ (us : List (List ℕ)) (j0 : ℕ), (famCols sh dU nR one emax tmax vcols us j0).2.2.2 = true →
    (famCols sh dU nR one emax tmax vcols us j0).2.2.1 =
        us.map (fun u => normOf sh.W (Nat.mul nR sh.g) (packGo sh.G false u 0 0 0)) ∧
    ∀ i, i < us.length →
      normOf sh.W (Nat.mul nR sh.g) ⟨(linGoR ((us.getD i []).map litSc) vcols 0 0).p,
          Nat.add (linGoR ((us.getD i []).map litSc) vcols 0 0).n (Nat.shiftLeft one (Nat.mul sh.G (j0 + i)))⟩ +
        normOf sh.W (Nat.mul nR sh.g) (packGo sh.G false (us.getD i []) 0 0 0) * emax ≤
          (famCols sh dU nR one emax tmax vcols us j0).1 ∧
      normOf sh.W (Nat.mul nR sh.g) (packGo sh.G false (us.getD i []) 0 0 0) ≤
          (famCols sh dU nR one emax tmax vcols us j0).2.1 ∧
      allB ((us.getD i []).map (digitsOk dU)) = true ∧ (us.getD i []).length = nR ∧
      normOf sh.W (Nat.mul nR sh.g) (packGo sh.G false (us.getD i []) 0 0 0) * tmax + one < 2 ^ (sh.W - 2)
  | [], _, _ => ⟨rfl, fun i hi => by simp at hi⟩
  | u :: us, j0, hok => by
    have hdef : famCols sh dU nR one emax tmax vcols (u :: us) j0 =
        (Nat.max (Nat.add (normOf sh.W (Nat.mul nR sh.g) ⟨(linGoR (u.map litSc) vcols 0 0).p,
            Nat.add (linGoR (u.map litSc) vcols 0 0).n (Nat.shiftLeft one (Nat.mul sh.G j0))⟩)
            (Nat.mul (normOf sh.W (Nat.mul nR sh.g) (packGo sh.G false u 0 0 0)) emax))
          (famCols sh dU nR one emax tmax vcols us (j0 + 1)).1,
         Nat.max (normOf sh.W (Nat.mul nR sh.g) (packGo sh.G false u 0 0 0))
          (famCols sh dU nR one emax tmax vcols us (j0 + 1)).2.1,
         normOf sh.W (Nat.mul nR sh.g) (packGo sh.G false u 0 0 0) ::
          (famCols sh dU nR one emax tmax vcols us (j0 + 1)).2.2.1,
         allB (u.map (digitsOk dU)) && Nat.beq u.length nR &&
          Nat.blt (Nat.add (Nat.mul (normOf sh.W (Nat.mul nR sh.g) (packGo sh.G false u 0 0 0)) tmax) one)
            (Nat.pow 2 (Nat.sub sh.W 2)) && (famCols sh dU nR one emax tmax vcols us (j0 + 1)).2.2.2) := rfl
    rw [hdef] at hok ⊢
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hd, hl⟩, hb⟩, hrest⟩ := hok
    obtain ⟨ih1, ih2⟩ := famCols_spec sh dU nR one emax tmax vcols us (j0 + 1) hrest
    refine ⟨by simp only [List.map_cons]; rw [ih1], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, hd, Nat.eq_of_beq_eq_true hl, (blt_true_iff _ _).mp hb⟩
    | succ i =>
      simp only [List.getD_cons_succ]
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih2 i (by simpa using hi)
      rw [show j0 + (i + 1) = j0 + 1 + i by ring]
      exact ⟨le_trans a1 (Nat.le_max_right _ _), le_trans a2 (Nat.le_max_right _ _), a3, a4, a5⟩

/-! ## The real estimate of a row -/

theorem fam_real {g nR hs j one SU S emax : ℕ} (hone : one = 2 ^ (SU + S)) (hg : 2 * hs ≤ g + 1) (hg1 : 1 ≤ g)
    (κ : ℕ → ℕ) (U : ℕ → Polynomial ℤ) (Fp : ℕ → ℕ → Polynomial ℤ) (hU : ∀ r, Deg hs (U r))
    (hF : ∀ r v, Deg hs (Fp r v)) (ρ : ℕ → ℕ → ℝ) (e : ℕ → ℕ → ℕ) (x : ℝ) (hx : |x| ≤ 1)
    (hρ : ∀ r v, r < nR → v < nR → |ρ r v * 2 ^ S - evR (Fp r v) x| ≤ e r v)
    (he : ∀ r, r < nR → ∑ v ∈ Finset.range nR, κ v * e r v ≤ emax) :
    ∑ v ∈ Finset.range nR, |(∑ r ∈ Finset.range nR, (evR (U r) x / 2 ^ SU) * ((κ v : ℝ) * ρ r v)) -
        (if j = v then 1 else 0)| ≤
      (((∑ v ∈ Finset.range nR, nrm g (famBlk nR j one κ U Fp v) : ℕ) : ℝ) +
        ((∑ r ∈ Finset.range nR, nrm hs (U r) : ℕ) : ℝ) * emax) / one := by
  have hone0 : (0 : ℝ) < (one : ℝ) := by rw [hone]; positivity
  have honeR : (one : ℝ) = 2 ^ SU * 2 ^ S := by rw [hone]; push_cast; rw [pow_add]
  have hterm : ∀ v, v ∈ Finset.range nR →
      |(∑ r ∈ Finset.range nR, (evR (U r) x / 2 ^ SU) * ((κ v : ℝ) * ρ r v)) - (if j = v then 1 else 0)| ≤
      ((nrm g (famBlk nR j one κ U Fp v) : ℝ) +
        ∑ r ∈ Finset.range nR, (nrm hs (U r) : ℝ) * ((κ v : ℝ) * e r v)) / one := by
    intro v hv
    have hv' := Finset.mem_range.mp hv
    have hid : (one : ℝ) * ((∑ r ∈ Finset.range nR, (evR (U r) x / 2 ^ SU) * ((κ v : ℝ) * ρ r v)) -
        (if j = v then 1 else 0)) =
        evR (famBlk nR j one κ U Fp v) x +
          ∑ r ∈ Finset.range nR, evR (U r) x * ((κ v : ℝ) * (ρ r v * 2 ^ S - evR (Fp r v) x)) := by
      have e1 : evR (famBlk nR j one κ U Fp v) x =
          (∑ r ∈ Finset.range nR, evR (U r) x * ((κ v : ℝ) * evR (Fp r v) x)) - (if v = j then (one : ℝ) else 0) := by
        unfold famBlk
        rw [evR_sub, evR_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [evR_mul, evR_mul, evR_C]; push_cast; rfl
        · split_ifs <;> simp [evR]
      rw [e1, mul_sub, Finset.mul_sum]
      have e2 : ∀ r, (one : ℝ) * ((evR (U r) x / 2 ^ SU) * ((κ v : ℝ) * ρ r v)) =
          evR (U r) x * ((κ v : ℝ) * (ρ r v * 2 ^ S)) := by
        intro r
        rw [honeR]
        field_simp
      simp only [e2]
      have e3 : (one : ℝ) * (if j = v then (1 : ℝ) else 0) = if v = j then (one : ℝ) else 0 := by
        by_cases h : j = v
        · rw [if_pos h, if_pos h.symm, mul_one]
        · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero]
      rw [e3]
      have e4 : ∑ r ∈ Finset.range nR, evR (U r) x * ((κ v : ℝ) * (ρ r v * 2 ^ S - evR (Fp r v) x)) =
          (∑ r ∈ Finset.range nR, evR (U r) x * ((κ v : ℝ) * (ρ r v * 2 ^ S))) -
          ∑ r ∈ Finset.range nR, evR (U r) x * ((κ v : ℝ) * evR (Fp r v) x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun r _ => by ring)
      rw [e4]; ring
    have hb1 : |evR (famBlk nR j one κ U Fp v) x| ≤ (nrm g (famBlk nR j one κ U Fp v) : ℝ) :=
      abs_evR_le (nrm_famBlk_le (nR := nR) (j := j) (one := one) hg hg1 κ U Fp hU hF v).1 hx
    have hb2 : |∑ r ∈ Finset.range nR, evR (U r) x * ((κ v : ℝ) * (ρ r v * 2 ^ S - evR (Fp r v) x))| ≤
        ∑ r ∈ Finset.range nR, (nrm hs (U r) : ℝ) * ((κ v : ℝ) * e r v) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun r hr => ?_))
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (κ v : ℝ) from Nat.cast_nonneg _)]
      exact mul_le_mul (abs_evR_le (hU r) hx)
        (mul_le_mul_of_nonneg_left (hρ r v (Finset.mem_range.mp hr) hv') (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg _)
    rw [le_div_iff₀ hone0]
    calc |(∑ r ∈ Finset.range nR, (evR (U r) x / 2 ^ SU) * ((κ v : ℝ) * ρ r v)) - (if j = v then 1 else 0)| * one
        = |(one : ℝ) * ((∑ r ∈ Finset.range nR, (evR (U r) x / 2 ^ SU) * ((κ v : ℝ) * ρ r v)) -
            (if j = v then 1 else 0))| := by rw [abs_mul, abs_of_pos hone0, mul_comm]
      _ ≤ _ := by rw [hid]; exact le_trans (abs_add_le _ _) (add_le_add hb1 hb2)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hone0.le
  rw [Finset.sum_add_distrib]
  push_cast
  refine add_le_add (le_refl _) ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum (fun r hr => ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have := he r (Finset.mem_range.mp hr)
  have h2 : ((∑ v ∈ Finset.range nR, κ v * e r v : ℕ) : ℝ) ≤ (emax : ℝ) := by exact_mod_cast this
  push_cast at h2
  exact h2

/-! ## The family -/

/-- the Taylor models of the pivot features at the contact rows -/
def famPv (c : Ctx) (cts : List TM) (F : Fam2) : List (List TM) :=
  (F.rows.map (genT c cts F.par)).map (fun ge => groupsT c ge F.groups)

def famVcols (c : Ctx) (sh : Shp) (cts : List TM) (F : Fam2) : List SN :=
  (famPv c cts F).map (fun ts => (packSc sh.G (tmScalars c ts ((groupTags F.groups).map kap)) 0 0 0).norm)

def famEmax (c : Ctx) (cts : List TM) (F : Fam2) : ℕ :=
  natMax ((famPv c cts F).map (fun ts => tmErr ts ((groupTags F.groups).map kap)))

def famTmax (c : Ctx) (cts : List TM) (F : Fam2) : ℕ :=
  natMax ((famPv c cts F).map (fun ts => sumN (tmBoundL ts ((groupTags F.groups).map kap))))

def famR (c : Ctx) (sh : Shp) (cert : Cert2) (cts : List TM) (F : Fam2) : ℕ × ℕ × List ℕ × Bool :=
  famCols sh (mkDigC sh.W c.m cert.cbU) F.rows.length (Nat.pow 2 (Nat.add cert.SU c.S)) (famEmax c cts F)
    (famTmax c cts F) (famVcols c sh cts F) F.U 0

theorem famPrep2_ok (c : Ctx) (sh : Shp) (cert : Cert2) (cts : List TM) (F : Fam2) :
    (famPrep2 c sh cert cts F).ok = (allB ((famPv c cts F).map tmOk) && (famR c sh cert cts F).2.2.2 &&
      Nat.ble (Nat.mul 2 (famR c sh cert cts F).1) (Nat.pow 2 (Nat.add cert.SU c.S)) &&
      Nat.beq F.U.length F.rows.length && Nat.beq (groupTags F.groups).length F.rows.length &&
      kindsOk F.par F.groups && labelsOk F.rows &&
      Nat.blt (Nat.mul (Nat.mul F.rows.length c.m) (Nat.pow 2 cert.cbU)) (Nat.pow 2 (Nat.sub sh.W 2))) := rfl

theorem famPrep2_cuL (c : Ctx) (sh : Shp) (cert : Cert2) (cts : List TM) (F : Fam2) :
    (famPrep2 c sh cert cts F).cuL = (famR c sh cert cts F).2.2.1.map (fun cu => Nat.add cu
      (Nat.add (cdivN (Nat.mul (famR c sh cert cts F).2.1 (Nat.mul 2 (famR c sh cert cts F).1))
        (Nat.pow 2 (Nat.add cert.SU c.S))) 1)) := rfl

theorem famPrep2_tags (c : Ctx) (sh : Shp) (cert : Cert2) (cts : List TM) (F : Fam2) :
    (famPrep2 c sh cert cts F).tags = groupTags F.groups := rfl

theorem famPrep2_gens (c : Ctx) (sh : Shp) (cert : Cert2) (cts : List TM) (F : Fam2) :
    (famPrep2 c sh cert cts F).gens = F.rows.map (genT c cts F.par) := rfl

theorem famPrep2_par (c : Ctx) (sh : Shp) (cert : Cert2) (cts : List TM) (F : Fam2) :
    (famPrep2 c sh cert cts F).par = F.par := rfl

/-- the scaled contact matrix of a family -/
def famV (af : ℝ → ℝ) (F : Fam2) (x : ℝ) (r v : ℕ) : ℝ :=
  (kap ((groupTags F.groups).getD v ft0) : ℝ) *
    MvPolynomial.eval (rowY af (F.rows.getD r (0, 0, 0, false)) x)
      (rawFt (F.rows.getD r (0, 0, 0, false)).2.2.2 ((groupTags F.groups).getD v ft0))

/-- The data of a family whose flag is set: polynomials of the contact values and of the witness. -/
structure FamSem (N S W g : ℕ) (cert : Cert2) (c : Ctx) (sh : Shp) (cts : List TM) (af : ℝ → ℝ) (F : Fam2) : Prop where
  tlen : (groupTags F.groups).length = F.rows.length
  kinds : kindsOk F.par F.groups = true
  labels : ∀ r, r < F.rows.length → (F.rows.getD r (0, 0, 0, false)).1 < 4 ∧
    (F.rows.getD r (0, 0, 0, false)).2.1 < 4 ∧ (F.rows.getD r (0, 0, 0, false)).2.2.1 < 4
  labelsMem : ∀ r, r < F.rows.length → ((F.rows.getD r (0, 0, 0, false)).1,
    (F.rows.getD r (0, 0, 0, false)).2.1, (F.rows.getD r (0, 0, 0, false)).2.2.1) ∈ contactLabels
  bound : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → ∀ (δ φ : ℕ → ℝ) (Φ : ℝ),
    (∀ r, r < F.rows.length → ∑ v ∈ Finset.range F.rows.length, famV af F x r v * δ v = -φ r) →
    (∀ r, r < F.rows.length → |φ r| ≤ Φ) →
    ∀ v, v < F.rows.length → |δ v| ≤ Φ * ((famPrep2 c sh cert cts F).cuL.getD v 0 : ℝ) / 2 ^ cert.SU

end Direct8.V2
end
end

-- ===================== Direct8.V2.FamB =====================
section


/-!
# Version 2, stage A: soundness of the check of a contact family

`fam_sem`: if the flag of `famPrep2` is set, then `FamSem` holds: the error of the rows of the pivot features is
bounded by the values of the transformed features at the contact rows (`contact_error`, with the witness `U`
of the certificate and the Taylor models of the contact matrix).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

variable {N S B W : ℕ}

theorem fam_sem (hg : Good N S B W) (hN : 1 ≤ N) {g r : ℕ} (cert : Cert2) (hcbU : cert.cbU + 2 ≤ W)
    (hgs : 2 * (N + 1) ≤ g + 1) {cts : List TM} {af : ℝ → ℝ}
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l)) (F : Fam2)
    (hok : (famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F).ok = true) :
    FamSem N S W g cert (mkCtx N S B W) (mkShp W g r) cts af F := by
  have hW2 : 2 ≤ W := by omega
  rw [famPrep2_ok] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h_tm, h_R⟩, h_q⟩, h_Ul⟩, h_tl⟩, h_kinds⟩, h_lab⟩, h_sum⟩ := hok
  have h_Ul' : F.U.length = F.rows.length := Nat.eq_of_beq_eq_true h_Ul
  have h_tl' : (groupTags F.groups).length = F.rows.length := Nat.eq_of_beq_eq_true h_tl
  have h_q' : 2 * (famR (mkCtx N S B W) (mkShp W g r) cert cts F).1 ≤ 2 ^ (cert.SU + S) := (ble_true_iff _ _).mp h_q
  have h_sum' : F.rows.length * (N + 1) * 2 ^ cert.cbU < 2 ^ (W - 2) := (blt_true_iff _ _).mp h_sum
  -- the contact rows
  have hlab : ∀ r', r' < F.rows.length → (F.rows.getD r' (0, 0, 0, false)).1 < 4 ∧
      (F.rows.getD r' (0, 0, 0, false)).2.1 < 4 ∧ (F.rows.getD r' (0, 0, 0, false)).2.2.1 < 4 := by
    intro r' hr'
    have hmem : F.rows.getD r' (0, 0, 0, false) ∈ F.rows := by
      rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem _
    exact contactLabels_lt _ (labelsOk_lt F.rows h_lab _ hmem)
  have hlabm : ∀ r', r' < F.rows.length → ((F.rows.getD r' (0, 0, 0, false)).1,
      (F.rows.getD r' (0, 0, 0, false)).2.1, (F.rows.getD r' (0, 0, 0, false)).2.2.1) ∈ contactLabels := by
    intro r' hr'
    have hmem : F.rows.getD r' (0, 0, 0, false) ∈ F.rows := by
      rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem _
    exact labelsOk_lt F.rows h_lab _ hmem
  refine ⟨h_tl', h_kinds, hlab, hlabm, ?_⟩
  -- the Taylor models of a contact row
  have hpv : ∀ r', r' < F.rows.length → (famPv (mkCtx N S B W) cts F).getD r' [] =
      groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par (F.rows.getD r' (0, 0, 0, false))) F.groups := by
    intro r' hr'
    unfold famPv
    rw [getD_map' _ _ r' (genT (mkCtx N S B W) cts F.par (0, 0, 0, false)) _ (by rw [List.length_map]; exact hr'),
      getD_map' _ _ r' (0, 0, 0, false) _ hr']
  have hpvlen : (famPv (mkCtx N S B W) cts F).length = F.rows.length := by
    unfold famPv; rw [List.length_map, List.length_map]
  have hmemPv : ∀ r', r' < F.rows.length →
      groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par (F.rows.getD r' (0, 0, 0, false))) F.groups ∈
        famPv (mkCtx N S B W) cts F := by
    intro r' hr'
    rw [← hpv r' hr', List.getD_eq_getElem _ _ (by rw [hpvlen]; exact hr')]
    exact List.getElem_mem _
  have hlenT : ∀ r', (groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par (F.rows.getD r' (0, 0, 0, false)))
      F.groups).length = F.rows.length := fun r' => by rw [length_groupsT, h_tl']
  have hokT : ∀ r', r' < F.rows.length → tmOk (groupsT (mkCtx N S B W)
      (genT (mkCtx N S B W) cts F.par (F.rows.getD r' (0, 0, 0, false))) F.groups) = true :=
    fun r' hr' => allB_mem _ h_tm _ (List.mem_map_of_mem (hmemPv r' hr'))
  -- the polynomials of the contact values
  have hex : ∀ r' v, ∃ Fp : Polynomial ℤ, Deg (N + 1) Fp ∧ (r' < F.rows.length → v < F.rows.length →
      (tmSN (mkCtx N S B W) ((groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par
        (F.rows.getD r' (0, 0, 0, false))) F.groups).getD v zeroTM)).val = Fp.eval (2 ^ W) ∧
      nrm (N + 1) Fp ≤ ((groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par
        (F.rows.getD r' (0, 0, 0, false))) F.groups).getD v zeroTM).s ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, |MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) t)
          (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((groupTags F.groups).getD v ft0)) - evR Fp t / 2 ^ S| ≤
        (((groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par
          (F.rows.getD r' (0, 0, 0, false))) F.groups).getD v zeroTM).e : ℝ) / 2 ^ S) := by
    intro r' v
    by_cases hrv : r' < F.rows.length ∧ v < F.rows.length
    · obtain ⟨hr', hv⟩ := hrv
      have hl := hlab r' hr'
      have heok := groupsT_eok hg hcts F.par (F.rows.getD r' (0, 0, 0, false)) hl.1 hl.2.1 hl.2.2 F.groups h_kinds v
        (by rw [h_tl']; exact hv)
      have hokv := tmOk_getD _ (hokT r' hr') v (by rw [hlenT]; exact hv)
      obtain ⟨Fp, h1, h2, h3, h4⟩ := tm_poly hg hN (heok hokv)
      exact ⟨Fp, h1, fun _ _ => ⟨h2, h3, h4⟩⟩
    · exact ⟨0, Deg.zero _, fun h1 h2 => absurd ⟨h1, h2⟩ hrv⟩
  choose Fp hFdeg hFp using hex
  intro x hx δ φ Φ hδ hΦ v0 hv0
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
  -- abbreviations
  have hkap : ∀ v, v < F.rows.length → ((groupTags F.groups).map kap).getD v 0 = kap ((groupTags F.groups).getD v ft0) :=
    fun v hv => getD_map' kap _ v ft0 0 (by rw [h_tl']; exact hv)
  -- the rows of the contact values
  have hvl : (famVcols (mkCtx N S B W) (mkShp W g r) cts F).length = F.rows.length := by
    unfold famVcols; rw [List.length_map, hpvlen]
  have hvc : ∀ r', r' < F.rows.length → ((famVcols (mkCtx N S B W) (mkShp W g r) cts F).getD r' ⟨false, 0⟩).val =
      (flat g F.rows.length (fun v => C (kap ((groupTags F.groups).getD v ft0) : ℤ) * Fp r' v)).eval (2 ^ W) := by
    intro r' hr'
    unfold famVcols
    rw [getD_map' _ _ r' [] _ (by rw [hpvlen]; exact hr'), hpv r' hr', PN.norm_val, packSc_val, eval_flat,
      length_tmScalars _ _ _ (by rw [hlenT, List.length_map, h_tl']), List.length_map, h_tl']
    simp only [Nat.cast_zero, sub_zero, zero_add, mkShp_G]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hv' := Finset.mem_range.mp hv
    rw [scVal_tmScalars _ _ _ v (by rw [hlenT]; exact hv') (by rw [List.length_map, h_tl']; exact hv'),
      hkap v hv', (hFp r' v hr' hv').1, eval_mul, eval_C, pow_mul]
  have htm : ∀ r', r' < F.rows.length → ∑ v ∈ Finset.range F.rows.length,
      kap ((groupTags F.groups).getD v ft0) * nrm (N + 1) (Fp r' v) ≤ famTmax (mkCtx N S B W) cts F := by
    intro r' hr'
    have h1 : sumN (tmBoundL (groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par
        (F.rows.getD r' (0, 0, 0, false))) F.groups) ((groupTags F.groups).map kap)) ≤ famTmax (mkCtx N S B W) cts F :=
      natMax_ge _ _ (List.mem_map_of_mem (hmemPv r' hr'))
    rw [tmBound_eq _ _ (by rw [hlenT, List.length_map, h_tl']), List.length_map, h_tl'] at h1
    refine le_trans (Finset.sum_le_sum (fun v hv => ?_)) h1
    have hv' := Finset.mem_range.mp hv
    rw [hkap v hv']
    exact Nat.mul_le_mul_left _ (hFp r' v hr' hv').2.1
  have hem : ∀ r', r' < F.rows.length → ∑ v ∈ Finset.range F.rows.length,
      kap ((groupTags F.groups).getD v ft0) * ((groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par
        (F.rows.getD r' (0, 0, 0, false))) F.groups).getD v zeroTM).e ≤ famEmax (mkCtx N S B W) cts F := by
    intro r' hr'
    have h1 : tmErr (groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par
        (F.rows.getD r' (0, 0, 0, false))) F.groups) ((groupTags F.groups).map kap) ≤ famEmax (mkCtx N S B W) cts F :=
      natMax_ge _ _ (List.mem_map_of_mem (hmemPv r' hr'))
    rw [tmErr_eq _ _ (by rw [hlenT, List.length_map, h_tl']), List.length_map, h_tl'] at h1
    refine le_trans (Finset.sum_le_sum (fun v hv => ?_)) h1
    rw [hkap v (Finset.mem_range.mp hv)]
  have hρ : ∀ r' v, r' < F.rows.length → v < F.rows.length →
      |MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
          (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((groupTags F.groups).getD v ft0)) * 2 ^ S -
        evR (Fp r' v) x| ≤ (((groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par
          (F.rows.getD r' (0, 0, 0, false))) F.groups).getD v zeroTM).e : ℝ) := by
    intro r' v hr' hv
    have h1 := (hFp r' v hr' hv).2.2 x hx
    have hS : (0 : ℝ) < 2 ^ S := by positivity
    have h2 : MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
          (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((groupTags F.groups).getD v ft0)) * 2 ^ S -
        evR (Fp r' v) x = (MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
          (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((groupTags F.groups).getD v ft0)) -
        evR (Fp r' v) x / 2 ^ S) * 2 ^ S := by field_simp
    rw [h2, abs_mul, abs_of_pos hS]
    calc _ ≤ (((groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par
          (F.rows.getD r' (0, 0, 0, false))) F.groups).getD v zeroTM).e : ℝ) / 2 ^ S * 2 ^ S :=
          mul_le_mul_of_nonneg_right h1 hS.le
      _ = _ := by field_simp
  -- the loop over the rows of the witness
  have hspec := famCols_spec (mkShp W g r) (mkDigC W (N + 1) cert.cbU) F.rows.length (2 ^ (cert.SU + S))
    (famEmax (mkCtx N S B W) cts F) (famTmax (mkCtx N S B W) cts F) (famVcols (mkCtx N S B W) (mkShp W g r) cts F)
    F.U 0 h_R
  obtain ⟨hcuL, hrows⟩ := hspec
  -- per row: the norms
  have hrow : ∀ j, j < F.rows.length →
      (∑ v ∈ Finset.range F.rows.length, |(∑ r' ∈ Finset.range F.rows.length,
          (evR (rowP W (N + 1) cert.cbU (F.U.getD j []) r') x / 2 ^ cert.SU) * famV af F x r' v) -
          (if j = v then 1 else 0)| ≤
        ((famR (mkCtx N S B W) (mkShp W g r) cert cts F).1 : ℝ) / ((2 ^ (cert.SU + S) : ℕ) : ℝ)) ∧
      (∑ r' ∈ Finset.range F.rows.length, |evR (rowP W (N + 1) cert.cbU (F.U.getD j []) r') x / 2 ^ cert.SU| ≤
        (((famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.2.1.getD j 0 : ℕ) : ℝ) / 2 ^ cert.SU) ∧
      (famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.2.1.getD j 0 ≤
        (famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.1 := by
    intro j hj
    obtain ⟨a1, a2, a3, a4, a5⟩ := hrows j (by rw [h_Ul']; exact hj)
    simp only [Nat.zero_add, mkShp_W, mkShp_g, mkShp_G] at a1 a2 a3 a4 a5
    have hud : ∀ b ∈ F.U.getD j [], digitsOk (mkDigC W (N + 1) cert.cbU) b = true :=
      fun b hb => allB_mem _ a3 _ (List.mem_map_of_mem hb)
    obtain ⟨hcu, hnr⟩ := famRow (W := W) (g := g) (nR := F.rows.length) (hs := N + 1) (cbU := cert.cbU)
      (one := 2 ^ (cert.SU + S)) (tmax := famTmax (mkCtx N S B W) cts F) (j := j) hcbU hgs (by omega)
      (fun v => kap ((groupTags F.groups).getD v ft0)) Fp hFdeg
      (famVcols (mkCtx N S B W) (mkShp W g r) cts F) hvl hvc htm (F.U.getD j []) a4 hud hj h_sum' a5
    have hcuj : (famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.2.1.getD j 0 =
        normOf W (F.rows.length * g) (packGo (W * g) false (F.U.getD j []) 0 0 0) := by
      have : (famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.2.1 =
          F.U.map (fun u => normOf W (F.rows.length * g) (packGo (W * g) false u 0 0 0)) := hcuL
      rw [this, getD_map' _ _ j [] 0 (by rw [h_Ul']; exact hj)]
    have hreal := fam_real (g := g) (nR := F.rows.length) (hs := N + 1) (j := j) (one := 2 ^ (cert.SU + S))
      (SU := cert.SU) (S := S) (emax := famEmax (mkCtx N S B W) cts F) rfl hgs (by omega)
      (fun v => kap ((groupTags F.groups).getD v ft0)) (rowP W (N + 1) cert.cbU (F.U.getD j [])) Fp
      (fun r' => rowP_deg hcbU _ hud r') hFdeg
      (fun r' v => MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
          (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((groupTags F.groups).getD v ft0)))
      (fun r' v => ((groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par
          (F.rows.getD r' (0, 0, 0, false))) F.groups).getD v zeroTM).e) x hxabs hρ hem
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans hreal ?_
      have hpos : (0 : ℝ) < ((2 ^ (cert.SU + S) : ℕ) : ℝ) := by positivity
      refine div_le_div_of_nonneg_right ?_ hpos.le
      have h1 : (∑ v ∈ Finset.range F.rows.length,
            nrm g (famBlk F.rows.length j (2 ^ (cert.SU + S)) (fun v => kap ((groupTags F.groups).getD v ft0))
              (rowP W (N + 1) cert.cbU (F.U.getD j [])) Fp v)) +
          (∑ r' ∈ Finset.range F.rows.length, nrm (N + 1) (rowP W (N + 1) cert.cbU (F.U.getD j []) r')) *
            famEmax (mkCtx N S B W) cts F ≤ (famR (mkCtx N S B W) (mkShp W g r) cert cts F).1 := by
        rw [← hnr, ← hcu]
        exact a1
      have h2 : (((∑ v ∈ Finset.range F.rows.length,
            nrm g (famBlk F.rows.length j (2 ^ (cert.SU + S)) (fun v => kap ((groupTags F.groups).getD v ft0))
              (rowP W (N + 1) cert.cbU (F.U.getD j [])) Fp v)) +
          (∑ r' ∈ Finset.range F.rows.length, nrm (N + 1) (rowP W (N + 1) cert.cbU (F.U.getD j []) r')) *
            famEmax (mkCtx N S B W) cts F : ℕ) : ℝ) ≤
          ((famR (mkCtx N S B W) (mkShp W g r) cert cts F).1 : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢
      exact h2
    · rw [hcuj, hcu]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_le_sum (fun r' _ => ?_)
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ cert.SU by positivity)]
      exact div_le_div_of_nonneg_right (abs_evR_le (rowP_deg hcbU _ hud r') hxabs) (by positivity)
    · rw [hcuj]; exact a2
  -- the estimate of the errors
  have hone : (0 : ℝ) < ((2 ^ (cert.SU + S) : ℕ) : ℝ) := by positivity
  have hSU : (0 : ℝ) < 2 ^ cert.SU := by positivity
  have hΦ0 : 0 ≤ Φ := le_trans (abs_nonneg _) (hΦ v0 hv0)
  have hce := contact_error (n := F.rows.length)
    (Matrix.of (fun (r' v : Fin F.rows.length) => famV af F x r'.val v.val))
    (Matrix.of (fun (j r' : Fin F.rows.length) =>
      evR (rowP W (N + 1) cert.cbU (F.U.getD j.val []) r'.val) x / 2 ^ cert.SU))
    (((famR (mkCtx N S B W) (mkShp W g r) cert cts F).1 : ℝ) / ((2 ^ (cert.SU + S) : ℕ) : ℝ))
    (by
      intro j
      have := (hrow j.val j.isLt).1
      rw [Finset.sum_range] at this
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, Finset.sum_range]
      simp only [Matrix.of_apply, Fin.ext_iff])
    (by
      rw [div_le_iff₀ hone]
      have : ((2 * (famR (mkCtx N S B W) (mkShp W g r) cert cts F).1 : ℕ) : ℝ) ≤ ((2 ^ (cert.SU + S) : ℕ) : ℝ) := by
        exact_mod_cast h_q'
      push_cast at this ⊢
      linarith)
    (fun v => δ v.val) (fun r' => φ r'.val)
    (by
      intro r'
      have := hδ r'.val r'.isLt
      rw [Finset.sum_range] at this
      simpa only [Matrix.of_apply] using this)
    Φ (fun r' => hΦ r'.val r'.isLt)
    (fun j => (((famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.2.1.getD j.val 0 : ℕ) : ℝ) / 2 ^ cert.SU)
    (by
      intro j
      have := (hrow j.val j.isLt).2.1
      rw [Finset.sum_range] at this
      simpa only [Matrix.of_apply] using this)
    (((famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.1 : ℝ) / 2 ^ cert.SU)
    (by
      intro j
      refine div_le_div_of_nonneg_right ?_ hSU.le
      exact_mod_cast (hrow j.val j.isLt).2.2)
    ⟨v0, hv0⟩
  -- the bound of the certificate
  have hce' : |δ v0| ≤ Φ * ((((famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.2.1.getD v0 0 : ℕ) : ℝ) / 2 ^ cert.SU +
      2 * (((famR (mkCtx N S B W) (mkShp W g r) cert cts F).1 : ℝ) / ((2 ^ (cert.SU + S) : ℕ) : ℝ)) *
        (((famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.1 : ℝ) / 2 ^ cert.SU)) := hce
  refine le_trans hce' ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hΦ0
  rw [famPrep2_cuL, getD_map' _ _ v0 0 0 (by
    have : (famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.2.1 =
        F.U.map (fun u => normOf W (F.rows.length * g) (packGo (W * g) false u 0 0 0)) := hcuL
    rw [this, List.length_map, h_Ul']; exact hv0)]
  generalize (famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.2.1.getD v0 0 = cu
  generalize (famR (mkCtx N S B W) (mkShp W g r) cert cts F).1 = R1
  generalize (famR (mkCtx N S B W) (mkShp W g r) cert cts F).2.1 = R21
  have hsl := le_ceil_div (R21 * (2 * R1)) (2 ^ (cert.SU + S)) (by positivity)
  have hcast : ((Nat.add cu (Nat.add (cdivN (Nat.mul R21 (Nat.mul 2 R1))
      (Nat.pow 2 (Nat.add cert.SU (mkCtx N S B W).S))) 1) : ℕ) : ℝ) =
      (cu : ℝ) + (((R21 * (2 * R1) + (2 ^ (cert.SU + S) - 1)) / 2 ^ (cert.SU + S) : ℕ) : ℝ) + 1 := by
    show (((cu + ((R21 * (2 * R1) + (2 ^ (cert.SU + S) - 1)) / 2 ^ (cert.SU + S) + 1) : ℕ)) : ℝ) = _
    push_cast; ring
  rw [hcast, le_div_iff₀ hSU]
  have h1 : ((cu : ℝ) / 2 ^ cert.SU + 2 * ((R1 : ℝ) / ((2 ^ (cert.SU + S) : ℕ) : ℝ)) * ((R21 : ℝ) / 2 ^ cert.SU)) *
      2 ^ cert.SU = (cu : ℝ) + ((R21 * (2 * R1) : ℕ) : ℝ) / ((2 ^ (cert.SU + S) : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [h1]
  linarith [hsl]

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalA =====================
section


/-!
# Version 2, stage A: the rows of a block

* `diagOk_pos`: a literal that passes `diagOk` is a polynomial that is positive on `[-1, 1]`;
* `triOk_spec`: the rows of the free features form a lower triangular matrix with such a diagonal;
* `isUnit_lower`: a lower triangular real matrix with nonzero diagonal is invertible;
* `rowN_spec`: the norms of the rows of literals.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

/-! ## The diagonal -/

theorem sum_range_split {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, f i = f 0 + ∑ i ∈ Finset.range (n - 1), f (i + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel, add_comm]

theorem snPN_val (a : SN) : (⟨cond a.ng 0 a.m, cond a.ng a.m 0⟩ : PN).val = a.val := by
  obtain ⟨ng, m⟩ := a
  cases ng <;> simp [PN.val, SN.val]

theorem flat_one (g : ℕ) (P : Polynomial ℤ) : flat g 1 (fun _ => P) = P := by
  unfold flat
  simp

theorem litPN_val (b : ℕ) :
    (⟨cond (Nat.beq (Nat.land b 1) 1) 0 (Nat.shiftRight b 1),
      cond (Nat.beq (Nat.land b 1) 1) (Nat.shiftRight b 1) 0⟩ : PN).val = litVal b := by
  have h := scVal_litSc b
  unfold scVal litSc at h
  unfold PN.val
  cases hb : Nat.beq (Nat.land b 1) 1
  · rw [hb] at h
    simp only [Bool.false_eq_true, if_false] at h
    simp only [cond_false, Nat.cast_zero, sub_zero]
    exact h
  · rw [hb] at h
    simp only [if_true] at h
    simp only [cond_true, Nat.cast_zero, zero_sub]
    exact h

/-- the norm of a literal -/
theorem normOf_lit {W n cb b : ℕ} (hcb : cb + 2 ≤ W) (hok : digitsOk (mkDigC W n cb) b = true)
    (hs : n * 2 ^ cb < 2 ^ W - 1) :
    normOf W n ⟨cond (Nat.beq (Nat.land b 1) 1) 0 (Nat.shiftRight b 1),
      cond (Nat.beq (Nat.land b 1) 1) (Nat.shiftRight b 1) 0⟩ = nrm n (litPoly W n cb b) := by
  obtain ⟨hdeg, hco, hval⟩ := litPoly_spec hcb hok
  have hb : Bnd n 1 (fun _ => litPoly W n cb b) (2 ^ cb) := ⟨fun _ _ => hdeg, fun _ _ t => hco t⟩
  have hsum : ∑ k ∈ Finset.range 1, nrm n (litPoly W n cb b) < 2 ^ W - 1 := by
    rw [Finset.sum_range_one]
    refine lt_of_le_of_lt ?_ hs
    unfold nrm
    calc ∑ i ∈ Finset.range n, ((litPoly W n cb b).coeff i).natAbs ≤ ∑ _i ∈ Finset.range n, 2 ^ cb :=
          Finset.sum_le_sum (fun i _ => hco i)
      _ = n * 2 ^ cb := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h := normOf_row (W := W) (g := n) (n := 1) (by omega) hb
    (Nat.pow_lt_pow_right (by norm_num) (by omega)) hsum _ (by rw [litPN_val, flat_one, hval])
  rw [Nat.mul_one, Finset.sum_range_one] at h
  exact h

/-- **A literal that passes `diagOk` is positive on `[-1, 1]`.** -/
theorem diagOk_pos {W n cb b : ℕ} (hcb : cb + 2 ≤ W) (hn : 1 ≤ n) (hok : digitsOk (mkDigC W n cb) b = true)
    (hs : n * 2 ^ cb < 2 ^ W - 1) (hd : diagOk W n b = true) {x : ℝ} (hx : |x| ≤ 1) :
    0 < evR (litPoly W n cb b) x := by
  have hW : 1 ≤ W := by omega
  obtain ⟨hdeg, hco, hval⟩ := litPoly_spec hcb hok
  have hb : Bnd n 1 (fun _ => litPoly W n cb b) (2 ^ cb) := ⟨fun _ _ => hdeg, fun _ _ t => hco t⟩
  have hcbW : 2 ^ cb < 2 ^ (W - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- the two sides of the test
  have hd' : normOf W n ⟨cond (Nat.beq (Nat.land b 1) 1) 0 (Nat.shiftRight b 1),
      cond (Nat.beq (Nat.land b 1) 1) (Nat.shiftRight b 1) 0⟩ <
      2 * ((biased (biasOf W n) ⟨cond (Nat.beq (Nat.land b 1) 1) 0 (Nat.shiftRight b 1),
        cond (Nat.beq (Nat.land b 1) 1) (Nat.shiftRight b 1) 0⟩) % 2 ^ W - 2 ^ (W - 1)) := by
    have h := (blt_true_iff _ _).mp hd
    rw [← Nat.and_two_pow_sub_one_eq_mod]
    exact h
  rw [normOf_lit hcb hok hs] at hd'
  have hbi := biased_row (W := W) (g := n) (n := 1) hW hb hcbW
    ⟨cond (Nat.beq (Nat.land b 1) 1) 0 (Nat.shiftRight b 1), cond (Nat.beq (Nat.land b 1) 1) (Nat.shiftRight b 1) 0⟩
    (by rw [litPN_val, flat_one, hval])
  rw [Nat.mul_one, flat_one] at hbi
  have hin : InR W (2 ^ (W - 1)) n (litPoly W n cb b).coeff := inR_of_natAbs hW (fun i _ => hco i) hcbW
  have hmod := enc_mod (by omega : 0 < W) hin 1
  rw [Nat.mul_one, Nat.min_eq_left hn] at hmod
  have hone : enc W (2 ^ (W - 1)) 1 (litPoly W n cb b).coeff = ((litPoly W n cb b).coeff 0 + 2 ^ (W - 1)).toNat := by
    unfold enc; simp
  rw [hbi, hmod, hone] at hd'
  -- the constant coefficient exceeds the others
  have h0 := (hin 0 (by omega)).1
  have hc0 : (((litPoly W n cb b).coeff 0 + 2 ^ (W - 1)).toNat : ℤ) = (litPoly W n cb b).coeff 0 + 2 ^ (W - 1) :=
    Int.toNat_of_nonneg h0
  have hlt : (nrm n (litPoly W n cb b) : ℤ) < 2 * (litPoly W n cb b).coeff 0 := by
    have h1 : 0 < ((litPoly W n cb b).coeff 0 + 2 ^ (W - 1)).toNat - 2 ^ (W - 1) := by
      by_contra h
      have : ((litPoly W n cb b).coeff 0 + 2 ^ (W - 1)).toNat - 2 ^ (W - 1) = 0 := by omega
      rw [this] at hd'
      omega
    have h2 : 2 ^ (W - 1) ≤ ((litPoly W n cb b).coeff 0 + 2 ^ (W - 1)).toNat := by omega
    have h3 : ((nrm n (litPoly W n cb b) : ℕ) : ℤ) <
        ((2 * (((litPoly W n cb b).coeff 0 + 2 ^ (W - 1)).toNat - 2 ^ (W - 1)) : ℕ) : ℤ) := by exact_mod_cast hd'
    rw [Nat.cast_mul, Nat.cast_sub h2, hc0] at h3
    push_cast at h3
    linarith
  -- the value
  rw [evR_eq_sum hdeg]
  have hsplit : ∑ i ∈ Finset.range n, ((litPoly W n cb b).coeff i : ℝ) * x ^ i =
      ((litPoly W n cb b).coeff 0 : ℝ) + ∑ i ∈ Finset.range (n - 1), ((litPoly W n cb b).coeff (i + 1) : ℝ) * x ^ (i + 1) := by
    rw [sum_range_split _ n hn]
    simp
  have hrest : |∑ i ∈ Finset.range (n - 1), ((litPoly W n cb b).coeff (i + 1) : ℝ) * x ^ (i + 1)| ≤
      ∑ i ∈ Finset.range (n - 1), (((litPoly W n cb b).coeff (i + 1)).natAbs : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
    rw [abs_mul, abs_pow]
    have h1 : |((litPoly W n cb b).coeff (i + 1) : ℝ)| = (((litPoly W n cb b).coeff (i + 1)).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [h1]
    calc (((litPoly W n cb b).coeff (i + 1)).natAbs : ℝ) * |x| ^ (i + 1) ≤
          (((litPoly W n cb b).coeff (i + 1)).natAbs : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx) (Nat.cast_nonneg _)
      _ = _ := mul_one _
  have hnsplit : (nrm n (litPoly W n cb b) : ℝ) = (((litPoly W n cb b).coeff 0).natAbs : ℝ) +
      ∑ i ∈ Finset.range (n - 1), (((litPoly W n cb b).coeff (i + 1)).natAbs : ℝ) := by
    unfold nrm
    rw [sum_range_split _ n hn]
    push_cast
    rfl
  have hltR : (nrm n (litPoly W n cb b) : ℝ) < 2 * ((litPoly W n cb b).coeff 0 : ℝ) := by exact_mod_cast hlt
  have hc0pos : (0 : ℤ) < (litPoly W n cb b).coeff 0 := by
    have : (0 : ℤ) ≤ (nrm n (litPoly W n cb b) : ℤ) := Int.natCast_nonneg _
    linarith
  have habs0 : (((litPoly W n cb b).coeff 0).natAbs : ℝ) = ((litPoly W n cb b).coeff 0 : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_pos hc0pos]
  rw [hsplit]
  rw [hnsplit, habs0] at hltR
  have := (abs_le.mp hrest).1
  linarith

/-! ## Triangular matrices -/

theorem isUnit_lower {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hz : ∀ i k : Fin n, i < k → M i k = 0)
    (hd : ∀ i, M i i ≠ 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_lowerTriangular M hz, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)

/-- the rows `free[i]` of `rows` have `i + 1` blocks, the last one passes `diagOk` -/
theorem triOk_spec (W hs : ℕ) (rows : List (List ℕ)) : ∀ (free : List ℕ) (i0 : ℕ), triOk W hs rows free i0 = true →
    ∀ i, i < free.length → (rows.getD (free.getD i 0) []).length = i0 + i + 1 ∧
      diagOk W hs ((rows.getD (free.getD i 0) []).getD (i0 + i) 0) = true
  | [], _, _, i, hi => by simp at hi
  | m :: ms, i0, hok, i, hi => by
    have hok' : (Nat.beq (rows.getD m []).length (i0 + 1) && diagOk W hs ((rows.getD m []).getD i0 0) &&
        triOk W hs rows ms (i0 + 1)) = true := hok
    simp only [Bool.and_eq_true] at hok'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hok'
    cases i with
    | zero => exact ⟨Nat.eq_of_beq_eq_true h1, h2⟩
    | succ i =>
      have := triOk_spec W hs rows ms (i0 + 1) h3 i (by simpa using hi)
      simp only [List.getD_cons_succ]
      rw [show i0 + (i + 1) = i0 + 1 + i by ring]
      exact this

/-! ## The rows of literals of a block -/

theorem rowsOk_spec (d : DigC) (n : ℕ) : ∀ (rows : List (List ℕ)), rowsOk d n rows = true →
    ∀ bs ∈ rows, bs.length ≤ n ∧ ∀ b ∈ bs, digitsOk d b = true
  | [], _, _, h => by simp at h
  | a :: rows, hok, bs, hbs => by
    have hok' : (Nat.ble a.length n && allB (a.map (digitsOk d)) && rowsOk d n rows) = true := hok
    simp only [Bool.and_eq_true] at hok'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hok'
    rcases List.mem_cons.mp hbs with rfl | h
    · exact ⟨(ble_true_iff _ _).mp h1, fun b hb => allB_mem _ h2 _ (List.mem_map_of_mem hb)⟩
    · exact rowsOk_spec d n rows h3 bs h

/-- the norm of a row of literals (as computed from its sign and magnitude) -/
theorem rowN_spec {W g hs cb n : ℕ} (hcb : cb + 2 ≤ W) (hg : hs ≤ g) (bs : List ℕ) (hlen : bs.length ≤ n)
    (hok : ∀ b ∈ bs, digitsOk (mkDigC W hs cb) b = true) (hsum : n * hs * 2 ^ cb < 2 ^ (W - 2)) :
    normOf W (n * g) ⟨cond (packGo (W * g) false bs 0 0 0).norm.ng 0 (packGo (W * g) false bs 0 0 0).norm.m,
      cond (packGo (W * g) false bs 0 0 0).norm.ng (packGo (W * g) false bs 0 0 0).norm.m 0⟩ =
      ∑ k ∈ Finset.range n, nrm hs (rowP W hs cb bs k) := by
  have hW2 : 2 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_sub2_lt hW2
  have hb := rowP_bnd (g := g) (n := n) hcb hg bs hok
  have hnr : ∀ k, nrm g (rowP W hs cb bs k) = nrm hs (rowP W hs cb bs k) :=
    fun k => nrm_eq_of_deg (rowP_deg hcb bs hok k) hg
  have hnle : ∀ k, nrm hs (rowP W hs cb bs k) ≤ hs * 2 ^ cb := by
    intro k
    have hcoef : ∀ i, ((rowP W hs cb bs k).coeff i).natAbs ≤ 2 ^ cb := by
      intro i
      unfold rowP
      split_ifs with h
      · have hmem : bs.getD k 0 ∈ bs := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
        exact (litPoly_spec hcb (hok _ hmem)).2.1 i
      · simp
    unfold nrm
    calc ∑ i ∈ Finset.range hs, ((rowP W hs cb bs k).coeff i).natAbs ≤ ∑ _i ∈ Finset.range hs, 2 ^ cb :=
          Finset.sum_le_sum (fun i _ => hcoef i)
      _ = hs * 2 ^ cb := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hs' : ∑ k ∈ Finset.range n, nrm g (rowP W hs cb bs k) < 2 ^ W - 1 := by
    calc ∑ k ∈ Finset.range n, nrm g (rowP W hs cb bs k) ≤ ∑ _k ∈ Finset.range n, hs * 2 ^ cb :=
          Finset.sum_le_sum (fun k _ => by rw [hnr]; exact hnle k)
      _ = n * hs * 2 ^ cb := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_assoc]
      _ < 2 ^ W - 1 := lt_of_lt_of_le hsum hp2
  have hval : (⟨cond (packGo (W * g) false bs 0 0 0).norm.ng 0 (packGo (W * g) false bs 0 0 0).norm.m,
      cond (packGo (W * g) false bs 0 0 0).norm.ng (packGo (W * g) false bs 0 0 0).norm.m 0⟩ : PN).val =
      (flat g n (rowP W hs cb bs)).eval (2 ^ W) := by
    rw [← packGo_row (g := g) (n := n) hcb bs hlen hok, snPN_val]
    exact PN.norm_val _
  have := normOf_row hW2 hb (Nat.pow_lt_pow_right (by norm_num) (by omega)) hs' _ hval
  rw [Nat.mul_comm n g, this]
  exact Finset.sum_congr rfl (fun k _ => hnr k)

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalC =====================
section


/-!
# Version 2, stage A: values of the transformed features of the certificate

`lin_tm_bound`: for Taylor models `T_m` of real functions `ρ_m`, scales `κ_m` and rows `P_m` of polynomials, the
norm of the row `∑ κ_m T_m · P_m` plus the errors bounds `∑ₖ |∑ₘ κ_m ρ_m(x) P_mk(x)|` (units `2^-S`). This is the
bound of the transformed features of the certificate at a contact row (`contactMax`) and of the residual of a
moment block.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

variable {N S B W : ℕ}

theorem dotN_eq : ∀ (as bs : List ℕ), as.length = bs.length →
    dotN as bs = ∑ m ∈ Finset.range as.length, as.getD m 0 * bs.getD m 0
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    show Nat.add (Nat.mul a b) (dotN as bs) = _
    rw [dotN_eq as bs (by simpa using h), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq, Nat.mul_eq]
    ring

theorem length_tmErrL : ∀ (Ts : List TM) (ks : List ℕ), Ts.length = ks.length → (tmErrL Ts ks).length = ks.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | T :: Ts, k :: ks, h => by
    show (Nat.mul k T.e :: tmErrL Ts ks).length = _
    rw [List.length_cons, length_tmErrL Ts ks (by simpa using h), List.length_cons]

theorem getD_tmErrL : ∀ (Ts : List TM) (ks : List ℕ) (m : ℕ), m < Ts.length → m < ks.length →
    (tmErrL Ts ks).getD m 0 = ks.getD m 0 * (Ts.getD m zeroTM).e
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | T :: Ts, k :: ks, 0, _, _ => rfl
  | T :: Ts, k :: ks, m + 1, h1, h2 => by
    show (Nat.mul k T.e :: tmErrL Ts ks).getD (m + 1) 0 = _
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_tmErrL Ts ks m (by simpa using h1) (by simpa using h2)

theorem length_tmBoundL : ∀ (Ts : List TM) (ks : List ℕ), Ts.length = ks.length → (tmBoundL Ts ks).length = ks.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | T :: Ts, k :: ks, h => by
    show (Nat.mul k T.s :: tmBoundL Ts ks).length = _
    rw [List.length_cons, length_tmBoundL Ts ks (by simpa using h), List.length_cons]

theorem getD_tmBoundL : ∀ (Ts : List TM) (ks : List ℕ) (m : ℕ), m < Ts.length → m < ks.length →
    (tmBoundL Ts ks).getD m 0 = ks.getD m 0 * (Ts.getD m zeroTM).s
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | T :: Ts, k :: ks, 0, _, _ => rfl
  | T :: Ts, k :: ks, m + 1, h1, h2 => by
    show (Nat.mul k T.s :: tmBoundL Ts ks).getD (m + 1) 0 = _
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_tmBoundL Ts ks m (by simpa using h1) (by simpa using h2)

/-- **The row `∑ κ_m T_m · P_m` bounds the real combination.** -/
theorem lin_tm_bound (hg : Good N S B W) (hN : 1 ≤ N) {g n M : ℕ} (hgs : 2 * (N + 1) ≤ g + 1)
    (Ts : List TM) (kaps : List ℕ) (hTl : Ts.length = M) (hkl : kaps.length = M)
    (ρ : ℕ → ℝ → ℝ) (hT : ∀ m, m < M → Encl (mkCtx N S B W) (Ts.getD m zeroTM) (ρ m))
    (asc : List SN) (hal : asc.length = M) (P : ℕ → ℕ → Polynomial ℤ) (hP : ∀ m k, Deg (N + 1) (P m k))
    (ha : ∀ m, m < M → (asc.getD m ⟨false, 0⟩).val = (flat g n (P m)).eval (2 ^ W))
    (rowN : List ℕ) (hrl : rowN.length = M)
    (hrn : ∀ m, m < M → rowN.getD m 0 = ∑ k ∈ Finset.range n, nrm (N + 1) (P m k))
    (hchk : dotN (tmBoundL Ts kaps) rowN < 2 ^ (W - 2)) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ k ∈ Finset.range n, |∑ m ∈ Finset.range M, (kaps.getD m 0 : ℝ) * ρ m x * evR (P m k) x| ≤
      ((normOf W (n * g) (linGoR (tmScalars (mkCtx N S B W) Ts kaps) asc 0 0) +
        dotN (tmErrL Ts kaps) rowN : ℕ) : ℝ) / 2 ^ S := by
  have hW2 : 2 ≤ W := by have := hg.BW; have := hg.B1; omega
  obtain ⟨hp1, hp2⟩ := pow_sub2_lt hW2
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
  have hS : (0 : ℝ) < 2 ^ S := by positivity
  -- the polynomials of the models
  have hex : ∀ m, ∃ Fq : Polynomial ℤ, Deg (N + 1) Fq ∧ (m < M →
      (tmSN (mkCtx N S B W) (Ts.getD m zeroTM)).val = Fq.eval (2 ^ W) ∧ nrm (N + 1) Fq ≤ (Ts.getD m zeroTM).s ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ρ m t - evR Fq t / 2 ^ S| ≤ ((Ts.getD m zeroTM).e : ℝ) / 2 ^ S) := by
    intro m
    by_cases hm : m < M
    · obtain ⟨Fq, h1, h2, h3, h4⟩ := tm_poly hg hN (hT m hm)
      exact ⟨Fq, h1, fun _ => ⟨h2, h3, h4⟩⟩
    · exact ⟨0, Deg.zero _, fun h => absurd h hm⟩
  choose Fq hFdeg hFq using hex
  -- the row
  have hsl : (tmScalars (mkCtx N S B W) Ts kaps).length = M := by
    rw [length_tmScalars _ _ _ (by rw [hTl, hkl]), hkl]
  have hcol := lin_rows (W := W) (g := g) (n := n) (tmScalars (mkCtx N S B W) Ts kaps) asc (by rw [hsl, hal])
    (fun m => C (kaps.getD m 0 : ℤ) * Fq m) P
    (by
      intro m hm
      rw [hsl] at hm
      rw [scVal_tmScalars _ _ _ m (by rw [hTl]; exact hm) (by rw [hkl]; exact hm), (hFq m hm).1, eval_mul, eval_C])
    (by intro m hm; rw [hsl] at hm; exact ha m hm)
  rw [hsl] at hcol
  -- the blocks
  have hblkdeg : ∀ k, Deg g (∑ m ∈ Finset.range M, C (kaps.getD m 0 : ℤ) * Fq m * P m k) :=
    fun k => Deg.sum _ _ (fun m _ => ((((hFdeg m).C_mul _).mul (hP m k)).mono (by omega)))
  have hblknrm : ∀ k, nrm g (∑ m ∈ Finset.range M, C (kaps.getD m 0 : ℤ) * Fq m * P m k) ≤
      ∑ m ∈ Finset.range M, kaps.getD m 0 * (Ts.getD m zeroTM).s * nrm (N + 1) (P m k) := by
    intro k
    refine le_trans (nrm_sum_le _ _ _) (Finset.sum_le_sum (fun m hm => ?_))
    have h1 := nrm_mul_le ((hFdeg m).C_mul (kaps.getD m 0 : ℤ)) (hP m k)
    rw [nrm_C_mul, Int.natAbs_natCast] at h1
    rw [nrm_eq_of_deg (((hFdeg m).C_mul _).mul (hP m k)) (show N + 1 + (N + 1) - 1 ≤ g by omega)]
    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hFq m (Finset.mem_range.mp hm)).2.1))
  have hdotB : dotN (tmBoundL Ts kaps) rowN =
      ∑ m ∈ Finset.range M, kaps.getD m 0 * (Ts.getD m zeroTM).s * ∑ k ∈ Finset.range n, nrm (N + 1) (P m k) := by
    rw [dotN_eq _ _ (by rw [length_tmBoundL _ _ (by rw [hTl, hkl]), hkl, hrl]),
      length_tmBoundL _ _ (by rw [hTl, hkl]), hkl]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' := Finset.mem_range.mp hm
    rw [getD_tmBoundL _ _ m (by rw [hTl]; exact hm') (by rw [hkl]; exact hm'), hrn m hm']
  have hdotE : dotN (tmErrL Ts kaps) rowN =
      ∑ m ∈ Finset.range M, kaps.getD m 0 * (Ts.getD m zeroTM).e * ∑ k ∈ Finset.range n, nrm (N + 1) (P m k) := by
    rw [dotN_eq _ _ (by rw [length_tmErrL _ _ (by rw [hTl, hkl]), hkl, hrl]),
      length_tmErrL _ _ (by rw [hTl, hkl]), hkl]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' := Finset.mem_range.mp hm
    rw [getD_tmErrL _ _ m (by rw [hTl]; exact hm') (by rw [hkl]; exact hm'), hrn m hm']
  have hsumle : ∑ k ∈ Finset.range n, nrm g (∑ m ∈ Finset.range M, C (kaps.getD m 0 : ℤ) * Fq m * P m k) ≤
      dotN (tmBoundL Ts kaps) rowN := by
    rw [hdotB]
    refine le_trans (Finset.sum_le_sum (fun k _ => hblknrm k)) ?_
    rw [Finset.sum_comm]
    exact le_of_eq (Finset.sum_congr rfl (fun m _ => by rw [Finset.mul_sum]))
  have hbnd : Bnd g n (fun k => ∑ m ∈ Finset.range M, C (kaps.getD m 0 : ℤ) * Fq m * P m k)
      (dotN (tmBoundL Ts kaps) rowN) := by
    refine ⟨fun k _ => hblkdeg k, fun k hk t => ?_⟩
    by_cases ht : t < g
    · exact le_trans (natAbs_coeff_le_nrm _ ht) (le_trans
        (Finset.single_le_sum (f := fun k => nrm g (∑ m ∈ Finset.range M, C (kaps.getD m 0 : ℤ) * Fq m * P m k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)) hsumle)
    · rw [hblkdeg k t (by omega)]; exact Nat.zero_le _
  have hnorm := normOf_row hW2 hbnd (lt_trans hchk hp1) (lt_of_le_of_lt hsumle (lt_of_lt_of_le hchk hp2)) _ hcol
  rw [Nat.mul_comm n g, hnorm, hdotE]
  -- the real estimate
  rw [le_div_iff₀ hS, Finset.sum_mul]
  push_cast
  have hterm : ∀ k, k ∈ Finset.range n →
      |∑ m ∈ Finset.range M, (kaps.getD m 0 : ℝ) * ρ m x * evR (P m k) x| * 2 ^ S ≤
      (nrm g (∑ m ∈ Finset.range M, C (kaps.getD m 0 : ℤ) * Fq m * P m k) : ℝ) +
        ∑ m ∈ Finset.range M, (kaps.getD m 0 : ℝ) * ((Ts.getD m zeroTM).e : ℝ) * (nrm (N + 1) (P m k) : ℝ) := by
    intro k _
    have hid : (∑ m ∈ Finset.range M, (kaps.getD m 0 : ℝ) * ρ m x * evR (P m k) x) * 2 ^ S =
        evR (∑ m ∈ Finset.range M, C (kaps.getD m 0 : ℤ) * Fq m * P m k) x +
          ∑ m ∈ Finset.range M, (kaps.getD m 0 : ℝ) * (ρ m x * 2 ^ S - evR (Fq m) x) * evR (P m k) x := by
      rw [evR_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [evR_mul, evR_mul, evR_C]
      push_cast
      ring
    rw [← abs_of_pos hS, ← abs_mul, hid]
    refine le_trans (abs_add_le _ _) (add_le_add (abs_evR_le (hblkdeg k) hxabs) ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun m hm => ?_))
    have hm' := Finset.mem_range.mp hm
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (kaps.getD m 0 : ℝ) from Nat.cast_nonneg _)]
    have h1 := (hFq m hm').2.2 x hx
    have h2 : |ρ m x * 2 ^ S - evR (Fq m) x| ≤ ((Ts.getD m zeroTM).e : ℝ) := by
      have e : ρ m x * 2 ^ S - evR (Fq m) x = (ρ m x - evR (Fq m) x / 2 ^ S) * 2 ^ S := by field_simp
      rw [e, abs_mul, abs_of_pos hS]
      calc _ ≤ ((Ts.getD m zeroTM).e : ℝ) / 2 ^ S * 2 ^ S := mul_le_mul_of_nonneg_right h1 hS.le
        _ = _ := by field_simp
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) (abs_evR_le (hP m k) hxabs) (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (le_refl _) ?_
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl (fun m _ => ?_))
  rw [Finset.mul_sum]

/-! ## The contact values of a scalar block -/

theorem contactMax_spec (c : Ctx) (sh : Shp) (n : ℕ) (groups : List Grp) (kaps : List ℕ) (asc : List SN)
    (rowN : List ℕ) : ∀ (gens : List GenT), (contactMax c sh n groups kaps asc rowN gens).2 = true →
    ∀ ge ∈ gens, tmOk (groupsT c ge groups) = true ∧
      dotN (tmBoundL (groupsT c ge groups) kaps) rowN < 2 ^ (sh.W - 2) ∧
      normOf sh.W (Nat.mul n sh.g) (linGoR (tmScalars c (groupsT c ge groups) kaps) asc 0 0) +
        dotN (tmErrL (groupsT c ge groups) kaps) rowN ≤ (contactMax c sh n groups kaps asc rowN gens).1
  | [], _, _, h => by simp at h
  | g0 :: gens, hok, ge, hge => by
    have hdef : contactMax c sh n groups kaps asc rowN (g0 :: gens) =
        (Nat.max (Nat.add (normOf sh.W (Nat.mul n sh.g) (linGoR (tmScalars c (groupsT c g0 groups) kaps) asc 0 0))
            (dotN (tmErrL (groupsT c g0 groups) kaps) rowN)) (contactMax c sh n groups kaps asc rowN gens).1,
         tmOk (groupsT c g0 groups) && Nat.blt (dotN (tmBoundL (groupsT c g0 groups) kaps) rowN)
            (Nat.pow 2 (Nat.sub sh.W 2)) && (contactMax c sh n groups kaps asc rowN gens).2) := rfl
    rw [hdef] at hok ⊢
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨h1, h2⟩, h3⟩ := hok
    rcases List.mem_cons.mp hge with rfl | h
    · exact ⟨h1, (blt_true_iff _ _).mp h2, Nat.le_max_left _ _⟩
    · obtain ⟨a1, a2, a3⟩ := contactMax_spec c sh n groups kaps asc rowN gens h3 ge h
      exact ⟨a1, a2, le_trans a3 (Nat.le_max_right _ _)⟩

/-- the rows of a scalar block as signed numbers -/
def sbAsc (sh : Shp) (S : SSpec) : List SN := S.rows.map (fun bs => (packGo sh.G false bs 0 0 0).norm)

def sbRowN (sh : Shp) (S : SSpec) : List ℕ :=
  (sbAsc sh S).map (fun a => normOf sh.W (Nat.mul S.n sh.g) ⟨cond a.ng 0 a.m, cond a.ng a.m 0⟩)

def sbFam (fp : List FamP) (S : SSpec) : FamP := fp.getD S.fam ⟨[], false, 0, 0, [], [], false⟩

def sbCm (c : Ctx) (sh : Shp) (fp : List FamP) (S : SSpec) : ℕ × Bool :=
  contactMax c sh S.n S.groups ((groupTags S.groups).map kap) (sbAsc sh S) (sbRowN sh S) (sbFam fp S).gens

/-- the bounds of the scalars of the rows of a block at the points with `|Y| ≤ R` -/
def sbZbs (R : ℕ) (S : SSpec) : List ℕ := (groupsSc (boundGen R S.par) S.groups).map (·.2)

theorem wBound_pos (R : ℕ) : 0 < wBound R := by
  show 0 < 4096 + (16 * (R * (R * R)) + 192 * (R * R))
  omega

theorem sblock_ok (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (S : SSpec) :
    (sblock c sh cert fp base S).ok = ((sbFam fp S).ok && (sbCm c sh fp S).2 &&
      cond (bxor (sbFam fp S).par S.par) false true && kindsOk S.par S.groups &&
      rowsOk (mkDigC sh.W c.m cert.cb) S.n S.rows && Nat.beq S.rows.length (groupTags S.groups).length &&
      Nat.blt (Nat.mul (wBound cert.cube) (Nat.mul (dotN (sbZbs cert.cube S) (sbRowN sh S)) (dotN (sbZbs cert.cube S) (sbRowN sh S))))
        (Nat.pow 2 (Nat.sub sh.W 2)) &&
      allB ((sbZbs cert.cube S).map (fun z => Nat.blt z (Nat.pow 2 62))) &&
      triOk sh.W c.m S.rows S.free 0 && Nat.beq S.free.length S.n &&
      coverOk S.free (sbFam fp S).tags (groupTags S.groups) 0 &&
      srcOk (Nat.sub (Nat.mul 2 S.n) 1) S.gath && Nat.blt 0 S.n &&
      Nat.blt (Nat.mul (Nat.mul S.n c.m) (Nat.pow 2 cert.cb)) (Nat.pow 2 (Nat.sub sh.W 2))) := rfl

theorem sblock_phi (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (S : SSpec) :
    (sblock c sh cert fp base S).phi = (sbCm c sh fp S).1 := rfl

/-- the facts of the flag of a scalar block -/
structure SOk (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (S : SSpec) : Prop where
  fam : (sbFam fp S).ok = true
  cm : (sbCm c sh fp S).2 = true
  par : (sbFam fp S).par = S.par
  kinds : kindsOk S.par S.groups = true
  rows : rowsOk (mkDigC sh.W c.m cert.cb) S.n S.rows = true
  rlen : S.rows.length = (groupTags S.groups).length
  wb : (wBound cert.cube) * (dotN (sbZbs cert.cube S) (sbRowN sh S) * dotN (sbZbs cert.cube S) (sbRowN sh S)) < 2 ^ (sh.W - 2)
  zb : allB ((sbZbs cert.cube S).map (fun z => Nat.blt z (Nat.pow 2 62))) = true
  tri : triOk sh.W c.m S.rows S.free 0 = true
  flen : S.free.length = S.n
  src : srcOk (2 * S.n - 1) S.gath = true
  npos : 0 < S.n
  sum : S.n * c.m * 2 ^ cert.cb < 2 ^ (sh.W - 2)

theorem sblock_sok (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (S : SSpec)
    (hok : (sblock c sh cert fp base S).ok = true) : SOk c sh cert fp S := by
  rw [sblock_ok] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, _⟩, h12⟩, h13⟩, h14⟩ := hok
  refine ⟨h1, h2, ?_, h4, h5, Nat.eq_of_beq_eq_true h6, (blt_true_iff _ _).mp h7, h8, h9, Nat.eq_of_beq_eq_true h10,
    h12, (blt_true_iff _ _).mp h13, (blt_true_iff _ _).mp h14⟩
  cases hf : (sbFam fp S).par <;> cases hs : S.par <;> simp [hf, hs, bxor] at h3 ⊢

/-- the literals of the rows of a block pass the test of the digits -/
theorem SOk.digits {c : Ctx} {sh : Shp} {cert : Cert2} {fp : List FamP} {S : SSpec} (h : SOk c sh cert fp S) (m : ℕ) :
    (S.rows.getD m []).length ≤ S.n ∧ ∀ b ∈ S.rows.getD m [], digitsOk (mkDigC sh.W c.m cert.cb) b = true := by
  by_cases hm : m < S.rows.length
  · have hmem : S.rows.getD m [] ∈ S.rows := by rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem _
    exact rowsOk_spec _ _ _ h.rows _ hmem
  · rw [List.getD_eq_default _ _ (by omega)]
    exact ⟨Nat.zero_le _, fun b hb => by simp at hb⟩

/-- **The transformed features of the certificate at the contact rows of the family are at most `phi`.** -/
theorem sblock_contact (hg : Good N S B W) (hN : 1 ≤ N) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W)
    (hgs : 2 * (N + 1) ≤ g + 1) {cts : List TM} {af : ℝ → ℝ}
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (Sp : SSpec) (F : Fam2) (fp : List FamP)
    (hfam : sbFam fp Sp = famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F)
    (hlab : ∀ r', r' < F.rows.length → (F.rows.getD r' (0, 0, 0, false)).1 < 4 ∧
      (F.rows.getD r' (0, 0, 0, false)).2.1 < 4 ∧ (F.rows.getD r' (0, 0, 0, false)).2.2.1 < 4)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp)
    (r' : ℕ) (hr' : r' < F.rows.length) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ k ∈ Finset.range Sp.n, |∑ m ∈ Finset.range (groupTags Sp.groups).length,
        (kap ((groupTags Sp.groups).getD m ft0) : ℝ) *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((groupTags Sp.groups).getD m ft0)) *
          evR (rowP W (N + 1) cert.cb (Sp.rows.getD m []) k) x| ≤
      ((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) / 2 ^ S := by
  have hpar : F.par = Sp.par := by
    have := hS.par
    rw [hfam, famPrep2_par] at this
    exact this
  have hgens : (sbFam fp Sp).gens = F.rows.map (genT (mkCtx N S B W) cts F.par) := by
    rw [hfam, famPrep2_gens]
  have hmem : genT (mkCtx N S B W) cts F.par (F.rows.getD r' (0, 0, 0, false)) ∈ (sbFam fp Sp).gens := by
    rw [hgens]
    refine List.mem_map_of_mem ?_
    rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem _
  obtain ⟨c1, c2, c3⟩ := contactMax_spec _ _ _ _ _ _ _ _ hS.cm _ hmem
  simp only [mkShp_W, mkShp_g] at c2 c3
  have hl := hlab r' hr'
  have hkinds : kindsOk F.par Sp.groups = true := by rw [hpar]; exact hS.kinds
  have hlenT : (groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par (F.rows.getD r' (0, 0, 0, false)))
      Sp.groups).length = (groupTags Sp.groups).length := length_groupsT _ _ _
  have hdig := fun m => hS.digits m
  simp only [mkShp_W, mk_m] at hdig
  have hsum : Sp.n * (N + 1) * 2 ^ cert.cb < 2 ^ (W - 2) := hS.sum
  have hmain := lin_tm_bound hg hN (g := g) (n := Sp.n) (M := (groupTags Sp.groups).length) hgs
    (groupsT (mkCtx N S B W) (genT (mkCtx N S B W) cts F.par (F.rows.getD r' (0, 0, 0, false))) Sp.groups)
    ((groupTags Sp.groups).map kap) hlenT (by rw [List.length_map])
    (fun m t => MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) t)
      (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((groupTags Sp.groups).getD m ft0)))
    (fun m hm => groupsT_eok hg hcts F.par (F.rows.getD r' (0, 0, 0, false)) hl.1 hl.2.1 hl.2.2 Sp.groups hkinds m hm
      (tmOk_getD _ c1 m (by rw [hlenT]; exact hm)))
    (sbAsc (mkShp W g r) Sp) (by unfold sbAsc; rw [List.length_map, hS.rlen])
    (fun m k => rowP W (N + 1) cert.cb (Sp.rows.getD m []) k)
    (fun m k => rowP_deg hcb _ (hdig m).2 k)
    (by
      intro m hm
      unfold sbAsc
      rw [getD_map' _ _ m [] _ (by rw [hS.rlen]; exact hm), PN.norm_val]
      exact packGo_row (g := g) (n := Sp.n) hcb _ (hdig m).1 (hdig m).2)
    (sbRowN (mkShp W g r) Sp) (by unfold sbRowN sbAsc; rw [List.length_map, List.length_map, hS.rlen])
    (by
      intro m hm
      unfold sbRowN sbAsc
      rw [List.map_map, getD_map' _ _ m [] _ (by rw [hS.rlen]; exact hm)]
      exact rowN_spec (g := g) (n := Sp.n) hcb (by omega) _ (hdig m).1 (hdig m).2 hsum)
    c2 x hx
  refine le_trans (le_of_eq ?_) (le_trans hmain ?_)
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [getD_map' kap _ m ft0 0 (Finset.mem_range.mp hm)]
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast c3

end Direct8.V2
end
end

-- ===================== Direct8.V2.LayoutP =====================
section


/-!
# Version 2: the layout of the scalar blocks of a certificate

`LayB d b Sp F`: the block `Sp` of the certificate is the scalar block `b` of the Lean proof for the half degree
`d`, with the contact family `F`: its kind, the tags of its free rows (`freeL d b`), the rows of the pivot
features of the family, and the partition of its rows. `layOne_spec`: this is what the check `layOne` gives.
-/

namespace Direct8.V2
open Blueprint.Thomson.Finite Blueprint.Thomson Direct8

set_option maxRecDepth 100000

/-- the index of a scalar block -/
def bIdx : ScalarBlockName → ℕ
  | .m0Plus => 0
  | .m0Sign => 1
  | .m0Standard => 2
  | .m1Even => 3
  | .m1Odd => 4
  | .mdetPlus => 5
  | .mdetSign => 6
  | .mdetStandard => 7

/-- **The free features of the scalar blocks are the lists of the table.** -/
theorem freeL_tab (d : ℕ) (hd : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) (b : ScalarBlockName) :
    freeL d b = freeTab d (bIdx b) := by
  rcases hd with rfl | rfl | rfl | rfl
  · cases b
    · exact freeL_6_m0Plus
    · exact freeL_6_m0Sign
    · exact freeL_6_m0Standard
    · exact freeL_6_m1Even
    · exact freeL_6_m1Odd
    · exact freeL_6_mdetPlus
    · exact freeL_6_mdetSign
    · exact freeL_6_mdetStandard
  · cases b
    · exact freeL_7_m0Plus
    · exact freeL_7_m0Sign
    · exact freeL_7_m0Standard
    · exact freeL_7_m1Even
    · exact freeL_7_m1Odd
    · exact freeL_7_mdetPlus
    · exact freeL_7_mdetSign
    · exact freeL_7_mdetStandard
  · cases b
    · exact freeL_8_m0Plus
    · exact freeL_8_m0Sign
    · exact freeL_8_m0Standard
    · exact freeL_8_m1Even
    · exact freeL_8_m1Odd
    · exact freeL_8_mdetPlus
    · exact freeL_8_mdetSign
    · exact freeL_8_mdetStandard
  · cases b
    · exact freeL_9_m0Plus
    · exact freeL_9_m0Sign
    · exact freeL_9_m0Standard
    · exact freeL_9_m1Even
    · exact freeL_9_m1Odd
    · exact freeL_9_mdetPlus
    · exact freeL_9_mdetSign
    · exact freeL_9_mdetStandard

theorem pivB_tab (b : ScalarBlockName) : pivB b = famTab (blockKind (bIdx b)).2.2.2 := by
  cases b <;> rfl

theorem nbeq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

theorem ftEq_iff (a b : Ft) : ftEq a b = true ↔ a = b := by
  obtain ⟨k, i, j, l⟩ := a
  obtain ⟨k', i', j', l'⟩ := b
  show (Nat.beq k k' && Nat.beq i i' && Nat.beq j j' && Nat.beq l l') = true ↔ _
  simp only [Bool.and_eq_true, nbeq_iff, Ft.mk.injEq]
  tauto

theorem ftListEq_iff : ∀ (as bs : List Ft), ftListEq as bs = true ↔ as = bs
  | [], [] => by simp [ftListEq]
  | [], _ :: _ => by simp [ftListEq]
  | _ :: _, [] => by simp [ftListEq]
  | a :: as, b :: bs => by
    show (ftEq a b && ftListEq as bs) = true ↔ _
    rw [Bool.and_eq_true, ftEq_iff, ftListEq_iff as bs]
    simp

theorem beqB_iff (a b : Bool) : beqB a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqB]

theorem natMem_iff (m : ℕ) : ∀ (l : List ℕ), natMem m l = true ↔ m ∈ l
  | [] => by simp [natMem]
  | a :: l => by
    show (Nat.beq a m || natMem m l) = true ↔ _
    rw [Bool.or_eq_true, natMem_iff m l, nbeq_iff, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem coversRange_spec (l : List ℕ) : ∀ (n : ℕ), coversRange l n = true → ∀ i, i < n → i ∈ l
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    have h' : (natMem n l && coversRange l n) = true := h
    rw [Bool.and_eq_true, natMem_iff] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
    · exact coversRange_spec l n h'.2 i h1
    · exact h'.1

/-- a list of length `n` that contains all `i < n` is a permutation of them -/
theorem perm_range_of_covers (l : List ℕ) (n : ℕ) (hlen : l.length = n) (hc : ∀ i, i < n → i ∈ l) :
    l.Perm (List.range n) := by
  have hsub : List.range n ⊆ l := fun i hi => hc i (List.mem_range.mp hi)
  have hsp := List.subperm_of_subset (List.nodup_range (n := n)) hsub
  exact (hsp.perm_of_length_le (by rw [hlen, List.length_range])).symm

/-- The block `Sp` of the certificate is the scalar block `b` of the half degree `d`, with the family `F`. -/
structure LayB (d : ℕ) (b : ScalarBlockName) (Sp : SSpec) (F : Fam2) : Prop where
  wk : Sp.wk = (blockKind (bIdx b)).1
  third : Sp.third = (blockKind (bIdx b)).2.1
  par : Sp.par = (blockKind (bIdx b)).2.2.1
  fam : Sp.fam = (blockKind (bIdx b)).2.2.2
  free : Sp.free.map (fun m => (groupTags Sp.groups).getD m ft0) = freeL d b
  piv : (pivRowsOf Sp F).map (fun m => (groupTags Sp.groups).getD m ft0) = pivB b
  ftags : groupTags F.groups = pivB b
  perm : (Sp.free ++ pivRowsOf Sp F).Perm (List.range (groupTags Sp.groups).length)

theorem layOne_spec (d : ℕ) (hd : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) (b : ScalarBlockName) (Sp : SSpec) (F : Fam2)
    (h : layOne (bIdx b) (freeTab d (bIdx b)) Sp F = true) : LayB d b Sp F := by
  have h' : (Nat.beq Sp.wk (blockKind (bIdx b)).1 && beqB Sp.third (blockKind (bIdx b)).2.1 &&
      beqB Sp.par (blockKind (bIdx b)).2.2.1 && Nat.beq Sp.fam (blockKind (bIdx b)).2.2.2 &&
      ftListEq (tagsAt Sp Sp.free) (freeTab d (bIdx b)) && ftListEq (tagsAt Sp (pivRowsOf Sp F)) (famTab Sp.fam) &&
      ftListEq (groupTags F.groups) (famTab Sp.fam) &&
      Nat.beq (Nat.add Sp.free.length (pivRowsOf Sp F).length) (groupTags Sp.groups).length &&
      coversRange (Sp.free ++ pivRowsOf Sp F) (groupTags Sp.groups).length) = true := h
  simp only [Bool.and_eq_true, nbeq_iff, beqB_iff, ftListEq_iff] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h'
  have hpiv : pivB b = famTab Sp.fam := by rw [pivB_tab, h4]
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · rw [freeL_tab d hd b]; exact h5
  · rw [hpiv]; exact h6
  · rw [hpiv]; exact h7
  · refine perm_range_of_covers _ _ ?_ (coversRange_spec _ _ h9)
    rw [List.length_append]; exact h8

theorem LayB.free_len {d : ℕ} {b : ScalarBlockName} {Sp : SSpec} {F : Fam2} (h : LayB d b Sp F) :
    Sp.free.length = scalarBlockDimension b d := by
  have := congrArg List.length h.free
  rw [List.length_map] at this
  rw [this, dim_eq]

theorem LayB.piv_len {d : ℕ} {b : ScalarBlockName} {Sp : SSpec} {F : Fam2} (h : LayB d b Sp F) :
    (pivRowsOf Sp F).length = (pivB b).length := by
  have := congrArg List.length h.piv
  rwa [List.length_map] at this

end Direct8.V2

end

-- ===================== Direct8.V2.ScalR =====================
section


/-!
# Version 2, stage A: the error of the pivot rows of a scalar block

`pivot_error`: for a scalar block of the Lean proof whose rows in the certificate pass the checks, the rows of
the pivot features of the true matrix `N L` (`X` of `block_features`, with `L` the rows of the free features of
the certificate) differ from the rows of the certificate by at most `phi · cuL_v / 2^(S + S1 + SU)` (in the
units of the data: divided by the scale `kap` of the feature).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

theorem kap_pos (f : Ft) : 0 < kap f := by
  obtain ⟨kind, i, j, k⟩ := f
  unfold kap
  split <;> first
    | exact Nat.pow_pos (by norm_num)
    | exact Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))

/-- the component does not matter for the features of the blocks with one component -/
theorem rawFt_comp (b : ScalarBlockName) (hst : scalarBlockStandard b = false) (f : Ft) (hf : kindB b f.kind = true)
    (c : Bool) : rawFt c f = rawFt false f := by
  obtain ⟨kind, i, j, k⟩ := f
  cases b <;> simp only [kindB, beq_iff_eq, Bool.or_eq_true, scalarBlockStandard] at hf hst <;>
    first
    | (subst hf; rfl)
    | exact absurd hst (by decide)

/-- every triple of contact labels is a permutation of a contact representative -/
theorem contact_labels_perm : ∀ t ∈ contactLabels, ∃ ρ : Fin 5, ∃ σ : Equiv.Perm (Fin 3),
    ∀ i : Fin 3, (![t.1, t.2.1, t.2.2] i : ℕ) = ((contactRepresentative ρ (σ i) : Fin 4) : ℕ) := by
  decide +kernel

theorem contact_point (a : ℝ) (t : ℕ × ℕ × ℕ) (ht : t ∈ contactLabels) :
    ∃ ρ : Fin 5, ∃ σ : Equiv.Perm (Fin 3), ![ctR a t.1, ctR a t.2.1, ctR a t.2.2] = permutedContact a ρ σ := by
  obtain ⟨ρ, σ, h⟩ := contact_labels_perm t ht
  refine ⟨ρ, σ, ?_⟩
  funext i
  simp only [permutedContact, contactTripleEval, Function.comp_apply]
  rw [ctR_eq, ← h i]
  fin_cases i <;> rfl

/-- a sum over all rows as a sum over two lists that partition the rows -/
theorem perm_sum_split (l1 l2 : List ℕ) (M : ℕ) (hp : (l1 ++ l2).Perm (List.range M)) (G : ℕ → ℝ) :
    ∑ m ∈ Finset.range M, G m =
      (∑ i ∈ Finset.range l1.length, G (l1.getD i 0)) + ∑ v ∈ Finset.range l2.length, G (l2.getD v 0) := by
  rw [← list_sum_range G M, ← (hp.map G).sum_eq, List.map_append, List.sum_append]
  congr 1
  · conv_lhs => rw [list_eq_range_getD l1 0, List.map_map, list_sum_range]
    rfl
  · conv_lhs => rw [list_eq_range_getD l2 0, List.map_map, list_sum_range]
    rfl

/-- the polynomials of the rows of a scalar block of the certificate -/
def sP (W hs cb : ℕ) (Sp : SSpec) (m k : ℕ) : Polynomial ℤ := rowP W hs cb (Sp.rows.getD m []) k

/-- the real factor of a scalar block at `x`: the rows of the free features, with their scales -/
def sL (W hs cb S1 : ℕ) (Sp : SSpec) (d : ℕ) (b : ScalarBlockName) (x : ℝ) :
    Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ :=
  fun i k => (kap ((groupTags Sp.groups).getD (Sp.free.getD i.val 0) ft0) : ℝ) *
    evR (sP W hs cb Sp (Sp.free.getD i.val 0) k.val) x / 2 ^ S1

theorem tag_free {d : ℕ} {b : ScalarBlockName} {Sp : SSpec} {F : Fam2} (hL : LayB d b Sp F) (i : ℕ)
    (hi : i < Sp.free.length) :
    (groupTags Sp.groups).getD (Sp.free.getD i 0) ft0 = (freeL d b).getD i ft0 := by
  have h : (Sp.free.map (fun m => (groupTags Sp.groups).getD m ft0)).getD i ft0 = (freeL d b).getD i ft0 := by
    rw [hL.free]
  rw [getD_map' _ _ i 0 ft0 hi] at h
  exact h

theorem tag_piv {d : ℕ} {b : ScalarBlockName} {Sp : SSpec} {F : Fam2} (hL : LayB d b Sp F) (v : ℕ)
    (hv : v < (pivRowsOf Sp F).length) :
    (groupTags Sp.groups).getD ((pivRowsOf Sp F).getD v 0) ft0 = (pivB b).getD v ft0 := by
  have h : ((pivRowsOf Sp F).map (fun m => (groupTags Sp.groups).getD m ft0)).getD v ft0 = (pivB b).getD v ft0 := by
    rw [hL.piv]
  rw [getD_map' _ _ v 0 ft0 hv] at h
  exact h

/-- **The error of the pivot rows of a scalar block.** -/
theorem pivot_error (hg : Good N S B W) (hN : 1 ≤ N) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W)
    (hcbU : cert.cbU + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g + 1) {cts : List TM} {af : ℝ → ℝ}
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (d : ℕ) (hd6 : 6 ≤ d) (b : ScalarBlockName) (Sp : SSpec) (F : Fam2) (fp : List FamP) (hL : LayB d b Sp F)
    (hfam : sbFam fp Sp = famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hphys : physical (af x))
    (X : Matrix (Fin (pivB b).length) (Fin (scalarBlockDimension b d)) ℝ)
    (hX : ∀ (c' : Fin 2), (c' = 0 ∨ scalarBlockStandard b = true) → ∀ (p : Fin 3 → ℝ),
      tvec (sL W (N + 1) cert.cb cert.S1 Sp d b x) (fun i => MvPolynomial.eval p (scalarFeature b (af x) d c' i)) =
        tvec (Matrix.fromRows (sL W (N + 1) cert.cb cert.S1 Sp d b x) X) (rawRow d b (decide (c' = 1)) p))
    (v : Fin (pivB b).length) (k : Fin (scalarBlockDimension b d)) :
    |X v k / (kap ((pivB b).getD v.val ft0) : ℝ) -
        evR (sP W (N + 1) cert.cb Sp ((pivRowsOf Sp F).getD v.val 0) k.val) x / 2 ^ cert.S1| ≤
      ((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) / 2 ^ (S + cert.S1) *
        ((famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F).cuL.getD v.val 0 : ℝ) / 2 ^ cert.SU := by
  have hfok : (famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F).ok = true := by rw [← hfam]; exact hS.fam
  have FS := fam_sem hg hN cert hcbU hgs hcts F hfok
  have htF : groupTags F.groups = pivB b := hL.ftags
  have hnR : F.rows.length = (pivB b).length := by rw [← FS.tlen, htF]
  have hrl := hL.free_len
  have hpl := hL.piv_len
  have hn : Sp.n = scalarBlockDimension b d := by rw [← hS.flen]; exact hL.free_len
  have hS1 : (0 : ℝ) < 2 ^ cert.S1 := by positivity
  -- the error, the values at the contact rows
  let E : ℕ → ℝ := fun m => evR (sP W (N + 1) cert.cb Sp m k.val) x / 2 ^ cert.S1
  let δ : ℕ → ℝ := fun v' => if h : v' < (pivB b).length then
    X ⟨v', h⟩ k / (kap ((pivB b).getD v' ft0) : ℝ) - E ((pivRowsOf Sp F).getD v' 0) else 0
  let ρ : ℕ → ℕ → ℝ := fun r' m => MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
    (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((groupTags Sp.groups).getD m ft0))
  let φ : ℕ → ℝ := fun r' => ∑ m ∈ Finset.range (groupTags Sp.groups).length, (kap ((groupTags Sp.groups).getD m ft0) : ℝ) * ρ r' m * E m
  -- the bound of the values
  have hΦ : ∀ r', r' < F.rows.length →
      |φ r'| ≤ ((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) / 2 ^ (S + cert.S1) := by
    intro r' hr'
    have hc := sblock_contact hg hN cert hcb hgs hcts Sp F fp hfam FS.labels hS r' hr' x hx
    have hk : k.val ∈ Finset.range Sp.n := Finset.mem_range.mpr (by rw [hn]; exact k.isLt)
    have h1 := le_trans (Finset.single_le_sum (f := fun k' => |∑ m ∈ Finset.range (groupTags Sp.groups).length,
        (kap ((groupTags Sp.groups).getD m ft0) : ℝ) *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((groupTags Sp.groups).getD m ft0)) *
          evR (rowP W (N + 1) cert.cb (Sp.rows.getD m []) k') x|) (fun _ _ => abs_nonneg _) hk) hc
    have e : φ r' = (∑ m ∈ Finset.range (groupTags Sp.groups).length, (kap ((groupTags Sp.groups).getD m ft0) : ℝ) *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((groupTags Sp.groups).getD m ft0)) *
          evR (rowP W (N + 1) cert.cb (Sp.rows.getD m []) k.val) x) / 2 ^ cert.S1 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun m _ => by simp only [ρ, E, sP]; ring)
    rw [e, abs_div, abs_of_pos hS1, pow_add, ← div_div]
    exact div_le_div_of_nonneg_right h1 hS1.le
  -- the equations of the contact rows
  have hδ : ∀ r', r' < F.rows.length →
      ∑ v' ∈ Finset.range F.rows.length, famV af F x r' v' * δ v' = -φ r' := by
    intro r' hr'
    obtain ⟨ρ0, σ, hp⟩ := contact_point (af x) _ (FS.labelsMem r' hr')
    have hp' : rowY af (F.rows.getD r' (0, 0, 0, false)) x = permutedContact (af x) ρ0 σ := hp
    -- the transformed features vanish
    have hvan : tvec (Matrix.fromRows (sL W (N + 1) cert.cb cert.S1 Sp d b x) X)
        (fun x' => MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
          (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 (tagR d b x'))) = 0 := by
      by_cases hst : scalarBlockStandard b = true
      · cases hc : (F.rows.getD r' (0, 0, 0, false)).2.2.2
        · have h1 := hX 0 (Or.inl rfl) (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
          rw [hp', block_vanish (af x) hphys d hd6 b _ 0 ρ0 σ] at h1
          rw [← hp'] at h1
          exact h1.symm
        · have h1 := hX 1 (Or.inr hst) (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
          rw [hp', block_vanish (af x) hphys d hd6 b _ 1 ρ0 σ] at h1
          rw [← hp'] at h1
          exact h1.symm
      · have hst' : scalarBlockStandard b = false := by simpa using hst
        have h1 := hX 0 (Or.inl rfl) (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
        rw [hp', block_vanish (af x) hphys d hd6 b _ 0 ρ0 σ] at h1
        rw [← hp'] at h1
        rw [h1]
        congr 1
        funext x'
        simp only [rawRow]
        rw [rawFt_comp b hst' _ (kindB_tagR d b x')]
        rfl
    have hvk := congrFun hvan k
    simp only [tvec, Fintype.sum_sum_type, Pi.zero_apply] at hvk
    have hvk' : (∑ i : Fin (scalarBlockDimension b d), sL W (N + 1) cert.cb cert.S1 Sp d b x i k *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((freeL d b).getD i.val ft0))) +
        ∑ v' : Fin (pivB b).length, X v' k *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((pivB b).getD v'.val ft0)) = 0 := hvk
    -- the value of the certificate, split into free and pivot rows
    have hsplit := perm_sum_split Sp.free (pivRowsOf Sp F) (groupTags Sp.groups).length (hL.perm)
      (fun m => (kap ((groupTags Sp.groups).getD m ft0) : ℝ) * ρ r' m * E m)
    have hfree : ∑ i ∈ Finset.range Sp.free.length,
        (kap ((groupTags Sp.groups).getD (Sp.free.getD i 0) ft0) : ℝ) * ρ r' (Sp.free.getD i 0) * E (Sp.free.getD i 0) =
        ∑ i : Fin (scalarBlockDimension b d), sL W (N + 1) cert.cb cert.S1 Sp d b x i k *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((freeL d b).getD i.val ft0)) := by
      rw [hrl, Finset.sum_range]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : i.val < Sp.free.length := by rw [hrl]; exact i.isLt
      simp only [ρ, E, sL]
      rw [tag_free hL i.val hi]
      ring
    have hpiv : ∑ v' ∈ Finset.range (pivRowsOf Sp F).length,
        (kap ((groupTags Sp.groups).getD ((pivRowsOf Sp F).getD v' 0) ft0) : ℝ) * ρ r' ((pivRowsOf Sp F).getD v' 0) *
          E ((pivRowsOf Sp F).getD v' 0) =
        ∑ v' : Fin (pivB b).length, (kap ((pivB b).getD v'.val ft0) : ℝ) *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((pivB b).getD v'.val ft0)) *
          E ((pivRowsOf Sp F).getD v'.val 0) := by
      rw [hpl, Finset.sum_range]
      refine Finset.sum_congr rfl (fun v' _ => ?_)
      have hv' : v'.val < (pivRowsOf Sp F).length := by rw [hpl]; exact v'.isLt
      simp only [ρ]
      rw [tag_piv hL v'.val hv']
    have hφ : φ r' = (∑ i : Fin (scalarBlockDimension b d), sL W (N + 1) cert.cb cert.S1 Sp d b x i k *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((freeL d b).getD i.val ft0))) +
        ∑ v' : Fin (pivB b).length, (kap ((pivB b).getD v'.val ft0) : ℝ) *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((pivB b).getD v'.val ft0)) *
          E ((pivRowsOf Sp F).getD v'.val 0) := by
      show ∑ m ∈ Finset.range (groupTags Sp.groups).length, (kap ((groupTags Sp.groups).getD m ft0) : ℝ) * ρ r' m * E m = _
      rw [hsplit, hfree, hpiv]
    -- the left-hand side
    have hlhs : ∑ v' ∈ Finset.range F.rows.length, famV af F x r' v' * δ v' =
        (∑ v' : Fin (pivB b).length, X v' k *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((pivB b).getD v'.val ft0))) -
        ∑ v' : Fin (pivB b).length, (kap ((pivB b).getD v'.val ft0) : ℝ) *
          MvPolynomial.eval (rowY af (F.rows.getD r' (0, 0, 0, false)) x)
            (rawFt (F.rows.getD r' (0, 0, 0, false)).2.2.2 ((pivB b).getD v'.val ft0)) *
          E ((pivRowsOf Sp F).getD v'.val 0) := by
      rw [hnR, Finset.sum_range, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun v' _ => ?_)
      have hk0 : ((kap ((pivB b).getD v'.val ft0) : ℕ) : ℝ) ≠ 0 := by
        have := kap_pos ((pivB b).getD v'.val ft0)
        positivity
      simp only [famV, δ, htF, dif_pos v'.isLt]
      field_simp
    rw [hlhs, hφ]
    linarith [hvk']
  have hmain := FS.bound x hx δ φ _ hδ hΦ v.val (by rw [hnR]; exact v.isLt)
  simp only [δ, dif_pos v.isLt] at hmain
  exact hmain

/-- **The factor `L` of a scalar block of the certificate is invertible.** -/
theorem sL_isUnit {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (b : ScalarBlockName) (Sp : SSpec)
    (fp : List FamP) (d : ℕ) (hlen : Sp.free.length = scalarBlockDimension b d)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp) (x : ℝ) (hx : |x| ≤ 1) :
    IsUnit (sL W (N + 1) cert.cb cert.S1 Sp d b x) := by
  have htri := triOk_spec W (N + 1) Sp.rows Sp.free 0 hS.tri
  have hrl := hlen
  have hS1 : (0 : ℝ) < 2 ^ cert.S1 := by positivity
  refine isUnit_lower _ (fun i k hik => ?_) (fun i => ?_)
  · have h1 := (htri i.val (by rw [hrl]; exact i.isLt)).1
    have hk : ¬ k.val < (Sp.rows.getD (Sp.free.getD i.val 0) []).length := by
      rw [h1]; have : i.val < k.val := hik; omega
    simp only [sL, sP, rowP, if_neg hk, evR_zero, mul_zero, zero_div]
  · obtain ⟨h1, h2⟩ := htri i.val (by rw [hrl]; exact i.isLt)
    simp only [Nat.zero_add] at h1 h2
    have hk : i.val < (Sp.rows.getD (Sp.free.getD i.val 0) []).length := by rw [h1]; omega
    have hdig := hS.digits (Sp.free.getD i.val 0)
    simp only [mkShp_W, mk_m] at hdig
    have hmem : (Sp.rows.getD (Sp.free.getD i.val 0) []).getD i.val 0 ∈ Sp.rows.getD (Sp.free.getD i.val 0) [] := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
    have hsum : (N + 1) * 2 ^ cert.cb < 2 ^ W - 1 := by
      have h3 : Sp.n * (N + 1) * 2 ^ cert.cb < 2 ^ (W - 2) := hS.sum
      have h4 := (pow_sub2_lt (W := W) (by omega)).2
      have h5 : (N + 1) * 2 ^ cert.cb ≤ Sp.n * (N + 1) * 2 ^ cert.cb := by
        rw [Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left _ hS.npos
      omega
    have hpos := diagOk_pos (W := W) (n := N + 1) (cb := cert.cb) hcb (by omega) (hdig.2 _ hmem) hsum h2 hx
    have hkap : (0 : ℝ) < (kap ((groupTags Sp.groups).getD (Sp.free.getD i.val 0) ft0) : ℝ) := by
      exact_mod_cast kap_pos _
    simp only [sL, sP, rowP, if_pos hk]
    exact (div_pos (mul_pos hkap hpos) hS1).ne'

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalB =====================
section


/-!
# Version 2, stage B: the rows of a scalar block in two layouts

A row of a scalar block is stored as a residue modulo `2^K` (`K = n G + W`) of the number with the column `k`
in the slots `0 … hs-1` of the block `k` and the column `n-1-k` in the slots `hs … 2hs-1`: the row of the
blocks `two hs n P k = P k + X^hs P (n-1-k)`.

* `resOf_spec`: the residue of a signed number;
* `zrow_spec`: the residue of a row of literals in the two layouts.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

/-! ## Residues of signed numbers -/

theorem PN.norm_pos (a : PN) : a.norm.ng = true → 0 < a.norm.m := by
  unfold PN.norm
  by_cases h : a.n ≤ a.p
  · rw [(ble_true_iff _ _).mpr h]; simp
  · rw [(ble_false_iff _ _).mpr (by omega)]
    intro _
    show 0 < a.n - a.p
    omega

theorem resOf_spec (twoK : ℕ) (a : SN) (hlt : |a.val| < (twoK : ℤ)) (hpos : a.ng = true → 0 < a.m) :
    resOf twoK a < twoK ∧ ((resOf twoK a : ℕ) : ℤ) ≡ a.val [ZMOD (twoK : ℤ)] := by
  obtain ⟨ng, m⟩ := a
  cases ng
  · have h1 : (m : ℤ) < twoK := by simpa [SN.val, abs_of_nonneg] using hlt
    exact ⟨by exact_mod_cast h1, by simp [resOf, SN.val, Int.ModEq.refl]⟩
  · have h0 : 0 < m := hpos rfl
    have h1 : (m : ℤ) < twoK := by
      have : |-(m : ℤ)| < twoK := by simpa [SN.val] using hlt
      rwa [abs_neg, abs_of_nonneg (Int.natCast_nonneg m)] at this
    have h2 : m < twoK := by exact_mod_cast h1
    refine ⟨by show twoK - m < twoK; omega, ?_⟩
    show (((twoK - m : ℕ)) : ℤ) ≡ -(m : ℤ) [ZMOD (twoK : ℤ)]
    rw [Nat.cast_sub h2.le, Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩

/-! ## Rows of literals, descending -/

theorem packSum_down (G : ℕ) : ∀ (bs : List ℕ) (off : ℕ), G * (bs.length - 1) ≤ off →
    packSum G true bs off = ∑ k ∈ Finset.range bs.length, litVal (bs.getD k 0) * 2 ^ (off - G * k)
  | [], _, _ => by simp [packSum]
  | b :: bs, off, h => by
    show litVal b * 2 ^ off + packSum G true bs (off - G) = _
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.mul_zero, Nat.sub_zero]
    rcases Nat.eq_zero_or_pos bs.length with h0 | h0
    · have : bs = [] := List.length_eq_zero_iff.mp h0
      subst this
      simp [packSum]
    · have hle : G ≤ off := by
        simp only [List.length_cons, Nat.add_sub_cancel] at h
        exact le_trans (Nat.le_mul_of_pos_right G h0) h
      have h' : G * (bs.length - 1) ≤ off - G := by
        simp only [List.length_cons, Nat.add_sub_cancel] at h
        have : G * bs.length = G * (bs.length - 1) + G := by
          conv_lhs => rw [show bs.length = (bs.length - 1) + 1 by omega, Nat.mul_succ]
        omega
      rw [packSum_down G bs (off - G) h', add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 2
      rw [Nat.mul_succ]
      omega

/-! ## The two layouts -/

/-- the blocks of the two layouts: the column `k` and, `hs` slots higher, the column `n - 1 - k` -/
def two (hs n : ℕ) (P : ℕ → Polynomial ℤ) (k : ℕ) : Polynomial ℤ := P k + X ^ hs * P (n - 1 - k)

theorem Deg.X_pow_mul {m : ℕ} {P : Polynomial ℤ} (hP : Deg m P) (s : ℕ) : Deg (s + m) (X ^ s * P) := by
  intro i hi
  rw [coeff_X_pow_mul']
  split_ifs with h
  · exact hP _ (by omega)
  · rfl

theorem two_deg {hs n g : ℕ} (hg : 2 * hs ≤ g) {P : ℕ → Polynomial ℤ} (hP : ∀ k, Deg hs (P k)) (k : ℕ) :
    Deg g (two hs n P k) :=
  ((hP k).mono (by omega)).add (((hP (n - 1 - k)).X_pow_mul hs).mono (by omega))

theorem two_coef {hs n : ℕ} {P : ℕ → Polynomial ℤ} (hP : ∀ k, Deg hs (P k)) {Bd : ℕ}
    (hB : ∀ k t, ((P k).coeff t).natAbs ≤ Bd) (k t : ℕ) : ((two hs n P k).coeff t).natAbs ≤ Bd := by
  unfold two
  rw [coeff_add, coeff_X_pow_mul']
  by_cases h : hs ≤ t
  · rw [if_pos h, hP k t h, zero_add]
    exact hB _ _
  · rw [if_neg h, add_zero]
    exact hB _ _

theorem eval_two (W g hs n : ℕ) (P : ℕ → Polynomial ℤ) :
    (flat g n (two hs n P)).eval ((2 : ℤ) ^ W) =
      (∑ k ∈ Finset.range n, (P k).eval ((2 : ℤ) ^ W) * (2 ^ (W * g)) ^ k) +
        (2 ^ W) ^ hs * ∑ k ∈ Finset.range n, (P k).eval ((2 : ℤ) ^ W) * (2 ^ (W * g)) ^ (n - 1 - k) := by
  rw [eval_flat]
  simp only [two, eval_add, eval_mul, eval_pow, eval_X, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  rw [show n - 1 - (n - 1 - k) = k by omega]
  ring

/-- **The residue of a row of literals in the two layouts.** -/
theorem zrow_spec {W g hs cb n : ℕ} (hcb : cb + 2 ≤ W) (hg : 2 * hs ≤ g) (hn : 1 ≤ n) (bs : List ℕ)
    (hlen : bs.length ≤ n) (hok : ∀ b ∈ bs, digitsOk (mkDigC W hs cb) b = true) :
    resOf (2 ^ (W * g * n + W)) (PN.norm (packGo (W * g) true bs (Nat.add (Nat.mul (W * g) (Nat.sub n 1))
        (Nat.mul W hs)) (packGo (W * g) false bs 0 0 0).p (packGo (W * g) false bs 0 0 0).n)) <
      2 ^ (W * g * n + W) ∧
    ((resOf (2 ^ (W * g * n + W)) (PN.norm (packGo (W * g) true bs (Nat.add (Nat.mul (W * g) (Nat.sub n 1))
        (Nat.mul W hs)) (packGo (W * g) false bs 0 0 0).p (packGo (W * g) false bs 0 0 0).n)) : ℕ) : ℤ) ≡
      (flat g n (two hs n (rowP W hs cb bs))).eval (2 ^ W) [ZMOD 2 ^ (W * g * n + W)] := by
  have hW : 1 ≤ W := by omega
  have hdeg : ∀ k, Deg hs (rowP W hs cb bs k) := fun k => rowP_deg hcb bs hok k
  have hco : ∀ k t, ((rowP W hs cb bs k).coeff t).natAbs ≤ 2 ^ cb := by
    intro k t
    unfold rowP
    split_ifs with h
    · have hmem : bs.getD k 0 ∈ bs := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
      exact (litPoly_spec hcb (hok _ hmem)).2.1 t
    · simp
  -- the value
  have hval : (packGo (W * g) true bs (Nat.add (Nat.mul (W * g) (Nat.sub n 1)) (Nat.mul W hs))
      (packGo (W * g) false bs 0 0 0).p (packGo (W * g) false bs 0 0 0).n).val =
      (flat g n (two hs n (rowP W hs cb bs))).eval (2 ^ W) := by
    rw [packGo_val, eval_two]
    have ha : ((packGo (W * g) false bs 0 0 0).p : ℤ) - ((packGo (W * g) false bs 0 0 0).n : ℤ) =
        ∑ k ∈ Finset.range n, (rowP W hs cb bs k).eval ((2 : ℤ) ^ W) * (2 ^ (W * g)) ^ k := by
      have := packGo_row (g := g) (n := n) hcb bs hlen hok
      rw [eval_flat] at this
      exact this
    rw [ha]
    congr 1
    rw [packSum_down _ _ _ (by
      show W * g * (bs.length - 1) ≤ W * g * (n - 1) + W * hs
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)), Finset.mul_sum]
    have hsub : Finset.range bs.length ⊆ Finset.range n :=
      fun k hk => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hlen)
    rw [← Finset.sum_subset hsub (fun k _ hk => by
      have : ¬ k < bs.length := fun h => hk (Finset.mem_range.mpr h)
      simp [rowP, this])]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    have hmem : bs.getD k 0 ∈ bs := by rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
    rw [rowP, if_pos hk', (litPoly_spec hcb (hok _ hmem)).2.2, ← pow_mul, ← pow_mul]
    have e : Nat.add (Nat.mul (W * g) (Nat.sub n 1)) (Nat.mul W hs) - W * g * k = W * hs + W * g * (n - 1 - k) := by
      show W * g * (n - 1) + W * hs - W * g * k = W * hs + W * g * (n - 1 - k)
      have : W * g * (n - 1) = W * g * (n - 1 - k) + W * g * k := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    rw [e, pow_add]
    ring
  -- the bound
  have hbnd : Bnd g n (two hs n (rowP W hs cb bs)) (2 ^ cb) :=
    ⟨fun k _ => two_deg hg hdeg k, fun k _ t => two_coef hdeg hco k t⟩
  have hin := hbnd.inR hW (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have habs := abs_sum_lt hW hin
  rw [(Deg.flat hbnd.deg).eval] at habs
  have hpow : (2 : ℤ) ^ (W * (g * n)) ≤ 2 ^ (W * g * n + W) :=
    pow_le_pow_right₀ (by norm_num) (by rw [Nat.mul_assoc]; omega)
  have h := resOf_spec (2 ^ (W * g * n + W)) (PN.norm (packGo (W * g) true bs
      (Nat.add (Nat.mul (W * g) (Nat.sub n 1)) (Nat.mul W hs)) (packGo (W * g) false bs 0 0 0).p
      (packGo (W * g) false bs 0 0 0).n))
    (by rw [PN.norm_val, hval]; push_cast; exact lt_of_lt_of_le habs hpow) (PN.norm_pos _)
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [PN.norm_val, hval] at h2
  push_cast at h2
  exact h2

/-! ## The split of the two layouts -/

theorem land_low {s a r : ℕ} (ha : a < 2 ^ s) : (a + 2 ^ s * r) &&& (2 ^ s - 1) = a := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem land_high {s a r : ℕ} (ha : a < 2 ^ s) (hr : r < 2 ^ s) :
    (a + 2 ^ s * r) &&& ((2 ^ s - 1) * 2 ^ s) = 2 ^ s * r := by
  have h := land_two_pow_mul_add (W := s) (d := a) (e := 0) ha (Nat.two_pow_pos s) r (2 ^ s - 1)
  rw [Nat.add_comm a, Nat.mul_comm (2 ^ s - 1)]
  rw [Nat.add_zero] at h
  rw [h, land_full hr]
  simp

theorem ones_sum {W : ℕ} (hW : 0 < W) (n : ℕ) : ones W n = ∑ k ∈ Finset.range n, (2 ^ W) ^ k := by
  rw [ones_eq hW]
  have := ofDigits_range (2 ^ W) n (fun _ => 1)
  simp only [one_mul] at this
  rw [← this]
  congr 1
  rw [List.map_const', List.length_range]

/-- the value of a list of blocks -/
theorem cast_ofDigits_blocks (G n : ℕ) (f : ℕ → ℕ) :
    ((Nat.ofDigits (2 ^ G) ((List.range n).map f) : ℕ) : ℤ) = ∑ k ∈ Finset.range n, (f k : ℤ) * (2 ^ G) ^ k := by
  rw [ofDigits_range]
  push_cast
  rfl

/-- **The two layouts of a biased residue**: the masks give the row of the columns and the row of the columns in
the reverse order. -/
theorem split_two {W g hs n : ℕ} (hW : 2 ≤ W) (hg : 2 * hs ≤ g) (hhs : 1 ≤ hs) {φ : ℕ → Polynomial ℤ}
    (hφ : ∀ k, Deg hs (φ k)) {Bd : ℕ} (hB : ∀ k t, ((φ k).coeff t).natAbs ≤ Bd) (hBd : Bd < 2 ^ (W - 1))
    (Xn : ℕ) (hXlt : Xn < 2 ^ (W * g * n + W))
    (hX : (Xn : ℤ) ≡ (flat g n (two hs n φ)).eval (2 ^ W) + ((2 ^ (W - 1) * ones W hs * ones (W * g) n : ℕ) : ℤ) +
      ((2 ^ (W - 1) * ones W hs * ones (W * g) n : ℕ) : ℤ) * 2 ^ (W * hs) [ZMOD 2 ^ (W * g * n + W)]) :
    (unbias (2 ^ (W - 1) * ones W hs * ones (W * g) n) (Xn &&& ((2 ^ (W * hs) - 1) * ones (W * g) n))).val =
        (flat g n φ).eval (2 ^ W) ∧
    (unbias (2 ^ (W - 1) * ones W hs * ones (W * g) n)
        ((Xn &&& (((2 ^ (W * hs) - 1) * ones (W * g) n) <<< (W * hs))) >>> (W * hs))).val =
      (flat g n (fun k => φ (n - 1 - k))).eval (2 ^ W) := by
  have hW1 : 1 ≤ W := by omega
  have hW0 : 0 < W := by omega
  have hG0 : 0 < W * g := Nat.mul_pos hW0 (by omega)
  have hin : ∀ k, InR W (2 ^ (W - 1)) hs (φ k).coeff := fun k => inR_of_natAbs hW1 (fun t _ => hB k t) hBd
  -- the blocks
  have ha : ∀ k, enc W (2 ^ (W - 1)) hs (φ k).coeff < 2 ^ (W * hs) := fun k => enc_lt hW0 (hin k)
  have hac : ∀ k, ((enc W (2 ^ (W - 1)) hs (φ k).coeff : ℕ) : ℤ) =
      (φ k).eval (2 ^ W) + ((2 ^ (W - 1) * ones W hs : ℕ) : ℤ) := by
    intro k
    rw [enc_cast hW0 _ _ _ (fun i hi => ((hin k) i hi).1), (hφ k).eval]
    push_cast; ring
  have h2s : 2 ^ (W * hs) * 2 ^ (W * hs) ≤ 2 ^ (W * g) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))
  have hdig : ∀ d ∈ (List.range n).map (fun k => enc W (2 ^ (W - 1)) hs (φ k).coeff +
      2 ^ (W * hs) * enc W (2 ^ (W - 1)) hs (φ (n - 1 - k)).coeff), d < 2 ^ (W * g) := by
    intro d hd
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd
    have h1 := ha k
    have h2 := ha (n - 1 - k)
    have h3 : 2 ^ (W * hs) * enc W (2 ^ (W - 1)) hs (φ (n - 1 - k)).coeff ≤ 2 ^ (W * hs) * (2 ^ (W * hs) - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : 2 ^ (W * hs) * (2 ^ (W * hs) - 1) + 2 ^ (W * hs) = 2 ^ (W * hs) * 2 ^ (W * hs) := by
      have := Nat.two_pow_pos (W * hs)
      rw [Nat.mul_sub, Nat.mul_one]
      have h5 : 2 ^ (W * hs) ≤ 2 ^ (W * hs) * 2 ^ (W * hs) := Nat.le_mul_of_pos_left _ this
      omega
    omega
  -- the residue is the number with these blocks
  have hD : Xn = Nat.ofDigits (2 ^ (W * g)) ((List.range n).map (fun k => enc W (2 ^ (W - 1)) hs (φ k).coeff +
      2 ^ (W * hs) * enc W (2 ^ (W - 1)) hs (φ (n - 1 - k)).coeff)) := by
    have hlt : Nat.ofDigits (2 ^ (W * g)) ((List.range n).map (fun k => enc W (2 ^ (W - 1)) hs (φ k).coeff +
        2 ^ (W * hs) * enc W (2 ^ (W - 1)) hs (φ (n - 1 - k)).coeff)) < 2 ^ (W * g * n + W) := by
      have := ofDigits_lt_pow hG0 _ hdig
      rw [List.length_map, List.length_range] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    have hval : ((Nat.ofDigits (2 ^ (W * g)) ((List.range n).map (fun k => enc W (2 ^ (W - 1)) hs (φ k).coeff +
        2 ^ (W * hs) * enc W (2 ^ (W - 1)) hs (φ (n - 1 - k)).coeff)) : ℕ) : ℤ) =
        (flat g n (two hs n φ)).eval (2 ^ W) + ((2 ^ (W - 1) * ones W hs * ones (W * g) n : ℕ) : ℤ) +
          ((2 ^ (W - 1) * ones W hs * ones (W * g) n : ℕ) : ℤ) * 2 ^ (W * hs) := by
      rw [cast_ofDigits_blocks, eval_flat, ones_sum hG0]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have h1 := hac k
      have h2 := hac (n - 1 - k)
      push_cast at h1 h2
      rw [h1, h2]
      simp only [two, eval_add, eval_mul, eval_pow, eval_X]
      rw [← pow_mul]
      ring
    have hmod : Xn ≡ Nat.ofDigits (2 ^ (W * g)) ((List.range n).map (fun k => enc W (2 ^ (W - 1)) hs (φ k).coeff +
        2 ^ (W * hs) * enc W (2 ^ (W - 1)) hs (φ (n - 1 - k)).coeff)) [MOD 2 ^ (W * g * n + W)] := by
      apply Int.natCast_modEq_iff.mp
      rw [hval]
      push_cast
      exact hX
    have h3 := hmod
    unfold Nat.ModEq at h3
    rw [Nat.mod_eq_of_lt hXlt, Nat.mod_eq_of_lt hlt] at h3
    exact h3
  have hbias : ((2 ^ (W - 1) * ones W hs * ones (W * g) n : ℕ) : ℤ) =
      ∑ k ∈ Finset.range n, ((2 ^ (W - 1) * ones W hs : ℕ) : ℤ) * (2 ^ (W * g)) ^ k := by
    rw [ones_sum hG0]; push_cast; rw [Finset.mul_sum]
  have hpat : ∀ m : ℕ, m < 2 ^ (W * g) → ∀ d ∈ List.replicate n m, d < 2 ^ (W * g) := by
    intro m hm d hd; rw [List.eq_of_mem_replicate hd]; exact hm
  constructor
  · -- the columns
    have hmask : (2 ^ (W * hs) - 1) * ones (W * g) n =
        Nat.ofDigits (2 ^ (W * g)) (List.replicate n (2 ^ (W * hs) - 1)) := (ofDigits_replicate hG0 n _).symm
    have hm1 : 2 ^ (W * hs) - 1 < 2 ^ (W * g) := by
      have := Nat.two_pow_pos (W * hs)
      have : 2 ^ (W * hs) ≤ 2 ^ (W * hs) * 2 ^ (W * hs) := Nat.le_mul_of_pos_left _ this
      omega
    have hland : Xn &&& ((2 ^ (W * hs) - 1) * ones (W * g) n) =
        Nat.ofDigits (2 ^ (W * g)) ((List.range n).map (fun k => enc W (2 ^ (W - 1)) hs (φ k).coeff)) := by
      rw [hD, hmask, ofDigits_land _ _ hdig (hpat _ hm1), zipWith_replicate_right',
        List.take_of_length_le (by rw [List.length_map, List.length_range]), List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      exact land_low (ha k)
    rw [unbias_val, hland, cast_ofDigits_blocks, hbias, ← Finset.sum_sub_distrib, eval_flat]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hac k]
    ring
  · -- the columns in the reverse order
    have hm2 : (2 ^ (W * hs) - 1) * 2 ^ (W * hs) < 2 ^ (W * g) := by
      have := Nat.two_pow_pos (W * hs)
      have h5 : (2 ^ (W * hs) - 1) * 2 ^ (W * hs) + 2 ^ (W * hs) = 2 ^ (W * hs) * 2 ^ (W * hs) := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : 2 ^ (W * hs) ≤ 2 ^ (W * hs) * 2 ^ (W * hs) := Nat.le_mul_of_pos_left _ this
        omega
      omega
    have hmask : ((2 ^ (W * hs) - 1) * ones (W * g) n) <<< (W * hs) =
        Nat.ofDigits (2 ^ (W * g)) (List.replicate n ((2 ^ (W * hs) - 1) * 2 ^ (W * hs))) := by
      rw [Nat.shiftLeft_eq, ofDigits_replicate hG0]; ring
    have hland : Xn &&& (((2 ^ (W * hs) - 1) * ones (W * g) n) <<< (W * hs)) =
        2 ^ (W * hs) * Nat.ofDigits (2 ^ (W * g)) ((List.range n).map
          (fun k => enc W (2 ^ (W - 1)) hs (φ (n - 1 - k)).coeff)) := by
      rw [hD, hmask, ofDigits_land _ _ hdig (hpat _ hm2), zipWith_replicate_right',
        List.take_of_length_le (by rw [List.length_map, List.length_range]), List.map_map,
        ← ofDigits_map_mul]
      congr 1
      apply List.map_congr_left
      intro k _
      exact land_high (ha k) (ha (n - 1 - k))
    rw [unbias_val, hland, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      cast_ofDigits_blocks, hbias, ← Finset.sum_sub_distrib, eval_flat]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hac (n - 1 - k)]
    ring

/-! ## Products of rows -/

/-- the blocks of a product of two rows: block `m` is `∑_{i + j = m} P i · Q j` -/
def conv2 (n : ℕ) (P Q : ℕ → Polynomial ℤ) (m : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i + j = m then P i * Q j else 0

/-- **The product of two rows is the row of the sums over the antidiagonals.** -/
theorem flat_mul (g n : ℕ) (P Q : ℕ → Polynomial ℤ) :
    flat g n P * flat g n Q = flat g (2 * n - 1) (conv2 n P Q) := by
  unfold flat conv2
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rw [Finset.sum_eq_single (i + j)]
  · rw [if_pos rfl, Nat.mul_add, pow_add]; ring
  · intro m _ hm
    rw [if_neg (fun h => hm h.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem conv2_deg {a b g n : ℕ} (hg : a + b ≤ g + 1) {P Q : ℕ → Polynomial ℤ} (hP : ∀ k, Deg a (P k))
    (hQ : ∀ k, Deg b (Q k)) (m : ℕ) : Deg g (conv2 n P Q m) := by
  unfold conv2
  refine Deg.sum _ _ (fun i _ => Deg.sum _ _ (fun j _ => ?_))
  split_ifs
  · exact ((hP i).mul (hQ j)).mono (by omega)
  · exact Deg.zero g

/-- the sum of the norms of the blocks of a product -/
theorem conv2_nrm {a b g n : ℕ} (hg : a + b ≤ g + 1) {P Q : ℕ → Polynomial ℤ} (hP : ∀ k, Deg a (P k))
    (hQ : ∀ k, Deg b (Q k)) :
    ∑ m ∈ Finset.range (2 * n - 1), nrm g (conv2 n P Q m) ≤
      (∑ i ∈ Finset.range n, nrm a (P i)) * ∑ j ∈ Finset.range n, nrm b (Q j) := by
  have h1 : ∀ m, nrm g (conv2 n P Q m) ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i + j = m then nrm a (P i) * nrm b (Q j) else 0 := by
    intro m
    unfold conv2
    refine le_trans (nrm_sum_le _ _ _) (Finset.sum_le_sum (fun i _ => ?_))
    refine le_trans (nrm_sum_le _ _ _) (Finset.sum_le_sum (fun j _ => ?_))
    split_ifs
    · rw [nrm_eq_of_deg ((hP i).mul (hQ j)) (show a + b - 1 ≤ g by omega)]
      exact nrm_mul_le (hP i) (hQ j)
    · simp [nrm]
  refine le_trans (Finset.sum_le_sum (fun m _ => h1 m)) ?_
  rw [Finset.sum_mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i hi => ?_)
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rw [Finset.sum_eq_single (i + j)]
  · rw [if_pos rfl]
  · intro m _ hm; rw [if_neg (fun h => hm h.symm)]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-! ## The blocks of the directions -/

theorem gathGoR_eq (sh : Shp) (XT XH : ℕ) : ∀ (gath : List (Bool × ℕ)) (dst acc : ℕ),
    gathGoR sh XT XH gath dst acc = gathGo sh XT XH gath dst acc
  | [], _, _ => rfl
  | e :: es, dst, acc => by
    show gathGoR sh XT XH es (Nat.add dst sh.G)
      (Nat.add acc (Nat.shiftLeft (takeR sh (cond e.1 XH XT) e.2) dst)) = _
    rw [gathGoR_eq sh XT XH es]; rfl

theorem gathGo_val (sh : Shp) (XT XH : ℕ) : ∀ (gath : List (Bool × ℕ)) (dst acc : ℕ),
    gathGo sh XT XH gath dst acc = acc + ∑ e ∈ Finset.range gath.length,
      takeR sh (cond (gath.getD e (false, 0)).1 XH XT) (gath.getD e (false, 0)).2 * 2 ^ (dst + sh.G * e)
  | [], _, _ => by simp [gathGo]
  | e :: es, dst, acc => by
    show gathGo sh XT XH es (Nat.add dst sh.G) (Nat.add acc (Nat.shiftLeft (takeR sh (cond e.1 XH XT) e.2) dst)) = _
    rw [gathGo_val sh XT XH es, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, Nat.add_eq]
    have e1 : Nat.shiftLeft (takeR sh (cond e.1 XH XT) e.2) dst = takeR sh (cond e.1 XH XT) e.2 * 2 ^ dst := by
      show (takeR sh (cond e.1 XH XT) e.2) <<< dst = _
      rw [Nat.shiftLeft_eq]
    rw [e1]
    have e2 : ∀ x ∈ Finset.range es.length,
        takeR sh (cond (es.getD x (false, 0)).1 XH XT) (es.getD x (false, 0)).2 * 2 ^ (dst + sh.G + sh.G * x) =
        takeR sh (cond (es.getD x (false, 0)).1 XH XT) (es.getD x (false, 0)).2 * 2 ^ (dst + sh.G * (x + 1)) := by
      intro x _
      congr 2
      ring
    rw [Finset.sum_congr rfl e2]
    ring

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalE =====================
section


/-!
# Version 2, stage B: one evaluation of a scalar block (integers)

* `zrowsOf_spec`: the stored rows of a block;
* `two_lin`: the row of a combination of rows in the two layouts;
* `evX_spec`: for integer scalars `z_m`, the number `X = (∑ Z_m (z_m + 2^63) + c0) mod 2^K` of an evaluation
  splits into `A = ∑ₖ φ̂ₖ Yᵏ` and `R = ∑ₖ φ̂_{n-1-k} Yᵏ` with `φ̂ₖ = ∑ₘ z_m P_mk`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

/-- the stored row of a list of literals -/
def zrow (sh : Shp) (n hs twoK : ℕ) (bs : List ℕ) : ℕ :=
  resOf twoK (PN.norm (packGo sh.G true bs (Nat.add (Nat.mul sh.G (Nat.sub n 1)) (Nat.mul sh.W hs))
    (packGo sh.G false bs 0 0 0).p (packGo sh.G false bs 0 0 0).n))

theorem zrowsOf_spec (sh : Shp) (n hs twoK maskK : ℕ) : ∀ (rows : List (List ℕ)) (nms cus : List ℕ),
    rows.length = nms.length → rows.length = cus.length →
    (zrowsOf sh n hs twoK maskK rows nms cus).rows = rows.map (zrow sh n hs twoK) ∧
    (zrowsOf sh n hs twoK maskK rows nms cus).metas =
      List.zipWith (fun nm cu => Nat.add nm (Nat.shiftLeft cu sh.W)) nms cus ∧
    (zrowsOf sh n hs twoK maskK rows nms cus).sumZ = sumN (zrowsOf sh n hs twoK maskK rows nms cus).rows ∧
    (zrowsOf sh n hs twoK maskK rows nms cus).sumM = sumN (zrowsOf sh n hs twoK maskK rows nms cus).metas
  | [], [], [], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | [], _ :: _, _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | bs :: r, nm :: nms, cu :: cus, h1, h2 => by
    obtain ⟨i1, i2, i3, i4⟩ := zrowsOf_spec sh n hs twoK maskK r nms cus (by simpa using h1) (by simpa using h2)
    have hdef : zrowsOf sh n hs twoK maskK (bs :: r) (nm :: nms) (cu :: cus) =
        ⟨zrow sh n hs twoK bs :: (zrowsOf sh n hs twoK maskK r nms cus).rows,
         Nat.add nm (Nat.shiftLeft cu sh.W) :: (zrowsOf sh n hs twoK maskK r nms cus).metas,
         Nat.add (zrow sh n hs twoK bs) (zrowsOf sh n hs twoK maskK r nms cus).sumZ,
         Nat.add (Nat.add nm (Nat.shiftLeft cu sh.W)) (zrowsOf sh n hs twoK maskK r nms cus).sumM⟩ := rfl
    rw [hdef]
    refine ⟨by simp only [List.map_cons]; rw [i1], by simp only [List.zipWith_cons_cons]; rw [i2], ?_, ?_⟩
    · show Nat.add _ _ = Nat.add _ (sumN _); rw [i3]
    · show Nat.add _ _ = Nat.add _ (sumN _); rw [i4]

theorem sumN_eq : ∀ (L : List ℕ), sumN L = L.sum
  | [] => rfl
  | a :: L => by show Nat.add a (sumN L) = _; rw [sumN_eq L]; simp

/-! ## Combinations of rows in the two layouts -/

theorem two_lin (hs n M : ℕ) (z : ℕ → ℤ) (P : ℕ → ℕ → Polynomial ℤ) (k : ℕ) :
    two hs n (fun k => ∑ m ∈ Finset.range M, C (z m) * P m k) k =
      ∑ m ∈ Finset.range M, C (z m) * two hs n (P m) k := by
  unfold two
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun m _ => by ring)

theorem Deg.lin {hs M : ℕ} (z : ℕ → ℤ) (P : ℕ → Polynomial ℤ) (hP : ∀ m, Deg hs (P m)) :
    Deg hs (∑ m ∈ Finset.range M, C (z m) * P m) :=
  Deg.sum _ _ (fun m _ => (hP m).C_mul _)

/-- the coefficients of a combination: bounded by the combination of the norms -/
theorem natAbs_coeff_lin {hs M : ℕ} (z : ℕ → ℤ) (P : ℕ → Polynomial ℤ) (hP : ∀ m, Deg hs (P m)) (t : ℕ) :
    ((∑ m ∈ Finset.range M, C (z m) * P m).coeff t).natAbs ≤ ∑ m ∈ Finset.range M, (z m).natAbs * nrm hs (P m) := by
  by_cases ht : t < hs
  · refine le_trans (natAbs_coeff_le_nrm _ ht) (le_trans (nrm_sum_le _ _ _) (le_of_eq ?_))
    exact Finset.sum_congr rfl (fun m _ => nrm_C_mul hs (z m) (P m))
  · rw [(Deg.lin z P hP) t (by omega)]; exact Nat.zero_le _

theorem land_mask_modEq (e a : ℕ) : ((a &&& (2 ^ e - 1) : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD 2 ^ e] := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  push_cast
  exact Int.mod_modEq _ _

theorem land_mask_lt (e a : ℕ) : a &&& (2 ^ e - 1) < 2 ^ e := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- the residue of `acc + c0`: the bias and the sum without the offsets `2^63` of the scalars -/
theorem evX_resid (e bA s acc sumZ : ℕ) (V : ℤ)
    (hV : (acc : ℤ) - 9223372036854775808 * (sumZ : ℤ) ≡ V [ZMOD 2 ^ e]) :
    (((acc + ((bA + bA <<< s + (2 ^ e - ((9223372036854775808 * sumZ) &&& (2 ^ e - 1)))) &&& (2 ^ e - 1))) &&&
        (2 ^ e - 1) : ℕ) : ℤ) ≡ V + (bA : ℤ) + (bA : ℤ) * 2 ^ s [ZMOD 2 ^ e] := by
  have hT : (((2 ^ e - ((9223372036854775808 * sumZ) &&& (2 ^ e - 1)) : ℕ)) : ℤ) ≡
      -(9223372036854775808 * (sumZ : ℤ)) [ZMOD 2 ^ e] := by
    rw [Nat.cast_sub (land_mask_lt e _).le]
    have h1 := land_mask_modEq e (9223372036854775808 * sumZ)
    have h2 : (((2 ^ e : ℕ)) : ℤ) ≡ 0 [ZMOD 2 ^ e] := by push_cast; exact Int.emod_self
    have h3 := h2.sub h1
    have e1 : (0 : ℤ) - ((9223372036854775808 * sumZ : ℕ) : ℤ) = -(9223372036854775808 * (sumZ : ℤ)) := by
      push_cast; ring
    rw [e1] at h3
    exact h3
  generalize 2 ^ e - ((9223372036854775808 * sumZ) &&& (2 ^ e - 1)) = T at hT ⊢
  refine (land_mask_modEq e _).trans ?_
  have e2 : ((acc + ((bA + bA <<< s + T) &&& (2 ^ e - 1)) : ℕ) : ℤ) =
      (acc : ℤ) + (((bA + bA <<< s + T) &&& (2 ^ e - 1) : ℕ) : ℤ) := Nat.cast_add _ _
  rw [e2]
  refine ((land_mask_modEq e _).add_left _).trans ?_
  have e3 : (acc : ℤ) + ((bA + bA <<< s + T : ℕ) : ℤ) = ((acc : ℤ) + (bA : ℤ) + (bA : ℤ) * 2 ^ s) + (T : ℤ) := by
    rw [Nat.shiftLeft_eq]; push_cast; ring
  rw [e3]
  refine (hT.add_left _).trans ?_
  have e4 : (acc : ℤ) + (bA : ℤ) + (bA : ℤ) * 2 ^ s + -(9223372036854775808 * (sumZ : ℤ)) =
      ((acc : ℤ) - 9223372036854775808 * (sumZ : ℤ)) + (bA : ℤ) + (bA : ℤ) * 2 ^ s := by ring
  rw [e4]
  exact (hV.add_right _).add_right _

/-- **The number of an evaluation in the two layouts.** `Z` are the stored rows, `z` the integer scalars. -/
theorem evX_spec {W g hs n M : ℕ} (hW : 2 ≤ W) (hg : 2 * hs ≤ g) (hhs : 1 ≤ hs) (P : ℕ → ℕ → Polynomial ℤ)
    (hP : ∀ m k, Deg hs (P m k)) (Z : ℕ → ℕ)
    (hZ : ∀ m, m < M → ((Z m : ℕ) : ℤ) ≡ (flat g n (two hs n (P m))).eval (2 ^ W) [ZMOD 2 ^ (W * g * n + W)])
    (z : ℕ → ℤ) {Bd : ℕ} (hB : ∀ k, ∑ m ∈ Finset.range M, (z m).natAbs * nrm hs (P m k) ≤ Bd) (hBd : Bd < 2 ^ (W - 1))
    (acc sumZ : ℕ) (hacc : (acc : ℤ) = ∑ m ∈ Finset.range M, (Z m : ℤ) * (z m + 9223372036854775808))
    (hsum : sumZ = ∑ m ∈ Finset.range M, Z m) :
    (unbias (2 ^ (W - 1) * ones W hs * ones (W * g) n)
        (((acc + ((2 ^ (W - 1) * ones W hs * ones (W * g) n +
            (2 ^ (W - 1) * ones W hs * ones (W * g) n) <<< (W * hs) +
            (2 ^ (W * g * n + W) - ((9223372036854775808 * sumZ) &&& (2 ^ (W * g * n + W) - 1)))) &&&
          (2 ^ (W * g * n + W) - 1))) &&& (2 ^ (W * g * n + W) - 1)) &&&
          ((2 ^ (W * hs) - 1) * ones (W * g) n))).val =
      (flat g n (fun k => ∑ m ∈ Finset.range M, C (z m) * P m k)).eval (2 ^ W) ∧
    (unbias (2 ^ (W - 1) * ones W hs * ones (W * g) n)
        ((((acc + ((2 ^ (W - 1) * ones W hs * ones (W * g) n +
            (2 ^ (W - 1) * ones W hs * ones (W * g) n) <<< (W * hs) +
            (2 ^ (W * g * n + W) - ((9223372036854775808 * sumZ) &&& (2 ^ (W * g * n + W) - 1)))) &&&
          (2 ^ (W * g * n + W) - 1))) &&& (2 ^ (W * g * n + W) - 1)) &&&
          (((2 ^ (W * hs) - 1) * ones (W * g) n) <<< (W * hs))) >>> (W * hs))).val =
      (flat g n (fun k => ∑ m ∈ Finset.range M, C (z m) * P m (n - 1 - k))).eval (2 ^ W) := by
  have hφ : ∀ k, Deg hs (∑ m ∈ Finset.range M, C (z m) * P m k) := fun k => Deg.lin z _ (fun m => hP m k)
  have hco : ∀ k t, ((∑ m ∈ Finset.range M, C (z m) * P m k).coeff t).natAbs ≤ Bd :=
    fun k t => le_trans (natAbs_coeff_lin z _ (fun m => hP m k) t) (hB k)
  -- the sum of the rows
  have h5 : (acc : ℤ) - 9223372036854775808 * (sumZ : ℤ) = ∑ m ∈ Finset.range M, (Z m : ℤ) * z m := by
    rw [hacc, hsum]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  have h6 : ∑ m ∈ Finset.range M, (Z m : ℤ) * z m ≡
      (flat g n (two hs n (fun k => ∑ m ∈ Finset.range M, C (z m) * P m k))).eval (2 ^ W)
      [ZMOD 2 ^ (W * g * n + W)] := by
    have e : (flat g n (two hs n (fun k => ∑ m ∈ Finset.range M, C (z m) * P m k))).eval ((2 : ℤ) ^ W) =
        ∑ m ∈ Finset.range M, z m * (flat g n (two hs n (P m))).eval ((2 : ℤ) ^ W) := by
      have h7 : flat g n (two hs n (fun k => ∑ m ∈ Finset.range M, C (z m) * P m k)) =
          ∑ m ∈ Finset.range M, C (z m) * flat g n (two hs n (P m)) := by
        rw [flat_sum_mul]
        unfold flat
        exact Finset.sum_congr rfl (fun k _ => by rw [two_lin])
      rw [h7, eval_finsetSum]
      exact Finset.sum_congr rfl (fun m _ => by rw [eval_mul, eval_C])
    rw [e]
    refine Int.ModEq.sum (fun m hm => ?_)
    rw [mul_comm ((Z m : ℕ) : ℤ) (z m)]
    exact (hZ m (Finset.mem_range.mp hm)).mul_left (z m)
  have hXmod := evX_resid (W * g * n + W) (2 ^ (W - 1) * ones W hs * ones (W * g) n) (W * hs) acc sumZ _
    (h5 ▸ h6)
  exact split_two hW hg hhs hφ hco hBd _ (land_mask_lt _ _) hXmod

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalF =====================
section


/-!
# Version 2, stage B: the loops of one evaluation of a scalar block

* `accG_sum`: the loop over the rows of a family with residues of integer generators is
  `∑ Zₘ (zₘ + 2^63)` with `zₘ = start · γ^i η^j κ^k` of the tags;
* the fields of a prepared scalar block (`sblock_*`, by definition);
* `sn_mul3`, `sn_mul2`: the signs of the products of an evaluation.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

theorem accG_sum {g h k : ℕ} {γ η κ : ℤ} (hg : Res g γ) (hh : Res h η) (hk : Res k κ) (st : List ℕ) (stz : List ℤ)
    (hst : ∀ i, Res (st.getD i 0) (stz.getD i 0)) (gs : List Grp) (rows : List ℕ)
    (hlen : rows.length = (groupTags gs).length)
    (hsmall : ∀ m, m < rows.length →
      -9223372036854775808 ≤ tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags gs).getD m ft0) ∧
      tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags gs).getD m ft0) < 9223372036854775808) :
    ((accGR g h k st (nestG gs rows) 0 : ℕ) : ℤ) = ∑ m ∈ Finset.range rows.length, (rows.getD m 0 : ℤ) *
      (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags gs).getD m ft0) + 9223372036854775808) := by
  have hcnt : cntG gs = rows.length := by rw [hlen, length_groupTags]
  have hsm : Small (groupsZ γ η κ stz gs) := by
    rw [groupsZ_tags]
    intro s hs
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hf
    have := hsmall m (by rw [hlen]; exact hm)
    rw [List.getD_eq_getElem _ _ hm] at this
    exact this
  rw [accGR_eq, accG_val hg hh hk st stz hst gs rows 0 hsm (by rw [hcnt]), hcnt, List.take_length]
  simp only [Nat.cast_zero, zero_add]
  unfold wsumZ
  rw [zipWith_sum _ 0 0 rows _ (by rw [groupsZ_tags, List.length_map, hlen])]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [groupsZ_tags, getD_map' _ _ m ft0 0 (by rw [← hlen]; exact Finset.mem_range.mp hm)]

/-! ## The signs of the products -/

theorem sn_mul3 (w : Sc) (A R : SN) :
    (if bxor w.1 (bxor A.ng R.ng) = true then -(((Nat.mul (Nat.mul (Nat.mul A.m w.2) R.m) 2 : ℕ)) : ℤ)
      else (((Nat.mul (Nat.mul (Nat.mul A.m w.2) R.m) 2 : ℕ)) : ℤ)) = 2 * scVal w * A.val * R.val := by
  obtain ⟨wn, wm⟩ := w
  obtain ⟨an, am⟩ := A
  obtain ⟨rn, rm⟩ := R
  cases wn <;> cases an <;> cases rn <;> simp [bxor, scVal, SN.val] <;> ring

theorem sn_mul2 (w : Sc) (A : SN) :
    (if w.1 = true then -(((Nat.mul (Nat.mul A.m w.2) A.m : ℕ)) : ℤ) else (((Nat.mul (Nat.mul A.m w.2) A.m : ℕ)) : ℤ)) =
      scVal w * A.val * A.val := by
  obtain ⟨wn, wm⟩ := w
  obtain ⟨an, am⟩ := A
  cases wn <;> cases an <;>
    simp only [scVal, SN.val, Bool.false_eq_true, if_false, if_true, Nat.mul_eq] <;> push_cast <;> ring

/-! ## The fields of a prepared scalar block -/

/-- the bounds of the errors of the rows of a block -/
def sbCuRow (fp : List FamP) (Sp : SSpec) : List ℕ :=
  (groupTags Sp.groups).map (cuOf (sbFam fp Sp).tags (sbFam fp Sp).cuL)

/-- the stored rows of a block -/
def sbRz (c : Ctx) (sh : Shp) (fp : List FamP) (Sp : SSpec) : RowsZ :=
  zrowsOf sh Sp.n c.m (Nat.pow 2 (Nat.add (Nat.mul sh.G Sp.n) sh.W))
    (Nat.sub (Nat.pow 2 (Nat.add (Nat.mul sh.G Sp.n) sh.W)) 1) Sp.rows (sbRowN sh Sp) (sbCuRow fp Sp)

theorem sblock_grows (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).grows = nestG Sp.groups (sbRz c sh fp Sp).rows := rfl

theorem sblock_nrows (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).nrows = nestG Sp.groups (sbRz c sh fp Sp).metas := rfl

theorem sblock_maskK (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).maskK = 2 ^ (sh.G * Sp.n + sh.W) - 1 := rfl

theorem sblock_c0 (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).c0 =
      (2 ^ (sh.W - 1) * ones sh.W c.m * ones sh.G Sp.n + (2 ^ (sh.W - 1) * ones sh.W c.m * ones sh.G Sp.n) <<< (sh.W * c.m) +
        (2 ^ (sh.G * Sp.n + sh.W) - ((9223372036854775808 * (sbRz c sh fp Sp).sumZ) &&&
          (2 ^ (sh.G * Sp.n + sh.W) - 1)))) &&& (2 ^ (sh.G * Sp.n + sh.W) - 1) := rfl

theorem sblock_maskA (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).maskA = (2 ^ (sh.W * c.m) - 1) * ones sh.G Sp.n := rfl

theorem sblock_maskR (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).maskR = ((2 ^ (sh.W * c.m) - 1) * ones sh.G Sp.n) <<< (sh.W * c.m) := rfl

theorem sblock_shR (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).shR = sh.W * c.m := rfl

theorem sblock_biasA (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).biasA = 2 ^ (sh.W - 1) * ones sh.W c.m * ones sh.G Sp.n := rfl

theorem sblock_cM (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).cM = 9223372036854775808 * (sbRz c sh fp Sp).sumM := rfl

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalG =====================
section


/-!
# Version 2, stage B: one evaluation of a scalar block

`evalV_AR`: for an evaluation whose generators are residues of integers, the two signed numbers of the
evaluation are the rows `A = ∑ₖ φ̂ₖ Yᵏ` and `R = ∑ₖ φ̂_{n-1-k} Yᵏ` of `φ̂ₖ = ∑ₘ zₘ P_mk`, where `zₘ` are the
integer scalars of the raw features and `P_mk` the polynomials of the rows of the certificate.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

variable {N S B W : ℕ}

/-- the two numbers of an evaluation -/
def evA (sh : Shp) (Bk : SB) (v : Sc × GenM × GenM) : SN :=
  unbias Bk.biasA (Nat.land (Nat.land (Nat.add (accGR v.2.1.g v.2.1.h v.2.1.k v.2.1.st Bk.grows 0) Bk.c0) Bk.maskK)
    Bk.maskA)

def evR' (sh : Shp) (Bk : SB) (v : Sc × GenM × GenM) : SN :=
  unbias Bk.biasA (Nat.shiftRight (Nat.land (Nat.land (Nat.add (accGR v.2.1.g v.2.1.h v.2.1.k v.2.1.st Bk.grows 0)
    Bk.c0) Bk.maskK) Bk.maskR) Bk.shR)

theorem addT_evalV (sh : Shp) (Bk : SB) (v : Sc × GenM × GenM) (t : PN) :
    (addT (evalV sh Bk v) t).val = t.val + 2 * scVal v.1 * (evA sh Bk v).val * (evR' sh Bk v).val := by
  show (addS (bxor v.1.1 (bxor (evA sh Bk v).ng (evR' sh Bk v).ng))
    (Nat.mul (Nat.mul (Nat.mul (evA sh Bk v).m v.1.2) (evR' sh Bk v).m) 2) t).val = _
  rw [addS_val, sn_mul3]

theorem addH_evalV (sh : Shp) (Bk : SB) (v : Sc × GenM × GenM) (h : PN) :
    (addH true (evalV sh Bk v) h).val = h.val + scVal v.1 * (evA sh Bk v).val * (evA sh Bk v).val := by
  show (addS v.1.1 (Nat.mul (Nat.mul (evA sh Bk v).m v.1.2) (evA sh Bk v).m) h).val = _
  rw [addS_val, sn_mul2]

theorem bg_false (Rc : ℕ) : boundGen Rc false = ⟨(false, 3 * Rc), (false, 3 * (Rc * Rc)), (false, Rc * (Rc * Rc)),
    ([1, 8 * (Rc * (Rc * Rc)), 54 * Rc, 216 * (Rc * Rc)] : List ℕ).map (fun x => (false, x))⟩ := rfl

theorem bg_true (Rc : ℕ) : boundGen Rc true = ⟨(false, Rc), (false, 2 * Rc), (false, Rc * Rc),
    ([1, 1, 1, 1, 1, 2 * Rc] : List ℕ).map (fun x => (false, x))⟩ := rfl

theorem length_sbZbs (Rc : ℕ) (Sp : SSpec) : (sbZbs Rc Sp).length = (groupTags Sp.groups).length := by
  unfold sbZbs
  rw [List.length_map]
  cases hp : Sp.par
  · rw [bg_false, groupsSc_nonneg, List.length_map]
  · rw [bg_true, groupsSc_nonneg, List.length_map]

/-- **The two numbers of an evaluation.** -/
theorem evalV_AR (hg : Good N S B W) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g)
    (Sp : SSpec) (fp : List FamP) (base : ℕ) (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp)
    (v : Sc × GenM × GenM) (γ η κ : ℤ) (stz : List ℤ)
    (hgγ : Res v.2.1.g γ) (hhη : Res v.2.1.h η) (hkκ : Res v.2.1.k κ)
    (hst : ∀ i, Res (v.2.1.st.getD i 0) (stz.getD i 0))
    (hz : ∀ m, m < (groupTags Sp.groups).length →
      (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)).natAbs ≤ (sbZbs cert.cube Sp).getD m 0) :
    (evA (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) v).val =
      (flat g Sp.n (fun k => ∑ m ∈ Finset.range (groupTags Sp.groups).length,
        C (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)) *
          sP W (N + 1) cert.cb Sp m k)).eval (2 ^ W) ∧
    (evR' (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) v).val =
      (flat g Sp.n (fun k => ∑ m ∈ Finset.range (groupTags Sp.groups).length,
        C (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)) *
          sP W (N + 1) cert.cb Sp m (Sp.n - 1 - k))).eval (2 ^ W) := by
  have hW2 : 2 ≤ W := by omega
  have hM : Sp.rows.length = (groupTags Sp.groups).length := hS.rlen
  have hdig := fun m => hS.digits m
  simp only [mkShp_W, mk_m] at hdig
  -- the stored rows
  have hrnl : (sbRowN (mkShp W g r) Sp).length = Sp.rows.length := by
    unfold sbRowN sbAsc; rw [List.length_map, List.length_map]
  have hcul : (sbCuRow fp Sp).length = Sp.rows.length := by
    unfold sbCuRow; rw [List.length_map, hM]
  obtain ⟨z1, _, z3, _⟩ := zrowsOf_spec (mkShp W g r) Sp.n (N + 1) (2 ^ (W * g * Sp.n + W))
    (2 ^ (W * g * Sp.n + W) - 1) Sp.rows (sbRowN (mkShp W g r) Sp) (sbCuRow fp Sp) hrnl.symm hcul.symm
  have hrzl : (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows.length = (groupTags Sp.groups).length := by
    have : (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows = Sp.rows.map (zrow (mkShp W g r) Sp.n (N + 1)
        (2 ^ (W * g * Sp.n + W))) := z1
    rw [this, List.length_map, hM]
  have hZ : ∀ m, m < (groupTags Sp.groups).length →
      (((sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows.getD m 0 : ℕ) : ℤ) ≡
        (flat g Sp.n (two (N + 1) Sp.n (fun k => sP W (N + 1) cert.cb Sp m k))).eval (2 ^ W)
        [ZMOD 2 ^ (W * g * Sp.n + W)] := by
    intro m hm
    have : (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows = Sp.rows.map (zrow (mkShp W g r) Sp.n (N + 1)
        (2 ^ (W * g * Sp.n + W))) := z1
    rw [this, getD_map' _ _ m [] 0 (by rw [hM]; exact hm)]
    exact (zrow_spec (g := g) (n := Sp.n) hcb hgs hS.npos _ (hdig m).1 (hdig m).2).2
  -- the bound of the scalars
  have hzbl := length_sbZbs cert.cube Sp
  have hzb62 : ∀ m, m < (groupTags Sp.groups).length → (sbZbs cert.cube Sp).getD m 0 < 2 ^ 62 := by
    intro m hm
    have hmem : Nat.blt ((sbZbs cert.cube Sp).getD m 0) (Nat.pow 2 62) ∈ (sbZbs cert.cube Sp).map (fun z => Nat.blt z (Nat.pow 2 62)) := by
      refine List.mem_map_of_mem ?_
      rw [List.getD_eq_getElem _ _ (by rw [hzbl]; exact hm)]; exact List.getElem_mem _
    exact (blt_true_iff _ _).mp (allB_mem _ hS.zb _ hmem)
  have hsmall : ∀ m, m < (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows.length →
      -9223372036854775808 ≤ tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0) ∧
      tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0) < 9223372036854775808 := by
    intro m hm
    rw [hrzl] at hm
    have h1 := hz m hm
    have h2 := hzb62 m hm
    have h3 : ((tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)).natAbs : ℤ) <
        4611686018427387904 := by
      have : (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)).natAbs < 2 ^ 62 :=
        lt_of_le_of_lt h1 h2
      exact_mod_cast this
    rw [Int.natCast_natAbs] at h3
    have := abs_lt.mp h3
    constructor <;> linarith
  have hacc := accG_sum hgγ hhη hkκ v.2.1.st stz hst Sp.groups
    (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows hrzl hsmall
  rw [hrzl] at hacc
  have hsumZ : (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).sumZ =
      ∑ m ∈ Finset.range (groupTags Sp.groups).length, (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows.getD m 0 := by
    have : (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).sumZ = sumN (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows := z3
    rw [this, sumN_eq]
    conv_lhs => rw [list_eq_range_getD (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows 0, list_sum_range, hrzl]
  -- the bound of the coefficients
  have hrowN : ∀ m, m < (groupTags Sp.groups).length → (sbRowN (mkShp W g r) Sp).getD m 0 =
      ∑ k ∈ Finset.range Sp.n, nrm (N + 1) (sP W (N + 1) cert.cb Sp m k) := by
    intro m hm
    unfold sbRowN sbAsc
    rw [List.map_map, getD_map' _ _ m [] _ (by rw [hM]; exact hm)]
    exact rowN_spec (g := g) (n := Sp.n) hcb (by omega) _ (hdig m).1 (hdig m).2 hS.sum
  have hBk : ∀ k, ∑ m ∈ Finset.range (groupTags Sp.groups).length,
      (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)).natAbs *
        nrm (N + 1) (sP W (N + 1) cert.cb Sp m k) ≤ dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) := by
    intro k
    rw [dotN_eq _ _ (by rw [hzbl, hrnl, hM]), hzbl]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hm' := Finset.mem_range.mp hm
    refine Nat.mul_le_mul (hz m hm') ?_
    rw [hrowN m hm']
    by_cases hk : k < Sp.n
    · exact Finset.single_le_sum (f := fun k => nrm (N + 1) (sP W (N + 1) cert.cb Sp m k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
    · have : sP W (N + 1) cert.cb Sp m k = 0 := by
        unfold sP rowP
        rw [if_neg (by have := (hdig m).1; omega)]
      rw [this]; simp [nrm]
  have hBd : dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) < 2 ^ (W - 1) := by
    have h1 : (wBound cert.cube) * (dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) * dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp)) <
        2 ^ (W - 2) := hS.wb
    have h2 := (pow_sub2_lt hW2).1
    rcases Nat.eq_zero_or_pos (dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp)) with h0 | h0
    · rw [h0]; exact Nat.two_pow_pos _
    · have h3 : dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) ≤
          (wBound cert.cube) * (dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) * dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp)) := by
        calc dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) ≤
              dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) * dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) :=
              Nat.le_mul_of_pos_left _ h0
          _ ≤ _ := Nat.le_mul_of_pos_left _ (wBound_pos _)
      omega
  have hmain := evX_spec (W := W) (g := g) (hs := N + 1) (n := Sp.n) (M := (groupTags Sp.groups).length) hW2 hgs
    (by omega) (fun m k => sP W (N + 1) cert.cb Sp m k) (fun m k => rowP_deg hcb _ (hdig m).2 k)
    (fun m => (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows.getD m 0) hZ
    (fun m => tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)) hBk hBd
    (accGR v.2.1.g v.2.1.h v.2.1.k v.2.1.st (nestG Sp.groups (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).rows) 0)
    (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).sumZ hacc hsumZ
  exact hmain

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalH =====================
section


/-!
# Version 2, stage B: the error of one evaluation of a scalar block

The second loop of an evaluation runs over the numbers `(norm of the row) + 2^W (bound of the error of the row)`
with the magnitudes of the scalars. `evalV_er`: the error of the evaluation is `errOf` of the two sums
`∑ |zₘ| · normₘ` and `∑ |zₘ| · cuₘ`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

variable {N S B W : ℕ}

/-- integer generators of an evaluation: the residues of the generators and of the start values, all below
`2^63` in absolute value -/
structure GenZ (ge : GenM) (γ η κ : ℤ) (stz : List ℤ) : Prop where
  g : Res ge.g γ
  h : Res ge.h η
  k : Res ge.k κ
  st : ∀ i, Res (ge.st.getD i 0) (stz.getD i 0)
  len : ge.st.length = stz.length
  bg : |γ| < 9223372036854775808
  bh : |η| < 9223372036854775808
  bk : |κ| < 9223372036854775808
  bst : ∀ z ∈ stz, |z| < 9223372036854775808

theorem mSc_abs {x : ℕ} {z : ℤ} (h : Res x z) (hz : |z| < 9223372036854775808) : Res (mSc x).2 (z.natAbs : ℤ) := by
  have hz' := abs_lt.mp hz
  have hs := h.mSc (le_of_lt hz'.1) hz'.2
  have hm : ((mSc x).2 : ℤ) = (z.natAbs : ℤ) := by
    rcases hx : mSc x with ⟨b, m⟩
    rw [hx] at hs
    cases b
    · have h1 : (m : ℤ) = z := by simpa [scVal] using hs
      rw [← h1]; simp
    · have h1 : -(m : ℤ) = z := by simpa [scVal] using hs
      rw [← h1]; simp
  have hlt : (mSc x).2 < 18446744073709551616 := by
    have h2 : ((mSc x).2 : ℤ) < 9223372036854775808 := by rw [hm, Int.natCast_natAbs]; exact hz
    omega
  have h3 := Res.ofNat hlt
  rwa [hm] at h3

theorem length_absL : ∀ (st : List ℕ), (absL st).length = st.length
  | [] => rfl
  | x :: st => by
    show ((mSc x).2 :: absL st).length = _
    rw [List.length_cons, length_absL st, List.length_cons]

theorem getD_absL : ∀ (st : List ℕ) (i : ℕ), i < st.length → (absL st).getD i 0 = (mSc (st.getD i 0)).2
  | [], _, h => by simp at h
  | x :: st, 0, _ => rfl
  | x :: st, i + 1, h => by
    show ((mSc x).2 :: absL st).getD (i + 1) 0 = _
    rw [List.getD_cons_succ, List.getD_cons_succ]
    exact getD_absL st i (by simpa using h)

theorem GenZ.abs {ge : GenM} {γ η κ : ℤ} {stz : List ℤ} (h : GenZ ge γ η κ stz) :
    GenZ (absGen ge) (γ.natAbs : ℤ) (η.natAbs : ℤ) (κ.natAbs : ℤ) (stz.map (fun z => (z.natAbs : ℤ))) := by
  refine ⟨mSc_abs h.g h.bg, mSc_abs h.h h.bh, mSc_abs h.k h.bk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    show Res ((absL ge.st).getD i 0) _
    by_cases hi : i < ge.st.length
    · have hi' : i < stz.length := by rw [← h.len]; exact hi
      rw [getD_absL ge.st i hi, getD_map' _ _ i 0 0 hi']
      refine mSc_abs (h.st i) (h.bst _ ?_)
      rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _
    · have h1 : (absL ge.st).getD i 0 = 0 := by
        rw [List.getD_eq_default]; rw [length_absL]; omega
      have h2 : (stz.map (fun z => (z.natAbs : ℤ))).getD i 0 = 0 := by
        rw [List.getD_eq_default]; rw [List.length_map, ← h.len]; omega
      rw [h1, h2]
      exact Res.ofNat (by norm_num)
  · show (absL ge.st).length = _
    rw [length_absL, List.length_map]; exact h.len
  · rw [Int.natCast_natAbs, abs_abs]; exact h.bg
  · rw [Int.natCast_natAbs, abs_abs]; exact h.bh
  · rw [Int.natCast_natAbs, abs_abs]; exact h.bk
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    rw [Int.natCast_natAbs, abs_abs]; exact h.bst w hw

theorem tagVal_abs (γ η κ : ℤ) (st : ℕ → ℤ) (f : Ft) :
    tagVal (γ.natAbs : ℤ) (η.natAbs : ℤ) (κ.natAbs : ℤ) (fun kind => ((st kind).natAbs : ℤ)) f =
      ((tagVal γ η κ st f).natAbs : ℤ) := by
  unfold tagVal
  simp only [Int.natCast_natAbs, abs_mul, abs_pow]

theorem getD_map_abs (stz : List ℤ) (i : ℕ) :
    (stz.map (fun z => (z.natAbs : ℤ))).getD i 0 = ((stz.getD i 0).natAbs : ℤ) := by
  by_cases hi : i < stz.length
  · rw [getD_map' _ _ i 0 0 hi]
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), List.getD_eq_default _ _ (by omega)]
    simp

theorem getD_zipWith' {α β γ' : Type} (f : α → β → γ') (d1 : α) (d2 : β) (d3 : γ') : ∀ (l1 : List α) (l2 : List β) (m : ℕ),
    m < l1.length → m < l2.length → (List.zipWith f l1 l2).getD m d3 = f (l1.getD m d1) (l2.getD m d2)
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l1, b :: l2, 0, _, _ => rfl
  | a :: l1, b :: l2, m + 1, h1, h2 => by
    rw [List.zipWith_cons_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_zipWith' f d1 d2 d3 l1 l2 m (by simpa using h1) (by simpa using h2)

/-- **The error of an evaluation.** -/
theorem evalV_er {g r : ℕ} (cert : Cert2) (hW : 2 ≤ W) (Sp : SSpec) (fp : List FamP) (base : ℕ)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp)
    (v : Sc × GenM × GenM) (γ η κ : ℤ) (stz : List ℤ) (hgz : GenZ v.2.1 γ η κ stz) (habs : v.2.2 = absGen v.2.1)
    (hz : ∀ m, m < (groupTags Sp.groups).length →
      (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)).natAbs ≤ (sbZbs cert.cube Sp).getD m 0) :
    (evalV (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) v).er =
      errOf (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) v.1.2
        ((sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp).phi *
          ∑ m ∈ Finset.range (groupTags Sp.groups).length,
            (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)).natAbs *
              (sbCuRow fp Sp).getD m 0)
        (∑ m ∈ Finset.range (groupTags Sp.groups).length,
            (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)).natAbs *
              (sbRowN (mkShp W g r) Sp).getD m 0) := by
  set M := (groupTags Sp.groups).length with hMdef
  set Z : ℕ → ℕ := fun m => (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)).natAbs
    with hZdef
  have hM : Sp.rows.length = M := hS.rlen
  have hrnl : (sbRowN (mkShp W g r) Sp).length = M := by
    unfold sbRowN sbAsc; rw [List.length_map, List.length_map, hM]
  have hcul : (sbCuRow fp Sp).length = M := by
    unfold sbCuRow; rw [List.length_map]
  obtain ⟨_, z2, _, z4⟩ := zrowsOf_spec (mkShp W g r) Sp.n (N + 1) (2 ^ (W * g * Sp.n + W))
    (2 ^ (W * g * Sp.n + W) - 1) Sp.rows (sbRowN (mkShp W g r) Sp) (sbCuRow fp Sp) (by rw [hrnl, hM])
    (by rw [hcul, hM])
  have hmetas : (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas =
      List.zipWith (fun nm cu => Nat.add nm (Nat.shiftLeft cu W)) (sbRowN (mkShp W g r) Sp) (sbCuRow fp Sp) := z2
  have hml : (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas.length = M := by
    rw [hmetas, List.length_zipWith, hrnl, hcul, Nat.min_self]
  have hmeta : ∀ m, m < M → (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas.getD m 0 =
      (sbRowN (mkShp W g r) Sp).getD m 0 + (sbCuRow fp Sp).getD m 0 * 2 ^ W := by
    intro m hm
    rw [hmetas, getD_zipWith' _ 0 0 0 _ _ m (by rw [hrnl]; exact hm) (by rw [hcul]; exact hm)]
    show _ + (sbCuRow fp Sp).getD m 0 <<< W = _
    rw [Nat.shiftLeft_eq]
  -- the bound of the scalars
  have hzbl := length_sbZbs cert.cube Sp
  have hzb62 : ∀ m, m < M → (sbZbs cert.cube Sp).getD m 0 < 2 ^ 62 := by
    intro m hm
    have hmem : Nat.blt ((sbZbs cert.cube Sp).getD m 0) (Nat.pow 2 62) ∈ (sbZbs cert.cube Sp).map (fun z => Nat.blt z (Nat.pow 2 62)) := by
      refine List.mem_map_of_mem ?_
      rw [List.getD_eq_getElem _ _ (by rw [hzbl]; exact hm)]; exact List.getElem_mem _
    exact (blt_true_iff _ _).mp (allB_mem _ hS.zb _ hmem)
  -- the second loop
  have ha := hgz.abs
  have hsmall : ∀ m, m < (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas.length →
      -9223372036854775808 ≤ tagVal (γ.natAbs : ℤ) (η.natAbs : ℤ) (κ.natAbs : ℤ)
        (fun kind => (stz.map (fun z => (z.natAbs : ℤ))).getD kind 0) ((groupTags Sp.groups).getD m ft0) ∧
      tagVal (γ.natAbs : ℤ) (η.natAbs : ℤ) (κ.natAbs : ℤ)
        (fun kind => (stz.map (fun z => (z.natAbs : ℤ))).getD kind 0) ((groupTags Sp.groups).getD m ft0) <
          9223372036854775808 := by
    intro m hm
    rw [hml] at hm
    simp only [getD_map_abs]
    rw [tagVal_abs]
    have h1 := hz m hm
    have h2 := hzb62 m hm
    have h3 : ((Z m : ℕ) : ℤ) < 4611686018427387904 := by
      have : Z m < 2 ^ 62 := lt_of_le_of_lt h1 h2
      exact_mod_cast this
    constructor
    · have : (0 : ℤ) ≤ ((Z m : ℕ) : ℤ) := Int.natCast_nonneg _
      linarith
    · linarith
  have hacc := accG_sum ha.g ha.h ha.k (absGen v.2.1).st (stz.map (fun z => (z.natAbs : ℤ))) ha.st Sp.groups
    (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas hml hsmall
  rw [hml] at hacc
  have hacc' : ((accGR (absGen v.2.1).g (absGen v.2.1).h (absGen v.2.1).k (absGen v.2.1).st
      (nestG Sp.groups (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas) 0 : ℕ) : ℤ) =
      ∑ m ∈ Finset.range M, ((sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas.getD m 0 : ℤ) *
        ((Z m : ℤ) + 9223372036854775808) := by
    rw [hacc]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [getD_map_abs]
    rw [tagVal_abs]
  have hsumM : (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).sumM =
      ∑ m ∈ Finset.range M, (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas.getD m 0 := by
    have : (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).sumM = sumN (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas := z4
    rw [this, sumN_eq]
    conv_lhs => rw [list_eq_range_getD (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas 0, list_sum_range, hml]
  -- the number `N`
  have hNval : Nat.sub (accGR (absGen v.2.1).g (absGen v.2.1).h (absGen v.2.1).k (absGen v.2.1).st
      (nestG Sp.groups (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas) 0)
      (9223372036854775808 * (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).sumM) =
      (∑ m ∈ Finset.range M, Z m * (sbRowN (mkShp W g r) Sp).getD m 0) +
        2 ^ W * ∑ m ∈ Finset.range M, Z m * (sbCuRow fp Sp).getD m 0 := by
    have h1 : ((accGR (absGen v.2.1).g (absGen v.2.1).h (absGen v.2.1).k (absGen v.2.1).st
        (nestG Sp.groups (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).metas) 0 : ℕ) : ℤ) =
        (((∑ m ∈ Finset.range M, Z m * (sbRowN (mkShp W g r) Sp).getD m 0) +
          2 ^ W * ∑ m ∈ Finset.range M, Z m * (sbCuRow fp Sp).getD m 0 +
          9223372036854775808 * (sbRz (mkCtx N S B W) (mkShp W g r) fp Sp).sumM : ℕ) : ℤ) := by
      rw [hacc', hsumM]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [hmeta m (Finset.mem_range.mp hm)]
      push_cast
      ring
    have h2 := Int.ofNat_inj.mp h1
    rw [h2]
    simp only [Nat.sub_eq]
    omega
  have hsN : ∑ m ∈ Finset.range M, Z m * (sbRowN (mkShp W g r) Sp).getD m 0 < 2 ^ W := by
    have h1 : ∑ m ∈ Finset.range M, Z m * (sbRowN (mkShp W g r) Sp).getD m 0 ≤
        dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) := by
      rw [dotN_eq _ _ (by rw [hzbl, hrnl]), hzbl]
      exact Finset.sum_le_sum (fun m hm => Nat.mul_le_mul_right _ (hz m (Finset.mem_range.mp hm)))
    have h2 : (wBound cert.cube) * (dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) * dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp)) <
        2 ^ (W - 2) := hS.wb
    have h3 := (pow_sub2_lt hW).1
    have h4 : 2 ^ (W - 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rcases Nat.eq_zero_or_pos (dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp)) with h0 | h0
    · rw [h0] at h1; have := Nat.two_pow_pos W; omega
    · have h5 : dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) ≤
          (wBound cert.cube) * (dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) * dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp)) := by
        calc dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) ≤
              dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) * dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) :=
              Nat.le_mul_of_pos_left _ h0
          _ ≤ _ := Nat.le_mul_of_pos_left _ (wBound_pos _)
      omega
  show errOf _ v.1.2 (Nat.mul _ (Nat.shiftRight (Nat.sub (accGR v.2.2.g v.2.2.h v.2.2.k v.2.2.st
      (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp).nrows 0)
      (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp).cM) W))
    (Nat.land (Nat.sub (accGR v.2.2.g v.2.2.h v.2.2.k v.2.2.st
      (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp).nrows 0)
      (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp).cM) (2 ^ W - 1)) = _
  rw [habs, sblock_nrows, sblock_cM, hNval]
  have e1 : Nat.shiftRight ((∑ m ∈ Finset.range M, Z m * (sbRowN (mkShp W g r) Sp).getD m 0) +
      2 ^ W * ∑ m ∈ Finset.range M, Z m * (sbCuRow fp Sp).getD m 0) W =
      ∑ m ∈ Finset.range M, Z m * (sbCuRow fp Sp).getD m 0 := by
    show (_ + _) >>> W = _
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt hsN, Nat.zero_add]
  have e2 : Nat.land ((∑ m ∈ Finset.range M, Z m * (sbRowN (mkShp W g r) Sp).getD m 0) +
      2 ^ W * ∑ m ∈ Finset.range M, Z m * (sbCuRow fp Sp).getD m 0) (2 ^ W - 1) =
      ∑ m ∈ Finset.range M, Z m * (sbRowN (mkShp W g r) Sp).getD m 0 := land_low hsN
  rw [e1, e2]
  rfl

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalI =====================
section


/-!
# Version 2, stage B: the products of a scalar block at a point

An evaluation with integer scalars `z` of the rows (`EvZ`) has the transformed features `phiZ z` (polynomials).
`prodGo_val`: the loop over the evaluations of a point sums the weighted products; `prod_poly`: the two sums are
the rows of the polynomials `tPol` (band products) and `hPol` (Hankel products).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

variable {N S B W : ℕ}

/-- the polynomials of the transformed features of an evaluation with the scalars `z` -/
def phiZ (W hs cb : ℕ) (Sp : SSpec) (z : ℕ → ℤ) (k : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (groupTags Sp.groups).length, C (z m) * sP W hs cb Sp m k

/-- an evaluation with the integer scalars `z` of the rows of the block -/
def EvZ (Rc : ℕ) (Sp : SSpec) (v : Sc × GenM × GenM) (z : ℕ → ℤ) : Prop :=
  ∃ (γ η κ : ℤ) (stz : List ℤ), GenZ v.2.1 γ η κ stz ∧ v.2.2 = absGen v.2.1 ∧
    (∀ m, z m = tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)) ∧
    ∀ m, m < (groupTags Sp.groups).length → (z m).natAbs ≤ (sbZbs Rc Sp).getD m 0

/-- the bound of the norm of the transformed features of an evaluation -/
def sNz (sh : Shp) (Sp : SSpec) (z : ℕ → ℤ) : ℕ :=
  ∑ m ∈ Finset.range (groupTags Sp.groups).length, (z m).natAbs * (sbRowN sh Sp).getD m 0

/-- the bound of the error of the pivot rows of an evaluation, without the factor of the block -/
def sCz (fp : List FamP) (Sp : SSpec) (z : ℕ → ℤ) : ℕ :=
  ∑ m ∈ Finset.range (groupTags Sp.groups).length, (z m).natAbs * (sbCuRow fp Sp).getD m 0

theorem sP_deg {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (Sp : SSpec) (fp : List FamP)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp) (m k : ℕ) : Deg (N + 1) (sP W (N + 1) cert.cb Sp m k) := by
  have hdig := hS.digits m
  simp only [mkShp_W, mk_m] at hdig
  exact rowP_deg hcb _ hdig.2 k

theorem phiZ_deg {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (Sp : SSpec) (fp : List FamP)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp) (z : ℕ → ℤ) (k : ℕ) :
    Deg (N + 1) (phiZ W (N + 1) cert.cb Sp z k) :=
  Deg.lin z _ (fun m => sP_deg cert hcb Sp fp hS m k)

theorem sbRowN_spec {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : N + 1 ≤ g) (Sp : SSpec) (fp : List FamP)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp) (m : ℕ) (hm : m < (groupTags Sp.groups).length) :
    (sbRowN (mkShp W g r) Sp).getD m 0 = ∑ k ∈ Finset.range Sp.n, nrm (N + 1) (sP W (N + 1) cert.cb Sp m k) := by
  have hdig := hS.digits m
  simp only [mkShp_W, mk_m] at hdig
  unfold sbRowN sbAsc
  rw [List.map_map, getD_map' _ _ m [] _ (by rw [hS.rlen]; exact hm)]
  exact rowN_spec (g := g) (n := Sp.n) hcb hgs _ hdig.1 hdig.2 hS.sum

theorem phiZ_nrm {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : N + 1 ≤ g) (Sp : SSpec) (fp : List FamP)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp) (z : ℕ → ℤ) :
    ∑ k ∈ Finset.range Sp.n, nrm (N + 1) (phiZ W (N + 1) cert.cb Sp z k) ≤ sNz (mkShp W g r) Sp z := by
  have h1 : ∀ k, nrm (N + 1) (phiZ W (N + 1) cert.cb Sp z k) ≤
      ∑ m ∈ Finset.range (groupTags Sp.groups).length, (z m).natAbs * nrm (N + 1) (sP W (N + 1) cert.cb Sp m k) := by
    intro k
    unfold phiZ
    refine (nrm_sum_le _ _ _).trans (le_of_eq (Finset.sum_congr rfl (fun m _ => ?_)))
    rw [nrm_C_mul]
  calc ∑ k ∈ Finset.range Sp.n, nrm (N + 1) (phiZ W (N + 1) cert.cb Sp z k)
      ≤ ∑ k ∈ Finset.range Sp.n, ∑ m ∈ Finset.range (groupTags Sp.groups).length,
          (z m).natAbs * nrm (N + 1) (sP W (N + 1) cert.cb Sp m k) := Finset.sum_le_sum (fun k _ => h1 k)
    _ = sNz (mkShp W g r) Sp z := by
      rw [Finset.sum_comm]
      unfold sNz
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [sbRowN_spec cert hcb hgs Sp fp hS m (Finset.mem_range.mp hm), Finset.mul_sum]

theorem sNz_le {g r : ℕ} {Rc : ℕ} (Sp : SSpec) (z : ℕ → ℤ)
    (hz : ∀ m, m < (groupTags Sp.groups).length → (z m).natAbs ≤ (sbZbs Rc Sp).getD m 0)
    (hrl : (sbRowN (mkShp W g r) Sp).length = (groupTags Sp.groups).length) :
    sNz (mkShp W g r) Sp z ≤ dotN (sbZbs Rc Sp) (sbRowN (mkShp W g r) Sp) := by
  rw [dotN_eq _ _ (by rw [length_sbZbs, hrl]), length_sbZbs]
  exact Finset.sum_le_sum (fun m hm => Nat.mul_le_mul_right _ (hz m (Finset.mem_range.mp hm)))

/-- **The two numbers and the error of an evaluation with integer scalars.** -/
theorem evalV_Z (hg : Good N S B W) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g)
    (Sp : SSpec) (fp : List FamP) (base : ℕ) (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp)
    (v : Sc × GenM × GenM) (z : ℕ → ℤ) (hv : EvZ cert.cube Sp v z) :
    (evA (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) v).val =
      (flat g Sp.n (phiZ W (N + 1) cert.cb Sp z)).eval (2 ^ W) ∧
    (evR' (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) v).val =
      (flat g Sp.n (fun k => phiZ W (N + 1) cert.cb Sp z (Sp.n - 1 - k))).eval (2 ^ W) ∧
    (evalV (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) v).er =
      errOf (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) v.1.2
        ((sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp).phi * sCz fp Sp z) (sNz (mkShp W g r) Sp z) := by
  obtain ⟨γ, η, κ, stz, hgz, habs, hzt, hzb⟩ := hv
  have hzb' : ∀ m, m < (groupTags Sp.groups).length →
      (tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)).natAbs ≤ (sbZbs cert.cube Sp).getD m 0 := by
    intro m hm; rw [← hzt m]; exact hzb m hm
  have h1 := evalV_AR hg cert hcb hgs Sp fp base hS v γ η κ stz hgz.g hgz.h hgz.k hgz.st hzb'
  have h2 := evalV_er cert (by omega) Sp fp base hS v γ η κ stz hgz habs hzb'
  simp only [← hzt] at h1 h2
  exact ⟨h1.1, h1.2, h2⟩

/-! ## The loop over the evaluations -/

theorem prodGoR_eq (sh : Shp) (B : SB) : ∀ (vs : List (Sc × GenM × GenM)) (t h : PN) (e : ℕ),
    prodGoR sh B vs t h e = prodGo sh B vs t h e
  | [], _, _, _ => rfl
  | v :: vs, t, h, e => by
    show prodGoR sh B vs (addT (evalV sh B v) t) (addH B.hasH (evalV sh B v) h) (Nat.add e (evalV sh B v).er) = _
    rw [prodGoR_eq sh B vs]; rfl

theorem prodGo_val (sh : Shp) (B : SB) : ∀ (vs : List (Sc × GenM × GenM)) (t h : PN) (e : ℕ),
    (prodGo sh B vs t h e).t.val =
      t.val + (vs.map (fun v => 2 * scVal v.1 * (evA sh B v).val * (evR' sh B v).val)).sum ∧
    (B.hasH = true → (prodGo sh B vs t h e).h.val =
      h.val + (vs.map (fun v => scVal v.1 * (evA sh B v).val * (evA sh B v).val)).sum) ∧
    (B.hasH = false → (prodGo sh B vs t h e).h = h) ∧
    (prodGo sh B vs t h e).e = e + (vs.map (fun v => (evalV sh B v).er)).sum
  | [], t, h, e => by simp [prodGo]
  | v :: vs, t, h, e => by
    obtain ⟨i1, i2, i3, i4⟩ := prodGo_val sh B vs (addT (evalV sh B v) t) (addH B.hasH (evalV sh B v) h)
      (Nat.add e (evalV sh B v).er)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (prodGo sh B vs (addT (evalV sh B v) t) (addH B.hasH (evalV sh B v) h)
        (Nat.add e (evalV sh B v).er)).t.val = _
      rw [i1, addT_evalV, List.map_cons, List.sum_cons]; ring
    · intro hH
      show (prodGo sh B vs (addT (evalV sh B v) t) (addH B.hasH (evalV sh B v) h)
        (Nat.add e (evalV sh B v).er)).h.val = _
      rw [i2 hH, hH, addH_evalV, List.map_cons, List.sum_cons]; ring
    · intro hH
      show (prodGo sh B vs (addT (evalV sh B v) t) (addH B.hasH (evalV sh B v) h)
        (Nat.add e (evalV sh B v).er)).h = _
      rw [i3 hH, hH]; rfl
    · show (prodGo sh B vs (addT (evalV sh B v) t) (addH B.hasH (evalV sh B v) h)
        (Nat.add e (evalV sh B v).er)).e = _
      rw [i4, List.map_cons, List.sum_cons]
      show e + (evalV sh B v).er + _ = _
      ring

/-! ## The polynomials of the products -/

/-- the blocks of the band products: `∑ₑ 2 wₑ · (φ̂ₑ ⋆ reversed φ̂ₑ)` -/
def tPol (W hs cb : ℕ) (Sp : SSpec) (L : ℕ) (w : ℕ → ℤ) (z : ℕ → ℕ → ℤ) (m : ℕ) : Polynomial ℤ :=
  ∑ e ∈ Finset.range L, C (2 * w e) *
    conv2 Sp.n (phiZ W hs cb Sp (z e)) (fun k => phiZ W hs cb Sp (z e) (Sp.n - 1 - k)) m

/-- the blocks of the Hankel products: `∑ₑ wₑ · (φ̂ₑ ⋆ φ̂ₑ)` -/
def hPol (W hs cb : ℕ) (Sp : SSpec) (L : ℕ) (w : ℕ → ℤ) (z : ℕ → ℕ → ℤ) (m : ℕ) : Polynomial ℤ :=
  ∑ e ∈ Finset.range L, C (w e) * conv2 Sp.n (phiZ W hs cb Sp (z e)) (phiZ W hs cb Sp (z e)) m

theorem list_map_sum_range {α : Type} (vs : List α) (d : α) (f : α → ℤ) :
    (vs.map f).sum = ∑ e ∈ Finset.range vs.length, f (vs.getD e d) := by
  conv_lhs => rw [list_eq_range_getD vs d, List.map_map, list_sum_range]
  rfl

theorem list_map_sum_range_nat {α : Type} (vs : List α) (d : α) (f : α → ℕ) :
    (vs.map f).sum = ∑ e ∈ Finset.range vs.length, f (vs.getD e d) := by
  conv_lhs => rw [list_eq_range_getD vs d, List.map_map, list_sum_range]
  rfl

/-- **The products of a point as rows of polynomials.** -/
theorem prod_poly (hg : Good N S B W) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g)
    (Sp : SSpec) (fp : List FamP) (base : ℕ) (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp)
    (vs : List (Sc × GenM × GenM)) (w : ℕ → ℤ) (z : ℕ → ℕ → ℤ)
    (hv : ∀ e, e < vs.length → scVal (vs.getD e ((false, 0), ⟨0, 0, 0, []⟩, ⟨0, 0, 0, []⟩)).1 = w e ∧
      EvZ cert.cube Sp (vs.getD e ((false, 0), ⟨0, 0, 0, []⟩, ⟨0, 0, 0, []⟩)) (z e)) :
    (prodGoR (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) vs ⟨0, 0⟩ ⟨0, 0⟩ 0).t.val =
      (flat g (2 * Sp.n - 1) (tPol W (N + 1) cert.cb Sp vs.length w z)).eval (2 ^ W) ∧
    ((sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp).hasH = true →
      (prodGoR (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) vs ⟨0, 0⟩ ⟨0, 0⟩ 0).h.val =
        (flat g (2 * Sp.n - 1) (hPol W (N + 1) cert.cb Sp vs.length w z)).eval (2 ^ W)) ∧
    (prodGoR (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) vs ⟨0, 0⟩ ⟨0, 0⟩ 0).e =
      ∑ e ∈ Finset.range vs.length,
        errOf (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp)
          (vs.getD e ((false, 0), ⟨0, 0, 0, []⟩, ⟨0, 0, 0, []⟩)).1.2
          ((sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp).phi * sCz fp Sp (z e)) (sNz (mkShp W g r) Sp (z e)) := by
  set Bk := sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp with hBk
  set dv : Sc × GenM × GenM := ((false, 0), ⟨0, 0, 0, []⟩, ⟨0, 0, 0, []⟩) with hdv
  obtain ⟨i1, i2, _, i4⟩ := prodGo_val (mkShp W g r) Bk vs ⟨0, 0⟩ ⟨0, 0⟩ 0
  have hZ := fun e (he : e < vs.length) => evalV_Z hg cert hcb hgs Sp fp base hS (vs.getD e dv) (z e) (hv e he).2
  rw [prodGoR_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [i1, list_map_sum_range vs dv]
    show (0 : ℤ) - 0 + _ = _
    rw [sub_zero, zero_add]
    have e1 : ∀ e ∈ Finset.range vs.length,
        2 * scVal (vs.getD e dv).1 * (evA (mkShp W g r) Bk (vs.getD e dv)).val * (evR' (mkShp W g r) Bk (vs.getD e dv)).val =
        (C (2 * w e) * flat g (2 * Sp.n - 1) (conv2 Sp.n (phiZ W (N + 1) cert.cb Sp (z e))
          (fun k => phiZ W (N + 1) cert.cb Sp (z e) (Sp.n - 1 - k)))).eval (2 ^ W) := by
      intro e he
      have he' := Finset.mem_range.mp he
      rw [(hv e he').1, (hZ e he').1, (hZ e he').2.1, ← flat_mul, eval_mul, eval_mul, eval_C]
      ring
    rw [Finset.sum_congr rfl e1, ← eval_finsetSum, flat_sum_mul]
    rfl
  · intro hH
    rw [i2 hH, list_map_sum_range vs dv]
    show (0 : ℤ) - 0 + _ = _
    rw [sub_zero, zero_add]
    have e1 : ∀ e ∈ Finset.range vs.length,
        scVal (vs.getD e dv).1 * (evA (mkShp W g r) Bk (vs.getD e dv)).val * (evA (mkShp W g r) Bk (vs.getD e dv)).val =
        (C (w e) * flat g (2 * Sp.n - 1) (conv2 Sp.n (phiZ W (N + 1) cert.cb Sp (z e))
          (phiZ W (N + 1) cert.cb Sp (z e)))).eval (2 ^ W) := by
      intro e he
      have he' := Finset.mem_range.mp he
      rw [(hv e he').1, (hZ e he').1, ← flat_mul, eval_mul, eval_mul, eval_C]
      ring
    rw [Finset.sum_congr rfl e1, ← eval_finsetSum, flat_sum_mul]
    rfl
  · rw [i4, list_map_sum_range_nat vs dv, Nat.zero_add]
    exact Finset.sum_congr rfl (fun e he => (hZ e (Finset.mem_range.mp he)).2.2)

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalJ =====================
section


/-!
# Version 2, stage B: the blocks of a scalar block at a point

`tPol_bnd`, `hPol_bnd`: degrees and coefficients of the polynomials of the products.
`evalFin_spec`: the local row of the directions of a block and the block of `T₀` are the rounded blocks of the
products (source blocks of the directions), as digits.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Polynomial

variable {N S B W : ℕ}

theorem sblock_gath (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).gath = Sp.gath.map (fun e => (e.1, Nat.mul sh.G e.2)) := rfl

theorem sblock_tsrc (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).tsrc = sh.G * (Sp.n - 1) := rfl

theorem sblock_biasT (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).biasT = biasOf sh.W ((2 * Sp.n - 1) * sh.g) := rfl

theorem sblock_hasH (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).hasH = anyH Sp.gath := rfl

theorem sblock_divE (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).divE = 2 ^ (2 * (c.S + cert.SU) + sh.r) := rfl

theorem sblock_sclE (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).sclE = 2 ^ (c.S + cert.SU) := rfl

theorem sblock_n (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : ℕ) (Sp : SSpec) :
    (sblock c sh cert fp base Sp).n = Sp.n := rfl

theorem anyH_false : ∀ (l : List (Bool × ℕ)), anyH l = false → ∀ e ∈ l, e.1 = false
  | [], _, e, he => by simp at he
  | a :: l, h, e, he => by
    have h' : (a.1 || anyH l) = false := h
    rw [Bool.or_eq_false_iff] at h'
    rcases List.mem_cons.mp he with rfl | h1
    · exact h'.1
    · exact anyH_false l h'.2 e h1

theorem srcOk_spec (lim : ℕ) : ∀ (l : List (Bool × ℕ)), srcOk lim l = true → ∀ e ∈ l, e.2 < lim
  | [], _, e, he => by simp at he
  | a :: l, h, e, he => by
    have h' : (Nat.blt a.2 lim && srcOk lim l) = true := h
    rw [Bool.and_eq_true, blt_true_iff] at h'
    rcases List.mem_cons.mp he with rfl | h1
    · exact h'.1
    · exact srcOk_spec lim l h'.2 e h1

/-! ## Bounds of the products -/

theorem sum_reflect_nrm (hs n : ℕ) (P : ℕ → Polynomial ℤ) :
    ∑ j ∈ Finset.range n, nrm hs (P (n - 1 - j)) = ∑ k ∈ Finset.range n, nrm hs (P k) :=
  Finset.sum_range_reflect (fun k => nrm hs (P k)) n

theorem conv2_coef {a b g n : ℕ} (hg : a + b ≤ g + 1) {P Q : ℕ → Polynomial ℤ} (hP : ∀ k, Deg a (P k))
    (hQ : ∀ k, Deg b (Q k)) (m : ℕ) (hm : m < 2 * n - 1) (t : ℕ) :
    ((conv2 n P Q m).coeff t).natAbs ≤ (∑ i ∈ Finset.range n, nrm a (P i)) * ∑ j ∈ Finset.range n, nrm b (Q j) := by
  by_cases ht : t < g
  · calc ((conv2 n P Q m).coeff t).natAbs ≤ nrm g (conv2 n P Q m) := natAbs_coeff_le_nrm _ ht
      _ ≤ ∑ m' ∈ Finset.range (2 * n - 1), nrm g (conv2 n P Q m') :=
          Finset.single_le_sum (f := fun m' => nrm g (conv2 n P Q m')) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr hm)
      _ ≤ _ := conv2_nrm hg hP hQ
  · rw [conv2_deg hg hP hQ m t (by omega)]
    simp

/-- the bound of the coefficients of the products of a point: `(∑ 2 |w|) · s²` -/
theorem tPol_bnd {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g) (Sp : SSpec)
    (fp : List FamP) (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp) (L : ℕ) (w : ℕ → ℤ) (z : ℕ → ℕ → ℤ)
    (s wb : ℕ) (hs : ∀ e, e < L → sNz (mkShp W g r) Sp (z e) ≤ s)
    (hw : ∑ e ∈ Finset.range L, 2 * (w e).natAbs ≤ wb) :
    Bnd g (2 * Sp.n - 1) (tPol W (N + 1) cert.cb Sp L w z) (wb * (s * s)) ∧
    Bnd g (2 * Sp.n - 1) (hPol W (N + 1) cert.cb Sp L w z) (wb * (s * s)) := by
  have hdeg := fun (zz : ℕ → ℤ) (k : ℕ) => phiZ_deg cert hcb Sp fp hS zz k
  have hnrm := fun (zz : ℕ → ℤ) => phiZ_nrm cert hcb (by omega : N + 1 ≤ g) Sp fp hS zz
  have hg2 : (N + 1) + (N + 1) ≤ g + 1 := by omega
  refine ⟨⟨fun m _ => ?_, fun m hm t => ?_⟩, ⟨fun m _ => ?_, fun m hm t => ?_⟩⟩
  · exact Deg.sum _ _ (fun e _ => (conv2_deg hg2 (hdeg (z e)) (fun k => hdeg (z e) (Sp.n - 1 - k)) m).C_mul _)
  · unfold tPol
    rw [finsetSum_coeff]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ e ∈ Finset.range L, ((C (2 * w e) * conv2 Sp.n (phiZ W (N + 1) cert.cb Sp (z e))
            (fun k => phiZ W (N + 1) cert.cb Sp (z e) (Sp.n - 1 - k)) m).coeff t).natAbs
        ≤ ∑ e ∈ Finset.range L, 2 * (w e).natAbs * (s * s) := by
          refine Finset.sum_le_sum (fun e he => ?_)
          rw [coeff_C_mul, Int.natAbs_mul]
          have h1 := conv2_coef hg2 (hdeg (z e)) (fun k => hdeg (z e) (Sp.n - 1 - k)) m hm t
          rw [sum_reflect_nrm] at h1
          have h2 := (hnrm (z e)).trans (hs e (Finset.mem_range.mp he))
          have h3 : (2 * w e).natAbs = 2 * (w e).natAbs := by rw [Int.natAbs_mul]; rfl
          rw [h3]
          exact Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul h2 h2))
      _ = (∑ e ∈ Finset.range L, 2 * (w e).natAbs) * (s * s) := by rw [Finset.sum_mul]
      _ ≤ wb * (s * s) := Nat.mul_le_mul_right _ hw
  · exact Deg.sum _ _ (fun e _ => (conv2_deg hg2 (hdeg (z e)) (hdeg (z e)) m).C_mul _)
  · unfold hPol
    rw [finsetSum_coeff]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ e ∈ Finset.range L, ((C (w e) * conv2 Sp.n (phiZ W (N + 1) cert.cb Sp (z e))
            (phiZ W (N + 1) cert.cb Sp (z e)) m).coeff t).natAbs
        ≤ ∑ e ∈ Finset.range L, 2 * (w e).natAbs * (s * s) := by
          refine Finset.sum_le_sum (fun e he => ?_)
          rw [coeff_C_mul, Int.natAbs_mul]
          have h1 := conv2_coef hg2 (hdeg (z e)) (hdeg (z e)) m hm t
          have h2 := (hnrm (z e)).trans (hs e (Finset.mem_range.mp he))
          calc (w e).natAbs * _ ≤ (w e).natAbs * (s * s) := Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul h2 h2))
            _ ≤ 2 * (w e).natAbs * (s * s) := by nlinarith [Nat.zero_le ((w e).natAbs * (s * s))]
      _ = (∑ e ∈ Finset.range L, 2 * (w e).natAbs) * (s * s) := by rw [Finset.sum_mul]
      _ ≤ wb * (s * s) := Nat.mul_le_mul_right _ hw

/-! ## The blocks of the directions -/

/-- the polynomial of the source block of the direction `e` of a block -/
def srcPol (Sp : SSpec) (tP hP : ℕ → Polynomial ℤ) (e : ℕ) : Polynomial ℤ :=
  cond (Sp.gath.getD e (false, 0)).1 (hP (Sp.gath.getD e (false, 0)).2) (tP (Sp.gath.getD e (false, 0)).2)

/-- **The local row of a scalar block from the products.** -/
theorem evalFin_spec {g r : ℕ} (cert : Cert2) (hr : r + 1 ≤ W) (Sp : SSpec) (fp : List FamP) (base : ℕ)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp) (pr : Prods) (tP hP : ℕ → Polynomial ℤ) (Bd : ℕ)
    (hBd : Bd < 2 ^ (W - 1))
    (ht : pr.t.val = (flat g (2 * Sp.n - 1) tP).eval (2 ^ W)) (hbt : Bnd g (2 * Sp.n - 1) tP Bd)
    (hh : anyH Sp.gath = true → pr.h.val = (flat g (2 * Sp.n - 1) hP).eval (2 ^ W) ∧ Bnd g (2 * Sp.n - 1) hP Bd) :
    (evalFin (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) pr).1 =
      ∑ e ∈ Finset.range Sp.gath.length,
        enc W (2 ^ (W - 1 - r)) g (fun t => (srcPol Sp tP hP e).coeff t / 2 ^ r) * 2 ^ (W * g * e) ∧
    (evalFin (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) pr).2.1 =
      enc W (2 ^ (W - 1 - r)) g (fun t => (tP (Sp.n - 1)).coeff t / 2 ^ r) ∧
    (evalFin (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) pr).2.2 =
      cdivN pr.e (2 ^ (2 * (S + cert.SU) + r)) + g := by
  have hW1 : 1 ≤ W := by omega
  have hbias : biasOf W ((2 * Sp.n - 1) * g) = biasOf W (g * (2 * Sp.n - 1)) := by rw [Nat.mul_comm]
  have hTk : ∀ k, k < 2 * Sp.n - 1 →
      takeR (mkShp W g r) (biased (biasOf W ((2 * Sp.n - 1) * g)) pr.t) (W * g * k) =
        enc W (2 ^ (W - 1 - r)) g (fun t => (tP k).coeff t / 2 ^ r) := by
    intro k hk
    rw [hbias]
    exact takeR_row hr hbt hBd pr.t ht k hk
  refine ⟨?_, ?_, rfl⟩
  · show gathGoR (mkShp W g r) (biased (biasOf W ((2 * Sp.n - 1) * g)) pr.t)
      (biased (biasOf W ((2 * Sp.n - 1) * g)) pr.h) (Sp.gath.map (fun e => (e.1, Nat.mul (W * g) e.2))) 0 0 = _
    rw [gathGoR_eq, gathGo_val, Nat.zero_add, List.length_map]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have he' := Finset.mem_range.mp he
    rw [getD_map' _ _ e (false, 0) (false, 0) he']
    have hmem : Sp.gath.getD e (false, 0) ∈ Sp.gath := by
      rw [List.getD_eq_getElem _ _ he']; exact List.getElem_mem _
    have hsrc := srcOk_spec _ _ hS.src _ hmem
    simp only [mkShp_G, Nat.zero_add]
    congr 1
    unfold srcPol
    cases hb : (Sp.gath.getD e (false, 0)).1
    · simp only [cond_false]
      exact hTk _ hsrc
    · simp only [cond_true]
      have hany : anyH Sp.gath = true := by
        by_contra hcon
        have := anyH_false _ (by simpa using hcon) _ hmem
        rw [hb] at this; exact absurd this (by decide)
      obtain ⟨h1, h2⟩ := hh hany
      show takeR (mkShp W g r) (biased (biasOf W ((2 * Sp.n - 1) * g)) pr.h) (W * g * (Sp.gath.getD e (false, 0)).2) = _
      rw [hbias]
      exact takeR_row hr h2 hBd pr.h h1 _ hsrc
  · show takeR (mkShp W g r) (biased (biasOf W ((2 * Sp.n - 1) * g)) pr.t) (W * g * (Sp.n - 1)) = _
    exact hTk _ (by have := hS.npos; omega)

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalK =====================
section


/-!
# Version 2, stage B: the value of a scalar block at a point, with its error

`feature_error`: the transformed features of the certificate at an evaluation (rows of the certificate with the
integer scalars) differ from the true transformed features (with the pivot rows `X` of `block_features`) by at
most `phi · sC / 2^(S + S1 + SU)`.
`block_point`: for a symmetric direction `D`, the weighted sum of `φ̂ᵀ D φ̂` over the evaluations differs from
`1536 ·` (the value of the block with the matrix `L D Lᵀ`) by the bound that the checker computes.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

variable {N S B W : ℕ}

theorem pivB_nodup (b : ScalarBlockName) : (pivB b).Nodup := by
  cases b <;> decide

theorem cuOf_getD : ∀ (tags : List Ft) (cuL : List ℕ) (v : ℕ), tags.Nodup → v < tags.length →
    cuOf tags cuL (tags.getD v ft0) = cuL.getD v 0
  | [], _, _, _, h => by simp at h
  | t :: ts, [], v, _, _ => by simp [cuOf]
  | t :: ts, c :: cs, 0, _, _ => by
    show cond (ftEq t t) c (cuOf ts cs t) = c
    rw [(ftEq_iff t t).mpr rfl]; rfl
  | t :: ts, c :: cs, v + 1, hnd, hv => by
    have hv' : v < ts.length := by simpa using hv
    have hmem : ts.getD v ft0 ∈ ts := by rw [List.getD_eq_getElem _ _ hv']; exact List.getElem_mem _
    have hne : ftEq t (ts.getD v ft0) = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [ftEq_iff] at h
      exact (List.nodup_cons.mp hnd).1 (h ▸ hmem)
    show cond (ftEq t (ts.getD v ft0)) c (cuOf ts cs (ts.getD v ft0)) = cs.getD v 0
    rw [hne]
    exact cuOf_getD ts cs v (List.nodup_cons.mp hnd).2 hv'

theorem evR_phiZ (W hs cb : ℕ) (Sp : SSpec) (z : ℕ → ℤ) (k : ℕ) (x : ℝ) :
    evR (phiZ W hs cb Sp z k) x =
      ∑ m ∈ Finset.range (groupTags Sp.groups).length, (z m : ℝ) * evR (sP W hs cb Sp m k) x := by
  unfold phiZ
  rw [evR_sum]
  exact Finset.sum_congr rfl (fun m _ => by rw [evR_mul, evR_C])

theorem list_map_sum_rangeR {α : Type} (vs : List α) (d : α) (f : α → ℝ) :
    (vs.map f).sum = ∑ e ∈ Finset.range vs.length, f (vs.getD e d) := by
  conv_lhs => rw [list_eq_range_getD vs d, List.map_map, list_sum_range]
  rfl

/-- the rows of the pivot features are rows of the block -/
theorem LayB.piv_lt {d : ℕ} {b : ScalarBlockName} {Sp : SSpec} {F : Fam2} (hL : LayB d b Sp F) (v : ℕ)
    (hv : v < (pivRowsOf Sp F).length) : (pivRowsOf Sp F).getD v 0 < (groupTags Sp.groups).length := by
  have hmem : (pivRowsOf Sp F).getD v 0 ∈ Sp.free ++ pivRowsOf Sp F := by
    rw [List.getD_eq_getElem _ _ hv]
    exact List.mem_append_right _ (List.getElem_mem _)
  exact List.mem_range.mp (hL.perm.mem_iff.mp hmem)

/-- **The error of the transformed features of an evaluation.** -/
theorem feature_error (hg : Good N S B W) (hN : 1 ≤ N) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W)
    (hcbU : cert.cbU + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g) {cts : List TM} {af : ℝ → ℝ}
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (d : ℕ) (hd6 : 6 ≤ d) (b : ScalarBlockName) (Sp : SSpec) (F : Fam2) (fp : List FamP) (hL : LayB d b Sp F)
    (hfam : sbFam fp Sp = famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp)
    (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hphys : physical (af y))
    (X : Matrix (Fin (pivB b).length) (Fin (scalarBlockDimension b d)) ℝ)
    (hX : ∀ (c' : Fin 2), (c' = 0 ∨ scalarBlockStandard b = true) → ∀ (p : Fin 3 → ℝ),
      tvec (sL W (N + 1) cert.cb cert.S1 Sp d b y) (fun i => MvPolynomial.eval p (scalarFeature b (af y) d c' i)) =
        tvec (Matrix.fromRows (sL W (N + 1) cert.cb cert.S1 Sp d b y) X) (rawRow d b (decide (c' = 1)) p))
    (pt : Fin 3 → ℝ) (comp : Bool) (zz : ℕ → ℤ)
    (hz : ∀ m, m < (groupTags Sp.groups).length → (zz m : ℝ) = (kap ((groupTags Sp.groups).getD m ft0) : ℝ) *
      MvPolynomial.eval pt (rawFt comp ((groupTags Sp.groups).getD m ft0)))
    (k : Fin (scalarBlockDimension b d)) :
    |tvec (Matrix.fromRows (sL W (N + 1) cert.cb cert.S1 Sp d b y) X) (rawRow d b comp pt) k -
        evR (phiZ W (N + 1) cert.cb Sp zz k.val) y / 2 ^ cert.S1| ≤
      ((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) * (sCz fp Sp zz : ℝ) / 2 ^ (S + cert.S1 + cert.SU) := by
  set M := (groupTags Sp.groups).length with hMdef
  set pr := pivRowsOf Sp F with hprdef
  have hrl := hL.free_len
  have hpl := hL.piv_len
  have hS1 : (0 : ℝ) < 2 ^ cert.S1 := by positivity
  let ρ : ℕ → ℝ := fun m => MvPolynomial.eval pt (rawFt comp ((groupTags Sp.groups).getD m ft0))
  let E : ℕ → ℝ := fun m => evR (sP W (N + 1) cert.cb Sp m k.val) y / 2 ^ cert.S1
  -- the features of the certificate, split into free and pivot rows
  have hhat : evR (phiZ W (N + 1) cert.cb Sp zz k.val) y / 2 ^ cert.S1 =
      ∑ m ∈ Finset.range M, (kap ((groupTags Sp.groups).getD m ft0) : ℝ) * ρ m * E m := by
    rw [evR_phiZ, Finset.sum_div]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [hz m (Finset.mem_range.mp hm)]
    simp only [ρ, E]
    ring
  have hsplit := perm_sum_split Sp.free pr M hL.perm
    (fun m => (kap ((groupTags Sp.groups).getD m ft0) : ℝ) * ρ m * E m)
  have hfree : ∑ i ∈ Finset.range Sp.free.length,
      (kap ((groupTags Sp.groups).getD (Sp.free.getD i 0) ft0) : ℝ) * ρ (Sp.free.getD i 0) * E (Sp.free.getD i 0) =
      ∑ i : Fin (scalarBlockDimension b d), sL W (N + 1) cert.cb cert.S1 Sp d b y i k *
        MvPolynomial.eval pt (rawFt comp ((freeL d b).getD i.val ft0)) := by
    rw [hrl, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi : i.val < Sp.free.length := by rw [hrl]; exact i.isLt
    simp only [ρ, E, sL]
    rw [tag_free hL i.val hi]
    ring
  have hpiv : ∑ v' ∈ Finset.range pr.length,
      (kap ((groupTags Sp.groups).getD (pr.getD v' 0) ft0) : ℝ) * ρ (pr.getD v' 0) * E (pr.getD v' 0) =
      ∑ v' : Fin (pivB b).length, (kap ((pivB b).getD v'.val ft0) : ℝ) *
        MvPolynomial.eval pt (rawFt comp ((pivB b).getD v'.val ft0)) * E (pr.getD v'.val 0) := by
    rw [hpl, Finset.sum_range]
    refine Finset.sum_congr rfl (fun v' _ => ?_)
    have hv' : v'.val < pr.length := by rw [hpl]; exact v'.isLt
    simp only [ρ]
    rw [tag_piv hL v'.val hv']
  -- the true features
  have htrue : tvec (Matrix.fromRows (sL W (N + 1) cert.cb cert.S1 Sp d b y) X) (rawRow d b comp pt) k =
      (∑ i : Fin (scalarBlockDimension b d), sL W (N + 1) cert.cb cert.S1 Sp d b y i k *
        MvPolynomial.eval pt (rawFt comp ((freeL d b).getD i.val ft0))) +
      ∑ v' : Fin (pivB b).length, X v' k * MvPolynomial.eval pt (rawFt comp ((pivB b).getD v'.val ft0)) := by
    simp only [tvec, Fintype.sum_sum_type]
    rfl
  -- the difference
  have hdiff : tvec (Matrix.fromRows (sL W (N + 1) cert.cb cert.S1 Sp d b y) X) (rawRow d b comp pt) k -
      evR (phiZ W (N + 1) cert.cb Sp zz k.val) y / 2 ^ cert.S1 =
      ∑ v' : Fin (pivB b).length, ((kap ((pivB b).getD v'.val ft0) : ℝ) *
        MvPolynomial.eval pt (rawFt comp ((pivB b).getD v'.val ft0))) *
        (X v' k / (kap ((pivB b).getD v'.val ft0) : ℝ) - E (pr.getD v'.val 0)) := by
    rw [htrue, hhat, hsplit, hfree, hpiv, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun v' _ => ?_)
    have hk0 : ((kap ((pivB b).getD v'.val ft0) : ℕ) : ℝ) ≠ 0 := by
      have := kap_pos ((pivB b).getD v'.val ft0)
      positivity
    field_simp
  -- the bound of every term
  have hcuL : (sbFam fp Sp).cuL = (famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F).cuL := by rw [hfam]
  have htagsF : (sbFam fp Sp).tags = pivB b := by rw [hfam, famPrep2_tags]; exact hL.ftags
  have hterm : ∀ v' : Fin (pivB b).length,
      |((kap ((pivB b).getD v'.val ft0) : ℝ) * MvPolynomial.eval pt (rawFt comp ((pivB b).getD v'.val ft0))) *
        (X v' k / (kap ((pivB b).getD v'.val ft0) : ℝ) - E (pr.getD v'.val 0))| ≤
      ((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) / 2 ^ (S + cert.S1 + cert.SU) *
        (((zz (pr.getD v'.val 0)).natAbs : ℝ) * ((sbCuRow fp Sp).getD (pr.getD v'.val 0) 0 : ℝ)) := by
    intro v'
    have hv' : v'.val < pr.length := by rw [hpl]; exact v'.isLt
    have hlt := hL.piv_lt v'.val hv'
    have hpe := pivot_error hg hN cert hcb hcbU (by omega) hcts d hd6 b Sp F fp hL hfam hS y hy hphys X hX v' k
    have hzv : (kap ((pivB b).getD v'.val ft0) : ℝ) * MvPolynomial.eval pt (rawFt comp ((pivB b).getD v'.val ft0)) =
        (zz (pr.getD v'.val 0) : ℝ) := by
      rw [hz _ hlt, tag_piv hL v'.val hv']
    have hcu : (sbCuRow fp Sp).getD (pr.getD v'.val 0) 0 =
        (famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F).cuL.getD v'.val 0 := by
      unfold sbCuRow
      rw [getD_map' _ _ _ ft0 0 hlt, tag_piv hL v'.val hv', htagsF, hcuL]
      exact cuOf_getD _ _ _ (pivB_nodup b) v'.isLt
    rw [abs_mul, hzv, hcu, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h0 : (0 : ℝ) ≤ ((zz (pr.getD v'.val 0)).natAbs : ℝ) := by positivity
    calc ((zz (pr.getD v'.val 0)).natAbs : ℝ) * |X v' k / (kap ((pivB b).getD v'.val ft0) : ℝ) - E (pr.getD v'.val 0)|
        ≤ ((zz (pr.getD v'.val 0)).natAbs : ℝ) *
          (((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) / 2 ^ (S + cert.S1) *
            ((famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F).cuL.getD v'.val 0 : ℝ) / 2 ^ cert.SU) :=
          mul_le_mul_of_nonneg_left hpe h0
      _ = _ := by
        rw [pow_add (2 : ℝ) (S + cert.S1) cert.SU]
        field_simp
  -- the sum
  have hsC : ∑ v' : Fin (pivB b).length, ((zz (pr.getD v'.val 0)).natAbs : ℝ) * ((sbCuRow fp Sp).getD (pr.getD v'.val 0) 0 : ℝ) ≤
      (sCz fp Sp zz : ℝ) := by
    have hs2 := perm_sum_split Sp.free pr M hL.perm
      (fun m => ((zz m).natAbs : ℝ) * ((sbCuRow fp Sp).getD m 0 : ℝ))
    have hnn : (0 : ℝ) ≤ ∑ i ∈ Finset.range Sp.free.length,
        ((zz (Sp.free.getD i 0)).natAbs : ℝ) * ((sbCuRow fp Sp).getD (Sp.free.getD i 0) 0 : ℝ) :=
      Finset.sum_nonneg (fun i _ => by positivity)
    have hcast : (sCz fp Sp zz : ℝ) = ∑ m ∈ Finset.range M, ((zz m).natAbs : ℝ) * ((sbCuRow fp Sp).getD m 0 : ℝ) := by
      unfold sCz; push_cast; rfl
    have hp2 : ∑ v ∈ Finset.range pr.length, ((zz (pr.getD v 0)).natAbs : ℝ) * ((sbCuRow fp Sp).getD (pr.getD v 0) 0 : ℝ) =
        ∑ v' : Fin (pivB b).length, ((zz (pr.getD v'.val 0)).natAbs : ℝ) * ((sbCuRow fp Sp).getD (pr.getD v'.val 0) 0 : ℝ) := by
      rw [hpl, Finset.sum_range]
    rw [hcast, hs2, hp2]
    linarith
  rw [hdiff]
  calc |∑ v' : Fin (pivB b).length, _| ≤ ∑ v' : Fin (pivB b).length, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v' : Fin (pivB b).length, ((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) / 2 ^ (S + cert.S1 + cert.SU) *
          (((zz (pr.getD v'.val 0)).natAbs : ℝ) * ((sbCuRow fp Sp).getD (pr.getD v'.val 0) 0 : ℝ)) :=
        Finset.sum_le_sum (fun v' _ => hterm v')
    _ = ((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) / 2 ^ (S + cert.S1 + cert.SU) *
          ∑ v' : Fin (pivB b).length, ((zz (pr.getD v'.val 0)).natAbs : ℝ) * ((sbCuRow fp Sp).getD (pr.getD v'.val 0) 0 : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ ((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) / 2 ^ (S + cert.S1 + cert.SU) * (sCz fp Sp zz : ℝ) :=
        mul_le_mul_of_nonneg_left hsC (by positivity)
    _ = _ := by ring

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalL =====================
section


/-!
# Version 2, stage B: the directions of the scalar blocks

`dirT n src` (band, source block `src` of the product with the reversed row; `src = n - 1` is `2 I`) and
`dirH n src` (Hankel, source block `src` of the square): symmetric, rows with sums at most 2.
`tPol_evR`, `hPol_evR`: the blocks of the products are `2^(2 S1) ∑ₑ wₑ φ̂ₑᵀ D φ̂ₑ` for these directions.
`block_point`: the value of a block with the matrix `L D Lᵀ` at a point, with the error.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

variable {N S B W : ℕ}

/-- the direction of the source block `src` of the band products -/
def dirT (n src : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => (if i.val + (n - 1) = src + k.val then 1 else 0) + (if k.val + (n - 1) = src + i.val then 1 else 0)

/-- the direction of the source block `src` of the Hankel products -/
def dirH (n src : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i k => if i.val + k.val = src then 1 else 0

theorem dirT_symm (n src : ℕ) : (dirT n src).IsSymm := by
  refine Matrix.IsSymm.ext (fun i k => ?_)
  simp only [dirT]
  ring

theorem dirH_symm (n src : ℕ) : (dirH n src).IsSymm := by
  refine Matrix.IsSymm.ext (fun i k => ?_)
  simp only [dirH, add_comm]

theorem sum_ite_le_one {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (h : ∀ a b, p a → p b → a = b) :
    ∑ k : Fin n, |(if p k then (1 : ℝ) else 0)| ≤ 1 := by
  by_cases hex : ∃ a, p a
  · obtain ⟨a, ha⟩ := hex
    rw [Finset.sum_eq_single a]
    · simp [ha]
    · intro b _ hb
      have : ¬ p b := fun hpb => hb (h b a hpb ha)
      simp [this]
    · intro h1; exact absurd (Finset.mem_univ a) h1
  · have : ∀ k, ¬ p k := fun k hk => hex ⟨k, hk⟩
    simp [this]

theorem dirT_rows (n src : ℕ) (i : Fin n) : ∑ k, |dirT n src i k| ≤ 2 := by
  have h1 : ∑ k : Fin n, |(if i.val + (n - 1) = src + k.val then (1 : ℝ) else 0)| ≤ 1 :=
    sum_ite_le_one (fun k : Fin n => i.val + (n - 1) = src + k.val) (fun a b ha hb => Fin.ext (by omega))
  have h2 : ∑ k : Fin n, |(if k.val + (n - 1) = src + i.val then (1 : ℝ) else 0)| ≤ 1 :=
    sum_ite_le_one (fun k : Fin n => k.val + (n - 1) = src + i.val) (fun a b ha hb => Fin.ext (by omega))
  calc ∑ k, |dirT n src i k| ≤ ∑ k : Fin n, (|(if i.val + (n - 1) = src + k.val then (1 : ℝ) else 0)| +
        |(if k.val + (n - 1) = src + i.val then (1 : ℝ) else 0)|) :=
        Finset.sum_le_sum (fun k _ => abs_add_le _ _)
    _ ≤ 2 := by rw [Finset.sum_add_distrib]; linarith

theorem dirH_rows (n src : ℕ) (i : Fin n) : ∑ k, |dirH n src i k| ≤ 2 := by
  have h1 : ∑ k : Fin n, |(if i.val + k.val = src then (1 : ℝ) else 0)| ≤ 1 :=
    sum_ite_le_one (fun k : Fin n => i.val + k.val = src) (fun a b ha hb => Fin.ext (by omega))
  exact le_trans h1 (by norm_num)

theorem evR_conv2 (n : ℕ) (P Q : ℕ → Polynomial ℤ) (m : ℕ) (x : ℝ) :
    evR (conv2 n P Q m) x =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i + j = m then evR (P i) x * evR (Q j) x else 0 := by
  unfold conv2
  rw [evR_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [evR_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs
  · rw [evR_mul]
  · rw [evR_zero]

theorem quad_dirT (n src : ℕ) (f : ℕ → ℝ) :
    quad (dirT n src) (fun k => f k.val) (fun k => f k.val) =
      2 * ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, if i + (n - 1) = src + k then f i * f k else 0 := by
  have h1 : quad (dirT n src) (fun k => f k.val) (fun k => f k.val) =
      (∑ i : Fin n, ∑ k : Fin n, if i.val + (n - 1) = src + k.val then f i.val * f k.val else 0) +
      ∑ i : Fin n, ∑ k : Fin n, if k.val + (n - 1) = src + i.val then f i.val * f k.val else 0 := by
    simp only [quad, dirT]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> ring
  have h2 : (∑ i : Fin n, ∑ k : Fin n, if k.val + (n - 1) = src + i.val then f i.val * f k.val else 0) =
      ∑ i : Fin n, ∑ k : Fin n, if i.val + (n - 1) = src + k.val then f i.val * f k.val else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
    split_ifs <;> ring
  rw [h1, h2, ← two_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ Finset.range n, if i + (n - 1) = src + k then f i * f k else 0)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun k => if i.val + (n - 1) = src + k then f i.val * f k else 0)]

theorem quad_dirH (n src : ℕ) (f : ℕ → ℝ) :
    quad (dirH n src) (fun k => f k.val) (fun k => f k.val) =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, if i + k = src then f i * f k else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ Finset.range n, if i + k = src then f i * f k else 0)]
  simp only [quad, dirH]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun k => if i.val + k = src then f i.val * f k else 0)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> ring

/-- the band product of a row with its reversal -/
theorem evR_conv2_rev (n : ℕ) (P : ℕ → Polynomial ℤ) (src : ℕ) (x : ℝ) :
    evR (conv2 n P (fun k => P (n - 1 - k)) src) x =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, if i + (n - 1) = src + k then evR (P i) x * evR (P k) x else 0 := by
  rw [evR_conv2]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_range_reflect (fun k => if i + (n - 1) = src + k then evR (P i) x * evR (P k) x else 0) n]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  by_cases h : i + j = src
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem tPol_evR (hs cb S1 : ℕ) (Sp : SSpec) (L : ℕ) (w : ℕ → ℤ) (z : ℕ → ℕ → ℤ) (n : ℕ) (hn : Sp.n = n) (src : ℕ)
    (x : ℝ) :
    evR (tPol W hs cb Sp L w z src) x = 2 ^ (2 * S1) * ∑ e ∈ Finset.range L, (w e : ℝ) *
      quad (dirT n src) (fun k => evR (phiZ W hs cb Sp (z e) k.val) x / 2 ^ S1)
        (fun k => evR (phiZ W hs cb Sp (z e) k.val) x / 2 ^ S1) := by
  subst hn
  unfold tPol
  rw [evR_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [evR_mul, evR_C, evR_conv2_rev, quad_dirT Sp.n src (fun k => evR (phiZ W hs cb Sp (z e) k) x / 2 ^ S1)]
  have hS : (2 : ℝ) ^ (2 * S1) = 2 ^ S1 * 2 ^ S1 := by rw [two_mul, pow_add]
  have h0 : (2 : ℝ) ^ S1 ≠ 0 := by positivity
  rw [hS]
  push_cast
  have e1 : ∀ i ∈ Finset.range Sp.n, ∀ k ∈ Finset.range Sp.n,
      (if i + (Sp.n - 1) = src + k then evR (phiZ W hs cb Sp (z e) i) x / 2 ^ S1 *
          (evR (phiZ W hs cb Sp (z e) k) x / 2 ^ S1) else 0) =
        (if i + (Sp.n - 1) = src + k then evR (phiZ W hs cb Sp (z e) i) x * evR (phiZ W hs cb Sp (z e) k) x else 0) /
          (2 ^ S1 * 2 ^ S1) := by
    intro i _ k _
    split_ifs
    · field_simp
    · simp
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun k hk => e1 i hi k hk))]
  simp only [← Finset.sum_div]
  field_simp

theorem hPol_evR (hs cb S1 : ℕ) (Sp : SSpec) (L : ℕ) (w : ℕ → ℤ) (z : ℕ → ℕ → ℤ) (n : ℕ) (hn : Sp.n = n) (src : ℕ)
    (x : ℝ) :
    evR (hPol W hs cb Sp L w z src) x = 2 ^ (2 * S1) * ∑ e ∈ Finset.range L, (w e : ℝ) *
      quad (dirH n src) (fun k => evR (phiZ W hs cb Sp (z e) k.val) x / 2 ^ S1)
        (fun k => evR (phiZ W hs cb Sp (z e) k.val) x / 2 ^ S1) := by
  subst hn
  unfold hPol
  rw [evR_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [evR_mul, evR_C, evR_conv2, quad_dirH Sp.n src (fun k => evR (phiZ W hs cb Sp (z e) k) x / 2 ^ S1)]
  have hS : (2 : ℝ) ^ (2 * S1) = 2 ^ S1 * 2 ^ S1 := by rw [two_mul, pow_add]
  have h0 : (2 : ℝ) ^ S1 ≠ 0 := by positivity
  rw [hS]
  have e1 : ∀ i ∈ Finset.range Sp.n, ∀ k ∈ Finset.range Sp.n,
      (if i + k = src then evR (phiZ W hs cb Sp (z e) i) x / 2 ^ S1 *
          (evR (phiZ W hs cb Sp (z e) k) x / 2 ^ S1) else 0) =
        (if i + k = src then evR (phiZ W hs cb Sp (z e) i) x * evR (phiZ W hs cb Sp (z e) k) x else 0) /
          (2 ^ S1 * 2 ^ S1) := by
    intro i _ k _
    split_ifs
    · field_simp
    · simp
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun k hk => e1 i hi k hk))]
  simp only [← Finset.sum_div]
  field_simp

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalM =====================
section


/-!
# Version 2, stage B: the value of a scalar block at a point

`block_point`: for a symmetric direction `D` with rows of sums at most 2, the weighted sum of `φ̂ᵀ D φ̂` over the
evaluations of a point differs from `1536 ·` (the value at the point of the block with the matrix `L D Lᵀ`) by
at most `∑ₑ |wₑ| · 2 (2 εₑ sₑ + n εₑ²)`, the bound that the checker computes (`errOf`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

variable {N S B W : ℕ}

/-- **The value of a scalar block at a point, with the error.** -/
theorem block_point (hg : Good N S B W) (hN : 1 ≤ N) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W)
    (hcbU : cert.cbU + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g) {cts : List TM} {af : ℝ → ℝ}
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (d : ℕ) (hd6 : 6 ≤ d) (b : ScalarBlockName) (Sp : SSpec) (F : Fam2) (fp : List FamP) (hL : LayB d b Sp F)
    (hfam : sbFam fp Sp = famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp)
    (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hphys : physical (af y)) (u v t : ℝ)
    (w : ℕ → ℤ) (z : ℕ → ℕ → ℤ)
    (hw : ∀ e, e < (evalsR b u v t).length → (w e : ℝ) = ((evalsR b u v t).getD e (0, ![0, 0, 0], false)).1)
    (hz : ∀ e, e < (evalsR b u v t).length → ∀ m, m < (groupTags Sp.groups).length →
      (z e m : ℝ) = (kap ((groupTags Sp.groups).getD m ft0) : ℝ) *
        MvPolynomial.eval ((evalsR b u v t).getD e (0, ![0, 0, 0], false)).2.1
          (rawFt ((evalsR b u v t).getD e (0, ![0, 0, 0], false)).2.2 ((groupTags Sp.groups).getD m ft0)))
    (D : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) (hDs : D.IsSymm)
    (hDr : ∀ i, ∑ k, |D i k| ≤ 2) :
    |(∑ e ∈ Finset.range (evalsR b u v t).length, (w e : ℝ) *
        quad D (fun k => evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1)
          (fun k => evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1)) -
      1536 * ∑ i, ∑ j, (sL W (N + 1) cert.cb cert.S1 Sp d b y * D *
          (sL W (N + 1) cert.cb cert.S1 Sp d b y).transpose) i j *
        MvPolynomial.eval ![u, v, t] (scalarBilinearKernel b (af y) d i j)| ≤
    ∑ e ∈ Finset.range (evalsR b u v t).length, |(w e : ℝ)| *
      (2 * (2 * (((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) * (sCz fp Sp (z e) : ℝ) /
            2 ^ (S + cert.S1 + cert.SU)) * ((sNz (mkShp W g r) Sp (z e) : ℝ) / 2 ^ cert.S1) +
        (scalarBlockDimension b d : ℝ) * (((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) *
          (sCz fp Sp (z e) : ℝ) / 2 ^ (S + cert.S1 + cert.SU)) ^ 2)) := by
  have hyabs : |y| ≤ 1 := abs_le.mpr hy
  have hn : Sp.n = scalarBlockDimension b d := by rw [← hS.flen]; exact hL.free_len
  obtain ⟨X, hX⟩ := block_features (af y) hphys d b (sL W (N + 1) cert.cb cert.S1 Sp d b y)
  rw [block_value (af y) d b _ D X hX u v t, list_map_sum_rangeR (evalsR b u v t) (0, ![0, 0, 0], false),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e he => ?_))
  have he' := Finset.mem_range.mp he
  rw [← hw e he', ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  set ε : ℝ := ((sbCm (mkCtx N S B W) (mkShp W g r) fp Sp).1 : ℝ) * (sCz fp Sp (z e) : ℝ) /
    2 ^ (S + cert.S1 + cert.SU) with hε
  set s : ℝ := (sNz (mkShp W g r) Sp (z e) : ℝ) / 2 ^ cert.S1 with hs
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hS1 : (0 : ℝ) < 2 ^ cert.S1 := by positivity
  -- the error of the features
  have hfe := fun k => feature_error hg hN cert hcb hcbU hgs hcts d hd6 b Sp F fp hL hfam hS y hy hphys X hX
    ((evalsR b u v t).getD e (0, ![0, 0, 0], false)).2.1 ((evalsR b u v t).getD e (0, ![0, 0, 0], false)).2.2
    (z e) (hz e he') k
  -- the norm of the features of the certificate
  have hsum : ∑ k : Fin (scalarBlockDimension b d), |evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1| ≤ s := by
    have h1 : ∀ k : Fin (scalarBlockDimension b d), |evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1| ≤
        (nrm (N + 1) (phiZ W (N + 1) cert.cb Sp (z e) k.val) : ℝ) / 2 ^ cert.S1 := by
      intro k
      rw [abs_div, abs_of_pos hS1]
      exact div_le_div_of_nonneg_right (abs_evR_le (phiZ_deg cert hcb Sp fp hS (z e) k.val) hyabs) hS1.le
    have h2 : ∑ k : Fin (scalarBlockDimension b d), (nrm (N + 1) (phiZ W (N + 1) cert.cb Sp (z e) k.val) : ℝ) ≤
        (sNz (mkShp W g r) Sp (z e) : ℝ) := by
      have h3 := phiZ_nrm cert hcb (by omega : N + 1 ≤ g) Sp fp hS (z e)
      rw [hn] at h3
      rw [Fin.sum_univ_eq_sum_range (fun k => (nrm (N + 1) (phiZ W (N + 1) cert.cb Sp (z e) k) : ℝ))]
      exact_mod_cast h3
    calc ∑ k : Fin (scalarBlockDimension b d), |evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1|
        ≤ ∑ k : Fin (scalarBlockDimension b d), (nrm (N + 1) (phiZ W (N + 1) cert.cb Sp (z e) k.val) : ℝ) / 2 ^ cert.S1 :=
          Finset.sum_le_sum (fun k _ => h1 k)
      _ = (∑ k : Fin (scalarBlockDimension b d), (nrm (N + 1) (phiZ W (N + 1) cert.cb Sp (z e) k.val) : ℝ)) / 2 ^ cert.S1 := by
          rw [Finset.sum_div]
      _ ≤ s := div_le_div_of_nonneg_right h2 hS1.le
  rw [abs_sub_comm]
  have hq := quad_error D hDs hDr
    (tvec (Matrix.fromRows (sL W (N + 1) cert.cb cert.S1 Sp d b y) X)
      (rawRow d b ((evalsR b u v t).getD e (0, ![0, 0, 0], false)).2.2 ((evalsR b u v t).getD e (0, ![0, 0, 0], false)).2.1))
    (tvec (Matrix.fromRows (sL W (N + 1) cert.cb cert.S1 Sp d b y) X)
      (rawRow d b ((evalsR b u v t).getD e (0, ![0, 0, 0], false)).2.2 ((evalsR b u v t).getD e (0, ![0, 0, 0], false)).2.1))
    (fun k => evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1)
    (fun k => evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1)
    ε ε s s hε0 hε0 hfe hfe hsum hsum
  calc _ ≤ 2 * (ε * s + ε * s + (scalarBlockDimension b d : ℝ) * ε * ε) := hq
    _ = _ := by ring

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalN =====================
section


/-!
# Version 2, stage B: the integer scalars of the raw features at a point

For a point `Y / 8` with integer `Y`: the scaled values `kap f · (raw feature f at the point)` are the products
`start · γ^i η^j κ^k` of integer generators (`tagVal_inv`, `tagVal_par`), which are the generators that the
checker computes modulo `2^64`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

/-- the integer start values of the invariant families at the point `Y / 8`, for the two components -/
def stInv (Y0 Y1 Y2 : ℤ) (c : Bool) : List ℤ :=
  [1, (Y0 - Y1) * (Y0 - Y2) * (Y1 - Y2),
   if c then 27 * (Y1 - Y2) else 9 * (3 * Y0 - (Y0 + Y1 + Y2)),
   if c then 9 * ((Y1 - Y2) * (3 * Y1 + 3 * Y2 - 2 * (Y0 + Y1 + Y2)))
   else 3 * ((3 * Y0 - (Y0 + Y1 + Y2)) * (3 * Y0 - (Y0 + Y1 + Y2))) -
     ((3 * Y0 - (Y0 + Y1 + Y2)) * (3 * Y0 - (Y0 + Y1 + Y2)) + (3 * Y1 - (Y0 + Y1 + Y2)) * (3 * Y1 - (Y0 + Y1 + Y2)) +
      (3 * Y2 - (Y0 + Y1 + Y2)) * (3 * Y2 - (Y0 + Y1 + Y2)))]

/-- the integer start values of the parity families at the point `(y0, y1, y2) / 8` -/
def stPar (y1 y2 : ℤ) : List ℤ := [1, 1, 1, 1, 1, y1 - y2]

theorem tagVal_cast (γ η κ : ℤ) (st : ℕ → ℤ) (f : Ft) :
    ((tagVal γ η κ st f : ℤ) : ℝ) = (st f.kind : ℝ) * (γ : ℝ) ^ f.i * (η : ℝ) ^ f.j * (κ : ℝ) ^ f.k := by
  unfold tagVal; push_cast; ring

theorem scale_identity (c0 st sR A Bv Cv b1 b2 b3 : ℝ) (i j k : ℕ) (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h3 : b3 ≠ 0)
    (h : st = c0 * sR) :
    st * A ^ i * Bv ^ j * Cv ^ k =
      (c0 * (b1 ^ i * b2 ^ j * b3 ^ k)) * (sR * (A / b1) ^ i * (Bv / b2) ^ j * (Cv / b3) ^ k) := by
  rw [h, div_pow, div_pow, div_pow]
  field_simp

theorem pow8_split (i j k : ℕ) : (8 : ℝ) ^ (i + 2 * j + 3 * k) = 8 ^ i * (8 ^ 2) ^ j * (8 ^ 3) ^ k := by
  rw [pow_add, pow_add, pow_mul, pow_mul]

theorem pow8_split' (i j k : ℕ) : (8 : ℝ) ^ (i + j + 2 * k) = 8 ^ i * 8 ^ j * (8 ^ 2) ^ k := by
  rw [pow_add, pow_add, pow_mul]

/-- **The integer scalars of the invariant families.** -/
theorem tagVal_inv (Y0 Y1 Y2 : ℤ) (c : Bool) (f : Ft) (hf : f.kind ≤ 3) :
    ((tagVal (Y0 + Y1 + Y2) (Y0 * Y1 + Y0 * Y2 + Y1 * Y2) (Y0 * Y1 * Y2)
        (fun kind => (stInv Y0 Y1 Y2 c).getD kind 0) f : ℤ) : ℝ) =
      (kap f : ℝ) * MvPolynomial.eval ![(Y0 : ℝ) / 8, (Y1 : ℝ) / 8, (Y2 : ℝ) / 8] (rawFt c f) := by
  obtain ⟨kind, i, j, k⟩ := f
  have hf' : kind ≤ 3 := hf
  rw [tagVal_cast, eval_rawFt]
  have hg : gR kind ![(Y0 : ℝ) / 8, (Y1 : ℝ) / 8, (Y2 : ℝ) / 8] = ((Y0 + Y1 + Y2 : ℤ) : ℝ) / 8 := by
    simp only [gR, sgR]; rw [if_pos hf']; simp; ring
  have hh : hR kind ![(Y0 : ℝ) / 8, (Y1 : ℝ) / 8, (Y2 : ℝ) / 8] = ((Y0 * Y1 + Y0 * Y2 + Y1 * Y2 : ℤ) : ℝ) / 8 ^ 2 := by
    simp only [hR, e2R]; rw [if_pos hf']; simp; ring
  have hk : kR kind ![(Y0 : ℝ) / 8, (Y1 : ℝ) / 8, (Y2 : ℝ) / 8] = ((Y0 * Y1 * Y2 : ℤ) : ℝ) / 8 ^ 3 := by
    simp only [kR, e3R]; rw [if_pos hf']; simp; ring
  show (((stInv Y0 Y1 Y2 c).getD kind 0 : ℤ) : ℝ) * _ ^ i * _ ^ j * _ ^ k =
    (kap ⟨kind, i, j, k⟩ : ℝ) * (startR c kind _ * gR kind _ ^ i * hR kind _ ^ j * kR kind _ ^ k)
  rw [hg, hh, hk]
  have hkind : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
  rcases hkind with rfl | rfl | rfl | rfl
  · have hkap : (kap ⟨0, i, j, k⟩ : ℝ) = 1 * (8 ^ i * (8 ^ 2) ^ j * (8 ^ 3) ^ k) := by
      rw [one_mul, ← pow8_split]; simp [kap]
    rw [hkap]
    refine scale_identity 1 _ _ _ _ _ 8 (8 ^ 2) (8 ^ 3) i j k (by norm_num) (by norm_num) (by norm_num) ?_
    simp [stInv, startR]
  · have hkap : (kap ⟨1, i, j, k⟩ : ℝ) = 8 ^ 3 * (8 ^ i * (8 ^ 2) ^ j * (8 ^ 3) ^ k) := by
      rw [← pow8_split, ← pow_add]; simp [kap]
      rw [show 3 + i + 2 * j + 3 * k = 3 + (i + 2 * j + 3 * k) by ring]
    rw [hkap]
    refine scale_identity (8 ^ 3) _ _ _ _ _ 8 (8 ^ 2) (8 ^ 3) i j k (by norm_num) (by norm_num) (by norm_num) ?_
    simp [stInv, startR, dlR]
    ring
  · have hkap : (kap ⟨2, i, j, k⟩ : ℝ) = 216 * (8 ^ i * (8 ^ 2) ^ j * (8 ^ 3) ^ k) := by
      rw [← pow8_split]; simp [kap]
      rw [show 1 + i + 2 * j + 3 * k = 1 + (i + 2 * j + 3 * k) by ring, pow_add]; ring
    rw [hkap]
    refine scale_identity 216 _ _ _ _ _ 8 (8 ^ 2) (8 ^ 3) i j k (by norm_num) (by norm_num) (by norm_num) ?_
    cases c <;> simp [stInv, startR, pR, sgR] <;> ring
  · have hkap : (kap ⟨3, i, j, k⟩ : ℝ) = 1728 * (8 ^ i * (8 ^ 2) ^ j * (8 ^ 3) ^ k) := by
      rw [← pow8_split]; simp [kap]
      rw [show 2 + i + 2 * j + 3 * k = 2 + (i + 2 * j + 3 * k) by ring, pow_add]; ring
    rw [hkap]
    refine scale_identity 1728 _ _ _ _ _ 8 (8 ^ 2) (8 ^ 3) i j k (by norm_num) (by norm_num) (by norm_num) ?_
    cases c <;> simp [stInv, startR, pR, qR, sgR] <;> ring

/-- **The integer scalars of the parity families** at the point `(y0, y1, y2) / 8`. -/
theorem tagVal_par (y0 y1 y2 : ℤ) (c : Bool) (f : Ft) (hf : 4 ≤ f.kind) (hf5 : f.kind ≤ 5) :
    ((tagVal y0 (y1 + y2) (y1 * y2) (fun kind => (stPar y1 y2).getD kind 0) f : ℤ) : ℝ) =
      (kap f : ℝ) * MvPolynomial.eval ![(y0 : ℝ) / 8, (y1 : ℝ) / 8, (y2 : ℝ) / 8] (rawFt c f) := by
  obtain ⟨kind, i, j, k⟩ := f
  have hf' : 4 ≤ kind := hf
  have hf5' : kind ≤ 5 := hf5
  rw [tagVal_cast, eval_rawFt]
  have hg : gR kind ![(y0 : ℝ) / 8, (y1 : ℝ) / 8, (y2 : ℝ) / 8] = (y0 : ℝ) / 8 := by
    simp only [gR]; rw [if_neg (by omega)]; simp
  have hh : hR kind ![(y0 : ℝ) / 8, (y1 : ℝ) / 8, (y2 : ℝ) / 8] = ((y1 + y2 : ℤ) : ℝ) / 8 := by
    simp only [hR]; rw [if_neg (by omega)]; simp; ring
  have hk : kR kind ![(y0 : ℝ) / 8, (y1 : ℝ) / 8, (y2 : ℝ) / 8] = ((y1 * y2 : ℤ) : ℝ) / 8 ^ 2 := by
    simp only [kR]; rw [if_neg (by omega)]; simp; ring
  show (((stPar y1 y2).getD kind 0 : ℤ) : ℝ) * _ ^ i * _ ^ j * _ ^ k =
    (kap ⟨kind, i, j, k⟩ : ℝ) * (startR c kind _ * gR kind _ ^ i * hR kind _ ^ j * kR kind _ ^ k)
  rw [hg, hh, hk]
  have hkind : kind = 4 ∨ kind = 5 := by omega
  rcases hkind with rfl | rfl
  · have hkap : (kap ⟨4, i, j, k⟩ : ℝ) = 1 * (8 ^ i * 8 ^ j * (8 ^ 2) ^ k) := by
      rw [one_mul, ← pow8_split']; simp [kap]
    rw [hkap]
    refine scale_identity 1 _ _ _ _ _ 8 8 (8 ^ 2) i j k (by norm_num) (by norm_num) (by norm_num) ?_
    simp [stPar, startR]
  · have hkap : (kap ⟨5, i, j, k⟩ : ℝ) = 8 * (8 ^ i * 8 ^ j * (8 ^ 2) ^ k) := by
      rw [← pow8_split']; simp [kap]
      rw [show 1 + i + j + 2 * k = 1 + (i + j + 2 * k) by ring, pow_add]; ring
    rw [hkap]
    refine scale_identity 8 _ _ _ _ _ 8 8 (8 ^ 2) i j k (by norm_num) (by norm_num) (by norm_num) ?_
    simp [stPar, startR]
    ring

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalO =====================
section


/-!
# Version 2, stage B: the evaluations of a point

The generators of the evaluations that the checker computes for a point `(Y + 8)` (`mkPt`) are the residues of
the integer generators of `ScalN` (`genZ_inv0`, `genZ_inv1`, `genZ_par`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

/-- the generators of the invariant families at a point, first component (as in `mkPt`) -/
def invGen0 (Y0 Y1 Y2 : ℕ) : GenM :=
  let s1 := madd (madd Y0 Y1) Y2
  let t0 := msub (mmul 3 Y0) s1
  let t1 := msub (mmul 3 Y1) s1
  let t2 := msub (mmul 3 Y2) s1
  let pm := msub Y1 Y2
  let dl := mmul (mmul (msub Y0 Y1) (msub Y0 Y2)) pm
  let h := madd (madd (mmul Y0 Y1) (mmul Y0 Y2)) (mmul Y1 Y2)
  let k := mmul (mmul Y0 Y1) Y2
  ⟨s1, h, k, [1, dl, mmul 9 t0, msub (mmul 3 (mmul t0 t0)) (madd (madd (mmul t0 t0) (mmul t1 t1)) (mmul t2 t2))]⟩

/-- the generators of the invariant families at a point, second component (as in `mkPt`) -/
def invGen1 (Y0 Y1 Y2 : ℕ) : GenM :=
  let s1 := madd (madd Y0 Y1) Y2
  let pm := msub Y1 Y2
  let dl := mmul (mmul (msub Y0 Y1) (msub Y0 Y2)) pm
  let h := madd (madd (mmul Y0 Y1) (mmul Y0 Y2)) (mmul Y1 Y2)
  let k := mmul (mmul Y0 Y1) Y2
  ⟨s1, h, k, [1, dl, mmul 27 pm, mmul 9 (mmul pm (msub (madd (mmul 3 Y1) (mmul 3 Y2)) (mmul 2 s1)))]⟩

/-- the weight `512 · det` of a point, as a residue (as in `mkPt`) -/
def wdRes (Y0 Y1 Y2 : ℕ) : ℕ :=
  msub (madd 512 (mmul 2 (mmul (mmul Y0 Y1) Y2))) (mmul 8 (madd (madd (mmul Y0 Y0) (mmul Y1 Y1)) (mmul Y2 Y2)))

theorem mkPt_inv0 (i0 i1 i2 : ℕ) : (mkPt i0 i1 i2).inv0 = gen2 (invGen0 (msub i0 8) (msub i1 8) (msub i2 8)) := rfl
theorem mkPt_inv1 (i0 i1 i2 : ℕ) : (mkPt i0 i1 i2).inv1 = gen2 (invGen1 (msub i0 8) (msub i1 8) (msub i2 8)) := rfl
theorem mkPt_par (i0 i1 i2 : ℕ) : (mkPt i0 i1 i2).par =
    [parV (msub i0 8) (msub i1 8) (msub i2 8), parV (msub i1 8) (msub i0 8) (msub i2 8),
     parV (msub i2 8) (msub i0 8) (msub i1 8)] := rfl
theorem mkPt_w00 (i0 i1 i2 : ℕ) : (mkPt i0 i1 i2).w00 = (false, 1536) := rfl
theorem mkPt_w01 (i0 i1 i2 : ℕ) : (mkPt i0 i1 i2).w01 = (false, 512) := rfl
theorem mkPt_w20 (i0 i1 i2 : ℕ) : (mkPt i0 i1 i2).w20 = mSc (mmul 3 (wdRes (msub i0 8) (msub i1 8) (msub i2 8))) := rfl
theorem mkPt_w21 (i0 i1 i2 : ℕ) : (mkPt i0 i1 i2).w21 = mSc (wdRes (msub i0 8) (msub i1 8) (msub i2 8)) := rfl

theorem invGen0_g (Y0 Y1 Y2 : ℕ) : (invGen0 Y0 Y1 Y2).g = madd (madd Y0 Y1) Y2 := rfl
theorem invGen0_h (Y0 Y1 Y2 : ℕ) : (invGen0 Y0 Y1 Y2).h = madd (madd (mmul Y0 Y1) (mmul Y0 Y2)) (mmul Y1 Y2) := rfl
theorem invGen0_k (Y0 Y1 Y2 : ℕ) : (invGen0 Y0 Y1 Y2).k = mmul (mmul Y0 Y1) Y2 := rfl
theorem invGen0_st (Y0 Y1 Y2 : ℕ) : (invGen0 Y0 Y1 Y2).st =
    [1, mmul (mmul (msub Y0 Y1) (msub Y0 Y2)) (msub Y1 Y2), mmul 9 (msub (mmul 3 Y0) (madd (madd Y0 Y1) Y2)), msub (mmul 3 (mmul (msub (mmul 3 Y0) (madd (madd Y0 Y1) Y2)) (msub (mmul 3 Y0) (madd (madd Y0 Y1) Y2)))) (madd (madd (mmul (msub (mmul 3 Y0) (madd (madd Y0 Y1) Y2)) (msub (mmul 3 Y0) (madd (madd Y0 Y1) Y2))) (mmul (msub (mmul 3 Y1) (madd (madd Y0 Y1) Y2)) (msub (mmul 3 Y1) (madd (madd Y0 Y1) Y2)))) (mmul (msub (mmul 3 Y2) (madd (madd Y0 Y1) Y2)) (msub (mmul 3 Y2) (madd (madd Y0 Y1) Y2))))] := rfl
theorem invGen1_g (Y0 Y1 Y2 : ℕ) : (invGen1 Y0 Y1 Y2).g = madd (madd Y0 Y1) Y2 := rfl
theorem invGen1_h (Y0 Y1 Y2 : ℕ) : (invGen1 Y0 Y1 Y2).h = madd (madd (mmul Y0 Y1) (mmul Y0 Y2)) (mmul Y1 Y2) := rfl
theorem invGen1_k (Y0 Y1 Y2 : ℕ) : (invGen1 Y0 Y1 Y2).k = mmul (mmul Y0 Y1) Y2 := rfl
theorem invGen1_st (Y0 Y1 Y2 : ℕ) : (invGen1 Y0 Y1 Y2).st =
    [1, mmul (mmul (msub Y0 Y1) (msub Y0 Y2)) (msub Y1 Y2), mmul 27 (msub Y1 Y2), mmul 9 (mmul (msub Y1 Y2) (msub (madd (mmul 3 Y1) (mmul 3 Y2)) (mmul 2 (madd (madd Y0 Y1) Y2))))] := rfl

/-- the generators of the parity families at a point `(y0, y1, y2)` (as in `parV`) -/
def parGen (y0 y1 y2 : ℕ) : GenM := ⟨y0, madd y1 y2, mmul y1 y2, [1, 1, 1, 1, 1, msub y1 y2]⟩

theorem parV_eq (y0 y1 y2 : ℕ) :
    parV y0 y1 y2 = (mSc (mmul 8 (msub 64 (mmul y0 y0))), gen2 (parGen y0 y1 y2)) := rfl

theorem stInv_0 (Y0 Y1 Y2 : ℤ) (c : Bool) : (stInv Y0 Y1 Y2 c).getD 0 0 = 1 := rfl
theorem stInv_1 (Y0 Y1 Y2 : ℤ) (c : Bool) : (stInv Y0 Y1 Y2 c).getD 1 0 = (Y0 - Y1) * (Y0 - Y2) * (Y1 - Y2) := rfl
theorem stInv_2f (Y0 Y1 Y2 : ℤ) : (stInv Y0 Y1 Y2 false).getD 2 0 = 9 * (3 * Y0 - (Y0 + Y1 + Y2)) := rfl
theorem stInv_2t (Y0 Y1 Y2 : ℤ) : (stInv Y0 Y1 Y2 true).getD 2 0 = 27 * (Y1 - Y2) := rfl
theorem stInv_3f (Y0 Y1 Y2 : ℤ) : (stInv Y0 Y1 Y2 false).getD 3 0 =
    3 * ((3 * Y0 - (Y0 + Y1 + Y2)) * (3 * Y0 - (Y0 + Y1 + Y2))) -
     ((3 * Y0 - (Y0 + Y1 + Y2)) * (3 * Y0 - (Y0 + Y1 + Y2)) + (3 * Y1 - (Y0 + Y1 + Y2)) * (3 * Y1 - (Y0 + Y1 + Y2)) +
      (3 * Y2 - (Y0 + Y1 + Y2)) * (3 * Y2 - (Y0 + Y1 + Y2))) := rfl
theorem stInv_3t (Y0 Y1 Y2 : ℤ) : (stInv Y0 Y1 Y2 true).getD 3 0 =
    9 * ((Y1 - Y2) * (3 * Y1 + 3 * Y2 - 2 * (Y0 + Y1 + Y2))) := rfl
theorem stInv_ge (Y0 Y1 Y2 : ℤ) (c : Bool) (n : ℕ) : (stInv Y0 Y1 Y2 c).getD (n + 4) 0 = 0 := rfl
theorem stInv_len (Y0 Y1 Y2 : ℤ) (c : Bool) : (stInv Y0 Y1 Y2 c).length = 4 := rfl

theorem res_lit (n : ℕ) (h : n < 18446744073709551616 := by norm_num) : Res n (n : ℤ) := Res.ofNat h

theorem Res.congr {x : ℕ} {z w : ℤ} (h : Res x z) (hw : z = w) : Res x w := hw ▸ h

theorem res_idx (i : ℕ) (hi : i ≤ 18) : Res (msub i 8) ((i : ℤ) - 8) :=
  ((Res.ofNat (n := i) (by omega)).sub (res_lit 8)).congr (by norm_num)

/-- the coordinates `Y = i - 8` of the points with the indices `i ≤ 8 + Rc` have `|Y| ≤ Rc` (`8 ≤ Rc`) -/
theorem abs_idx (i Rc : ℕ) (h8 : 8 ≤ Rc) (hi : i ≤ 8 + Rc) : |(i : ℤ) - 8| ≤ (Rc : ℤ) := by
  rw [abs_le]; constructor <;> omega

/-- the products of a bound `0 ≤ R ≤ 10` of the coordinates -/
theorem cube_pows {R : ℤ} (h0 : 0 ≤ R) (h10 : R ≤ 10) :
    R * R ≤ 100 ∧ R * (R * R) ≤ 1000 ∧ 0 ≤ R * R ∧ 0 ≤ R * (R * R) := by
  have h2 : R * R ≤ 100 := by nlinarith
  have h2' : 0 ≤ R * R := mul_nonneg h0 h0
  exact ⟨h2, by nlinarith, h2', mul_nonneg h0 h2'⟩

theorem abs_mul_le' {a b : ℤ} {A Bd : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ Bd) : |a * b| ≤ A * Bd := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)

theorem abs_add_le' {a b : ℤ} {A Bd : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ Bd) : |a + b| ≤ A + Bd :=
  (abs_add_le a b).trans (add_le_add ha hb)

theorem abs_sub_le' {a b : ℤ} {A Bd : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ Bd) : |a - b| ≤ A + Bd := by
  have := abs_add_le' ha (show |(-b)| ≤ Bd by rwa [abs_neg])
  rwa [← sub_eq_add_neg] at this

theorem natAbs_le_of_abs {a : ℤ} {A : ℕ} (h : |a| ≤ (A : ℤ)) : a.natAbs ≤ A := by
  have : ((a.natAbs : ℕ) : ℤ) ≤ (A : ℤ) := by rw [Int.natCast_natAbs]; exact h
  exact_mod_cast this

/-- bounds of the integer generators and start values of the invariant families for `|Y| ≤ R` -/
theorem stInv_bounds {Y0 Y1 Y2 R : ℤ} (b0 : |Y0| ≤ R) (b1 : |Y1| ≤ R) (b2 : |Y2| ≤ R) (c : Bool) :
    |Y0 + Y1 + Y2| ≤ 3 * R ∧ |Y0 * Y1 + Y0 * Y2 + Y1 * Y2| ≤ 3 * (R * R) ∧ |Y0 * Y1 * Y2| ≤ R * (R * R) ∧
    |(stInv Y0 Y1 Y2 c).getD 0 0| ≤ 1 ∧ |(stInv Y0 Y1 Y2 c).getD 1 0| ≤ 8 * (R * (R * R)) ∧
    |(stInv Y0 Y1 Y2 c).getD 2 0| ≤ 54 * R ∧ |(stInv Y0 Y1 Y2 c).getD 3 0| ≤ 216 * (R * R) := by
  have bs : |Y0 + Y1 + Y2| ≤ 3 * R := by have := abs_add_le' (abs_add_le' b0 b1) b2; linarith
  have bh : |Y0 * Y1 + Y0 * Y2 + Y1 * Y2| ≤ 3 * (R * R) := by
    have := abs_add_le' (abs_add_le' (abs_mul_le' b0 b1) (abs_mul_le' b0 b2)) (abs_mul_le' b1 b2); linarith
  have bk : |Y0 * Y1 * Y2| ≤ R * (R * R) := by have := abs_mul_le' (abs_mul_le' b0 b1) b2; linarith
  have bd01 : |Y0 - Y1| ≤ 2 * R := by have := abs_sub_le' b0 b1; linarith
  have bd02 : |Y0 - Y2| ≤ 2 * R := by have := abs_sub_le' b0 b2; linarith
  have bd12 : |Y1 - Y2| ≤ 2 * R := by have := abs_sub_le' b1 b2; linarith
  have bdl : |(Y0 - Y1) * (Y0 - Y2) * (Y1 - Y2)| ≤ 8 * (R * (R * R)) := by
    have := abs_mul_le' (abs_mul_le' bd01 bd02) bd12; linarith
  have b3 : ∀ {Y : ℤ}, |Y| ≤ R → |3 * Y| ≤ 3 * R := fun hY =>
    abs_mul_le' (show |(3 : ℤ)| ≤ 3 by norm_num) hY
  have bt : ∀ {Y : ℤ}, |Y| ≤ R → |3 * Y - (Y0 + Y1 + Y2)| ≤ 6 * R := fun hY => by
    have := abs_sub_le' (b3 hY) bs; linarith
  refine ⟨bs, bh, bk, ?_, ?_, ?_, ?_⟩
  · rw [stInv_0]; norm_num
  · rw [stInv_1]; exact bdl
  · cases c
    · rw [stInv_2f]
      have := abs_mul_le' (show |(9 : ℤ)| ≤ 9 by norm_num) (bt b0); linarith
    · rw [stInv_2t]
      have := abs_mul_le' (show |(27 : ℤ)| ≤ 27 by norm_num) bd12; linarith
  · cases c
    · rw [stInv_3f]
      have h1' := abs_mul_le' (show |(3 : ℤ)| ≤ 3 by norm_num) (abs_mul_le' (bt b0) (bt b0))
      have h2' := abs_add_le' (abs_add_le' (abs_mul_le' (bt b0) (bt b0)) (abs_mul_le' (bt b1) (bt b1)))
        (abs_mul_le' (bt b2) (bt b2))
      have := abs_sub_le' h1' h2'
      linarith
    · rw [stInv_3t]
      have h1' : |3 * Y1 + 3 * Y2 - 2 * (Y0 + Y1 + Y2)| ≤ 12 * R := by
        have := abs_sub_le' (abs_add_le' (b3 b1) (b3 b2)) (abs_mul_le' (show |(2 : ℤ)| ≤ 2 by norm_num) bs); linarith
      have := abs_mul_le' (show |(9 : ℤ)| ≤ 9 by norm_num) (abs_mul_le' bd12 h1')
      linarith

theorem stInv_mem {Y0 Y1 Y2 : ℤ} {c : Bool} {z : ℤ} (hz : z ∈ stInv Y0 Y1 Y2 c) :
    z = (stInv Y0 Y1 Y2 c).getD 0 0 ∨ z = (stInv Y0 Y1 Y2 c).getD 1 0 ∨
      z = (stInv Y0 Y1 Y2 c).getD 2 0 ∨ z = (stInv Y0 Y1 Y2 c).getD 3 0 := by
  simp only [stInv, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **The integer generators of the invariant families, first component.** -/
theorem genZ_inv0 {y0 y1 y2 : ℕ} {Y0 Y1 Y2 R : ℤ} (h0 : Res y0 Y0) (h1 : Res y1 Y1) (h2 : Res y2 Y2)
    (b0 : |Y0| ≤ R) (b1 : |Y1| ≤ R) (b2 : |Y2| ≤ R) (hR : R ≤ 10) :
    GenZ (invGen0 y0 y1 y2) (Y0 + Y1 + Y2) (Y0 * Y1 + Y0 * Y2 + Y1 * Y2) (Y0 * Y1 * Y2) (stInv Y0 Y1 Y2 false) := by
  obtain ⟨bs, bh, bk, c0, c1, c2, c3⟩ := stInv_bounds b0 b1 b2 false
  obtain ⟨p2, p3, _, _⟩ := cube_pows (le_trans (abs_nonneg _) b0) hR
  have hs := (h0.add h1).add h2
  have r3 := res_lit 3
  have ht0 := (r3.mul h0).sub hs
  have ht1 := (r3.mul h1).sub hs
  have ht2 := (r3.mul h2).sub hs
  refine ⟨?_, ?_, ?_, ?_, ?_, by linarith, by linarith, by linarith, ?_⟩
  · rw [invGen0_g]; exact hs
  · rw [invGen0_h]; exact ((h0.mul h1).add (h0.mul h2)).add (h1.mul h2)
  · rw [invGen0_k]; exact (h0.mul h1).mul h2
  · intro i
    rw [invGen0_st]
    match i with
    | 0 => rw [stInv_0]; exact (res_lit 1).congr (by norm_num)
    | 1 => rw [stInv_1]; exact ((h0.sub h1).mul (h0.sub h2)).mul (h1.sub h2)
    | 2 => rw [stInv_2f]; exact ((res_lit 9).mul ht0).congr (by norm_num)
    | 3 =>
      rw [stInv_3f]
      exact ((r3.mul (ht0.mul ht0)).sub (((ht0.mul ht0).add (ht1.mul ht1)).add (ht2.mul ht2))).congr (by norm_num)
    | (n + 4) => rw [stInv_ge]; exact (res_lit 0).congr (by norm_num)
  · rw [invGen0_st, stInv_len]; rfl
  · intro z hz
    rcases stInv_mem hz with rfl | rfl | rfl | rfl <;> linarith

/-- **The integer generators of the invariant families, second component.** -/
theorem genZ_inv1 {y0 y1 y2 : ℕ} {Y0 Y1 Y2 R : ℤ} (h0 : Res y0 Y0) (h1 : Res y1 Y1) (h2 : Res y2 Y2)
    (b0 : |Y0| ≤ R) (b1 : |Y1| ≤ R) (b2 : |Y2| ≤ R) (hR : R ≤ 10) :
    GenZ (invGen1 y0 y1 y2) (Y0 + Y1 + Y2) (Y0 * Y1 + Y0 * Y2 + Y1 * Y2) (Y0 * Y1 * Y2) (stInv Y0 Y1 Y2 true) := by
  obtain ⟨bs, bh, bk, c0, c1, c2, c3⟩ := stInv_bounds b0 b1 b2 true
  obtain ⟨p2, p3, _, _⟩ := cube_pows (le_trans (abs_nonneg _) b0) hR
  have hs := (h0.add h1).add h2
  have r3 := res_lit 3
  refine ⟨?_, ?_, ?_, ?_, ?_, by linarith, by linarith, by linarith, ?_⟩
  · rw [invGen1_g]; exact hs
  · rw [invGen1_h]; exact ((h0.mul h1).add (h0.mul h2)).add (h1.mul h2)
  · rw [invGen1_k]; exact (h0.mul h1).mul h2
  · intro i
    rw [invGen1_st]
    match i with
    | 0 => rw [stInv_0]; exact (res_lit 1).congr (by norm_num)
    | 1 => rw [stInv_1]; exact ((h0.sub h1).mul (h0.sub h2)).mul (h1.sub h2)
    | 2 => rw [stInv_2t]; exact ((res_lit 27).mul (h1.sub h2)).congr (by norm_num)
    | 3 =>
      rw [stInv_3t]
      exact ((res_lit 9).mul ((h1.sub h2).mul (((r3.mul h1).add (r3.mul h2)).sub ((res_lit 2).mul hs)))).congr
        (by norm_num)
    | (n + 4) => rw [stInv_ge]; exact (res_lit 0).congr (by norm_num)
  · rw [invGen1_st, stInv_len]; rfl
  · intro z hz
    rcases stInv_mem hz with rfl | rfl | rfl | rfl <;> linarith

/-- **The integer generators of the parity families.** -/
theorem genZ_par {y0 y1 y2 : ℕ} {Y0 Y1 Y2 R : ℤ} (h0 : Res y0 Y0) (h1 : Res y1 Y1) (h2 : Res y2 Y2)
    (b0 : |Y0| ≤ R) (b1 : |Y1| ≤ R) (b2 : |Y2| ≤ R) (hR : R ≤ 10) :
    GenZ (parGen y0 y1 y2) Y0 (Y1 + Y2) (Y1 * Y2) (stPar Y1 Y2) := by
  obtain ⟨p2, p3, _, _⟩ := cube_pows (le_trans (abs_nonneg _) b0) hR
  have bh : |Y1 + Y2| ≤ 2 * R := by have := abs_add_le' b1 b2; linarith
  have bk : |Y1 * Y2| ≤ R * R := abs_mul_le' b1 b2
  have bd : |Y1 - Y2| ≤ 2 * R := by have := abs_sub_le' b1 b2; linarith
  refine ⟨h0, h1.add h2, h1.mul h2, ?_, rfl, by linarith, by linarith, by linarith, ?_⟩
  · intro i
    match i with
    | 0 => exact (res_lit 1).congr (by norm_num [stPar])
    | 1 => exact (res_lit 1).congr (by norm_num [stPar])
    | 2 => exact (res_lit 1).congr (by norm_num [stPar])
    | 3 => exact (res_lit 1).congr (by norm_num [stPar])
    | 4 => exact (res_lit 1).congr (by norm_num [stPar])
    | 5 => exact (h1.sub h2).congr (by simp [stPar])
    | (n + 6) => exact (res_lit 0).congr (by simp [stPar])
  · intro z hz
    simp only [stPar, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | linarith
      | norm_num

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalP =====================
section


/-!
# Version 2, stage B: the evaluations of a block at a point

`EvRel`: an evaluation of the checker (weight, generators) and an evaluation of the Lean proof (weight, point,
component) with the same weight and the scaled values of the raw features as integer scalars.
`point_evals`: for a point `(Y + 8)` and a scalar block, the evaluations `varsOf (mkPt …)` of the checker are the
evaluations `evalsR` of the block at `Y / 8`, and the sum of twice their weights is at most `wBound`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

/-- an evaluation of the checker and an evaluation of the block: the weight and the scalars of the rows -/
def EvRel (Rc : ℕ) (Sp : SSpec) (v : Sc × GenM × GenM) (ev : ℝ × (Fin 3 → ℝ) × Bool) : Prop :=
  ∃ z : ℕ → ℤ, EvZ Rc Sp v z ∧ ((scVal v.1 : ℤ) : ℝ) = ev.1 ∧
    ∀ m, m < (groupTags Sp.groups).length → (z m : ℝ) = (kap ((groupTags Sp.groups).getD m ft0) : ℝ) *
      MvPolynomial.eval ev.2.1 (rawFt ev.2.2 ((groupTags Sp.groups).getD m ft0))

theorem tag_kind (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (m : ℕ) (hm : m < (groupTags Sp.groups).length) :
    if Sp.par = true then 4 ≤ ((groupTags Sp.groups).getD m ft0).kind ∧ ((groupTags Sp.groups).getD m ft0).kind ≤ 5
    else ((groupTags Sp.groups).getD m ft0).kind ≤ 3 := by
  have hmem : (groupTags Sp.groups).getD m ft0 ∈ groupTags Sp.groups := by
    rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem _
  obtain ⟨gr, hgr, hkind⟩ := mem_groupTags _ _ hmem
  rw [hkind]
  exact kindsOk_mem _ hk gr hgr

/-- an evaluation with integer generators whose magnitudes are below the generators of the bounds -/
theorem evz_of_genZ (Rc : ℕ) (Sp : SSpec) (ge : GenM) (wr : Sc) (γ η κ : ℤ) (stz : List ℤ) (hgz : GenZ ge γ η κ stz)
    (G H K : ℕ) (sb : List ℕ)
    (hbg : boundGen Rc Sp.par = ⟨(false, G), (false, H), (false, K), sb.map (fun x => (false, x))⟩)
    (hG : γ.natAbs ≤ G) (hH : η.natAbs ≤ H) (hK : κ.natAbs ≤ K)
    (hst : ∀ m, m < (groupTags Sp.groups).length →
      (stz.getD ((groupTags Sp.groups).getD m ft0).kind 0).natAbs ≤ sb.getD ((groupTags Sp.groups).getD m ft0).kind 0) :
    EvZ Rc Sp (wr, gen2 ge)
      (fun m => tagVal γ η κ (fun kind => stz.getD kind 0) ((groupTags Sp.groups).getD m ft0)) := by
  refine ⟨γ, η, κ, stz, hgz, rfl, fun m => rfl, fun m hm => ?_⟩
  have hzb : (sbZbs Rc Sp).getD m 0 = tagVal G H K (fun kind => sb.getD kind 0) ((groupTags Sp.groups).getD m ft0) := by
    unfold sbZbs
    rw [hbg, groupsSc_nonneg, List.map_map, getD_map' _ _ m ft0 0 hm]
    rfl
  rw [hzb]
  exact natAbs_tagVal_le hG hH hK _ (hst m hm)

/-- the evaluation of an invariant family at the point `Y / 8`, `|Y| ≤ Rc` -/
theorem evrel_inv (Rc : ℕ) (h10 : Rc ≤ 10) (Sp : SSpec) (hpar : Sp.par = false) (hk : kindsOk Sp.par Sp.groups = true)
    {y0 y1 y2 : ℕ} {Y0 Y1 Y2 : ℤ} (h0 : Res y0 Y0) (h1 : Res y1 Y1) (h2 : Res y2 Y2)
    (b0 : |Y0| ≤ (Rc : ℤ)) (b1 : |Y1| ≤ (Rc : ℤ)) (b2 : |Y2| ≤ (Rc : ℤ)) (c : Bool) (wr : Sc) (wR : ℝ)
    (hw : ((scVal wr : ℤ) : ℝ) = wR) :
    EvRel Rc Sp (wr, gen2 (cond c (invGen1 y0 y1 y2) (invGen0 y0 y1 y2)))
      (wR, ![(Y0 : ℝ) / 8, (Y1 : ℝ) / 8, (Y2 : ℝ) / 8], c) := by
  have hRz : (Rc : ℤ) ≤ 10 := by exact_mod_cast h10
  obtain ⟨bs, bh, bk, c0, c1, c2, c3⟩ := stInv_bounds b0 b1 b2 c
  have hkind : ∀ m, m < (groupTags Sp.groups).length → ((groupTags Sp.groups).getD m ft0).kind ≤ 3 := by
    intro m hm
    have := tag_kind Sp hk m hm
    simp only [hpar, Bool.false_eq_true, if_false] at this
    exact this
  have hgz : GenZ (cond c (invGen1 y0 y1 y2) (invGen0 y0 y1 y2)) (Y0 + Y1 + Y2) (Y0 * Y1 + Y0 * Y2 + Y1 * Y2)
      (Y0 * Y1 * Y2) (stInv Y0 Y1 Y2 c) := by
    cases c
    · exact genZ_inv0 h0 h1 h2 b0 b1 b2 hRz
    · exact genZ_inv1 h0 h1 h2 b0 b1 b2 hRz
  refine ⟨_, evz_of_genZ Rc Sp _ wr _ _ _ _ hgz (3 * Rc) (3 * (Rc * Rc)) (Rc * (Rc * Rc))
    [1, 8 * (Rc * (Rc * Rc)), 54 * Rc, 216 * (Rc * Rc)] (by rw [hpar]; exact bg_false Rc)
    (natAbs_le_of_abs (by push_cast; exact bs)) (natAbs_le_of_abs (by push_cast; exact bh))
    (natAbs_le_of_abs (by push_cast; exact bk)) ?_, hw, fun m hm => ?_⟩
  · intro m hm
    have hk3 := hkind m hm
    have h4 : ((groupTags Sp.groups).getD m ft0).kind = 0 ∨ ((groupTags Sp.groups).getD m ft0).kind = 1 ∨
        ((groupTags Sp.groups).getD m ft0).kind = 2 ∨ ((groupTags Sp.groups).getD m ft0).kind = 3 := by omega
    rcases h4 with h | h | h | h <;> rw [h]
    · exact natAbs_le_of_abs c0
    · refine natAbs_le_of_abs ?_
      show |_| ≤ ((8 * (Rc * (Rc * Rc)) : ℕ) : ℤ)
      push_cast; exact c1
    · refine natAbs_le_of_abs ?_
      show |_| ≤ ((54 * Rc : ℕ) : ℤ)
      push_cast; exact c2
    · refine natAbs_le_of_abs ?_
      show |_| ≤ ((216 * (Rc * Rc) : ℕ) : ℤ)
      push_cast; exact c3
  · exact tagVal_inv Y0 Y1 Y2 c _ (hkind m hm)

/-- the evaluation of a parity family at the point `(Y0, Y1, Y2) / 8`, `|Y| ≤ Rc` -/
theorem evrel_par (Rc : ℕ) (h10 : Rc ≤ 10) (Sp : SSpec) (hpar : Sp.par = true) (hk : kindsOk Sp.par Sp.groups = true)
    {y0 y1 y2 : ℕ} {Y0 Y1 Y2 : ℤ} (h0 : Res y0 Y0) (h1 : Res y1 Y1) (h2 : Res y2 Y2)
    (b0 : |Y0| ≤ (Rc : ℤ)) (b1 : |Y1| ≤ (Rc : ℤ)) (b2 : |Y2| ≤ (Rc : ℤ)) :
    EvRel Rc Sp (parV y0 y1 y2) (512 * (1 - ((Y0 : ℝ) / 8) ^ 2), ![(Y0 : ℝ) / 8, (Y1 : ℝ) / 8, (Y2 : ℝ) / 8], false) ∧
    (scVal (parV y0 y1 y2).1).natAbs ≤ 512 := by
  have hRz : (Rc : ℤ) ≤ 10 := by exact_mod_cast h10
  obtain ⟨p2, p3, _, _⟩ := cube_pows (le_trans (abs_nonneg _) b0) hRz
  have hgz := genZ_par h0 h1 h2 b0 b1 b2 hRz
  have bh : |Y1 + Y2| ≤ 2 * (Rc : ℤ) := by have := abs_add_le' b1 b2; linarith
  have bk : |Y1 * Y2| ≤ (Rc : ℤ) * (Rc : ℤ) := abs_mul_le' b1 b2
  have bd : |Y1 - Y2| ≤ 2 * (Rc : ℤ) := by have := abs_sub_le' b1 b2; linarith
  have hkind : ∀ m, m < (groupTags Sp.groups).length → 4 ≤ ((groupTags Sp.groups).getD m ft0).kind ∧
      ((groupTags Sp.groups).getD m ft0).kind ≤ 5 := by
    intro m hm
    have := tag_kind Sp hk m hm
    simp only [hpar, if_true] at this
    exact this
  have hsq : 0 ≤ Y0 * Y0 ∧ Y0 * Y0 ≤ 100 := by
    have := abs_mul_le' b0 b0
    rw [abs_mul_self] at this
    exact ⟨mul_self_nonneg _, by linarith⟩
  have hres : Res (mmul 8 (msub 64 (mmul y0 y0))) (8 * (64 - Y0 * Y0)) :=
    ((res_lit 8).mul ((res_lit 64).sub (h0.mul h0))).congr (by norm_num)
  have hsc : scVal (mSc (mmul 8 (msub 64 (mmul y0 y0)))) = 8 * (64 - Y0 * Y0) :=
    hres.mSc (by linarith [hsq.1, hsq.2]) (by linarith [hsq.1, hsq.2])
  rw [parV_eq]
  refine ⟨⟨_, evz_of_genZ Rc Sp _ _ _ _ _ _ hgz Rc (2 * Rc) (Rc * Rc) [1, 1, 1, 1, 1, 2 * Rc] (by rw [hpar]; exact bg_true Rc)
    (natAbs_le_of_abs b0) (natAbs_le_of_abs (by push_cast; exact bh)) (natAbs_le_of_abs (by push_cast; exact bk)) ?_, ?_,
    fun m hm => ?_⟩, ?_⟩
  · intro m hm
    obtain ⟨hk4, hk5⟩ := hkind m hm
    have h2' : ((groupTags Sp.groups).getD m ft0).kind = 4 ∨ ((groupTags Sp.groups).getD m ft0).kind = 5 := by omega
    rcases h2' with h | h <;> rw [h]
    · simp [stPar]
    · refine natAbs_le_of_abs ?_
      show |(stPar Y1 Y2).getD 5 0| ≤ ((2 * Rc : ℕ) : ℤ)
      push_cast
      simpa [stPar] using bd
  · show ((scVal (mSc (mmul 8 (msub 64 (mmul y0 y0)))) : ℤ) : ℝ) = _
    rw [hsc]; push_cast; ring
  · exact tagVal_par Y0 Y1 Y2 false _ (hkind m hm).1 (hkind m hm).2
  · show (scVal (mSc (mmul 8 (msub 64 (mmul y0 y0))))).natAbs ≤ 512
    rw [hsc]
    refine natAbs_le_of_abs ?_
    rw [abs_le]
    push_cast
    constructor <;> linarith [hsq.1, hsq.2]

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalQ =====================
section


/-!
# Version 2, stage B: the evaluations of the scalar blocks at a point

`point_evals`: for a point `(Y + 8)` and a scalar block of the certificate, the evaluations of the checker
(`varsOf (mkPt …)`) correspond to the evaluations `evalsR` of the block at `Y / 8`, and the sum of twice the
magnitudes of their weights is at most `wBound Rc` (`|Y| ≤ Rc`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

theorem varsOf_plus0 (pt : PtC) : varsOf pt 0 false false = [(pt.w00, pt.inv0)] := rfl
theorem varsOf_std0 (pt : PtC) : varsOf pt 0 true false = [(pt.w00, pt.inv0), (pt.w01, pt.inv1)] := rfl
theorem varsOf_plus2 (pt : PtC) : varsOf pt 2 false false = [(pt.w20, pt.inv0)] := rfl
theorem varsOf_std2 (pt : PtC) : varsOf pt 2 true false = [(pt.w20, pt.inv0), (pt.w21, pt.inv1)] := rfl
theorem varsOf_par (pt : PtC) (wk : ℕ) (third : Bool) : varsOf pt wk third true = pt.par := rfl

/-- the weight `512 · det` of a point with `|Y| ≤ R` -/
theorem wd_res {y0 y1 y2 : ℕ} {Y0 Y1 Y2 R : ℤ} (h0 : Res y0 Y0) (h1 : Res y1 Y1) (h2 : Res y2 Y2)
    (b0 : |Y0| ≤ R) (b1 : |Y1| ≤ R) (b2 : |Y2| ≤ R) (hR : R ≤ 10) :
    scVal (mSc (wdRes y0 y1 y2)) = 512 + 2 * (Y0 * Y1 * Y2) - 8 * (Y0 * Y0 + Y1 * Y1 + Y2 * Y2) ∧
    scVal (mSc (mmul 3 (wdRes y0 y1 y2))) = 3 * (512 + 2 * (Y0 * Y1 * Y2) - 8 * (Y0 * Y0 + Y1 * Y1 + Y2 * Y2)) ∧
    |512 + 2 * (Y0 * Y1 * Y2) - 8 * (Y0 * Y0 + Y1 * Y1 + Y2 * Y2)| ≤ 512 + 2 * (R * (R * R)) + 24 * (R * R) := by
  obtain ⟨p2, p3, _, _⟩ := cube_pows (le_trans (abs_nonneg _) b0) hR
  have bk : |Y0 * Y1 * Y2| ≤ R * (R * R) := by have := abs_mul_le' (abs_mul_le' b0 b1) b2; linarith
  have bq : |Y0 * Y0 + Y1 * Y1 + Y2 * Y2| ≤ 3 * (R * R) := by
    have := abs_add_le' (abs_add_le' (abs_mul_le' b0 b0) (abs_mul_le' b1 b1)) (abs_mul_le' b2 b2); linarith
  have bw : |512 + 2 * (Y0 * Y1 * Y2) - 8 * (Y0 * Y0 + Y1 * Y1 + Y2 * Y2)| ≤ 512 + 2 * (R * (R * R)) + 24 * (R * R) := by
    have h1' := abs_mul_le' (show |(2 : ℤ)| ≤ 2 by norm_num) bk
    have h2' := abs_mul_le' (show |(8 : ℤ)| ≤ 8 by norm_num) bq
    have := abs_sub_le' (abs_add_le' (show |(512 : ℤ)| ≤ 512 by norm_num) h1') h2'
    linarith
  have hr : Res (wdRes y0 y1 y2) (512 + 2 * (Y0 * Y1 * Y2) - 8 * (Y0 * Y0 + Y1 * Y1 + Y2 * Y2)) :=
    (((res_lit 512).add ((res_lit 2).mul ((h0.mul h1).mul h2))).sub
      ((res_lit 8).mul (((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)))).congr (by norm_num)
  have hr3 : Res (mmul 3 (wdRes y0 y1 y2)) (3 * (512 + 2 * (Y0 * Y1 * Y2) - 8 * (Y0 * Y0 + Y1 * Y1 + Y2 * Y2))) :=
    ((res_lit 3).mul hr).congr (by norm_num)
  have bw' := abs_le.mp bw
  exact ⟨hr.mSc (by linarith) (by linarith), hr3.mSc (by linarith) (by linarith), bw⟩

theorem evals_plus0 (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc) (h2 : i2 ≤ 8 + Rc) (hp : Sp.par = false) :
    List.Forall₂ (EvRel Rc Sp) [((false, 1536), gen2 (invGen0 (msub i0 8) (msub i1 8) (msub i2 8)))]
      [(1536, ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false)] := by
  have := evrel_inv Rc h10 Sp hp hk (res_idx i0 (by omega)) (res_idx i1 (by omega)) (res_idx i2 (by omega)) (abs_idx i0 Rc h8 h0) (abs_idx i1 Rc h8 h1)
    (abs_idx i2 Rc h8 h2) false (false, 1536) 1536 (by simp [scVal])
  simp only [cond_false] at this
  exact List.Forall₂.cons this List.Forall₂.nil

theorem evals_std0 (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc) (h2 : i2 ≤ 8 + Rc) (hp : Sp.par = false) :
    List.Forall₂ (EvRel Rc Sp) [((false, 1536), gen2 (invGen0 (msub i0 8) (msub i1 8) (msub i2 8))),
        ((false, 512), gen2 (invGen1 (msub i0 8) (msub i1 8) (msub i2 8)))]
      [(1536, ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false), (512, ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], true)] := by
  have e0 := evrel_inv Rc h10 Sp hp hk (res_idx i0 (by omega)) (res_idx i1 (by omega)) (res_idx i2 (by omega)) (abs_idx i0 Rc h8 h0) (abs_idx i1 Rc h8 h1)
    (abs_idx i2 Rc h8 h2) false (false, 1536) 1536 (by simp [scVal])
  have e1 := evrel_inv Rc h10 Sp hp hk (res_idx i0 (by omega)) (res_idx i1 (by omega)) (res_idx i2 (by omega)) (abs_idx i0 Rc h8 h0) (abs_idx i1 Rc h8 h1)
    (abs_idx i2 Rc h8 h2) true (false, 512) 512 (by simp [scVal])
  simp only [cond_false] at e0
  simp only [cond_true] at e1
  exact List.Forall₂.cons e0 (List.Forall₂.cons e1 List.Forall₂.nil)

theorem evals_par (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc) (h2 : i2 ≤ 8 + Rc) (hp : Sp.par = true) :
    List.Forall₂ (EvRel Rc Sp) [parV (msub i0 8) (msub i1 8) (msub i2 8), parV (msub i1 8) (msub i0 8) (msub i2 8),
        parV (msub i2 8) (msub i0 8) (msub i1 8)]
      [(512 * (1 - ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2), ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false), (512 * (1 - ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2), ![((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false),
       (512 * (1 - ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2), ![((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8)], false)] ∧
    2 * (scVal (parV (msub i0 8) (msub i1 8) (msub i2 8)).1).natAbs +
      (2 * (scVal (parV (msub i1 8) (msub i0 8) (msub i2 8)).1).natAbs +
        (2 * (scVal (parV (msub i2 8) (msub i0 8) (msub i1 8)).1).natAbs + 0)) ≤ 3072 := by
  obtain ⟨p0, q0⟩ := evrel_par Rc h10 Sp hp hk (res_idx i0 (by omega)) (res_idx i1 (by omega)) (res_idx i2 (by omega)) (abs_idx i0 Rc h8 h0) (abs_idx i1 Rc h8 h1)
    (abs_idx i2 Rc h8 h2)
  obtain ⟨p1, q1⟩ := evrel_par Rc h10 Sp hp hk (res_idx i1 (by omega)) (res_idx i0 (by omega)) (res_idx i2 (by omega)) (abs_idx i1 Rc h8 h1) (abs_idx i0 Rc h8 h0)
    (abs_idx i2 Rc h8 h2)
  obtain ⟨p2, q2⟩ := evrel_par Rc h10 Sp hp hk (res_idx i2 (by omega)) (res_idx i0 (by omega)) (res_idx i1 (by omega)) (abs_idx i2 Rc h8 h2) (abs_idx i0 Rc h8 h0)
    (abs_idx i1 Rc h8 h1)
  exact ⟨List.Forall₂.cons p0 (List.Forall₂.cons p1 (List.Forall₂.cons p2 List.Forall₂.nil)),
    le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 q0) (Nat.add_le_add (Nat.mul_le_mul_left 2 q1)
      (Nat.add_le_add (Nat.mul_le_mul_left 2 q2) (le_refl 0)))) (by norm_num)⟩

theorem evals_plus2 (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc) (h2 : i2 ≤ 8 + Rc) (hp : Sp.par = false) :
    List.Forall₂ (EvRel Rc Sp) [(mSc (mmul 3 (wdRes (msub i0 8) (msub i1 8) (msub i2 8))),
        gen2 (invGen0 (msub i0 8) (msub i1 8) (msub i2 8)))]
      [(1536 * (1 + 2 * ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) - (((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2)), ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false)] ∧
    2 * (scVal (mSc (mmul 3 (wdRes (msub i0 8) (msub i1 8) (msub i2 8))))).natAbs + 0 ≤ 6 * (512 + 2 * (Rc * (Rc * Rc)) + 24 * (Rc * Rc)) := by
  obtain ⟨hw1, hw3, hwb⟩ := wd_res (res_idx i0 (by omega)) (res_idx i1 (by omega)) (res_idx i2 (by omega)) (abs_idx i0 Rc h8 h0) (abs_idx i1 Rc h8 h1)
    (abs_idx i2 Rc h8 h2) (by exact_mod_cast h10)
  have hwb' := abs_le.mp hwb
  have n3 : (scVal (mSc (mmul 3 (wdRes (msub i0 8) (msub i1 8) (msub i2 8))))).natAbs ≤ 3 * (512 + 2 * (Rc * (Rc * Rc)) + 24 * (Rc * Rc)) := by
    rw [hw3]; refine natAbs_le_of_abs ?_; rw [abs_le]; push_cast; constructor <;> linarith
  have e0 := evrel_inv Rc h10 Sp hp hk (res_idx i0 (by omega)) (res_idx i1 (by omega)) (res_idx i2 (by omega)) (abs_idx i0 Rc h8 h0) (abs_idx i1 Rc h8 h1)
    (abs_idx i2 Rc h8 h2) false (mSc (mmul 3 (wdRes (msub i0 8) (msub i1 8) (msub i2 8)))) (1536 * (1 + 2 * ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) - (((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2)))
    (by rw [hw3]; push_cast; ring)
  simp only [cond_false] at e0
  exact ⟨List.Forall₂.cons e0 List.Forall₂.nil,
    le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 n3) (le_refl 0)) (le_of_eq (by ring))⟩

theorem evals_std2 (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc) (h2 : i2 ≤ 8 + Rc) (hp : Sp.par = false) :
    List.Forall₂ (EvRel Rc Sp) [(mSc (mmul 3 (wdRes (msub i0 8) (msub i1 8) (msub i2 8))),
        gen2 (invGen0 (msub i0 8) (msub i1 8) (msub i2 8))),
       (mSc (wdRes (msub i0 8) (msub i1 8) (msub i2 8)), gen2 (invGen1 (msub i0 8) (msub i1 8) (msub i2 8)))]
      [(1536 * (1 + 2 * ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) - (((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2)), ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false), (512 * (1 + 2 * ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) - (((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2)), ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], true)] ∧
    2 * (scVal (mSc (mmul 3 (wdRes (msub i0 8) (msub i1 8) (msub i2 8))))).natAbs +
      (2 * (scVal (mSc (wdRes (msub i0 8) (msub i1 8) (msub i2 8)))).natAbs + 0) ≤ 8 * (512 + 2 * (Rc * (Rc * Rc)) + 24 * (Rc * Rc)) := by
  obtain ⟨hw1, hw3, hwb⟩ := wd_res (res_idx i0 (by omega)) (res_idx i1 (by omega)) (res_idx i2 (by omega)) (abs_idx i0 Rc h8 h0) (abs_idx i1 Rc h8 h1)
    (abs_idx i2 Rc h8 h2) (by exact_mod_cast h10)
  have hwb' := abs_le.mp hwb
  have n3 : (scVal (mSc (mmul 3 (wdRes (msub i0 8) (msub i1 8) (msub i2 8))))).natAbs ≤ 3 * (512 + 2 * (Rc * (Rc * Rc)) + 24 * (Rc * Rc)) := by
    rw [hw3]; refine natAbs_le_of_abs ?_; rw [abs_le]; push_cast; constructor <;> linarith
  have n1 : (scVal (mSc (wdRes (msub i0 8) (msub i1 8) (msub i2 8)))).natAbs ≤ 512 + 2 * (Rc * (Rc * Rc)) + 24 * (Rc * Rc) := by
    rw [hw1]; exact natAbs_le_of_abs (by push_cast; exact hwb)
  have e0 := evrel_inv Rc h10 Sp hp hk (res_idx i0 (by omega)) (res_idx i1 (by omega)) (res_idx i2 (by omega)) (abs_idx i0 Rc h8 h0) (abs_idx i1 Rc h8 h1)
    (abs_idx i2 Rc h8 h2) false (mSc (mmul 3 (wdRes (msub i0 8) (msub i1 8) (msub i2 8)))) (1536 * (1 + 2 * ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) - (((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2)))
    (by rw [hw3]; push_cast; ring)
  have e1 := evrel_inv Rc h10 Sp hp hk (res_idx i0 (by omega)) (res_idx i1 (by omega)) (res_idx i2 (by omega)) (abs_idx i0 Rc h8 h0) (abs_idx i1 Rc h8 h1)
    (abs_idx i2 Rc h8 h2) true (mSc (wdRes (msub i0 8) (msub i1 8) (msub i2 8))) (512 * (1 + 2 * ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) - (((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2)))
    (by rw [hw1]; push_cast; ring)
  simp only [cond_false] at e0
  simp only [cond_true] at e1
  exact ⟨List.Forall₂.cons e0 (List.Forall₂.cons e1 List.Forall₂.nil),
    le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 n3) (Nat.add_le_add (Nat.mul_le_mul_left 2 n1) (le_refl 0)))
      (le_of_eq (by ring))⟩

theorem weight_m0 : 2 * (scVal ((false, 1536) : Sc)).natAbs + 0 ≤ 3072 ∧
    2 * (scVal ((false, 1536) : Sc)).natAbs + (2 * (scVal ((false, 512) : Sc)).natAbs + 0) ≤ 4096 := by
  have h1 : (scVal ((false, 1536) : Sc)).natAbs = 1536 := by simp [scVal]
  have h2 : (scVal ((false, 512) : Sc)).natAbs = 512 := by simp [scVal]
  rw [h1, h2]
  constructor <;> norm_num

theorem wBound_eq (Rc : ℕ) : wBound Rc = 8 * (512 + 2 * (Rc * (Rc * Rc)) + 24 * (Rc * Rc)) := by
  show 4096 + (16 * (Rc * (Rc * Rc)) + 192 * (Rc * Rc)) = _
  ring

/-- the constant weights are below the bound of the weights -/
theorem wBound_ge (Rc : ℕ) : 4096 ≤ 8 * (512 + 2 * (Rc * (Rc * Rc)) + 24 * (Rc * Rc)) := by
  have h3 := Nat.zero_le (Rc * (Rc * Rc))
  have h2 := Nat.zero_le (Rc * Rc)
  linarith

theorem sum_map1 (f : Sc → ℕ) (w : Sc) (g : GenM × GenM) :
    ([(w, g)].map (fun v => f v.1)).sum = f w + 0 := rfl

theorem sum_map2 (f : Sc → ℕ) (w1 w2 : Sc) (g1 g2 : GenM × GenM) :
    ([(w1, g1), (w2, g2)].map (fun v => f v.1)).sum = f w1 + (f w2 + 0) := rfl

theorem sum_map3 {α : Type} (f : α → ℕ) (a b c : α) : ([a, b, c].map f).sum = f a + (f b + (f c + 0)) := rfl

theorem pe_plus0 (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (b : ScalarBlockName) (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc)
    (h2 : i2 ≤ 8 + Rc) (hwk : Sp.wk = 0) (hth : Sp.third = false) (hp : Sp.par = false)
    (hb : evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) = [(1536, ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false)]) :
    List.Forall₂ (EvRel Rc Sp) (varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par) (evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)) ∧
    ((varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par).map (fun v => 2 * (scVal v.1).natAbs)).sum ≤ wBound Rc := by
  rw [hb, wBound_eq, hwk, hth, hp, varsOf_plus0, mkPt_w00, mkPt_inv0]
  refine ⟨evals_plus0 Rc h8 h10 Sp hk i0 i1 i2 h0 h1 h2 hp, ?_⟩
  rw [sum_map1 (fun s => 2 * (scVal s).natAbs)]
  exact le_trans weight_m0.1 (le_trans (by norm_num) (wBound_ge Rc))


theorem pe_std0 (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (b : ScalarBlockName) (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc)
    (h2 : i2 ≤ 8 + Rc) (hwk : Sp.wk = 0) (hth : Sp.third = true) (hp : Sp.par = false)
    (hb : evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) = [(1536, ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false), (512, ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], true)]) :
    List.Forall₂ (EvRel Rc Sp) (varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par) (evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)) ∧
    ((varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par).map (fun v => 2 * (scVal v.1).natAbs)).sum ≤ wBound Rc := by
  rw [hb, wBound_eq, hwk, hth, hp, varsOf_std0, mkPt_w00, mkPt_w01, mkPt_inv0, mkPt_inv1]
  refine ⟨evals_std0 Rc h8 h10 Sp hk i0 i1 i2 h0 h1 h2 hp, ?_⟩
  rw [sum_map2 (fun s => 2 * (scVal s).natAbs)]
  exact le_trans weight_m0.2 (wBound_ge Rc)


theorem pe_par (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (b : ScalarBlockName) (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc)
    (h2 : i2 ≤ 8 + Rc) (hwk : Sp.wk = 1) (hth : Sp.third = false) (hp : Sp.par = true)
    (hb : evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) = [(512 * (1 - ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2), ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false), (512 * (1 - ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2), ![((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false),
      (512 * (1 - ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2), ![((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8)], false)]) :
    List.Forall₂ (EvRel Rc Sp) (varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par) (evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)) ∧
    ((varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par).map (fun v => 2 * (scVal v.1).natAbs)).sum ≤ wBound Rc := by
  rw [hb, wBound_eq, hwk, hth, hp, varsOf_par, mkPt_par]
  obtain ⟨hF, hW⟩ := evals_par Rc h8 h10 Sp hk i0 i1 i2 h0 h1 h2 hp
  refine ⟨hF, ?_⟩
  rw [sum_map3]
  exact le_trans hW (le_trans (by norm_num) (wBound_ge Rc))


theorem pe_plus2 (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (b : ScalarBlockName) (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc)
    (h2 : i2 ≤ 8 + Rc) (hwk : Sp.wk = 2) (hth : Sp.third = false) (hp : Sp.par = false)
    (hb : evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) = [(1536 * (1 + 2 * ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) - (((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2)), ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false)]) :
    List.Forall₂ (EvRel Rc Sp) (varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par) (evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)) ∧
    ((varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par).map (fun v => 2 * (scVal v.1).natAbs)).sum ≤ wBound Rc := by
  rw [hb, wBound_eq, hwk, hth, hp, varsOf_plus2, mkPt_w20, mkPt_inv0]
  obtain ⟨hF, hW⟩ := evals_plus2 Rc h8 h10 Sp hk i0 i1 i2 h0 h1 h2 hp
  refine ⟨hF, ?_⟩
  rw [sum_map1 (fun s => 2 * (scVal s).natAbs)]
  exact le_trans hW (Nat.mul_le_mul_right _ (by norm_num))


theorem pe_std2 (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (b : ScalarBlockName) (Sp : SSpec) (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc)
    (h2 : i2 ≤ 8 + Rc) (hwk : Sp.wk = 2) (hth : Sp.third = true) (hp : Sp.par = false)
    (hb : evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) = [(1536 * (1 + 2 * ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) - (((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2)), ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], false), (512 * (1 + 2 * ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) * ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) - (((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2 + ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8) ^ 2)), ![((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8), ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)], true)]) :
    List.Forall₂ (EvRel Rc Sp) (varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par) (evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)) ∧
    ((varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par).map (fun v => 2 * (scVal v.1).natAbs)).sum ≤ wBound Rc := by
  rw [hb, wBound_eq, hwk, hth, hp, varsOf_std2, mkPt_w20, mkPt_w21, mkPt_inv0, mkPt_inv1]
  obtain ⟨hF, hW⟩ := evals_std2 Rc h8 h10 Sp hk i0 i1 i2 h0 h1 h2 hp
  refine ⟨hF, ?_⟩
  rw [sum_map2 (fun s => 2 * (scVal s).natAbs)]
  exact hW


/-- **The evaluations of a scalar block at a point.** -/
theorem point_evals (Rc : ℕ) (h8 : 8 ≤ Rc) (h10 : Rc ≤ 10) (d : ℕ) (b : ScalarBlockName) (Sp : SSpec) (F : Fam2) (hL : LayB d b Sp F)
    (hk : kindsOk Sp.par Sp.groups = true) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + Rc) (h1 : i1 ≤ 8 + Rc) (h2 : i2 ≤ 8 + Rc) :
    List.Forall₂ (EvRel Rc Sp) (varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par) (evalsR b ((((i0 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i1 : ℤ) - 8 : ℤ) : ℝ) / 8) ((((i2 : ℤ) - 8 : ℤ) : ℝ) / 8)) ∧
    ((varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par).map (fun v => 2 * (scVal v.1).natAbs)).sum ≤ wBound Rc := by
  have hwk := hL.wk
  have hth := hL.third
  have hpar := hL.par
  cases b
  · exact pe_plus0 Rc h8 h10 _ Sp hk i0 i1 i2 h0 h1 h2 hwk hth hpar rfl
  · exact pe_plus0 Rc h8 h10 _ Sp hk i0 i1 i2 h0 h1 h2 hwk hth hpar rfl
  · exact pe_std0 Rc h8 h10 _ Sp hk i0 i1 i2 h0 h1 h2 hwk hth hpar rfl
  · exact pe_par Rc h8 h10 _ Sp hk i0 i1 i2 h0 h1 h2 hwk hth hpar rfl
  · exact pe_par Rc h8 h10 _ Sp hk i0 i1 i2 h0 h1 h2 hwk hth hpar rfl
  · exact pe_plus2 Rc h8 h10 _ Sp hk i0 i1 i2 h0 h1 h2 hwk hth hpar rfl
  · exact pe_plus2 Rc h8 h10 _ Sp hk i0 i1 i2 h0 h1 h2 hwk hth hpar rfl
  · exact pe_std2 Rc h8 h10 _ Sp hk i0 i1 i2 h0 h1 h2 hwk hth hpar rfl

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalS =====================
section


/-!
# Version 2, stage B: a scalar block at a point (helpers)

`forall2_getD`: a relation between two lists, by index. `errOf_real`: the error bound of the checker (`errOf`,
integer) dominates the bound of `block_point` in the units of the rounded rows.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

theorem forall2_getD {α β : Type} (R : α → β → Prop) (d1 : α) (d2 : β) : ∀ (l1 : List α) (l2 : List β),
    List.Forall₂ R l1 l2 → l1.length = l2.length ∧ ∀ e, e < l1.length → R (l1.getD e d1) (l2.getD e d2)
  | [], [], _ => ⟨rfl, fun e he => by simp at he⟩
  | a :: l1, b :: l2, h => by
    obtain ⟨hab, hrest⟩ := List.forall₂_cons.mp h
    obtain ⟨hl, hi⟩ := forall2_getD R d1 d2 l1 l2 hrest
    refine ⟨by simp [hl], fun e he => ?_⟩
    cases e with
    | zero => exact hab
    | succ e =>
      rw [List.getD_cons_succ, List.getD_cons_succ]
      exact hi e (by simpa using he)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem scVal_natAbs (s : Sc) : (scVal s).natAbs = s.2 := by
  obtain ⟨b, m⟩ := s
  cases b <;> simp [scVal]

theorem scVal_abs (s : Sc) : |((scVal s : ℤ) : ℝ)| = (s.2 : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, scVal_natAbs]
  simp

/-- the error bound of the checker for one evaluation dominates the real bound, in the units `2^-(2 S1 - r)` -/
theorem errOf_real (wabs eps sN n S SU S1 r : ℕ) (hr : r ≤ 2 * S1) :
    (wabs : ℝ) * (2 * (2 * ((eps : ℝ) / 2 ^ (S + S1 + SU)) * ((sN : ℝ) / 2 ^ S1) +
        (n : ℝ) * ((eps : ℝ) / 2 ^ (S + S1 + SU)) ^ 2)) * 2 ^ (2 * S1 - r) ≤
      ((2 * wabs * (2 * eps * (2 * sN * 2 ^ (S + SU) + n * eps)) : ℕ) : ℝ) / 2 ^ (2 * (S + SU) + r) := by
  have h2 : (2 : ℝ) ^ (2 * S1 - r) * 2 ^ r = 2 ^ (2 * S1) := by rw [← pow_add]; congr 1; omega
  have e1 : (wabs : ℝ) * (2 * (2 * ((eps : ℝ) / 2 ^ (S + S1 + SU)) * ((sN : ℝ) / 2 ^ S1) +
        (n : ℝ) * ((eps : ℝ) / 2 ^ (S + S1 + SU)) ^ 2)) * 2 ^ (2 * S1 - r) =
      ((wabs : ℝ) * (2 * eps * (2 * sN * 2 ^ (S + SU) + n * eps))) / 2 ^ (2 * (S + SU) + r) := by
    have h3 : (2 : ℝ) ^ (2 * (S + SU) + r) = 2 ^ S * 2 ^ S * (2 ^ SU * 2 ^ SU) * 2 ^ r := by
      rw [show 2 * (S + SU) + r = S + S + (SU + SU) + r by ring, pow_add, pow_add, pow_add, pow_add]
    have h4 : (2 : ℝ) ^ (S + S1 + SU) = 2 ^ S * 2 ^ S1 * 2 ^ SU := by rw [pow_add, pow_add]
    have h5 : (2 : ℝ) ^ (S + SU) = 2 ^ S * 2 ^ SU := by rw [pow_add]
    have h6 : (2 : ℝ) ^ (2 * S1 - r) = 2 ^ S1 * 2 ^ S1 / 2 ^ r := by
      rw [eq_div_iff (by positivity), h2, two_mul, pow_add]
    rw [h3, h4, h5, h6]
    field_simp
  rw [e1]
  have hnn : (0 : ℝ) ≤ (wabs : ℝ) * (2 * eps * (2 * sN * 2 ^ (S + SU) + n * eps)) := by positivity
  rw [div_le_div_iff_of_pos_right (by positivity)]
  push_cast
  linarith

end Direct8.V2
end
end

-- ===================== Direct8.V2.ScalT =====================
section


/-!
# Version 2, stage B: a scalar block at a point

`evalS_spec`: the local row of the directions of a scalar block at a point and its block of `T₀` are the digits
of polynomials `R e`, `RT` with `|R e (y) - 2^(2 S1 - r) · 1536 · (value of the block with L Dₑ Lᵀ)| ≤ err`, where
`err` is the error that the checker returns.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

variable {N S B W : ℕ}

/-- the value at a point of a scalar block with the matrix `L D Lᵀ`, `L` the factor of the certificate -/
def sVal (W hs cb S1 : ℕ) (Sp : SSpec) (d : ℕ) (b : ScalarBlockName) (a y : ℝ) (pt : Fin 3 → ℝ)
    (D : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) : ℝ :=
  ∑ i, ∑ j, (sL W hs cb S1 Sp d b y * D * (sL W hs cb S1 Sp d b y).transpose) i j *
    MvPolynomial.eval pt (scalarBilinearKernel b a d i j)

/-- the direction `e` of a scalar block of the certificate -/
def sDir (Sp : SSpec) (n e : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  cond (Sp.gath.getD e (false, 0)).1 (dirH n (Sp.gath.getD e (false, 0)).2) (dirT n (Sp.gath.getD e (false, 0)).2)

theorem sDir_symm (Sp : SSpec) (n e : ℕ) : (sDir Sp n e).IsSymm := by
  unfold sDir
  cases (Sp.gath.getD e (false, 0)).1
  · exact dirT_symm _ _
  · exact dirH_symm _ _

theorem sDir_rows (Sp : SSpec) (n e : ℕ) (i : Fin n) : ∑ k, |sDir Sp n e i k| ≤ 2 := by
  unfold sDir
  cases (Sp.gath.getD e (false, 0)).1
  · exact dirT_rows _ _ i
  · exact dirH_rows _ _ i

theorem cdivN_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (cdivN a b : ℝ) := by
  have h1 : a ≤ b * cdivN a b := by
    show a ≤ b * ((a + (b - 1)) / b)
    have h2 := Nat.div_add_mod (a + (b - 1)) b
    have h3 := Nat.mod_lt (a + (b - 1)) hb
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have : ((a : ℕ) : ℝ) ≤ ((b * cdivN a b : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  linarith

/-- the magnitude of a rounded coefficient -/
theorem natAbs_ediv_pow_le (c : ℤ) (Bd r : ℕ) (hc : c.natAbs ≤ Bd) : (c / 2 ^ r).natAbs ≤ Bd / 2 ^ r + 1 := by
  have hP : (0 : ℤ) < 2 ^ r := by positivity
  have hc' : |c| ≤ (Bd : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hc
  obtain ⟨h1, h2⟩ := abs_le.mp hc'
  have hup : c / 2 ^ r ≤ (Bd : ℤ) / 2 ^ r := Int.ediv_le_ediv hP h2
  have hlt : (Bd : ℤ) < ((Bd : ℤ) / 2 ^ r + 1) * 2 ^ r := Int.lt_ediv_add_one_mul_self _ hP
  have hlo : -((Bd : ℤ) / 2 ^ r + 1) ≤ c / 2 ^ r := by
    have h3 : -((Bd : ℤ) / 2 ^ r + 1) * 2 ^ r ≤ c := by linarith
    have h4 := Int.ediv_le_ediv hP h3
    rwa [Int.mul_ediv_cancel _ hP.ne'] at h4
  have : ((c / 2 ^ r).natAbs : ℤ) ≤ ((Bd / 2 ^ r + 1 : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs, abs_le]
    push_cast
    constructor <;> linarith
  exact_mod_cast this

theorem enc_rnd (W : ℕ) (h : ℤ) (g r : ℕ) (P : Polynomial ℤ) :
    enc W h g (fun t => P.coeff t / 2 ^ r) = enc W h g (rnd r P).coeff :=
  enc_congr (fun i _ => (coeff_rnd r P i).symm)

/-- the products of two transformed features have degree below `2 (N + 1) - 1` -/
theorem tPol_deg2 {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (Sp : SSpec) (fp : List FamP)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp) (L : ℕ) (w : ℕ → ℤ) (z : ℕ → ℕ → ℤ) (m : ℕ) :
    Deg (2 * (N + 1) - 1) (tPol W (N + 1) cert.cb Sp L w z m) ∧
      Deg (2 * (N + 1) - 1) (hPol W (N + 1) cert.cb Sp L w z m) :=
  ⟨Deg.sum _ _ (fun e _ => (conv2_deg (by omega) (fun k => phiZ_deg cert hcb Sp fp hS (z e) k)
      (fun k => phiZ_deg cert hcb Sp fp hS (z e) _) m).C_mul _),
   Deg.sum _ _ (fun e _ => (conv2_deg (by omega) (fun k => phiZ_deg cert hcb Sp fp hS (z e) k)
      (fun k => phiZ_deg cert hcb Sp fp hS (z e) k) m).C_mul _)⟩

/-- **A scalar block at a point.** -/
theorem evalS_spec (hg : Good N S B W) (hN : 1 ≤ N) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W)
    (hcbU : cert.cbU + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g) (hr : r + 1 ≤ W) (hrS : r ≤ 2 * cert.S1)
    {cts : List TM} {af : ℝ → ℝ}
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (hphys : ∀ y ∈ Set.Icc (-1 : ℝ) 1, physical (af y))
    (d : ℕ) (hd6 : 6 ≤ d) (b : ScalarBlockName) (Sp : SSpec) (F : Fam2) (fp : List FamP) (base : ℕ)
    (hL : LayB d b Sp F) (hfam : sbFam fp Sp = famPrep2 (mkCtx N S B W) (mkShp W g r) cert cts F)
    (hS : SOk (mkCtx N S B W) (mkShp W g r) cert fp Sp)
    (h8 : 8 ≤ cert.cube) (h10 : cert.cube ≤ 10)
    (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube) (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) :
    ∃ (R : ℕ → Polynomial ℤ) (RT : Polynomial ℤ),
      (evalS (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) (mkPt i0 i1 i2)).1 =
        ∑ e ∈ Finset.range Sp.gath.length, enc W (2 ^ (W - 1 - r)) g (R e).coeff * 2 ^ (W * g * e) ∧
      (evalS (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) (mkPt i0 i1 i2)).2.1 =
        enc W (2 ^ (W - 1 - r)) g RT.coeff ∧
      (∀ e, Deg g (R e) ∧ ∀ t', ((R e).coeff t').natAbs ≤
        (wBound cert.cube) * (dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) * dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp)) / 2 ^ r + 1) ∧
      (Deg g RT ∧ ∀ t', (RT.coeff t').natAbs ≤
        (wBound cert.cube) * (dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp) * dotN (sbZbs cert.cube Sp) (sbRowN (mkShp W g r) Sp)) / 2 ^ r + 1) ∧
      (∀ e, Deg (2 * (N + 1) - 1) (R e)) ∧ Deg (2 * (N + 1) - 1) RT ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        (∀ e, e < Sp.gath.length → |evR (R e) y - 2 ^ (2 * cert.S1 - r) * (1536 *
            sVal W (N + 1) cert.cb cert.S1 Sp d b (af y) y
              ![(((i0 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8]
              (sDir Sp (scalarBlockDimension b d) e))| ≤
          ((evalS (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) (mkPt i0 i1 i2)).2.2 : ℝ)) ∧
        |evR RT y - 2 ^ (2 * cert.S1 - r) * (1536 *
            sVal W (N + 1) cert.cb cert.S1 Sp d b (af y) y
              ![(((i0 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8, (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8]
              (dirT (scalarBlockDimension b d) (Sp.n - 1)))| ≤
          ((evalS (mkShp W g r) (sblock (mkCtx N S B W) (mkShp W g r) cert fp base Sp) (mkPt i0 i1 i2)).2.2 : ℝ) := by
  set sh := mkShp W g r with hsh
  set Bk := sblock (mkCtx N S B W) sh cert fp base Sp with hBk
  set vs := varsOf (mkPt i0 i1 i2) Sp.wk Sp.third Sp.par with hvs
  set dv : Sc × GenM × GenM := ((false, 0), ⟨0, 0, 0, []⟩, ⟨0, 0, 0, []⟩) with hdv
  set dR : ℝ × (Fin 3 → ℝ) × Bool := (0, ![0, 0, 0], false) with hdR
  set u : ℝ := (((i0 : ℤ) - 8 : ℤ) : ℝ) / 8 with hu
  set v : ℝ := (((i1 : ℤ) - 8 : ℤ) : ℝ) / 8 with hv'
  set t : ℝ := (((i2 : ℤ) - 8 : ℤ) : ℝ) / 8 with ht
  set sphi := dotN (sbZbs cert.cube Sp) (sbRowN sh Sp) with hsphi
  have hW2 : 2 ≤ W := by omega
  have hn : Sp.n = scalarBlockDimension b d := by rw [← hS.flen]; exact hL.free_len
  have hev : evalS sh Bk (mkPt i0 i1 i2) = evalFin sh Bk (prodGoR sh Bk vs ⟨0, 0⟩ ⟨0, 0⟩ 0) := rfl
  -- the evaluations of the point
  obtain ⟨hF2, hWb⟩ := point_evals cert.cube h8 h10 d b Sp F hL hS.kinds i0 i1 i2 h0 h1 h2
  obtain ⟨hlen, hidx⟩ := forall2_getD (EvRel cert.cube Sp) dv dR _ _ hF2
  have hidx' : ∀ e, ∃ zz : ℕ → ℤ, e < vs.length → (EvZ cert.cube Sp (vs.getD e dv) zz ∧
      ((scVal (vs.getD e dv).1 : ℤ) : ℝ) = ((evalsR b u v t).getD e dR).1 ∧
      ∀ m, m < (groupTags Sp.groups).length → (zz m : ℝ) = (kap ((groupTags Sp.groups).getD m ft0) : ℝ) *
        MvPolynomial.eval ((evalsR b u v t).getD e dR).2.1
          (rawFt ((evalsR b u v t).getD e dR).2.2 ((groupTags Sp.groups).getD m ft0))) := by
    intro e
    by_cases he : e < vs.length
    · obtain ⟨zz, hzz⟩ := hidx e he
      exact ⟨zz, fun _ => hzz⟩
    · exact ⟨fun _ => 0, fun he' => absurd he' he⟩
  choose z hz using hidx'
  set w : ℕ → ℤ := fun e => scVal (vs.getD e dv).1 with hw
  have hvz : ∀ e, e < vs.length → scVal (vs.getD e dv).1 = w e ∧ EvZ cert.cube Sp (vs.getD e dv) (z e) :=
    fun e he => ⟨rfl, (hz e he).1⟩
  obtain ⟨pt1, pt2, pt3⟩ := prod_poly hg cert hcb hgs Sp fp base hS vs w z hvz
  -- bounds
  have hrl : (sbRowN sh Sp).length = (groupTags Sp.groups).length := by
    unfold sbRowN sbAsc; rw [List.length_map, List.length_map, hS.rlen]
  have hsN : ∀ e, e < vs.length → sNz sh Sp (z e) ≤ sphi := by
    intro e he
    obtain ⟨_, _, _, _, _, _, _, hzb⟩ := (hz e he).1
    exact sNz_le Sp (z e) hzb hrl
  have hw2 : ∑ e ∈ Finset.range vs.length, 2 * (w e).natAbs ≤ (wBound cert.cube) := by
    rw [← list_map_sum_range_nat vs dv (fun v => 2 * (scVal v.1).natAbs)]
    exact hWb
  obtain ⟨bT, bH⟩ := tPol_bnd cert hcb hgs Sp fp hS vs.length w z sphi (wBound cert.cube) hsN hw2
  have hBd : (wBound cert.cube) * (sphi * sphi) < 2 ^ (W - 1) := lt_trans hS.wb (pow_sub2_lt hW2).1
  obtain ⟨f1, f2, f3⟩ := evalFin_spec cert hr Sp fp base hS (prodGoR sh Bk vs ⟨0, 0⟩ ⟨0, 0⟩ 0)
    (tPol W (N + 1) cert.cb Sp vs.length w z) (hPol W (N + 1) cert.cb Sp vs.length w z) _ hBd pt1 bT
    (fun hany => ⟨pt2 (by rw [sblock_hasH]; exact hany), bH⟩)
  -- the polynomials of the sources
  have hnpos := hS.npos
  have hsrcB : ∀ e, Deg g (srcPol Sp (tPol W (N + 1) cert.cb Sp vs.length w z) (hPol W (N + 1) cert.cb Sp vs.length w z) e) ∧
      ∀ t', ((srcPol Sp (tPol W (N + 1) cert.cb Sp vs.length w z) (hPol W (N + 1) cert.cb Sp vs.length w z) e).coeff t').natAbs ≤
        (wBound cert.cube) * (sphi * sphi) := by
    intro e
    have hsrc : (Sp.gath.getD e (false, 0)).2 < 2 * Sp.n - 1 := by
      by_cases he : e < Sp.gath.length
      · have hmem : Sp.gath.getD e (false, 0) ∈ Sp.gath := by
          rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem _
        exact srcOk_spec _ _ hS.src _ hmem
      · rw [List.getD_eq_default _ _ (by omega)]
        show 0 < 2 * Sp.n - 1
        omega
    unfold srcPol
    cases (Sp.gath.getD e (false, 0)).1
    · exact ⟨bT.deg _ hsrc, bT.coef _ hsrc⟩
    · exact ⟨bH.deg _ hsrc, bH.coef _ hsrc⟩
  have hTB : Deg g (tPol W (N + 1) cert.cb Sp vs.length w z (Sp.n - 1)) ∧
      ∀ t', ((tPol W (N + 1) cert.cb Sp vs.length w z (Sp.n - 1)).coeff t').natAbs ≤ (wBound cert.cube) * (sphi * sphi) :=
    ⟨bT.deg _ (by omega), bT.coef _ (by omega)⟩
  refine ⟨fun e => rnd r (srcPol Sp (tPol W (N + 1) cert.cb Sp vs.length w z)
      (hPol W (N + 1) cert.cb Sp vs.length w z) e),
    rnd r (tPol W (N + 1) cert.cb Sp vs.length w z (Sp.n - 1)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hev, f1]
    exact Finset.sum_congr rfl (fun e _ => by rw [enc_rnd])
  · rw [hev, f2, enc_rnd]
  · intro e
    refine ⟨(hsrcB e).1.rnd r, fun t' => ?_⟩
    rw [coeff_rnd]
    exact natAbs_ediv_pow_le _ _ r ((hsrcB e).2 t')
  · refine ⟨hTB.1.rnd r, fun t' => ?_⟩
    rw [coeff_rnd]
    exact natAbs_ediv_pow_le _ _ r (hTB.2 t')
  · intro e
    refine Deg.rnd ?_ r
    unfold srcPol
    cases (Sp.gath.getD e (false, 0)).1
    · exact (tPol_deg2 cert hcb Sp fp hS vs.length w z _).1
    · exact (tPol_deg2 cert hcb Sp fp hS vs.length w z _).2
  · exact Deg.rnd (tPol_deg2 cert hcb Sp fp hS vs.length w z _).1 r
  · intro y hy
    have hyabs : |y| ≤ 1 := abs_le.mpr hy
    have hphy := hphys y hy
    -- the error of a direction
    have hwR : ∀ e, e < (evalsR b u v t).length → (w e : ℝ) = ((evalsR b u v t).getD e dR).1 :=
      fun e he => (hz e (by rw [hlen]; exact he)).2.1
    have hzR : ∀ e, e < (evalsR b u v t).length → ∀ m, m < (groupTags Sp.groups).length →
        (z e m : ℝ) = (kap ((groupTags Sp.groups).getD m ft0) : ℝ) *
          MvPolynomial.eval ((evalsR b u v t).getD e dR).2.1
            (rawFt ((evalsR b u v t).getD e dR).2.2 ((groupTags Sp.groups).getD m ft0)) :=
      fun e he => (hz e (by rw [hlen]; exact he)).2.2
    -- the sum of the errors, in the units of the rounded rows
    have herr : ∀ (Dm : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ),
        Dm.IsSymm → (∀ i, ∑ k, |Dm i k| ≤ 2) → ∀ (P : Polynomial ℤ), Deg g P →
        evR P y = 2 ^ (2 * cert.S1) * ∑ e ∈ Finset.range vs.length, (w e : ℝ) *
          quad Dm (fun k => evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1)
            (fun k => evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1) →
        |evR (rnd r P) y - 2 ^ (2 * cert.S1 - r) * (1536 * sVal W (N + 1) cert.cb cert.S1 Sp d b (af y) y ![u, v, t] Dm)| ≤
          ((evalS sh Bk (mkPt i0 i1 i2)).2.2 : ℝ) := by
      intro Dm hDs hDr P hPd hPv
      have hbp := block_point hg hN cert hcb hcbU hgs hcts d hd6 b Sp F fp hL hfam hS y hy hphy u v t w z hwR hzR Dm hDs hDr
      rw [← hlen] at hbp
      have hrnd := abs_evR_rnd hPd r hyabs
      have h2r : (0 : ℝ) < 2 ^ r := by positivity
      have h2S : (2 : ℝ) ^ (2 * cert.S1 - r) * 2 ^ r = 2 ^ (2 * cert.S1) := by rw [← pow_add]; congr 1; omega
      -- the bound of the checker
      have hchk : (2 : ℝ) ^ (2 * cert.S1 - r) * (∑ e ∈ Finset.range vs.length, |(w e : ℝ)| *
          (2 * (2 * (((sbCm (mkCtx N S B W) sh fp Sp).1 : ℝ) * (sCz fp Sp (z e) : ℝ) / 2 ^ (S + cert.S1 + cert.SU)) *
              ((sNz sh Sp (z e) : ℝ) / 2 ^ cert.S1) +
            (scalarBlockDimension b d : ℝ) * (((sbCm (mkCtx N S B W) sh fp Sp).1 : ℝ) * (sCz fp Sp (z e) : ℝ) /
              2 ^ (S + cert.S1 + cert.SU)) ^ 2))) ≤
          (cdivN (prodGoR sh Bk vs ⟨0, 0⟩ ⟨0, 0⟩ 0).e (2 ^ (2 * (S + cert.SU) + r)) : ℝ) := by
        refine le_trans ?_ (cdivN_ge _ _ (Nat.two_pow_pos _))
        rw [pt3, Finset.mul_sum]
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_le_sum (fun e he => ?_)
        have h1 := errOf_real (vs.getD e dv).1.2 ((sbCm (mkCtx N S B W) sh fp Sp).1 * sCz fp Sp (z e))
          (sNz sh Sp (z e)) Sp.n S cert.SU cert.S1 r hrS
        have hwabs : |(w e : ℝ)| = ((vs.getD e dv).1.2 : ℝ) := scVal_abs _
        rw [hwabs, ← hn]
        have h3 : ((errOf Bk (vs.getD e dv).1.2 (Bk.phi * sCz fp Sp (z e)) (sNz sh Sp (z e)) : ℕ) : ℝ) =
            ((2 * (vs.getD e dv).1.2 * (2 * ((sbCm (mkCtx N S B W) sh fp Sp).1 * sCz fp Sp (z e)) *
              (2 * sNz sh Sp (z e) * 2 ^ (S + cert.SU) + Sp.n * ((sbCm (mkCtx N S B W) sh fp Sp).1 * sCz fp Sp (z e)))) : ℕ) : ℝ) := rfl
        rw [h3]
        push_cast at h1 ⊢
        linarith
      rw [hev, f3]
      push_cast
      -- combine
      have hkey : evR (rnd r P) y - 2 ^ (2 * cert.S1 - r) * (1536 * sVal W (N + 1) cert.cb cert.S1 Sp d b (af y) y ![u, v, t] Dm) =
          (2 ^ r * evR (rnd r P) y - evR P y) / 2 ^ r +
          2 ^ (2 * cert.S1 - r) * ((∑ e ∈ Finset.range vs.length, (w e : ℝ) *
            quad Dm (fun k => evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1)
              (fun k => evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1)) -
            1536 * sVal W (N + 1) cert.cb cert.S1 Sp d b (af y) y ![u, v, t] Dm) := by
        rw [hPv, ← h2S]
        field_simp
        ring
      rw [hkey]
      have ha : |(2 ^ r * evR (rnd r P) y - evR P y) / 2 ^ r| ≤ (g : ℝ) := by
        rw [abs_div, abs_of_pos h2r, div_le_iff₀ h2r, abs_sub_comm]
        exact hrnd
      have hb' : |(2 : ℝ) ^ (2 * cert.S1 - r) * ((∑ e ∈ Finset.range vs.length, (w e : ℝ) *
            quad Dm (fun k => evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1)
              (fun k => evR (phiZ W (N + 1) cert.cb Sp (z e) k.val) y / 2 ^ cert.S1)) -
            1536 * sVal W (N + 1) cert.cb cert.S1 Sp d b (af y) y ![u, v, t] Dm)| ≤
          (cdivN (prodGoR sh Bk vs ⟨0, 0⟩ ⟨0, 0⟩ 0).e (2 ^ (2 * (S + cert.SU) + r)) : ℝ) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * cert.S1 - r))]
        exact le_trans (mul_le_mul_of_nonneg_left hbp (by positivity)) hchk
      calc _ ≤ |(2 ^ r * evR (rnd r P) y - evR P y) / 2 ^ r| + |(2 : ℝ) ^ (2 * cert.S1 - r) * _| := abs_add_le _ _
        _ ≤ _ := by linarith
    refine ⟨fun e he => ?_, ?_⟩
    · refine herr (sDir Sp (scalarBlockDimension b d) e) (sDir_symm _ _ _) (sDir_rows _ _ _) _ (hsrcB e).1 ?_
      unfold srcPol sDir
      cases (Sp.gath.getD e (false, 0)).1
      · exact tPol_evR (N + 1) cert.cb cert.S1 Sp vs.length w z _ hn _ y
      · exact hPol_evR (N + 1) cert.cb cert.S1 Sp vs.length w z _ hn _ y
    · exact herr (dirT (scalarBlockDimension b d) (Sp.n - 1)) (dirT_symm _ _) (dirT_rows _ _) _ hTB.1
        (tPol_evR (N + 1) cert.cb cert.S1 Sp vs.length w z _ hn _ y)

end Direct8.V2
end
end

-- ===================== Direct8.V2.MomA =====================
section


/-!
# Version 2, stage A of the moment blocks: Taylor models of the moments

`momentPL_eok`: the models that the checker computes for the block `k` (`momentPL`) enclose the moments
`momentP k i` of the Lean proof at the height `af y`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

variable {N S B W : ℕ}

/-! ## Linear combinations of models -/

theorem linGoT_ok (c : Ctx) : ∀ (ts : List Term) (a : Acc),
    (Direct8.linGo c (ts.map (·.1)) (ts.map (·.2.1)) a).ok = true → a.ok = true ∧ ∀ t ∈ ts, t.2.1.ok = true
  | [], a, h => ⟨h, fun t ht => by simp at ht⟩
  | t :: ts, a, h => by
    have h' : (Direct8.linGo c (ts.map (·.1)) (ts.map (·.2.1)) (accStep c a t.1.1 t.1.2 t.2.1)).ok = true := h
    obtain ⟨h1, h2⟩ := linGoT_ok c ts _ h'
    have h3 : (a.ok && t.2.1.ok && Nat.blt t.1.2 c.twoB) = true := h1
    simp only [Bool.and_eq_true] at h3
    refine ⟨h3.1.1, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact h3.1.2
    · exact h2 u hu'

/-- a linear combination of models that enclose their functions when their flags hold -/
theorem lin_eok (hg : Good N S B W) (ts : List Term)
    (hts : ∀ t ∈ ts, |t.2.2.1 - (if t.1.1 then -(t.1.2 : ℝ) else t.1.2) / 2 ^ S| ≤ 1 / 2 ^ S ∧
      EOK (mkCtx N S B W) t.2.1 t.2.2.2) :
    EOK (mkCtx N S B W) (Direct8.lin (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1)))
      (fun x => (ts.map (fun t => t.2.2.1 * t.2.2.2 x)).sum) := by
  intro hok
  have hok' : (Direct8.linFin (mkCtx N S B W) (Direct8.linGo (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1))
      ⟨0, 0, 0, 0, 0, true⟩)).ok = true := by
    have e : Direct8.lin (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1)) =
        Direct8.linFin (mkCtx N S B W) (Direct8.linGo (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1)) ⟨0, 0, 0, 0, 0, true⟩) := by
      show Direct8.linFin _ (Direct8.linGoR _ _ _ _) = _
      rw [Direct8.linGoR_eq]
    rw [← e]; exact hok
  have hacc : (Direct8.linGo (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1)) ⟨0, 0, 0, 0, 0, true⟩).ok = true := by
    have h3 : ((Direct8.linGo (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1)) ⟨0, 0, 0, 0, 0, true⟩).ok &&
        Nat.blt (Direct8.linGo (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1)) ⟨0, 0, 0, 0, 0, true⟩).ss
          (Nat.pow 2 (Nat.mul 2 (mkCtx N S B W).B)) &&
        Nat.blt (ssum (mkCtx N S B W) (Nat.shiftRight (Nat.land (Nat.add
          (Direct8.linGo (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1)) ⟨0, 0, 0, 0, 0, true⟩).aa
            (mkCtx N S B W).ceilAdd) (mkCtx N S B W).rmask) (mkCtx N S B W).S)) (mkCtx N S B W).twoB) = true := hok'
    simp only [Bool.and_eq_true] at h3
    exact h3.1.1
  obtain ⟨_, hall⟩ := linGoT_ok _ ts _ hacc
  exact lin_sound hg ts (fun t ht => ⟨(hts t ht).1, (hts t ht).2 (hall t ht)⟩) hok

/-! ## Tables of powers -/

theorem powersFrom_eok (hg : Good N S B W) {T : TM} {f : ℝ → ℝ} (hT : EOK (mkCtx N S B W) T f) :
    ∀ (n : ℕ) (cur : TM) (g' : ℝ → ℝ), EOK (mkCtx N S B W) cur g' → ∀ j, j < n →
      EOK (mkCtx N S B W) ((powersFrom (rmul (mkCtx N S B W)) T n cur).getD j zeroTM) (fun x => g' x * f x ^ j)
  | 0, _, _, _, j, hj => by omega
  | n + 1, cur, g', hc, 0, _ => by
    show EOK _ cur _
    exact hc.congr (fun t _ => by simp)
  | n + 1, cur, g', hc, j + 1, hj => by
    show EOK _ ((powersFrom (rmul (mkCtx N S B W)) T n (rmul (mkCtx N S B W) cur T)).getD j zeroTM) _
    exact (powersFrom_eok hg hT n _ _ (rmul_eok hg hc hT) j (by omega)).congr (fun t _ => by ring)

theorem powers_eok (hg : Good N S B W) {T : TM} {f : ℝ → ℝ} (hT : EOK (mkCtx N S B W) T f) (n j : ℕ) (hj : j ≤ n) :
    EOK (mkCtx N S B W) ((powers (rmul (mkCtx N S B W)) (tone (mkCtx N S B W)) T n).getD j zeroTM)
      (fun x => f x ^ j) :=
  (powersFrom_eok hg hT (n + 1) _ _ (tone_eok hg) j (by omega)).congr (fun t _ => by ring)

/-! ## The sums `momentR` -/

theorem choose_eq : ∀ (n k : ℕ), Direct8.choose n k = n.choose k
  | _, 0 => by simp [Direct8.choose]
  | 0, k + 1 => by simp [Direct8.choose]
  | n + 1, k + 1 => by
    show Direct8.choose n k + Direct8.choose n (k + 1) = _
    rw [choose_eq n k, choose_eq n (k + 1), Nat.choose_succ_succ]

/-- the terms of `momentRGo`, with their meaning -/
def momTerms (c : Ctx) (k : ℕ) (cp dp ap : List TM) (cf df af : ℝ → ℝ) : ℕ → List Term
  | 0 => []
  | j + 1 =>
    if j % 2 = 0 ∧ j ≤ k then
      ((Nat.beq ((j / 2) % 2) 1, Nat.mul (Direct8.choose k j) c.twoS),
       rmul c (rmul c (cp.getD (k - j) zeroTM) (dp.getD j zeroTM)) (ap.getD ((k - j - k % 2) / 2) zeroTM),
       (k.choose j : ℝ) * (-1) ^ (j / 2),
       fun x => cf x ^ (k - j) * df x ^ j * af x ^ ((k - j - k % 2) / 2)) :: momTerms c k cp dp ap cf df af j
    else momTerms c k cp dp ap cf df af j

theorem momentRGo_terms (c : Ctx) (k : ℕ) (cp dp ap : List TM) (cf df af : ℝ → ℝ) : ∀ n,
    momentRGo c k cp dp ap n =
      ((momTerms c k cp dp ap cf df af n).map (·.1), (momTerms c k cp dp ap cf df af n).map (·.2.1))
  | 0 => rfl
  | j + 1 => by
    show (cond (Nat.beq (j % 2) 0 && Nat.ble j k) _ (momentRGo c k cp dp ap j)) = _
    rw [momentRGo_terms c k cp dp ap cf df af j]
    by_cases h : j % 2 = 0 ∧ j ≤ k
    · have hb : (Nat.beq (j % 2) 0 && Nat.ble j k) = true := by
        rw [Bool.and_eq_true, nbeq_iff, ble_true_iff]; exact h
      rw [hb]
      simp only [momTerms, if_pos h, cond_true, List.map_cons]
    · have hb : (Nat.beq (j % 2) 0 && Nat.ble j k) = false := by
        rw [Bool.eq_false_iff]
        intro hb
        rw [Bool.and_eq_true, nbeq_iff, ble_true_iff] at hb
        exact h hb
      rw [hb]
      simp only [momTerms, if_neg h, cond_false]

theorem momTerms_sum (c : Ctx) (k : ℕ) (cp dp ap : List TM) (cf df af : ℝ → ℝ) (x : ℝ) : ∀ n, n ≤ k + 1 →
    ((momTerms c k cp dp ap cf df af n).map (fun t => t.2.2.1 * t.2.2.2 x)).sum =
      ∑ j ∈ (Finset.range n).filter (fun j => j % 2 = 0),
        (k.choose j : ℝ) * cf x ^ (k - j) * df x ^ j * (-1) ^ (j / 2) * af x ^ ((k - j - k % 2) / 2)
  | 0, _ => by simp [momTerms]
  | j + 1, hj => by
    have ih := momTerms_sum c k cp dp ap cf df af x j (by omega)
    rw [Finset.sum_filter] at ih ⊢
    rw [Finset.sum_range_succ, ← ih]
    by_cases h : j % 2 = 0
    · have h' : j % 2 = 0 ∧ j ≤ k := ⟨h, by omega⟩
      simp only [momTerms, if_pos h', List.map_cons, List.sum_cons, if_pos h]
      ring
    · have h' : ¬ (j % 2 = 0 ∧ j ≤ k) := fun hh => h hh.1
      simp only [momTerms, if_neg h', if_neg h, add_zero]

theorem neg_one_pow_half (j : ℕ) : ((-1 : ℝ)) ^ j = if j % 2 = 1 then -1 else 1 := by
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow, if_neg (by have := Nat.even_iff.mp he; omega)]
  · rw [ho.neg_one_pow, if_pos (Nat.odd_iff.mp ho)]

theorem momentR_eok (hg : Good N S B W) (k : ℕ) {cp dp ap : List TM} {cf df af : ℝ → ℝ}
    (hc : ∀ j, j ≤ k → EOK (mkCtx N S B W) (cp.getD j zeroTM) (fun x => cf x ^ j))
    (hd : ∀ j, j ≤ k → EOK (mkCtx N S B W) (dp.getD j zeroTM) (fun x => df x ^ j))
    (ha : ∀ j, j ≤ k → EOK (mkCtx N S B W) (ap.getD j zeroTM) (fun x => af x ^ j)) :
    EOK (mkCtx N S B W) (Direct8.momentR (mkCtx N S B W) k cp dp ap)
      (fun x => Blueprint.Thomson.Finite.momentR k (cf x) (df x) (af x)) := by
  have hval : ∀ n, ∀ t ∈ momTerms (mkCtx N S B W) k cp dp ap cf df af n,
      |t.2.2.1 - (if t.1.1 then -(t.1.2 : ℝ) else t.1.2) / 2 ^ S| ≤ 1 / 2 ^ S ∧ EOK (mkCtx N S B W) t.2.1 t.2.2.2 := by
    intro n
    induction n with
    | zero => intro t ht; simp [momTerms] at ht
    | succ j ih =>
      intro t ht
      by_cases h : j % 2 = 0 ∧ j ≤ k
      · simp only [momTerms, if_pos h, List.mem_cons] at ht
        rcases ht with rfl | ht
        · refine ⟨?_, rmul_eok hg (rmul_eok hg (hc _ (by omega)) (hd _ h.2)) (ha _ (by omega))⟩
          have hS : ((2 : ℝ) ^ S) ≠ 0 := by positivity
          have e : (if Nat.beq ((j / 2) % 2) 1 = true then -((Nat.mul (Direct8.choose k j) (mkCtx N S B W).twoS : ℕ) : ℝ)
              else ((Nat.mul (Direct8.choose k j) (mkCtx N S B W).twoS : ℕ) : ℝ)) / 2 ^ S =
              (k.choose j : ℝ) * (-1) ^ (j / 2) := by
            rw [neg_one_pow_half, choose_eq]
            have h2 : ((Nat.mul (k.choose j) (mkCtx N S B W).twoS : ℕ) : ℝ) = (k.choose j : ℝ) * 2 ^ S := by
              show ((k.choose j * 2 ^ S : ℕ) : ℝ) = _
              push_cast; ring
            rw [h2]
            by_cases hp : (j / 2) % 2 = 1
            · rw [if_pos ((nbeq_iff _ _).mpr hp), if_pos hp]; field_simp
            · rw [if_neg (fun hb => hp ((nbeq_iff _ _).mp hb)), if_neg hp]; field_simp
          show |(k.choose j : ℝ) * (-1) ^ (j / 2) - _| ≤ _
          rw [e, sub_self, abs_zero]
          positivity
        · exact ih t ht
      · simp only [momTerms, if_neg h] at ht
        exact ih t ht
  have hlin := lin_eok hg (momTerms (mkCtx N S B W) k cp dp ap cf df af (k + 1)) (hval (k + 1))
  have hdef : Direct8.momentR (mkCtx N S B W) k cp dp ap = refresh (mkCtx N S B W)
      (Direct8.lin (mkCtx N S B W) ((momTerms (mkCtx N S B W) k cp dp ap cf df af (k + 1)).map (·.1))
        ((momTerms (mkCtx N S B W) k cp dp ap cf df af (k + 1)).map (·.2.1))) := by
    show refresh _ (Direct8.lin _ (momentRGo (mkCtx N S B W) k cp dp ap (k + 1)).1
      (momentRGo (mkCtx N S B W) k cp dp ap (k + 1)).2) = _
    rw [momentRGo_terms (mkCtx N S B W) k cp dp ap cf df af (k + 1)]
  rw [hdef]
  refine (refresh_eok hg hlin).congr (fun x _ => ?_)
  rw [momTerms_sum _ k cp dp ap cf df af x (k + 1) (le_refl _)]
  rfl

/-! ## The moments -/

theorem length_momentPs (c : Ctx) (k : ℕ) (ap pA pB pC pD : List TM) (r1 r2 r3 : TM) : ∀ cnt,
    (momentPs c k ap pA pB pC pD r1 r2 r3 cnt).length = cnt
  | 0 => rfl
  | n + 1 => by
    show (momentPs c k ap pA pB pC pD r1 r2 r3 n ++ [_]).length = _
    rw [List.length_append, length_momentPs c k ap pA pB pC pD r1 r2 r3 n]
    rfl

theorem scal_exact (m : ℕ) : |(m : ℝ) - (if false = true then -((Nat.mul m (2 ^ S) : ℕ) : ℝ)
    else ((Nat.mul m (2 ^ S) : ℕ) : ℝ)) / 2 ^ S| ≤ 1 / 2 ^ S := by
  have h : ((Nat.mul m (2 ^ S) : ℕ) : ℝ) / 2 ^ S = m := by
    show ((m * 2 ^ S : ℕ) : ℝ) / 2 ^ S = m
    push_cast; field_simp
  simp only [Bool.false_eq_true, if_false]
  rw [h, sub_self, abs_zero]
  positivity

theorem momentPs_eok (hg : Good N S B W) (k : ℕ) {ap pA pB pC pD : List TM} {r1 r2 r3 : TM} {af : ℝ → ℝ}
    (hap : EOK (mkCtx N S B W) (ap.getD (k / 2) zeroTM) (fun x => af x ^ (k / 2)))
    (h1 : EOK (mkCtx N S B W) r1 (fun x => Blueprint.Thomson.Finite.momentR k 1 1 (af x)))
    (h2 : EOK (mkCtx N S B W) r2
      (fun x => Blueprint.Thomson.Finite.momentR k (-1 - 1 / Real.sqrt 2) (1 / Real.sqrt 2) (af x)))
    (h3 : EOK (mkCtx N S B W) r3
      (fun x => Blueprint.Thomson.Finite.momentR k (-1 + 1 / Real.sqrt 2) (1 / Real.sqrt 2) (af x))) :
    ∀ (cnt : ℕ),
      (∀ n, n < cnt → EOK (mkCtx N S B W) (pA.getD n zeroTM) (fun x => ctR (af x) 0 ^ n)) →
      (∀ n, n < cnt → EOK (mkCtx N S B W) (pB.getD n zeroTM) (fun x => ctR (af x) 1 ^ n)) →
      (∀ n, n < cnt → EOK (mkCtx N S B W) (pC.getD n zeroTM) (fun x => ctR (af x) 2 ^ n)) →
      (∀ n, n < cnt → EOK (mkCtx N S B W) (pD.getD n zeroTM) (fun x => ctR (af x) 3 ^ n)) →
      ∀ i, i < cnt → EOK (mkCtx N S B W) ((momentPs (mkCtx N S B W) k ap pA pB pC pD r1 r2 r3 cnt).getD i zeroTM)
        (fun x => momentP k i (af x))
  | 0, _, _, _, _, i, hi => by omega
  | n + 1, hA, hB, hC, hD, i, hi => by
    have hdef : momentPs (mkCtx N S B W) k ap pA pB pC pD r1 r2 r3 (n + 1) =
        momentPs (mkCtx N S B W) k ap pA pB pC pD r1 r2 r3 n ++
        [cond (Nat.beq k 0)
          (addC (mkCtx N S B W) false (mkCtx N S B W).twoS 0 (Direct8.lin (mkCtx N S B W)
            [(false, Nat.mul 2 (mkCtx N S B W).twoS), (false, (mkCtx N S B W).twoS),
             (false, Nat.mul 2 (mkCtx N S B W).twoS), (false, Nat.mul 2 (mkCtx N S B W).twoS)]
            [pA.getD n zeroTM, pB.getD n zeroTM, pC.getD n zeroTM, pD.getD n zeroTM]))
          (Direct8.lin (mkCtx N S B W)
            [(false, Nat.mul (Nat.pow 2 k) (mkCtx N S B W).twoS), (false, Nat.mul 2 (mkCtx N S B W).twoS),
             (false, Nat.mul 2 (mkCtx N S B W).twoS), (false, Nat.mul 2 (mkCtx N S B W).twoS)]
            [rmul (mkCtx N S B W) (ap.getD (k / 2) zeroTM) (pB.getD n zeroTM), rmul (mkCtx N S B W) (pA.getD n zeroTM) r1,
             rmul (mkCtx N S B W) (pC.getD n zeroTM) r2, rmul (mkCtx N S B W) (pD.getD n zeroTM) r3])] := rfl
    rw [hdef]
    have hlen := length_momentPs (mkCtx N S B W) k ap pA pB pC pD r1 r2 r3 n
    by_cases hin : i < n
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hin)]
      exact momentPs_eok hg k hap h1 h2 h3 n (fun m hm => hA m (by omega)) (fun m hm => hB m (by omega))
        (fun m hm => hC m (by omega)) (fun m hm => hD m (by omega)) i hin
    · have hi' : i = n := by omega
      subst hi'
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self, List.getD_cons_zero]
      have eA := hA i (by omega)
      have eB := hB i (by omega)
      have eC := hC i (by omega)
      have eD := hD i (by omega)
      have c0 : ∀ a : ℝ, contacts a 0 = ctR a 0 := fun a => ctR_eq a 0
      have c1 : ∀ a : ℝ, contacts a 1 = ctR a 1 := fun a => ctR_eq a 1
      have c2 : ∀ a : ℝ, contacts a 2 = ctR a 2 := fun a => ctR_eq a 2
      have c3 : ∀ a : ℝ, contacts a 3 = ctR a 3 := fun a => ctR_eq a 3
      by_cases hk0 : k = 0
      · subst hk0
        show EOK _ (addC _ false _ 0 (Direct8.lin _ _ _)) _
        have hlin := lin_eok hg
          [((false, Nat.mul 2 (2 ^ S)), pA.getD i zeroTM, (2 : ℝ), fun x => ctR (af x) 0 ^ i),
           ((false, Nat.mul 1 (2 ^ S)), pB.getD i zeroTM, (1 : ℝ), fun x => ctR (af x) 1 ^ i),
           ((false, Nat.mul 2 (2 ^ S)), pC.getD i zeroTM, (2 : ℝ), fun x => ctR (af x) 2 ^ i),
           ((false, Nat.mul 2 (2 ^ S)), pD.getD i zeroTM, (2 : ℝ), fun x => ctR (af x) 3 ^ i)]
          (by
            intro t ht
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl
            · exact ⟨by simpa using scal_exact (S := S) 2, eA⟩
            · exact ⟨by simpa using scal_exact (S := S) 1, eB⟩
            · exact ⟨by simpa using scal_exact (S := S) 2, eC⟩
            · exact ⟨by simpa using scal_exact (S := S) 2, eD⟩)
        have hadd := addC_eok hg hlin false (2 ^ S) 0 1 (by simp)
        have e1 : Nat.mul 1 (2 ^ S) = 2 ^ S := Nat.one_mul _
        simp only [List.map_cons, List.map_nil, e1] at hadd
        refine hadd.congr (fun x _ => ?_)
        simp only [List.sum_cons, List.sum_nil, momentP, if_true, c0, c1, c2, c3]
        ring
      · have hb : Nat.beq k 0 = false := by
          rw [Bool.eq_false_iff]; intro hb; exact hk0 ((nbeq_iff _ _).mp hb)
        rw [hb]
        show EOK _ (Direct8.lin _ _ _) _
        have hlin := lin_eok hg
          [((false, Nat.mul (Nat.pow 2 k) (2 ^ S)), rmul (mkCtx N S B W) (ap.getD (k / 2) zeroTM) (pB.getD i zeroTM),
              ((2 ^ k : ℕ) : ℝ), fun x => af x ^ (k / 2) * ctR (af x) 1 ^ i),
           ((false, Nat.mul 2 (2 ^ S)), rmul (mkCtx N S B W) (pA.getD i zeroTM) r1, (2 : ℝ),
              fun x => ctR (af x) 0 ^ i * Blueprint.Thomson.Finite.momentR k 1 1 (af x)),
           ((false, Nat.mul 2 (2 ^ S)), rmul (mkCtx N S B W) (pC.getD i zeroTM) r2, (2 : ℝ),
              fun x => ctR (af x) 2 ^ i *
                Blueprint.Thomson.Finite.momentR k (-1 - 1 / Real.sqrt 2) (1 / Real.sqrt 2) (af x)),
           ((false, Nat.mul 2 (2 ^ S)), rmul (mkCtx N S B W) (pD.getD i zeroTM) r3, (2 : ℝ),
              fun x => ctR (af x) 3 ^ i *
                Blueprint.Thomson.Finite.momentR k (-1 + 1 / Real.sqrt 2) (1 / Real.sqrt 2) (af x))]
          (by
            intro t ht
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl
            · exact ⟨by simpa using scal_exact (S := S) (2 ^ k), rmul_eok hg hap eB⟩
            · exact ⟨by simpa using scal_exact (S := S) 2, rmul_eok hg eA h1⟩
            · exact ⟨by simpa using scal_exact (S := S) 2, rmul_eok hg eC h2⟩
            · exact ⟨by simpa using scal_exact (S := S) 2, rmul_eok hg eD h3⟩)
        simp only [List.map_cons, List.map_nil] at hlin
        refine hlin.congr (fun x _ => ?_)
        simp only [List.sum_cons, List.sum_nil, momentP, if_neg hk0, c0, c1, c2, c3]
        push_cast
        ring

/-- **The models of the moments of a block.** -/
theorem momentPL_eok (hg : Good N S B W) {IR2 A : TM} {cts : List TM} {af : ℝ → ℝ}
    (hI : EOK (mkCtx N S B W) IR2 (fun _ => (Real.sqrt 2)⁻¹)) (hA : EOK (mkCtx N S B W) A af)
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (d k : ℕ) (hk : k ≤ d) (i : ℕ) (hi : i ≤ d - k) :
    EOK (mkCtx N S B W) ((momentPL (mkCtx N S B W) d IR2 A cts k).getD i zeroTM) (fun x => momentP k i (af x)) := by
  have hone : EOK (mkCtx N S B W) (tone (mkCtx N S B W)) (fun _ => (1 : ℝ)) := tone_eok hg
  have hcC : EOK (mkCtx N S B W) (neg (mkCtx N S B W) (addC (mkCtx N S B W) false (mkCtx N S B W).twoS 0 IR2))
      (fun _ => -1 - 1 / Real.sqrt 2) :=
    (neg_eok (addC_eok hg hI false (2 ^ S) 0 1 (by simp)) rfl).congr (fun t _ => by rw [one_div]; ring)
  have hcD : EOK (mkCtx N S B W) (addC (mkCtx N S B W) true (mkCtx N S B W).twoS 0 IR2)
      (fun _ => -1 + 1 / Real.sqrt 2) :=
    (addC_eok hg hI true (2 ^ S) 0 (-1) (by simp)).congr (fun t _ => by rw [one_div]; ring)
  have hIR : EOK (mkCtx N S B W) IR2 (fun _ => 1 / Real.sqrt 2) := hI.congr (fun t _ => by rw [one_div])
  have hap := fun j (hj : j ≤ d) => powers_eok hg hA d j hj
  show EOK _ ((momentPs (mkCtx N S B W) k _ _ _ _ _ _ _ _ (d - k + 1)).getD i zeroTM) _
  refine momentPs_eok hg k (hap _ (by omega)) ?_ ?_ ?_ (d - k + 1)
    (fun n hn => powers_eok hg (hcts 0 (by norm_num)) d n (by omega))
    (fun n hn => powers_eok hg (hcts 1 (by norm_num)) d n (by omega))
    (fun n hn => powers_eok hg (hcts 2 (by norm_num)) d n (by omega))
    (fun n hn => powers_eok hg (hcts 3 (by norm_num)) d n (by omega)) i (by omega)
  · exact momentR_eok hg k (fun j hj => powers_eok hg hone d j (by omega))
      (fun j hj => powers_eok hg hone d j (by omega)) (fun j hj => hap j (by omega))
  · exact momentR_eok hg k (fun j hj => powers_eok hg hcC d j (by omega))
      (fun j hj => powers_eok hg hIR d j (by omega)) (fun j hj => hap j (by omega))
  · exact momentR_eok hg k (fun j hj => powers_eok hg hcD d j (by omega))
      (fun j hj => powers_eok hg hIR d j (by omega)) (fun j hj => hap j (by omega))

end Direct8.V2
end
end

-- ===================== Direct8.V2.Mom =====================
section


/-!
# Version 2: the moment blocks (real numbers)

The matrix `ν = N L` of a moment block (`N` the kernel matrix of the pivot): its rows of the free monomials
are the rows of `L` (`mom_free`), and its columns are annihilated by the moments `P` (`mom_ann`), which
determines the row of the pivot. `piv12`: the pivots of the degree 12.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open Blueprint.Thomson.Finite Blueprint.Thomson Direct8

/-- the moment pivots `[0, 3, 2, 1, 0, 0]` of the degree 12 -/
def piv12 : MomentPivots 6 := fun k => ⟨![0, 3, 2, 1, 0, 0] k, by fin_cases k <;> decide⟩

theorem piv12_valid : ValidMomentPivots piv12 := by
  intro k
  refine ⟨⟨k.val, by omega⟩, ?_⟩
  fin_cases k <;> rfl

theorem mom_free (a : ℝ) (d : ℕ) (p : MomentPivots d) (k : Fin d) (L : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ)
    (i k' : Fin (d - k.val)) :
    (momentKernelMatrix a d p k * L) ((p k).succAbove i) k' = L i k' := by
  have h : ∀ j, momentKernelMatrix a d p k ((p k).succAbove i) j = if i = j then 1 else 0 := by
    intro j
    have := momentNullspaceColumn_free (fun r : Fin (d - k.val + 1) => momentP k.val r.val a) (p k)
      (finSuccAboveEquiv (p k) i) (finSuccAboveEquiv (p k) j)
    have e : ((finSuccAboveEquiv (p k)) i).val = (p k).succAbove i := rfl
    rw [e] at this
    simpa [momentKernelMatrix] using this
  simp [Matrix.mul_apply, h]

theorem mom_ann (a : ℝ) (d : ℕ) (p : MomentPivots d) (k : Fin d) (L : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ)
    (hP : momentP k.val (p k).val a ≠ 0) (k' : Fin (d - k.val)) :
    ∑ r, momentP k.val r.val a * (momentKernelMatrix a d p k * L) r k' = 0 := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h := momentNullspaceColumn_dot (fun r : Fin (d - k.val + 1) => momentP k.val r.val a) (p k) hP
    (finSuccAboveEquiv (p k) j)
  have h2 : ∑ r, momentP k.val r.val a * (momentKernelMatrix a d p k r j * L j k') =
      (∑ r, momentP k.val r.val a * momentKernelMatrix a d p k r j) * L j k' := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun r _ => by ring)
  rw [h2]
  have h3 : ∑ r, momentP k.val r.val a * momentKernelMatrix a d p k r j = 0 := h
  rw [h3, zero_mul]

end Direct8.V2
end
end

-- ===================== Direct8.V2.MomB =====================
section


/-!
# Version 2, stage A of the moment blocks: the factor and the error of the pivot row

For a moment block `k` whose flag holds:
* `mL`: the real factor of the block (the rows of the free monomials, with the scales `8^(row + k)`), invertible
  (`mL_isUnit`);
* `mom_pivot_error`: the row of the pivot of the true matrix `ν = N L` differs from the row of the certificate by
  at most `eps · 8^(k + p) / (cube^p 2^(S1 + 2 S))` (sum over the columns, `p` the pivot);
* `mom_feature_error`: so do the transformed features at the values `U / 8` of the grid (divided by `8^k`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-! ## The fields of a prepared moment block -/

/-- the rows of a moment block as signed numbers -/
def mAsc (sh : Shp) (S : MSpec) : List SN := S.rows.map (fun bs => (packGo sh.G false bs 0 0 0).norm)

def mRowN (sh : Shp) (S : MSpec) : List ℕ :=
  (mAsc sh S).map (fun a => normOf sh.W (Nat.mul S.n sh.g) ⟨cond a.ng 0 a.m, cond a.ng a.m 0⟩)

/-- the norm of the residual of the annihilation, with the errors of the models -/
def mRn (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) (S : MSpec) : ℕ :=
  Nat.add (normOf sh.W (Nat.mul S.n sh.g)
      (linGoR (tmScalars c (momentPL c cert.d IR2 A cts k) (momKaps k (S.n + 1) 0)) (mAsc sh S) 0 0))
    (dotN (tmErrL (momentPL c cert.d IR2 A cts k) (momKaps k (S.n + 1) 0)) (mRowN sh S))

/-- the model of the reciprocal of the moment of the pivot -/
def mRi (c : Ctx) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) : TM :=
  recip c ((momentPL c cert.d IR2 A cts k).getD (cert.mpiv.getD k 0) zeroTM)
    (ofPQ c (cert.rw.getD k (0, 0)).1 (cert.rw.getD k (0, 0)).2 0)

theorem mblock_n (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) (S : MSpec) :
    (mblock c sh cert IR2 A cts k S).n = S.n := rfl

theorem mblock_asc (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) (S : MSpec) :
    (mblock c sh cert IR2 A cts k S).asc = mAsc sh S := rfl

theorem mblock_str (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) (S : MSpec) :
    (mblock c sh cert IR2 A cts k S).str =
      S.rows.map (fun bs => (packGo (Nat.mul sh.G S.n) false bs 0 0 0).norm) := rfl

theorem mblock_eps (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) (S : MSpec) :
    (mblock c sh cert IR2 A cts k S).eps =
      cdivN (Nat.mul (Nat.mul (mRn c sh cert IR2 A cts k S) (rangeX c (mRi c cert IR2 A cts k)))
        (Nat.pow cert.cube (cert.mpiv.getD k 0))) (Nat.pow 8 (Nat.add k (cert.mpiv.getD k 0))) := rfl

theorem mblock_sphi (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) (S : MSpec) :
    (mblock c sh cert IR2 A cts k S).sphi = dotN (powersR cert.cube (S.n + 1) 1) (mRowN sh S) := rfl

theorem mblock_ok (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) (S : MSpec) :
    (mblock c sh cert IR2 A cts k S).ok =
      (tmOk (momentPL c cert.d IR2 A cts k) && (mRi c cert IR2 A cts k).ok &&
        rowsOk (mkDigC sh.W c.m cert.cb) S.n S.rows && Nat.beq S.rows.length (S.n + 1) &&
        Nat.beq (Nat.add S.n k) cert.d && Nat.ble (cert.mpiv.getD k 0) S.n && pivKeyOk k (cert.mpiv.getD k 0) &&
        Nat.blt (dotN (tmBoundL (momentPL c cert.d IR2 A cts k) (momKaps k (S.n + 1) 0)) (mRowN sh S))
          (Nat.pow 2 (Nat.sub sh.W 2)) &&
        triOk sh.W c.m S.rows (momFree (cert.mpiv.getD k 0) (S.n + 1) 0) 0 &&
        natListEq (flagged S.gath) (diagSrc S.n S.n 0) && srcOkM (Nat.mul S.n S.n) S.gath &&
        Nat.blt (Nat.mul (Nat.mul S.n c.m) (Nat.pow 2 cert.cb)) (Nat.pow 2 (Nat.sub sh.W 2))) := rfl

/-- the facts of the flag of a moment block -/
structure MOk (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) (S : MSpec) : Prop where
  tm : tmOk (momentPL c cert.d IR2 A cts k) = true
  ri : (mRi c cert IR2 A cts k).ok = true
  rows : rowsOk (mkDigC sh.W c.m cert.cb) S.n S.rows = true
  rlen : S.rows.length = S.n + 1
  nk : S.n + k = cert.d
  ple : cert.mpiv.getD k 0 ≤ S.n
  key : pivKeyOk k (cert.mpiv.getD k 0) = true
  bnd : dotN (tmBoundL (momentPL c cert.d IR2 A cts k) (momKaps k (S.n + 1) 0)) (mRowN sh S) < 2 ^ (sh.W - 2)
  tri : triOk sh.W c.m S.rows (momFree (cert.mpiv.getD k 0) (S.n + 1) 0) 0 = true
  flag : natListEq (flagged S.gath) (diagSrc S.n S.n 0) = true
  src : srcOkM (S.n * S.n) S.gath = true
  sum : S.n * c.m * 2 ^ cert.cb < 2 ^ (sh.W - 2)

theorem mblock_mok (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) (S : MSpec)
    (hok : (mblock c sh cert IR2 A cts k S).ok = true) : MOk c sh cert IR2 A cts k S := by
  rw [mblock_ok] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hok
  exact ⟨h1, h2, h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, (ble_true_iff _ _).mp h6, h7,
    (blt_true_iff _ _).mp h8, h9, h10, h11, (blt_true_iff _ _).mp h12⟩

/-- the literals of the rows of a block pass the test of the digits -/
theorem MOk.digits {c : Ctx} {sh : Shp} {cert : Cert2} {IR2 A : TM} {cts : List TM} {k : ℕ} {S : MSpec}
    (h : MOk c sh cert IR2 A cts k S) (m : ℕ) :
    (S.rows.getD m []).length ≤ S.n ∧ ∀ b ∈ S.rows.getD m [], digitsOk (mkDigC sh.W c.m cert.cb) b = true := by
  by_cases hm : m < S.rows.length
  · have hmem : S.rows.getD m [] ∈ S.rows := by rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem _
    exact rowsOk_spec _ _ _ h.rows _ hmem
  · rw [List.getD_eq_default _ _ (by omega)]
    exact ⟨Nat.zero_le _, fun b hb => by simp at hb⟩

/-! ## The lists of the scales and of the free rows -/

theorem length_momKaps (k : ℕ) : ∀ (n r : ℕ), (momKaps k n r).length = n
  | 0, _ => rfl
  | n + 1, r => by
    show (Nat.pow 8 (r + k) :: momKaps k n (r + 1)).length = _
    rw [List.length_cons, length_momKaps k n (r + 1)]

theorem getD_momKaps (k : ℕ) : ∀ (n r m : ℕ), m < n → (momKaps k n r).getD m 0 = 8 ^ (r + m + k)
  | 0, _, _, h => by omega
  | n + 1, r, 0, _ => by
    show (Nat.pow 8 (r + k) :: momKaps k n (r + 1)).getD 0 0 = _
    rfl
  | n + 1, r, m + 1, h => by
    show (Nat.pow 8 (r + k) :: momKaps k n (r + 1)).getD (m + 1) 0 = _
    rw [List.getD_cons_succ, getD_momKaps k n (r + 1) m (by omega)]
    congr 1
    omega

theorem length_powersR (Rc : ℕ) : ∀ (n cur : ℕ), (powersR Rc n cur).length = n
  | 0, _ => rfl
  | n + 1, cur => by
    show (cur :: powersR Rc n (Nat.mul cur Rc)).length = _
    rw [List.length_cons, length_powersR Rc n]

theorem getD_powersR (Rc : ℕ) : ∀ (n cur m : ℕ), m < n → (powersR Rc n cur).getD m 0 = cur * Rc ^ m
  | 0, _, _, h => by omega
  | n + 1, cur, 0, _ => by
    show (cur :: powersR Rc n (Nat.mul cur Rc)).getD 0 0 = _
    simp
  | n + 1, cur, m + 1, h => by
    show (cur :: powersR Rc n (Nat.mul cur Rc)).getD (m + 1) 0 = _
    rw [List.getD_cons_succ, getD_powersR Rc n _ m (by omega)]
    show cur * Rc * Rc ^ m = _
    rw [pow_succ]
    ring

/-- the row of the free monomial `i` of a moment block with the pivot `p` -/
def freeRow (p i : ℕ) : ℕ := if i < p then i else i + 1

theorem momFree_above (p : ℕ) : ∀ (c r : ℕ), p < r →
    (momFree p c r).length = c ∧ ∀ i, i < c → (momFree p c r).getD i 0 = r + i
  | 0, _, _ => ⟨rfl, fun i hi => by omega⟩
  | c + 1, r, h => by
    have hb : Nat.beq r p = false := by
      rw [Bool.eq_false_iff]; intro hb; have := (nbeq_iff _ _).mp hb; omega
    have hdef : momFree p (c + 1) r = r :: momFree p c (r + 1) := by
      show cond (Nat.beq r p) (momFree p c (r + 1)) (r :: momFree p c (r + 1)) = _
      rw [hb]; rfl
    obtain ⟨h1, h2⟩ := momFree_above p c (r + 1) (by omega)
    rw [hdef]
    refine ⟨by rw [List.length_cons, h1], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => rw [List.getD_cons_succ, h2 i (by omega)]; omega

theorem momFree_spec (p : ℕ) : ∀ (c r : ℕ), r ≤ p → p < r + c →
    (momFree p c r).length = c - 1 ∧ ∀ i, i < c - 1 → (momFree p c r).getD i 0 = if r + i < p then r + i else r + i + 1
  | 0, _, _, h => by omega
  | c + 1, r, h1, h2 => by
    by_cases hrp : r = p
    · subst hrp
      have hb : Nat.beq r r = true := Nat.beq_refl r
      have hdef : momFree r (c + 1) r = momFree r c (r + 1) := by
        show cond (Nat.beq r r) (momFree r c (r + 1)) (r :: momFree r c (r + 1)) = _
        rw [hb]; rfl
      obtain ⟨a1, a2⟩ := momFree_above r c (r + 1) (by omega)
      rw [hdef]
      refine ⟨by rw [a1]; omega, fun i hi => ?_⟩
      rw [a2 i (by omega), if_neg (by omega)]
      omega
    · have hb : Nat.beq r p = false := by
        rw [Bool.eq_false_iff]; intro hb; exact hrp ((nbeq_iff _ _).mp hb)
      have hdef : momFree p (c + 1) r = r :: momFree p c (r + 1) := by
        show cond (Nat.beq r p) (momFree p c (r + 1)) (r :: momFree p c (r + 1)) = _
        rw [hb]; rfl
      obtain ⟨a1, a2⟩ := momFree_spec p c (r + 1) (by omega) (by omega)
      rw [hdef]
      refine ⟨by rw [List.length_cons, a1]; omega, fun i hi => ?_⟩
      cases i with
      | zero =>
        rw [List.getD_cons_zero, if_pos (by omega)]
        rfl
      | succ i =>
        rw [List.getD_cons_succ, a2 i (by omega)]
        by_cases hlt : r + 1 + i < p
        · rw [if_pos hlt, if_pos (by omega)]; omega
        · rw [if_neg hlt, if_neg (by omega)]; omega

theorem momFree_zero (p n : ℕ) (hp : p ≤ n) :
    (momFree p (n + 1) 0).length = n ∧ ∀ i, i < n → (momFree p (n + 1) 0).getD i 0 = freeRow p i := by
  obtain ⟨h1, h2⟩ := momFree_spec p (n + 1) 0 (Nat.zero_le _) (by omega)
  refine ⟨by rw [h1]; omega, fun i hi => ?_⟩
  rw [h2 i (by omega)]
  simp only [Nat.zero_add, freeRow]

theorem succAbove_val {n : ℕ} (p : Fin (n + 1)) (i : Fin n) : (p.succAbove i).val = freeRow p.val i.val := by
  unfold freeRow
  by_cases h : i.val < p.val
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact h)]
    rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simpa using h)]
    rfl

theorem length_momentPL (c : Ctx) (d : ℕ) (IR2 A : TM) (cts : List TM) (k : ℕ) :
    (momentPL c d IR2 A cts k).length = d - k + 1 :=
  length_momentPs _ _ _ _ _ _ _ _ _ _ _

/-! ## The rows of the certificate -/

/-- the polynomials of the rows of a moment block of the certificate -/
def mP (W hs cb : ℕ) (Sp : MSpec) (m j : ℕ) : Polynomial ℤ := rowP W hs cb (Sp.rows.getD m []) j

/-- the real factor of a moment block at `x`: the rows of the free monomials, with their scales -/
def mL (W hs cb S1 : ℕ) (Sp : MSpec) (d : ℕ) (k : Fin d) (p : ℕ) (x : ℝ) :
    Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ :=
  fun i j => (8 : ℝ) ^ (freeRow p i.val + k.val) * evR (mP W hs cb Sp (freeRow p i.val) j.val) x / 2 ^ S1

/-- **The factor `L` of a moment block of the certificate is invertible.** -/
theorem mL_isUnit {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) {IR2 A : TM} {cts : List TM}
    (d : ℕ) (k : Fin d) (Sp : MSpec) (hd : cert.d = d)
    (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp) (x : ℝ) (hx : |x| ≤ 1) :
    IsUnit (mL W (N + 1) cert.cb cert.S1 Sp d k (cert.mpiv.getD k.val 0) x) := by
  have hn : Sp.n = d - k.val := by have := hM.nk; omega
  obtain ⟨hfl, hfg⟩ := momFree_zero (cert.mpiv.getD k.val 0) Sp.n hM.ple
  have htri := triOk_spec W (N + 1) Sp.rows (momFree (cert.mpiv.getD k.val 0) (Sp.n + 1) 0) 0 hM.tri
  have hS1 : (0 : ℝ) < 2 ^ cert.S1 := by positivity
  have hnpos : ∀ i : Fin (d - k.val), 0 < Sp.n := fun i => by have := i.isLt; omega
  refine isUnit_lower _ (fun i j hij => ?_) (fun i => ?_)
  · have hi : i.val < Sp.n := by rw [hn]; exact i.isLt
    have h1 := (htri i.val (by rw [hfl]; exact hi)).1
    rw [hfg i.val hi] at h1
    have hk : ¬ j.val < (Sp.rows.getD (freeRow (cert.mpiv.getD k.val 0) i.val) []).length := by
      rw [h1]; have : i.val < j.val := hij; omega
    simp only [mL, mP, rowP, if_neg hk, evR_zero, mul_zero, zero_div]
  · have hi : i.val < Sp.n := by rw [hn]; exact i.isLt
    obtain ⟨h1, h2⟩ := htri i.val (by rw [hfl]; exact hi)
    rw [hfg i.val hi] at h1 h2
    simp only [Nat.zero_add] at h1 h2
    have hk : i.val < (Sp.rows.getD (freeRow (cert.mpiv.getD k.val 0) i.val) []).length := by rw [h1]; omega
    have hdig := hM.digits (freeRow (cert.mpiv.getD k.val 0) i.val)
    simp only [mkShp_W, mk_m] at hdig
    have hmem : (Sp.rows.getD (freeRow (cert.mpiv.getD k.val 0) i.val) []).getD i.val 0 ∈
        Sp.rows.getD (freeRow (cert.mpiv.getD k.val 0) i.val) [] := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
    have hsum : (N + 1) * 2 ^ cert.cb < 2 ^ W - 1 := by
      have h3 : Sp.n * (N + 1) * 2 ^ cert.cb < 2 ^ (W - 2) := hM.sum
      have h4 := (pow_sub2_lt (W := W) (by omega)).2
      have h5 : (N + 1) * 2 ^ cert.cb ≤ Sp.n * (N + 1) * 2 ^ cert.cb := by
        rw [Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left _ (hnpos i)
      omega
    have hpos := diagOk_pos (W := W) (n := N + 1) (cb := cert.cb) hcb (by omega) (hdig.2 _ hmem) hsum h2 hx
    simp only [mL, mP, rowP, if_pos hk]
    exact (div_pos (mul_pos (by positivity) hpos) hS1).ne'

/-! ## The residual of the annihilation -/

/-- **The moments annihilate the rows of the certificate up to the bound `mRn`.** -/
theorem mom_resid (hg : Good N S B W) (hN : 1 ≤ N) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W)
    (hgs : 2 * (N + 1) ≤ g + 1) {IR2 A : TM} {cts : List TM} {af : ℝ → ℝ}
    (hI : EOK (mkCtx N S B W) IR2 (fun _ => (Real.sqrt 2)⁻¹)) (hA : EOK (mkCtx N S B W) A af)
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (k : ℕ) (Sp : MSpec) (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j ∈ Finset.range Sp.n, |∑ m ∈ Finset.range (Sp.n + 1),
        ((8 ^ (m + k) : ℕ) : ℝ) * momentP k m (af x) * evR (mP W (N + 1) cert.cb Sp m j) x| ≤
      (mRn (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp : ℝ) / 2 ^ S := by
  have hdk : cert.d - k + 1 = Sp.n + 1 := by have := hM.nk; omega
  have hlenT : (momentPL (mkCtx N S B W) cert.d IR2 A cts k).length = Sp.n + 1 := by
    rw [length_momentPL, hdk]
  have hdig := fun m => hM.digits m
  simp only [mkShp_W, mk_m] at hdig
  have hsum : Sp.n * (N + 1) * 2 ^ cert.cb < 2 ^ (W - 2) := hM.sum
  have hmain := lin_tm_bound hg hN (g := g) (n := Sp.n) (M := Sp.n + 1) hgs
    (momentPL (mkCtx N S B W) cert.d IR2 A cts k) (momKaps k (Sp.n + 1) 0) hlenT (length_momKaps k _ _)
    (fun m t => momentP k m (af t))
    (fun m hm => momentPL_eok hg hI hA hcts cert.d k (by have := hM.nk; omega) m (by have := hM.nk; omega)
      (tmOk_getD _ hM.tm m (by rw [hlenT]; exact hm)))
    (mAsc (mkShp W g r) Sp) (by unfold mAsc; rw [List.length_map, hM.rlen])
    (fun m j => mP W (N + 1) cert.cb Sp m j)
    (fun m j => rowP_deg hcb _ (hdig m).2 j)
    (by
      intro m hm
      unfold mAsc
      rw [getD_map' _ _ m [] _ (by rw [hM.rlen]; exact hm), PN.norm_val]
      exact packGo_row (g := g) (n := Sp.n) hcb _ (hdig m).1 (hdig m).2)
    (mRowN (mkShp W g r) Sp) (by unfold mRowN mAsc; rw [List.length_map, List.length_map, hM.rlen])
    (by
      intro m hm
      unfold mRowN mAsc
      rw [List.map_map, getD_map' _ _ m [] _ (by rw [hM.rlen]; exact hm)]
      exact rowN_spec (g := g) (n := Sp.n) hcb (by omega) _ (hdig m).1 (hdig m).2 hsum)
    hM.bnd x hx
  refine le_trans (le_of_eq ?_) hmain
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [getD_momKaps k _ 0 m (Finset.mem_range.mp hm), Nat.zero_add]

/-- **The moment of the pivot does not vanish, and its reciprocal is bounded by `rangeX`.** -/
theorem mom_pivot_recip (hg : Good N S B W) (cert : Cert2) {g r : ℕ} {IR2 A : TM} {cts : List TM} {af : ℝ → ℝ}
    (hI : EOK (mkCtx N S B W) IR2 (fun _ => (Real.sqrt 2)⁻¹)) (hA : EOK (mkCtx N S B W) A af)
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (k : ℕ) (Sp : MSpec) (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    momentP k (cert.mpiv.getD k 0) (af x) ≠ 0 ∧
      |(momentP k (cert.mpiv.getD k 0) (af x))⁻¹| ≤ (rangeX (mkCtx N S B W) (mRi (mkCtx N S B W) cert IR2 A cts k) : ℝ) / 2 ^ S := by
  have hlenT : (momentPL (mkCtx N S B W) cert.d IR2 A cts k).length = Sp.n + 1 := by
    rw [length_momentPL]; have := hM.nk; omega
  have hQ : Encl (mkCtx N S B W) ((momentPL (mkCtx N S B W) cert.d IR2 A cts k).getD (cert.mpiv.getD k 0) zeroTM)
      (fun t => momentP k (cert.mpiv.getD k 0) (af t)) :=
    momentPL_eok hg hI hA hcts cert.d k (by have := hM.nk; omega) _ (by have := hM.nk; have := hM.ple; omega)
      (tmOk_getD _ hM.tm _ (by rw [hlenT]; have := hM.ple; omega))
  have hri : (recip (mkCtx N S B W) ((momentPL (mkCtx N S B W) cert.d IR2 A cts k).getD (cert.mpiv.getD k 0) zeroTM)
      (ofPQ (mkCtx N S B W) (cert.rw.getD k (0, 0)).1 (cert.rw.getD k (0, 0)).2 0)).ok = true := hM.ri
  obtain ⟨cs, al, hR, _⟩ := ofPQ_sound hg _ _ 0 (recip_ok hri).1
  obtain ⟨hne, henc⟩ := recip_sound hg hQ hR hri
  exact ⟨hne x hx, rangeX_sound hg henc x hx⟩

/-! ## The error of the row of the pivot -/

/-- a sum over the rows of a moment block of the certificate, as a sum over `Fin` -/
theorem sum_range_fin {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.range n, f m = ∑ r : Fin n, f r.val := (Fin.sum_univ_eq_sum_range f n).symm

/-- **The error of the row of the pivot of a moment block.** -/
theorem mom_pivot_error (hg : Good N S B W) (hN : 1 ≤ N) {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W)
    (hgs : 2 * (N + 1) ≤ g + 1) {IR2 A : TM} {cts : List TM} {af : ℝ → ℝ}
    (hI : EOK (mkCtx N S B W) IR2 (fun _ => (Real.sqrt 2)⁻¹)) (hA : EOK (mkCtx N S B W) A af)
    (hcts : ∀ l, l < 4 → EOK (mkCtx N S B W) (cts.getD l zeroTM) (fun x => ctR (af x) l))
    (d : ℕ) (k : Fin d) (Sp : MSpec) (hd : cert.d = d)
    (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp)
    (pv : MomentPivots d) (hpv : (pv k).val = cert.mpiv.getD k.val 0) (hc0 : 0 < cert.cube)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    momentP k.val (pv k).val (af x) ≠ 0 ∧
    ∑ j : Fin (d - k.val),
      |(momentKernelMatrix (af x) d pv k * mL W (N + 1) cert.cb cert.S1 Sp d k (pv k).val x) (pv k) j -
        (8 : ℝ) ^ ((pv k).val + k.val) * evR (mP W (N + 1) cert.cb Sp (pv k).val j.val) x / 2 ^ cert.S1| ≤
      ((mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).eps : ℝ) * 8 ^ (k.val + (pv k).val) /
        ((cert.cube : ℝ) ^ (pv k).val * 2 ^ (cert.S1 + 2 * S)) := by
  have hn : Sp.n = d - k.val := by have := hM.nk; omega
  obtain ⟨hne, hrec⟩ := mom_pivot_recip hg cert hI hA hcts k.val Sp hM x hx
  rw [← hpv] at hne hrec
  refine ⟨hne, ?_⟩
  have hres := mom_resid hg hN cert hcb hgs hI hA hcts k.val Sp hM x hx
  have hS1 : (0 : ℝ) < 2 ^ cert.S1 := by positivity
  have hS : (0 : ℝ) < 2 ^ S := by positivity
  set ν := momentKernelMatrix (af x) d pv k * mL W (N + 1) cert.cb cert.S1 Sp d k (pv k).val x with hν
  let P : ℕ → ℝ := fun m => momentP k.val m (af x)
  let Rj : ℕ → ℝ := fun j => ∑ m ∈ Finset.range (Sp.n + 1),
    ((8 ^ (m + k.val) : ℕ) : ℝ) * P m * evR (mP W (N + 1) cert.cb Sp m j) x
  -- the row of the pivot from the annihilation
  have hrow : ∀ j : Fin (d - k.val),
      ν (pv k) j - (8 : ℝ) ^ ((pv k).val + k.val) * evR (mP W (N + 1) cert.cb Sp (pv k).val j.val) x / 2 ^ cert.S1 =
        -(P (pv k).val)⁻¹ * Rj j.val / 2 ^ cert.S1 := by
    intro j
    have hann := mom_ann (af x) d pv k (mL W (N + 1) cert.cb cert.S1 Sp d k (pv k).val x) hne j
    rw [Fin.sum_univ_succAbove _ (pv k)] at hann
    have hfree : ∀ i : Fin (d - k.val), ν ((pv k).succAbove i) j =
        (8 : ℝ) ^ (((pv k).succAbove i).val + k.val) *
          evR (mP W (N + 1) cert.cb Sp ((pv k).succAbove i).val j.val) x / 2 ^ cert.S1 := by
      intro i
      rw [hν, mom_free, succAbove_val]
      rfl
    have hR : Rj j.val = (8 : ℝ) ^ ((pv k).val + k.val) * P (pv k).val *
          evR (mP W (N + 1) cert.cb Sp (pv k).val j.val) x +
        ∑ i : Fin (d - k.val), (8 : ℝ) ^ (((pv k).succAbove i).val + k.val) * P ((pv k).succAbove i).val *
          evR (mP W (N + 1) cert.cb Sp ((pv k).succAbove i).val j.val) x := by
      show ∑ m ∈ Finset.range (Sp.n + 1), ((8 ^ (m + k.val) : ℕ) : ℝ) * P m * evR (mP W (N + 1) cert.cb Sp m j.val) x = _
      rw [hn, sum_range_fin, Fin.sum_univ_succAbove _ (pv k)]
      push_cast
      rfl
    have hann' : P (pv k).val * ν (pv k) j +
        ∑ i : Fin (d - k.val), P ((pv k).succAbove i).val * ν ((pv k).succAbove i) j = 0 := hann
    have hsum : ∑ i : Fin (d - k.val), P ((pv k).succAbove i).val * ν ((pv k).succAbove i) j =
        (∑ i : Fin (d - k.val), (8 : ℝ) ^ (((pv k).succAbove i).val + k.val) * P ((pv k).succAbove i).val *
          evR (mP W (N + 1) cert.cb Sp ((pv k).succAbove i).val j.val) x) / 2 ^ cert.S1 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hfree i]
      ring
    rw [hsum] at hann'
    have hP : P (pv k).val ≠ 0 := hne
    rw [hR]
    field_simp
    have h2 : P (pv k).val * ν (pv k) j * 2 ^ cert.S1 +
        ∑ i : Fin (d - k.val), (8 : ℝ) ^ (((pv k).succAbove i).val + k.val) * P ((pv k).succAbove i).val *
          evR (mP W (N + 1) cert.cb Sp ((pv k).succAbove i).val j.val) x = 0 := by
      have := hann'
      field_simp at this
      linarith
    linarith
  -- the bound
  have hsumR : ∑ j : Fin (d - k.val), |Rj j.val| ≤
      (mRn (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp : ℝ) / 2 ^ S := by
    rw [← hn, ← sum_range_fin Sp.n (fun j => |Rj j|)]
    exact hres
  have hcp : (0 : ℝ) < (cert.cube : ℝ) ^ (pv k).val := pow_pos (by exact_mod_cast hc0) _
  have heps : (mRn (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp : ℝ) *
      (rangeX (mkCtx N S B W) (mRi (mkCtx N S B W) cert IR2 A cts k.val) : ℝ) * (cert.cube : ℝ) ^ (pv k).val ≤
      ((mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp).eps : ℝ) * 8 ^ (k.val + (pv k).val) := by
    rw [mblock_eps, ← hpv]
    have h8 : (0 : ℝ) < ((Nat.pow 8 (Nat.add k.val (pv k).val) : ℕ) : ℝ) := by
      have : 0 < Nat.pow 8 (Nat.add k.val (pv k).val) := Nat.pow_pos (by norm_num)
      exact_mod_cast this
    have h1 := cdivN_ge (Nat.mul (Nat.mul (mRn (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp)
      (rangeX (mkCtx N S B W) (mRi (mkCtx N S B W) cert IR2 A cts k.val))) (Nat.pow cert.cube (pv k).val))
      (Nat.pow 8 (Nat.add k.val (pv k).val)) (Nat.pow_pos (by norm_num))
    rw [div_le_iff₀ h8] at h1
    have e8 : ((Nat.pow 8 (Nat.add k.val (pv k).val) : ℕ) : ℝ) = 8 ^ (k.val + (pv k).val) := by
      show ((8 ^ (k.val + (pv k).val) : ℕ) : ℝ) = _
      push_cast; rfl
    rw [e8] at h1
    refine le_trans (le_of_eq ?_) h1
    show _ = ((mRn (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp *
      rangeX (mkCtx N S B W) (mRi (mkCtx N S B W) cert IR2 A cts k.val) * cert.cube ^ (pv k).val : ℕ) : ℝ)
    push_cast; rfl
  calc ∑ j : Fin (d - k.val), |ν (pv k) j -
          (8 : ℝ) ^ ((pv k).val + k.val) * evR (mP W (N + 1) cert.cb Sp (pv k).val j.val) x / 2 ^ cert.S1|
      = ∑ j : Fin (d - k.val), |(P (pv k).val)⁻¹| * |Rj j.val| / 2 ^ cert.S1 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hrow j, abs_div, abs_mul, abs_neg, abs_of_pos hS1]
    _ = |(P (pv k).val)⁻¹| * (∑ j : Fin (d - k.val), |Rj j.val|) / 2 ^ cert.S1 := by
        rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ (rangeX (mkCtx N S B W) (mRi (mkCtx N S B W) cert IR2 A cts k.val) : ℝ) / 2 ^ S *
          ((mRn (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp : ℝ) / 2 ^ S) / 2 ^ cert.S1 := by
        refine div_le_div_of_nonneg_right ?_ hS1.le
        exact mul_le_mul hrec hsumR (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) hS.le)
    _ = (mRn (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp : ℝ) *
          (rangeX (mkCtx N S B W) (mRi (mkCtx N S B W) cert IR2 A cts k.val) : ℝ) / 2 ^ (cert.S1 + 2 * S) := by
        have e : (2 : ℝ) ^ (cert.S1 + 2 * S) = 2 ^ cert.S1 * (2 ^ S * 2 ^ S) := by rw [pow_add, two_mul, pow_add]
        rw [e]
        field_simp
    _ = (mRn (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k.val Sp : ℝ) *
          (rangeX (mkCtx N S B W) (mRi (mkCtx N S B W) cert IR2 A cts k.val) : ℝ) * (cert.cube : ℝ) ^ (pv k).val /
          ((cert.cube : ℝ) ^ (pv k).val * 2 ^ (cert.S1 + 2 * S)) := by
        field_simp
    _ ≤ _ := div_le_div_of_nonneg_right heps (by positivity)

end Direct8.V2
end
end

-- ===================== Direct8.V2.MomC =====================
section


/-!
# Version 2, stage B of the moment blocks: the rows of the pairs of coordinates

* `mPhi`: the transformed features of the certificate at a value `U` of the grid (polynomials in `x`);
  `momPhi_spec`: the two layouts of them that the checker computes;
* `ppol`: the product polynomials of a pair `(U, V)`: the entry `s = i + n k` is
  `φ_i(U) φ_k(V) + φ_i(V) φ_k(U)`, which is `φ(U)ᵀ D φ(V)` for the unit direction `D = E_ik + E_ki`;
* `pairRow_spec`: the row of a pair is the residue of the number with the product polynomials of the directions
  in their blocks, minus the diagonal ones in the block `0`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-! ## The transformed features at the values of the grid -/

/-- the transformed features of the certificate at the value `U` of the grid -/
def mPhi (W hs cb : ℕ) (Sp : MSpec) (U : ℤ) (j : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (Sp.n + 1), C (U ^ m) * mP W hs cb Sp m j

theorem scI_val (U : ℤ) : scVal (scI U) = U := by
  cases U with
  | ofNat n => simp [scI, scVal]
  | negSucc n =>
    show (if true = true then -((Nat.succ n : ℕ) : ℤ) else _) = _
    rw [if_pos rfl, Int.negSucc_eq]
    push_cast
    ring

theorem runI_pow (g : Sc) : ∀ (n : ℕ) (x : Sc), (runI g n x []).length = n ∧
    ∀ m, m < n → scVal ((runI g n x []).getD m (false, 0)) = scVal x * scVal g ^ m
  | 0, _ => ⟨rfl, fun m hm => by omega⟩
  | n + 1, x => by
    obtain ⟨h1, h2⟩ := runI_pow g n (scMul x g)
    have hdef : runI g (n + 1) x [] = x :: runI g n (scMul x g) [] := rfl
    rw [hdef]
    refine ⟨by rw [List.length_cons, h1], fun m hm => ?_⟩
    cases m with
    | zero => simp
    | succ m =>
      rw [List.getD_cons_succ, h2 m (by omega), scMul_val, pow_succ]
      ring

theorem grid_getD (iu : ℕ) (hiu : iu ≤ 18) : grid.getD iu 0 = (iu : ℤ) - 8 := by
  interval_cases iu <;> rfl

theorem length_grid : grid.length = 19 := rfl

theorem mPhi_deg {W hs cb : ℕ} {Sp : MSpec} (hP : ∀ m j, Deg hs (mP W hs cb Sp m j)) (U : ℤ) (j : ℕ) :
    Deg hs (mPhi W hs cb Sp U j) :=
  Deg.sum _ _ (fun m _ => (hP m j).C_mul _)

/-- the two layouts of the transformed features at the values of the grid -/
theorem momPhi_spec {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) {IR2 A : TM} {cts : List TM} (k : ℕ)
    (Sp : MSpec) (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp) (iu : ℕ) (hiu : iu ≤ 18) :
    ((momPhi (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)).getD iu (⟨false, 0⟩, ⟨false, 0⟩)).1.val =
      (flat g Sp.n (mPhi W (N + 1) cert.cb Sp ((iu : ℤ) - 8))).eval (2 ^ W) ∧
    ((momPhi (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)).getD iu (⟨false, 0⟩, ⟨false, 0⟩)).2.val =
      (flat (g * Sp.n) Sp.n (mPhi W (N + 1) cert.cb Sp ((iu : ℤ) - 8))).eval (2 ^ W) := by
  have hdig := fun m => hM.digits m
  simp only [mkShp_W, mk_m] at hdig
  obtain ⟨hl, hv⟩ := runI_pow (scI ((iu : ℤ) - 8)) (Sp.n + 1) (false, 1)
  have hq : ∀ m, m < (runI (scI ((iu : ℤ) - 8)) (Sp.n + 1) (false, 1) []).length →
      scVal ((runI (scI ((iu : ℤ) - 8)) (Sp.n + 1) (false, 1) []).getD m (false, 0)) =
        (C (((iu : ℤ) - 8) ^ m) : Polynomial ℤ).eval (2 ^ W) := by
    intro m hm
    rw [hl] at hm
    rw [hv m hm, scI_val, eval_C]
    show (if false = true then -((1 : ℕ) : ℤ) else ((1 : ℕ) : ℤ)) * _ = _
    simp
  have hdef : (momPhi (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)).getD iu (⟨false, 0⟩, ⟨false, 0⟩) =
      ((lin (runI (scI ((iu : ℤ) - 8)) (Sp.n + 1) (false, 1) []) (mAsc (mkShp W g r) Sp)).norm,
       (lin (runI (scI ((iu : ℤ) - 8)) (Sp.n + 1) (false, 1) [])
          (Sp.rows.map (fun bs => (packGo (Nat.mul (mkShp W g r).G Sp.n) false bs 0 0 0).norm))).norm) := by
    unfold momPhi
    rw [getD_map' _ _ iu 0 _ (by rw [length_grid]; omega), grid_getD iu hiu]
    rfl
  rw [hdef]
  constructor
  · show (lin _ _).norm.val = _
    rw [PN.norm_val]
    have h := lin_rows (W := W) (g := g) (n := Sp.n) (runI (scI ((iu : ℤ) - 8)) (Sp.n + 1) (false, 1) [])
      (mAsc (mkShp W g r) Sp) (by unfold mAsc; rw [hl, List.length_map, hM.rlen])
      (fun m => C (((iu : ℤ) - 8) ^ m)) (fun m j => mP W (N + 1) cert.cb Sp m j) hq
      (by
        intro m hm
        rw [hl] at hm
        unfold mAsc
        rw [getD_map' _ _ m [] _ (by rw [hM.rlen]; exact hm), PN.norm_val]
        exact packGo_row (g := g) (n := Sp.n) hcb _ (hdig m).1 (hdig m).2)
    rw [hl] at h
    exact h
  · show (lin _ _).norm.val = _
    rw [PN.norm_val]
    have h := lin_rows (W := W) (g := g * Sp.n) (n := Sp.n) (runI (scI ((iu : ℤ) - 8)) (Sp.n + 1) (false, 1) [])
      (Sp.rows.map (fun bs => (packGo (Nat.mul (mkShp W g r).G Sp.n) false bs 0 0 0).norm))
      (by rw [hl, List.length_map, hM.rlen])
      (fun m => C (((iu : ℤ) - 8) ^ m)) (fun m j => mP W (N + 1) cert.cb Sp m j) hq
      (by
        intro m hm
        rw [hl] at hm
        rw [getD_map' _ _ m [] _ (by rw [hM.rlen]; exact hm), PN.norm_val]
        have e : Nat.mul (mkShp W g r).G Sp.n = W * (g * Sp.n) := by
          show W * g * Sp.n = _
          rw [Nat.mul_assoc]
        rw [e]
        exact packGo_row (g := g * Sp.n) (n := Sp.n) hcb _ (hdig m).1 (hdig m).2)
    rw [hl] at h
    exact h

/-! ## Bounds of the transformed features -/

theorem mRowN_spec {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : N + 1 ≤ g) {IR2 A : TM} {cts : List TM}
    (k : ℕ) (Sp : MSpec) (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp) (m : ℕ) (hm : m < Sp.n + 1) :
    (mRowN (mkShp W g r) Sp).getD m 0 = ∑ j ∈ Finset.range Sp.n, nrm (N + 1) (mP W (N + 1) cert.cb Sp m j) := by
  have hdig := fun m => hM.digits m
  simp only [mkShp_W, mk_m] at hdig
  have hsum : Sp.n * (N + 1) * 2 ^ cert.cb < 2 ^ (W - 2) := hM.sum
  unfold mRowN mAsc
  rw [List.map_map, getD_map' _ _ m [] _ (by rw [hM.rlen]; exact hm)]
  exact rowN_spec (g := g) (n := Sp.n) hcb hgs _ (hdig m).1 (hdig m).2 hsum

/-- the sum of the norms of the transformed features at a value of the grid is at most `sphi` -/
theorem mPhi_nrm {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : N + 1 ≤ g) {IR2 A : TM} {cts : List TM}
    (k : ℕ) (Sp : MSpec) (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp) (U : ℤ) (hU : U.natAbs ≤ cert.cube) :
    ∑ j ∈ Finset.range Sp.n, nrm (N + 1) (mPhi W (N + 1) cert.cb Sp U j) ≤
      (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp).sphi := by
  rw [mblock_sphi, dotN_eq _ _ (by
    rw [length_powersR]; unfold mRowN mAsc; rw [List.length_map, List.length_map, hM.rlen]), length_powersR]
  calc ∑ j ∈ Finset.range Sp.n, nrm (N + 1) (mPhi W (N + 1) cert.cb Sp U j)
      ≤ ∑ j ∈ Finset.range Sp.n, ∑ m ∈ Finset.range (Sp.n + 1), cert.cube ^ m * nrm (N + 1) (mP W (N + 1) cert.cb Sp m j) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        refine le_trans (nrm_sum_le _ _ _) (Finset.sum_le_sum (fun m _ => ?_))
        rw [nrm_C_mul, Int.natAbs_pow]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hU m)
    _ = ∑ m ∈ Finset.range (Sp.n + 1), (powersR cert.cube (Sp.n + 1) 1).getD m 0 * (mRowN (mkShp W g r) Sp).getD m 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [getD_powersR _ _ _ m (Finset.mem_range.mp hm), mRowN_spec cert hcb hgs k Sp hM m (Finset.mem_range.mp hm),
          Nat.one_mul, Finset.mul_sum]

/-! ## The products of a pair -/

/-- the product polynomials of the pair `(U, V)`: the entry `s = i + n k` -/
def ppol (W hs cb : ℕ) (Sp : MSpec) (U V : ℤ) (s : ℕ) : Polynomial ℤ :=
  mPhi W hs cb Sp U (s % Sp.n) * mPhi W hs cb Sp V (s / Sp.n) +
    mPhi W hs cb Sp V (s % Sp.n) * mPhi W hs cb Sp U (s / Sp.n)

/-- the product of a row with blocks of `g` slots and a row with the stride `n` -/
theorem flat_mul_stride (g n : ℕ) (hn : 0 < n) (P Q : ℕ → Polynomial ℤ) :
    flat g n P * flat (g * n) n Q = flat g (n * n) (fun s => P (s % n) * Q (s / n)) := by
  unfold flat
  rw [sum_range_mul n (fun s => P (s % n) * Q (s / n) * Polynomial.X ^ (g * s)) n, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun i hi => ?_))
  have hi' := Finset.mem_range.mp hi
  have e1 : (n * k + i) % n = i := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi'
  have e2 : (n * k + i) / n = k := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi', Nat.add_zero]
  rw [e1, e2, show g * (n * k + i) = g * i + g * n * k by ring, pow_add]
  ring

theorem sn_mul_pair (a b c e : SN) :
    (⟨Nat.add (cond (bxor a.ng b.ng) 0 (Nat.mul a.m b.m)) (cond (bxor c.ng e.ng) 0 (Nat.mul c.m e.m)),
      Nat.add (cond (bxor a.ng b.ng) (Nat.mul a.m b.m) 0) (cond (bxor c.ng e.ng) (Nat.mul c.m e.m) 0)⟩ : PN).val =
      a.val * b.val + c.val * e.val := by
  obtain ⟨an, am⟩ := a
  obtain ⟨bn, bm⟩ := b
  obtain ⟨cn, cm⟩ := c
  obtain ⟨en, em⟩ := e
  cases an <;> cases bn <;> cases cn <;> cases en <;>
    simp only [PN.val, SN.val, bxor, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, cond_true,
      cond_false, Nat.add_eq, Nat.mul_eq, Bool.false_eq_true, if_false, if_true] <;> push_cast <;> ring

/-- the bound of the coefficients of the product polynomials -/
theorem ppol_bnd {g : ℕ} {hs : ℕ} {cb : ℕ} {Sp : MSpec} (hg : 2 * hs ≤ g + 1) (hn : 0 < Sp.n)
    (hP : ∀ m j, Deg hs (mP W hs cb Sp m j)) (U V : ℤ) (sU sV : ℕ)
    (hU : ∑ j ∈ Finset.range Sp.n, nrm hs (mPhi W hs cb Sp U j) ≤ sU)
    (hV : ∑ j ∈ Finset.range Sp.n, nrm hs (mPhi W hs cb Sp V j) ≤ sV) :
    Bnd g (Sp.n * Sp.n) (ppol W hs cb Sp U V) (2 * (sU * sV)) := by
  have hdeg := fun (U : ℤ) (j : ℕ) => mPhi_deg hP U j
  have hone : ∀ (U V : ℤ) (sU sV : ℕ), ∑ j ∈ Finset.range Sp.n, nrm hs (mPhi W hs cb Sp U j) ≤ sU →
      ∑ j ∈ Finset.range Sp.n, nrm hs (mPhi W hs cb Sp V j) ≤ sV → ∀ s, s < Sp.n * Sp.n → ∀ t,
      ((mPhi W hs cb Sp U (s % Sp.n) * mPhi W hs cb Sp V (s / Sp.n)).coeff t).natAbs ≤ sU * sV := by
    intro U V sU sV hU hV s hs' t
    have h1 := natAbs_coeff_mul_le (hdeg U (s % Sp.n)) (nrm hs (mPhi W hs cb Sp V (s / Sp.n)))
      (fun i => by
        by_cases hi : i < hs
        · exact natAbs_coeff_le_nrm _ hi
        · rw [hdeg V (s / Sp.n) i (by omega)]; exact Nat.zero_le _) t
    have h2 : nrm hs (mPhi W hs cb Sp U (s % Sp.n)) ≤ sU :=
      le_trans (Finset.single_le_sum (f := fun j => nrm hs (mPhi W hs cb Sp U j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.mod_lt _ hn))) hU
    have h3 : nrm hs (mPhi W hs cb Sp V (s / Sp.n)) ≤ sV :=
      le_trans (Finset.single_le_sum (f := fun j => nrm hs (mPhi W hs cb Sp V j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr hs'))) hV
    exact le_trans h1 (Nat.mul_le_mul h2 h3)
  refine ⟨fun s _ => ?_, fun s hs' t => ?_⟩
  · exact (((hdeg U _).mul (hdeg V _)).add ((hdeg V _).mul (hdeg U _))).mono (by omega)
  · unfold ppol
    rw [coeff_add]
    refine le_trans (Int.natAbs_add_le _ _) ?_
    have a1 := hone U V sU sV hU hV s hs' t
    have a2 := hone V U sV sU hV hU s hs' t
    rw [Nat.mul_comm sV sU] at a2
    omega

/-! ## The blocks of a biased row -/

theorem block_enc {W g n : ℕ} (hW : 1 ≤ W) {P : ℕ → Polynomial ℤ} {Bd : ℕ} (h : Bnd g n P Bd)
    (hB : Bd < 2 ^ (W - 1)) (k : ℕ) (hk : k < n) :
    Nat.land (Nat.shiftRight (enc W (2 ^ (W - 1)) (g * n) (flat g n P).coeff) (W * g * k)) (2 ^ (W * g) - 1) =
      enc W (2 ^ (W - 1)) g (fun t => (P k).coeff t) := by
  have hin := h.inR hW hB
  show (enc W (2 ^ (W - 1)) (g * n) (flat g n P).coeff >>> (W * g * k)) &&& (2 ^ (W * g) - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mul_assoc,
    enc_block (by omega) hin (g * k) g (by
      have : g * (k + 1) ≤ g * n := Nat.mul_le_mul_left g hk
      rw [Nat.mul_succ] at this; exact this)]
  apply enc_congr
  intro t ht
  rw [coeff_flat h.deg k t ht, if_pos hk]

/-- the value of a block: the polynomial at `2^W` plus the bias -/
theorem cast_block {W g : ℕ} (hW : 1 ≤ W) {Q : Polynomial ℤ} {Bd : ℕ} (hQ : Deg g Q)
    (hc : ∀ t, (Q.coeff t).natAbs ≤ Bd) (hB : Bd < 2 ^ (W - 1)) :
    ((enc W (2 ^ (W - 1)) g (fun t => Q.coeff t) : ℕ) : ℤ) = Q.eval (2 ^ W) + ((2 ^ (W - 1) * ones W g : ℕ) : ℤ) := by
  have hin := inR_of_natAbs hW (m := g) (fun t _ => hc t) hB
  rw [enc_cast (by omega) _ _ _ (fun i hi => (hin i hi).1), hQ.eval]
  push_cast
  ring

/-! ## The gathering of the blocks of the directions -/

theorem gathMR_eq (sh : Shp) (X : ℕ) : ∀ (gath : List (ℕ × Bool)) (dst acc rho : ℕ),
    gathMR sh X gath dst acc rho = gathM sh X gath dst acc rho
  | [], _, _, _ => rfl
  | e :: es, dst, acc, rho => by
    show gathMR sh X es (Nat.add dst sh.G)
      (Nat.add acc (Nat.shiftLeft (Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG) dst))
      (cond e.2 (Nat.add rho (Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG)) rho) = _
    rw [gathMR_eq sh X es]
    rfl

theorem gathM_val (sh : Shp) (X : ℕ) : ∀ (gath : List (ℕ × Bool)) (dst acc rho : ℕ),
    (gathM sh X gath dst acc rho).p = acc + ∑ e ∈ Finset.range gath.length,
      Nat.land (Nat.shiftRight X (Nat.mul sh.G (gath.getD e (0, false)).1)) sh.maskG * 2 ^ (dst + sh.G * e) ∧
    (gathM sh X gath dst acc rho).n = rho + ∑ e ∈ Finset.range gath.length,
      (if (gath.getD e (0, false)).2 = true then
        Nat.land (Nat.shiftRight X (Nat.mul sh.G (gath.getD e (0, false)).1)) sh.maskG else 0)
  | [], _, _, _ => by simp [gathM]
  | e :: es, dst, acc, rho => by
    have hdef : gathM sh X (e :: es) dst acc rho = gathM sh X es (Nat.add dst sh.G)
        (Nat.add acc (Nat.shiftLeft (Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG) dst))
        (cond e.2 (Nat.add rho (Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG)) rho) := rfl
    obtain ⟨h1, h2⟩ := gathM_val sh X es (Nat.add dst sh.G)
      (Nat.add acc (Nat.shiftLeft (Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG) dst))
      (cond e.2 (Nat.add rho (Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG)) rho)
    rw [hdef, h1, h2, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, Nat.add_eq]
    have e1 : Nat.shiftLeft (Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG) dst =
        Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG * 2 ^ dst := Nat.shiftLeft_eq _ _
    rw [e1]
    constructor
    · have e2 : ∀ i, dst + sh.G + sh.G * i = dst + sh.G * (i + 1) := fun i => by ring
      simp only [e2]
      ring
    · cases e.2
      · simp only [cond_false, Bool.false_eq_true, if_false, Nat.add_zero]
      · simp only [cond_true, if_true]
        ring

theorem gathMBias_val (sh : Shp) : ∀ (gath : List (ℕ × Bool)) (dst p n : ℕ),
    (gathMBias sh gath dst p n).p = p + ∑ e ∈ Finset.range gath.length,
      (if (gath.getD e (0, false)).2 = true then sh.hbG else 0) ∧
    (gathMBias sh gath dst p n).n = n + ∑ e ∈ Finset.range gath.length, sh.hbG * 2 ^ (dst + sh.G * e)
  | [], _, _, _ => by simp [gathMBias]
  | e :: es, dst, p, n => by
    have hdef : gathMBias sh (e :: es) dst p n = gathMBias sh es (Nat.add dst sh.G)
        (cond e.2 (Nat.add p sh.hbG) p) (Nat.add n (Nat.shiftLeft sh.hbG dst)) := rfl
    obtain ⟨h1, h2⟩ := gathMBias_val sh es (Nat.add dst sh.G) (cond e.2 (Nat.add p sh.hbG) p)
      (Nat.add n (Nat.shiftLeft sh.hbG dst))
    rw [hdef, h1, h2, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, Nat.add_eq]
    have e1 : Nat.shiftLeft sh.hbG dst = sh.hbG * 2 ^ dst := Nat.shiftLeft_eq _ _
    rw [e1]
    constructor
    · cases e.2
      · simp only [cond_false, Bool.false_eq_true, if_false, Nat.add_zero]
      · simp only [cond_true, if_true]
        ring
    · have e2 : ∀ i, dst + sh.G + sh.G * i = dst + sh.G * (i + 1) := fun i => by ring
      simp only [e2]
      ring

/-- digits of `G` bits at the positions `e < n` -/
theorem sum_digits_lt (G : ℕ) (b : ℕ → ℕ) (hb : ∀ e, b e < 2 ^ G) : ∀ n : ℕ,
    ∑ e ∈ Finset.range n, b e * 2 ^ (G * e) < 2 ^ (G * n)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have h1 := sum_digits_lt G b hb n
    have h2 : b n * 2 ^ (G * n) ≤ (2 ^ G - 1) * 2 ^ (G * n) := Nat.mul_le_mul_right _ (by have := hb n; omega)
    have h3 : (2 ^ G - 1) * 2 ^ (G * n) + 2 ^ (G * n) = 2 ^ (G * n) * 2 ^ G := by
      have : 0 < 2 ^ G := Nat.two_pow_pos G
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ G)]
      have h4 : 2 ^ (G * n) ≤ 2 ^ (G * n) * 2 ^ G := Nat.le_mul_of_pos_right _ this
      omega
    omega

/-! ## The row of a pair -/

/-- the data of a moment block for the rows of the pairs -/
def mpOf (sh : Shp) (S : MSpec) (Bk : MB) (base : ℕ) : MP :=
  ⟨S.n, S.gath, Nat.mul sh.G base, gathMBias sh S.gath (Nat.mul sh.G base) 0 0, momPhi Bk⟩

theorem srcOkM_spec (lim : ℕ) : ∀ (l : List (ℕ × Bool)), srcOkM lim l = true → ∀ e ∈ l, e.1 < lim
  | [], _, e, he => by simp at he
  | a :: l, h, e, he => by
    have h' : (Nat.blt a.1 lim && srcOkM lim l) = true := h
    rw [Bool.and_eq_true, blt_true_iff] at h'
    rcases List.mem_cons.mp he with rfl | h1
    · exact h'.1
    · exact srcOkM_spec lim l h'.2 e h1

/-- **The row of the pair `(U, V)` of a moment block.** -/
theorem pairRow_spec {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g + 1)
    {IR2 A : TM} {cts : List TM} (k : ℕ) (Sp : MSpec)
    (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)
    (hsp : 2 * ((mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp).sphi *
      (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp).sphi) < 2 ^ (W - 1))
    (base K : ℕ) (hbase : 1 ≤ base) (hK : W * g * (base + Sp.gath.length) + W ≤ K)
    (h8 : 8 ≤ cert.cube) (h10 : cert.cube ≤ 10) (iu iv : ℕ) (hiu : iu ≤ 8 + cert.cube) (hiv : iv ≤ 8 + cert.cube) :
    pairRow (mkShp W g r) (2 ^ K)
        (mpOf (mkShp W g r) Sp (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp) base)
        ((momPhi (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)).getD iu (⟨false, 0⟩, ⟨false, 0⟩))
        ((momPhi (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)).getD iv (⟨false, 0⟩, ⟨false, 0⟩)) < 2 ^ K ∧
    ((pairRow (mkShp W g r) (2 ^ K)
        (mpOf (mkShp W g r) Sp (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp) base)
        ((momPhi (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)).getD iu (⟨false, 0⟩, ⟨false, 0⟩))
        ((momPhi (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)).getD iv (⟨false, 0⟩, ⟨false, 0⟩)) : ℕ) : ℤ) ≡
      (∑ e ∈ Finset.range Sp.gath.length,
          (ppol W (N + 1) cert.cb Sp ((iu : ℤ) - 8) ((iv : ℤ) - 8) (Sp.gath.getD e (0, false)).1).eval (2 ^ W) *
            2 ^ (W * g * (base + e))) -
        ∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then
          (ppol W (N + 1) cert.cb Sp ((iu : ℤ) - 8) ((iv : ℤ) - 8) (Sp.gath.getD e (0, false)).1).eval (2 ^ W) else 0)
      [ZMOD 2 ^ K] := by
  have hW2 : 2 ≤ W := by omega
  have hW1 : 1 ≤ W := by omega
  have hdig := fun m => hM.digits m
  simp only [mkShp_W, mk_m] at hdig
  have hP : ∀ m j, Deg (N + 1) (mP W (N + 1) cert.cb Sp m j) := fun m j => rowP_deg hcb _ (hdig m).2 j
  set fu := (momPhi (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)).getD iu (⟨false, 0⟩, ⟨false, 0⟩) with hfu
  set fv := (momPhi (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp)).getD iv (⟨false, 0⟩, ⟨false, 0⟩) with hfv
  obtain ⟨hu1, hu2⟩ := momPhi_spec cert hcb k Sp hM iu (by omega)
  obtain ⟨hv1, hv2⟩ := momPhi_spec cert hcb k Sp hM iv (by omega)
  rw [← hfu] at hu1 hu2
  rw [← hfv] at hv1 hv2
  set U : ℤ := (iu : ℤ) - 8 with hU
  set V : ℤ := (iv : ℤ) - 8 with hV
  set sphi := (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp).sphi with hsphi
  have hUa : U.natAbs ≤ cert.cube := by omega
  have hVa : V.natAbs ≤ cert.cube := by omega
  rcases Nat.eq_zero_or_pos Sp.gath.length with hlen0 | hlenpos
  · -- no directions: the row is zero
    have hg0 : Sp.gath = [] := List.length_eq_zero_iff.mp hlen0
    have hrow : pairRow (mkShp W g r) (2 ^ K)
        (mpOf (mkShp W g r) Sp (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp) base) fu fv = 0 := by
      unfold pairRow mpOf
      simp only [hg0]
      rfl
    rw [hrow, hlen0]
    refine ⟨Nat.two_pow_pos K, ?_⟩
    simp
  have hnpos : 0 < Sp.n := by
    rcases Nat.eq_zero_or_pos Sp.n with h0 | h
    · exfalso
      have hsrc := srcOkM_spec _ _ hM.src (Sp.gath.getD 0 (0, false))
        (by rw [List.getD_eq_getElem _ _ hlenpos]; exact List.getElem_mem _)
      rw [h0] at hsrc
      simp at hsrc
    · exact h
  have hnU := mPhi_nrm cert hcb (by omega) k Sp hM U hUa
  have hnV := mPhi_nrm cert hcb (by omega) k Sp hM V hVa
  rw [← hsphi] at hnU hnV
  have hbnd := ppol_bnd (W := W) (g := g) (hs := N + 1) (cb := cert.cb) (Sp := Sp) (by omega) hnpos hP U V sphi sphi hnU hnV
  -- the product
  have hval : (⟨Nat.add (cond (bxor fu.1.ng fv.2.ng) 0 (Nat.mul fu.1.m fv.2.m))
        (cond (bxor fv.1.ng fu.2.ng) 0 (Nat.mul fv.1.m fu.2.m)),
      Nat.add (cond (bxor fu.1.ng fv.2.ng) (Nat.mul fu.1.m fv.2.m) 0)
        (cond (bxor fv.1.ng fu.2.ng) (Nat.mul fv.1.m fu.2.m) 0)⟩ : PN).val =
      (flat g (Sp.n * Sp.n) (ppol W (N + 1) cert.cb Sp U V)).eval (2 ^ W) := by
    rw [sn_mul_pair, hu1, hv2, hv1, hu2, ← eval_mul, ← eval_mul, ← eval_add, flat_mul_stride g Sp.n hnpos,
      flat_mul_stride g Sp.n hnpos]
    congr 1
    unfold flat ppol
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  have hX : biased (biasOf W (Nat.mul (Nat.mul Sp.n Sp.n) g))
      ⟨Nat.add (cond (bxor fu.1.ng fv.2.ng) 0 (Nat.mul fu.1.m fv.2.m))
        (cond (bxor fv.1.ng fu.2.ng) 0 (Nat.mul fv.1.m fu.2.m)),
      Nat.add (cond (bxor fu.1.ng fv.2.ng) (Nat.mul fu.1.m fv.2.m) 0)
        (cond (bxor fv.1.ng fu.2.ng) (Nat.mul fv.1.m fu.2.m) 0)⟩ =
      enc W (2 ^ (W - 1)) (g * (Sp.n * Sp.n)) (flat g (Sp.n * Sp.n) (ppol W (N + 1) cert.cb Sp U V)).coeff := by
    have e : Nat.mul (Nat.mul Sp.n Sp.n) g = g * (Sp.n * Sp.n) := Nat.mul_comm _ _
    rw [e]
    exact biased_row hW1 hbnd hsp _ hval
  -- the blocks
  have hsrc : ∀ e, e < Sp.gath.length → (Sp.gath.getD e (0, false)).1 < Sp.n * Sp.n := by
    intro e he
    exact srcOkM_spec _ _ hM.src _ (by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem _)
  set X := enc W (2 ^ (W - 1)) (g * (Sp.n * Sp.n)) (flat g (Sp.n * Sp.n) (ppol W (N + 1) cert.cb Sp U V)).coeff with hXdef
  let blk : ℕ → ℕ := fun e => Nat.land (Nat.shiftRight X (Nat.mul (W * g) (Sp.gath.getD e (0, false)).1)) (2 ^ (W * g) - 1)
  have hblk : ∀ e, e < Sp.gath.length →
      blk e = enc W (2 ^ (W - 1)) g (fun t => (ppol W (N + 1) cert.cb Sp U V (Sp.gath.getD e (0, false)).1).coeff t) :=
    fun e he => block_enc hW1 hbnd hsp _ (hsrc e he)
  have hblkZ : ∀ e, e < Sp.gath.length → ((blk e : ℕ) : ℤ) =
      (ppol W (N + 1) cert.cb Sp U V (Sp.gath.getD e (0, false)).1).eval (2 ^ W) + ((2 ^ (W - 1) * ones W g : ℕ) : ℤ) := by
    intro e he
    rw [hblk e he]
    exact cast_block hW1 (hbnd.deg _ (hsrc e he)) (hbnd.coef _ (hsrc e he)) hsp
  have hblklt : ∀ e, blk e < 2 ^ (W * g) := by
    intro e
    show Nat.land _ (2 ^ (W * g) - 1) < _
    have : Nat.land (Nat.shiftRight X (Nat.mul (W * g) (Sp.gath.getD e (0, false)).1)) (2 ^ (W * g) - 1) =
        (X >>> ((W * g) * (Sp.gath.getD e (0, false)).1)) % 2 ^ (W * g) := Nat.and_two_pow_sub_one_eq_mod _ _
    rw [this]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hhb : 2 ^ (W - 1) * ones W g < 2 ^ (W * g) := ones_mul_half_lt hW1
  -- the numbers of the row
  obtain ⟨g1, g2⟩ := gathM_val (mkShp W g r) X Sp.gath (Nat.mul (W * g) base) 0 0
  obtain ⟨b1, b2⟩ := gathMBias_val (mkShp W g r) Sp.gath (Nat.mul (W * g) base) 0 0
  simp only [mkShp_G, mkShp_maskG, Nat.zero_add] at g1 g2 b1 b2
  have hhbG : (mkShp W g r).hbG = 2 ^ (W - 1) * ones W g := rfl
  rw [hhbG] at b1 b2
  have hrow : pairRow (mkShp W g r) (2 ^ K)
      (mpOf (mkShp W g r) Sp (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp) base) fu fv =
      resOf (2 ^ K) (PN.norm ⟨Nat.add (gathM (mkShp W g r) X Sp.gath (Nat.mul (W * g) base) 0 0).p
          (gathMBias (mkShp W g r) Sp.gath (Nat.mul (W * g) base) 0 0).p,
        Nat.add (gathM (mkShp W g r) X Sp.gath (Nat.mul (W * g) base) 0 0).n
          (gathMBias (mkShp W g r) Sp.gath (Nat.mul (W * g) base) 0 0).n⟩) := by
    show resOf (2 ^ K) (PN.norm ⟨Nat.add (gathMR (mkShp W g r) (biased (biasOf W (Nat.mul (Nat.mul Sp.n Sp.n) g)) _)
        Sp.gath (Nat.mul (W * g) base) 0 0).p _, Nat.add (gathMR (mkShp W g r)
        (biased (biasOf W (Nat.mul (Nat.mul Sp.n Sp.n) g)) _) Sp.gath (Nat.mul (W * g) base) 0 0).n _⟩) = _
    rw [hX, gathMR_eq]
    rfl
  -- bounds of the two parts
  have hpow : 2 ^ (W * g * (base + Sp.gath.length)) * 2 ≤ 2 ^ K := by
    have h1 : 2 ^ (W * g * (base + Sp.gath.length) + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h1
    exact h1
  have hsmall : Sp.gath.length * 2 ^ (W * g) < 2 ^ (W * g * (base + Sp.gath.length)) := by
    have hG1 : 1 ≤ W * g := by
      rcases Nat.eq_zero_or_pos g with h0 | h
      · omega
      · exact Nat.mul_pos (by omega) h
    have h1 : Sp.gath.length < 2 ^ Sp.gath.length := Nat.lt_two_pow_self
    have h2 : 2 ^ Sp.gath.length ≤ 2 ^ (W * g * Sp.gath.length) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hG1)
    have h3 : 2 ^ (W * g * Sp.gath.length) * 2 ^ (W * g) ≤ 2 ^ (W * g * (base + Sp.gath.length)) := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have : W * g * (base + Sp.gath.length) = W * g * Sp.gath.length + W * g * base := by ring
      rw [this]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hbase) _
    calc Sp.gath.length * 2 ^ (W * g) < 2 ^ Sp.gath.length * 2 ^ (W * g) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      _ ≤ 2 ^ (W * g * Sp.gath.length) * 2 ^ (W * g) := Nat.mul_le_mul_right _ h2
      _ ≤ _ := h3
  have hshift : ∀ (b : ℕ → ℕ), (∀ e, b e < 2 ^ (W * g)) →
      ∑ e ∈ Finset.range Sp.gath.length, b e * 2 ^ (W * g * base + W * g * e) < 2 ^ (W * g * (base + Sp.gath.length)) := by
    intro b hb
    have h1 := sum_digits_lt (W * g) b hb Sp.gath.length
    have h2 : ∑ e ∈ Finset.range Sp.gath.length, b e * 2 ^ (W * g * base + W * g * e) =
        2 ^ (W * g * base) * ∑ e ∈ Finset.range Sp.gath.length, b e * 2 ^ (W * g * e) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by rw [pow_add]; ring)
    rw [h2, Nat.mul_add, pow_add]
    exact Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos _)
  have hflag : ∀ (b : ℕ → ℕ), (∀ e, b e < 2 ^ (W * g)) →
      ∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then b e else 0) ≤
        Sp.gath.length * 2 ^ (W * g) := by
    intro b hb
    calc ∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then b e else 0)
        ≤ ∑ _e ∈ Finset.range Sp.gath.length, 2 ^ (W * g) := by
          refine Finset.sum_le_sum (fun e _ => ?_)
          split_ifs
          · exact (hb e).le
          · exact Nat.zero_le _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hp := hshift blk hblklt
  have hn := hflag blk hblklt
  have hbp : ∑ e ∈ Finset.range Sp.gath.length,
      (if (Sp.gath.getD e (0, false)).2 = true then 2 ^ (W - 1) * ones W g else 0) ≤ Sp.gath.length * 2 ^ (W * g) :=
    hflag (fun _ => 2 ^ (W - 1) * ones W g) (fun _ => hhb)
  have hbn : ∑ e ∈ Finset.range Sp.gath.length, 2 ^ (W - 1) * ones W g * 2 ^ (W * g * base + W * g * e) <
      2 ^ (W * g * (base + Sp.gath.length)) := hshift (fun _ => 2 ^ (W - 1) * ones W g) (fun _ => hhb)
  set PNv : PN := ⟨Nat.add (gathM (mkShp W g r) X Sp.gath (Nat.mul (W * g) base) 0 0).p
      (gathMBias (mkShp W g r) Sp.gath (Nat.mul (W * g) base) 0 0).p,
    Nat.add (gathM (mkShp W g r) X Sp.gath (Nat.mul (W * g) base) 0 0).n
      (gathMBias (mkShp W g r) Sp.gath (Nat.mul (W * g) base) 0 0).n⟩ with hPN
  have hPp : PNv.p < 2 ^ K := by
    show Nat.add _ _ < _
    rw [g1, b1]
    show (∑ e ∈ Finset.range Sp.gath.length, blk e * 2 ^ (W * g * base + W * g * e)) +
      (∑ e ∈ Finset.range Sp.gath.length,
        (if (Sp.gath.getD e (0, false)).2 = true then 2 ^ (W - 1) * ones W g else 0)) < _
    omega
  have hPn : PNv.n < 2 ^ K := by
    show Nat.add _ _ < _
    rw [g2, b2]
    show (∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then blk e else 0)) +
      (∑ e ∈ Finset.range Sp.gath.length, 2 ^ (W - 1) * ones W g * 2 ^ (W * g * base + W * g * e)) < _
    omega
  have habs : |PNv.norm.val| < ((2 ^ K : ℕ) : ℤ) := by
    rw [PN.norm_val]
    show |(PNv.p : ℤ) - (PNv.n : ℤ)| < _
    rw [abs_lt]
    constructor <;> omega
  obtain ⟨r1, r2⟩ := resOf_spec (2 ^ K) PNv.norm habs (PN.norm_pos PNv)
  rw [hrow]
  refine ⟨r1, ?_⟩
  have r2' : ((resOf (2 ^ K) PNv.norm : ℕ) : ℤ) ≡ PNv.norm.val [ZMOD 2 ^ K] := by
    have : (((2 ^ K : ℕ)) : ℤ) = 2 ^ K := by push_cast; rfl
    rw [this] at r2
    exact r2
  have hfinal : PNv.norm.val =
      (∑ e ∈ Finset.range Sp.gath.length,
          (ppol W (N + 1) cert.cb Sp U V (Sp.gath.getD e (0, false)).1).eval (2 ^ W) * 2 ^ (W * g * (base + e))) -
        ∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then
          (ppol W (N + 1) cert.cb Sp U V (Sp.gath.getD e (0, false)).1).eval (2 ^ W) else 0) := by
    rw [PN.norm_val]
    show ((Nat.add _ _ : ℕ) : ℤ) - ((Nat.add _ _ : ℕ) : ℤ) = _
    rw [g1, b1, g2, b2]
    show (((∑ e ∈ Finset.range Sp.gath.length, blk e * 2 ^ (W * g * base + W * g * e)) +
        ∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then 2 ^ (W - 1) * ones W g else 0) : ℕ) : ℤ) -
      (((∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then blk e else 0)) +
        ∑ e ∈ Finset.range Sp.gath.length, 2 ^ (W - 1) * ones W g * 2 ^ (W * g * base + W * g * e) : ℕ) : ℤ) = _
    push_cast
    have s1 : ∑ e ∈ Finset.range Sp.gath.length, ((blk e : ℕ) : ℤ) * 2 ^ (W * g * base + W * g * e) =
        (∑ e ∈ Finset.range Sp.gath.length,
          (ppol W (N + 1) cert.cb Sp U V (Sp.gath.getD e (0, false)).1).eval (2 ^ W) * 2 ^ (W * g * (base + e))) +
        ∑ e ∈ Finset.range Sp.gath.length, (2 ^ (W - 1) * (ones W g : ℤ)) * 2 ^ (W * g * base + W * g * e) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [hblkZ e (Finset.mem_range.mp he), Nat.mul_add]
      push_cast
      ring
    have s2 : ∑ e ∈ Finset.range Sp.gath.length,
          (if (Sp.gath.getD e (0, false)).2 = true then ((blk e : ℕ) : ℤ) else 0) =
        (∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then
          (ppol W (N + 1) cert.cb Sp U V (Sp.gath.getD e (0, false)).1).eval (2 ^ W) else 0)) +
        ∑ e ∈ Finset.range Sp.gath.length,
          (if (Sp.gath.getD e (0, false)).2 = true then (2 ^ (W - 1) * (ones W g : ℤ)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e he => ?_)
      split_ifs
      · rw [hblkZ e (Finset.mem_range.mp he)]
        push_cast
        ring
      · simp
    rw [s1, s2]
    ring
  rw [hfinal] at r2'
  exact r2'

end Direct8.V2
end
end

-- ===================== Direct8.V2.MomD =====================
section


/-!
# Version 2, stage B of the moment blocks: the weighted sums over the pairs

* `ResL`: residues modulo `2^128` (the weights `3072 qₖ` of the pairs do not fit into 64 bits for `k ≥ 7`);
* `qZ`: the integers `qₖ` (numerators of `kernelQ k` over `64^k` at the points of the grid), `qZ_bound`;
* `momAcc_val`: the weighted sum of the rows of a pair;
* the table of the pairs (`tab_getD`) and the lists of the blocks (`getD_mblocks`, `getD_mpairs`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

/-! ## Residues modulo `2^128` -/

/-- `x` is the residue of the integer `z` modulo `2^128` -/
def ResL (x : ℕ) (z : ℤ) : Prop :=
  x < 340282366920938463463374607431768211456 ∧ (x : ℤ) ≡ z [ZMOD 340282366920938463463374607431768211456]

theorem land_mask128 (a : ℕ) : Nat.land a mask128 = a % 340282366920938463463374607431768211456 := by
  show a &&& (2 ^ 128 - 1) = a % 2 ^ 128
  exact Nat.and_two_pow_sub_one_eq_mod a 128

theorem ResL.ofNat {n : ℕ} (h : n < 340282366920938463463374607431768211456) : ResL n n := ⟨h, Int.ModEq.refl _⟩

theorem ResL.congr {x : ℕ} {z w : ℤ} (h : ResL x z) (e : z = w) : ResL x w := e ▸ h

theorem ResL.mul {x y : ℕ} {z w : ℤ} (hx : ResL x z) (hy : ResL y w) : ResL (mmulL x y) (z * w) := by
  have e : mmulL x y = (x * y) % 340282366920938463463374607431768211456 := land_mask128 _
  refine ⟨e ▸ Nat.mod_lt _ (by norm_num), ?_⟩
  rw [e]
  have h1 : (((x * y) % 340282366920938463463374607431768211456 : ℕ) : ℤ) ≡ ((x * y : ℕ) : ℤ)
      [ZMOD 340282366920938463463374607431768211456] := by
    push_cast; exact Int.mod_modEq _ _
  exact h1.trans (by push_cast; exact hx.2.mul hy.2)

theorem ResL.sub {x y : ℕ} {z w : ℤ} (hx : ResL x z) (hy : ResL y w) : ResL (msubL x y) (z - w) := by
  have e : msubL x y = (x + (340282366920938463463374607431768211456 - y)) % 340282366920938463463374607431768211456 :=
    land_mask128 _
  refine ⟨e ▸ Nat.mod_lt _ (by norm_num), ?_⟩
  rw [e]
  have hy1 := hy.1
  have h1 : (((x + (340282366920938463463374607431768211456 - y)) % 340282366920938463463374607431768211456 : ℕ) : ℤ) ≡
      ((x + (340282366920938463463374607431768211456 - y) : ℕ) : ℤ) [ZMOD 340282366920938463463374607431768211456] := by
    push_cast; exact Int.mod_modEq _ _
  refine h1.trans ?_
  have h2 : ((x + (340282366920938463463374607431768211456 - y) : ℕ) : ℤ) =
      (x : ℤ) - y + 340282366920938463463374607431768211456 := by omega
  rw [h2]
  have h3 : (x : ℤ) - y + 340282366920938463463374607431768211456 ≡ (x : ℤ) - y
      [ZMOD 340282366920938463463374607431768211456] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
  exact h3.trans (hx.2.sub hy.2)

/-- the scalar plus `2^127`, a natural number -/
theorem ResL.flip {x : ℕ} {z : ℤ} (h : ResL x z) (h0 : -170141183460469231731687303715884105728 ≤ z)
    (h1 : z < 170141183460469231731687303715884105728) :
    ((Nat.land (Nat.add half128 x) mask128 : ℕ) : ℤ) = z + 170141183460469231731687303715884105728 := by
  have e : Nat.land (Nat.add half128 x) mask128 =
      (170141183460469231731687303715884105728 + x) % 340282366920938463463374607431768211456 := land_mask128 _
  rw [e]
  obtain ⟨hx, hm⟩ := h
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).1 hm
  omega

/-! ## The numerators of the kernels -/

/-- `q₀ = 1`, `q₁ = qb`, `qₖ₊₂ = 2 qb qₖ₊₁ - aa qₖ` -/
def qZ (qb aa : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => qb
  | k + 2 => 2 * qb * qZ qb aa (k + 1) - aa * qZ qb aa k

theorem qZ_abs (qb aa : ℤ) (hb : |qb| ≤ 180) (ha : |aa| ≤ 4096) : ∀ k, |qZ qb aa k| ≤ 384 ^ k
  | 0 => by simp [qZ]
  | 1 => by
    show |qb| ≤ 384 ^ 1
    norm_num; linarith
  | k + 2 => by
    have h0 := qZ_abs qb aa hb ha k
    have h1 := qZ_abs qb aa hb ha (k + 1)
    show |2 * qb * qZ qb aa (k + 1) - aa * qZ qb aa k| ≤ 384 ^ (k + 2)
    have e1 : |2 * qb * qZ qb aa (k + 1)| ≤ 360 * 384 ^ (k + 1) := by
      rw [abs_mul, abs_mul]
      have : |(2 : ℤ)| = 2 := by norm_num
      rw [this]
      exact mul_le_mul (by linarith) h1 (abs_nonneg _) (by norm_num)
    have e2 : |aa * qZ qb aa k| ≤ 4096 * 384 ^ k := by
      rw [abs_mul]
      exact mul_le_mul ha h0 (abs_nonneg _) (by norm_num)
    have e3 : (360 : ℤ) * 384 ^ (k + 1) + 4096 * 384 ^ k ≤ 384 ^ (k + 2) := by
      have hp := pow_pos (show (0 : ℤ) < 384 by norm_num) k
      rw [pow_succ, pow_succ, pow_succ]
      nlinarith
    calc |2 * qb * qZ qb aa (k + 1) - aa * qZ qb aa k|
        ≤ |2 * qb * qZ qb aa (k + 1)| + |aa * qZ qb aa k| := abs_sub _ _
      _ ≤ _ := by linarith

/-- the weights `3072 qₖ` are small residues modulo `2^128` for `k < 12` -/
theorem qZ_small (qb aa : ℤ) (hb : |qb| ≤ 180) (ha : |aa| ≤ 4096) (k : ℕ) (hk : k < 12) :
    -170141183460469231731687303715884105728 ≤ 3072 * qZ qb aa k ∧
      3072 * qZ qb aa k < 170141183460469231731687303715884105728 := by
  have h := qZ_abs qb aa hb ha k
  have hp : (384 : ℤ) ^ k ≤ 384 ^ 11 := pow_le_pow_right₀ (by norm_num) (by omega)
  have h11 : (384 : ℤ) ^ 11 = 26769697770909089301459369984 := by norm_num
  rw [h11] at hp
  have := abs_le.mp (le_trans h hp)
  constructor <;> linarith [this.1, this.2]

/-- the bounds `qbnd` of the numerators: `2 |qb| ≤ c2`, `|aa| ≤ 4096` -/
theorem qbnd_spec (qb aa : ℤ) (c2 : ℕ) (hb : 2 * |qb| ≤ (c2 : ℤ)) (ha : |aa| ≤ 4096) : ∀ (n k0 b0 b1 : ℕ),
    |qZ qb aa k0| ≤ (b0 : ℤ) → |qZ qb aa (k0 + 1)| ≤ (b1 : ℤ) →
    ∀ i, i < n → |qZ qb aa (k0 + i)| ≤ ((qbnd c2 n b0 b1).getD i 0 : ℤ)
  | 0, _, _, _, _, _, i, hi => by omega
  | n + 1, k0, b0, b1, h0, h1, i, hi => by
    have hdef : qbnd c2 (n + 1) b0 b1 = b0 :: qbnd c2 n b1 (Nat.add (Nat.mul c2 b1) (Nat.mul 4096 b0)) := rfl
    rw [hdef]
    cases i with
    | zero => simpa using h0
    | succ i =>
      rw [List.getD_cons_succ]
      have h2 : |qZ qb aa (k0 + 1 + 1)| ≤ ((Nat.add (Nat.mul c2 b1) (Nat.mul 4096 b0) : ℕ) : ℤ) := by
        show |2 * qb * qZ qb aa (k0 + 1) - aa * qZ qb aa k0| ≤ ((c2 * b1 + 4096 * b0 : ℕ) : ℤ)
        push_cast
        have e1 : |2 * qb * qZ qb aa (k0 + 1)| ≤ (c2 : ℤ) * (b1 : ℤ) := by
          rw [abs_mul, abs_mul]
          have : |(2 : ℤ)| = 2 := by norm_num
          rw [this]
          exact mul_le_mul hb h1 (abs_nonneg _) (Int.natCast_nonneg _)
        have e2 : |aa * qZ qb aa k0| ≤ 4096 * (b0 : ℤ) := by
          rw [abs_mul]
          exact mul_le_mul ha h0 (abs_nonneg _) (by norm_num)
        calc |2 * qb * qZ qb aa (k0 + 1) - aa * qZ qb aa k0|
            ≤ |2 * qb * qZ qb aa (k0 + 1)| + |aa * qZ qb aa k0| := abs_sub _ _
          _ ≤ _ := by linarith
      have := qbnd_spec qb aa c2 hb ha n (k0 + 1) b1 _ h1 h2 i (by omega)
      rw [show k0 + (i + 1) = k0 + 1 + i by ring]
      exact this

/-- the numerators are the kernels at the points of the grid -/
theorem qZ_kernel (Ya Yb Yc : ℤ) : ∀ k : ℕ,
    (qZ (8 * Yc - Ya * Yb) ((64 - Ya * Ya) * (64 - Yb * Yb)) k : ℝ) =
      64 ^ k * GenericMoments.kernelQ k ((Ya : ℝ) / 8) ((Yb : ℝ) / 8) ((Yc : ℝ) / 8)
  | 0 => by simp [qZ, GenericMoments.kernelQ]
  | 1 => by
    simp only [qZ, GenericMoments.kernelQ]
    push_cast
    ring
  | k + 2 => by
    have h0 := qZ_kernel Ya Yb Yc k
    have h1 := qZ_kernel Ya Yb Yc (k + 1)
    show ((2 * (8 * Yc - Ya * Yb) * qZ _ _ (k + 1) - (64 - Ya * Ya) * (64 - Yb * Yb) * qZ _ _ k : ℤ) : ℝ) = _
    push_cast
    rw [h0, h1]
    simp only [GenericMoments.kernelQ]
    ring

/-! ## The weighted sum of the rows of a pair -/

theorem momAccR_eq (qb2 aa : ℕ) : ∀ (rows : List ℕ) (q0 q1 acc : ℕ),
    momAccR qb2 aa rows q0 q1 acc = momAcc qb2 aa rows q0 q1 acc
  | [], _, _, _ => rfl
  | row :: rs, q0, q1, acc => by
    show momAccR qb2 aa rs q1 (msubL (mmulL qb2 q1) (mmulL aa q0))
      (Nat.add acc (Nat.mul row (Nat.land (Nat.add half128 (mmulL 3072 q0)) mask128))) = _
    rw [momAccR_eq qb2 aa rs]
    rfl

theorem momAcc_val {qb2 aa : ℕ} {qbz aaz : ℤ} (h2 : ResL qb2 (2 * qbz)) (ha : ResL aa aaz) :
    ∀ (rows : List ℕ) (k0 q0 q1 acc : ℕ), ResL q0 (qZ qbz aaz k0) → ResL q1 (qZ qbz aaz (k0 + 1)) →
      (∀ k, k < k0 + rows.length → -170141183460469231731687303715884105728 ≤ 3072 * qZ qbz aaz k ∧
        3072 * qZ qbz aaz k < 170141183460469231731687303715884105728) →
      ((momAcc qb2 aa rows q0 q1 acc : ℕ) : ℤ) = (acc : ℤ) + ∑ i ∈ Finset.range rows.length,
        (rows.getD i 0 : ℤ) * (3072 * qZ qbz aaz (k0 + i) + 170141183460469231731687303715884105728)
  | [], _, _, _, acc, _, _, _ => by simp [momAcc]
  | row :: rs, k0, q0, q1, acc, hq0, hq1, hsm => by
    have hdef : momAcc qb2 aa (row :: rs) q0 q1 acc = momAcc qb2 aa rs q1 (msubL (mmulL qb2 q1) (mmulL aa q0))
        (Nat.add acc (Nat.mul row (Nat.land (Nat.add half128 (mmulL 3072 q0)) mask128))) := rfl
    have hq2 : ResL (msubL (mmulL qb2 q1) (mmulL aa q0)) (qZ qbz aaz (k0 + 1 + 1)) :=
      ((h2.mul hq1).sub (ha.mul hq0)).congr rfl
    have hw : ResL (mmulL 3072 q0) (3072 * qZ qbz aaz k0) :=
      ((ResL.ofNat (n := 3072) (by norm_num)).mul hq0).congr (by push_cast; ring)
    have hs0 := hsm k0 (by rw [List.length_cons]; omega)
    have hfl := hw.flip hs0.1 hs0.2
    have ih := momAcc_val h2 ha rs (k0 + 1) q1 (msubL (mmulL qb2 q1) (mmulL aa q0))
      (Nat.add acc (Nat.mul row (Nat.land (Nat.add half128 (mmulL 3072 q0)) mask128))) hq1 hq2
      (fun k hk => hsm k (by rw [List.length_cons]; omega))
    rw [hdef, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    have e1 : ((Nat.add acc (Nat.mul row (Nat.land (Nat.add half128 (mmulL 3072 q0)) mask128)) : ℕ) : ℤ) =
        (acc : ℤ) + (row : ℤ) * ((Nat.land (Nat.add half128 (mmulL 3072 q0)) mask128 : ℕ) : ℤ) := by
      show ((acc + row * _ : ℕ) : ℤ) = _
      push_cast; rfl
    rw [e1, hfl]
    have e2 : ∀ i, k0 + 1 + i = k0 + (i + 1) := fun i => by ring
    simp only [e2]
    ring

/-! ## The table of the pairs -/

theorem pairRows_eq (sh : Shp) (twoK iu iv : ℕ) : ∀ (Ms : List MP), pairRows sh twoK iu iv Ms =
    Ms.map (fun M => pairRow sh twoK M (M.phi.getD iu (⟨false, 0⟩, ⟨false, 0⟩)) (M.phi.getD iv (⟨false, 0⟩, ⟨false, 0⟩)))
  | [] => rfl
  | M :: Ms => by
    show _ :: pairRows sh twoK iu iv Ms = _
    rw [pairRows_eq sh twoK iu iv Ms]
    rfl

theorem pairList_getD (sh : Shp) (twoK : ℕ) (Ms : List MP) (iu : ℕ) : ∀ (n iv j : ℕ), j < n →
    (pairList sh twoK Ms iu n iv).getD j ⟨[], 0⟩ =
      ⟨pairRows sh twoK iu (iv + j) Ms, sumN (pairRows sh twoK iu (iv + j) Ms)⟩
  | 0, _, _, h => by omega
  | n + 1, iv, 0, _ => rfl
  | n + 1, iv, j + 1, h => by
    show (_ :: pairList sh twoK Ms iu n (iv + 1)).getD (j + 1) ⟨[], 0⟩ = _
    rw [List.getD_cons_succ, pairList_getD sh twoK Ms iu n (iv + 1) j (by omega)]
    rw [show iv + 1 + j = iv + (j + 1) by ring]

theorem pairTab_getD (sh : Shp) (twoK : ℕ) (Ms : List MP) : ∀ (n iu j : ℕ), j < n →
    (pairTab sh twoK Ms n iu).getD j [] = pairList sh twoK Ms (iu + j) (19 - (iu + j)) (iu + j)
  | 0, _, _, h => by omega
  | n + 1, iu, 0, _ => rfl
  | n + 1, iu, j + 1, h => by
    show (_ :: pairTab sh twoK Ms n (iu + 1)).getD (j + 1) [] = _
    rw [List.getD_cons_succ, pairTab_getD sh twoK Ms n (iu + 1) j (by omega)]
    rw [show iu + 1 + j = iu + (j + 1) by ring]

/-- the entry of the pair with the indices `ia ≤ ib` -/
theorem tab_getD (sh : Shp) (twoK : ℕ) (Ms : List MP) (ia ib : ℕ) (hab : ia ≤ ib) (hb : ib ≤ 18) :
    ((pairTab sh twoK Ms 19 0).getD ia []).getD (ib - ia) ⟨[], 0⟩ =
      ⟨pairRows sh twoK ia ib Ms, sumN (pairRows sh twoK ia ib Ms)⟩ := by
  rw [pairTab_getD sh twoK Ms 19 0 ia (by omega), Nat.zero_add,
    pairList_getD sh twoK Ms ia (19 - ia) ia (ib - ia) (by omega)]
  rw [show ia + (ib - ia) = ib by omega]

/-! ## The lists of the moment blocks -/

theorem length_mblocks (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) : ∀ (ms : List MSpec) (k0 : ℕ),
    (mblocks c sh cert IR2 A cts ms k0).length = ms.length
  | [], _ => rfl
  | S :: Ss, k0 => by
    show (_ :: mblocks c sh cert IR2 A cts Ss (k0 + 1)).length = _
    rw [List.length_cons, length_mblocks c sh cert IR2 A cts Ss, List.length_cons]

def mspec0 : MSpec := ⟨0, [], []⟩

def mb0 : MB := ⟨0, [], [], 0, 0, false⟩

theorem getD_mblocks (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) :
    ∀ (ms : List MSpec) (k0 k : ℕ), k < ms.length →
      (mblocks c sh cert IR2 A cts ms k0).getD k mb0 = mblock c sh cert IR2 A cts (k0 + k) (ms.getD k mspec0)
  | [], _, _, h => by simp at h
  | S :: Ss, k0, 0, _ => rfl
  | S :: Ss, k0, k + 1, h => by
    show (_ :: mblocks c sh cert IR2 A cts Ss (k0 + 1)).getD (k + 1) mb0 = _
    rw [List.getD_cons_succ, getD_mblocks c sh cert IR2 A cts Ss (k0 + 1) k (by simpa using h), List.getD_cons_succ]
    rw [show k0 + 1 + k = k0 + (k + 1) by ring]

/-- the number of the directions of the moment blocks before the block `k` -/
def mOff : List MSpec → ℕ → ℕ
  | [], _ => 0
  | _, 0 => 0
  | S :: Ss, k + 1 => S.gath.length + mOff Ss k

theorem mOff_zero (ms : List MSpec) : mOff ms 0 = 0 := by cases ms <;> rfl

theorem length_mpairs (sh : Shp) : ∀ (ms : List MSpec) (mbs : List MB) (base : ℕ), mbs.length = ms.length →
    (mpairs sh ms mbs base).length = ms.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | S :: Ss, Bk :: Bs, base, h => by
    show (_ :: mpairs sh Ss Bs (Nat.add base S.gath.length)).length = _
    rw [List.length_cons, length_mpairs sh Ss Bs _ (by simpa using h), List.length_cons]

def mp0 : MP := ⟨0, [], 0, ⟨0, 0⟩, []⟩

theorem getD_mpairs (sh : Shp) : ∀ (ms : List MSpec) (mbs : List MB) (base k : ℕ), mbs.length = ms.length →
    k < ms.length → (mpairs sh ms mbs base).getD k mp0 = mpOf sh (ms.getD k mspec0) (mbs.getD k mb0) (base + mOff ms k)
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | S :: Ss, Bk :: Bs, base, 0, _, _ => rfl
  | S :: Ss, Bk :: Bs, base, k + 1, h, hk => by
    show (_ :: mpairs sh Ss Bs (Nat.add base S.gath.length)).getD (k + 1) mp0 = _
    rw [List.getD_cons_succ, getD_mpairs sh Ss Bs _ k (by simpa using h) (by simpa using hk), List.getD_cons_succ,
      List.getD_cons_succ]
    show mpOf sh _ _ (base + S.gath.length + mOff Ss k) = mpOf sh _ _ (base + (S.gath.length + mOff Ss k))
    rw [Nat.add_assoc]

/-- the directions before a block and its own are among all directions of the moment blocks -/
theorem mOff_le : ∀ (ms : List MSpec) (k : ℕ), k < ms.length →
    mOff ms k + (ms.getD k mspec0).gath.length ≤ sumN (ms.map (fun S => S.gath.length))
  | [], _, h => by simp at h
  | S :: Ss, 0, _ => by
    show 0 + S.gath.length ≤ Nat.add S.gath.length (sumN (Ss.map (fun S => S.gath.length)))
    show 0 + S.gath.length ≤ S.gath.length + _
    omega
  | S :: Ss, k + 1, h => by
    have ih := mOff_le Ss k (by simpa using h)
    show S.gath.length + mOff Ss k + (Ss.getD k mspec0).gath.length ≤
      S.gath.length + sumN (Ss.map (fun S => S.gath.length))
    omega

/-- the windows of the blocks are disjoint -/
theorem mOff_mono : ∀ (ms : List MSpec) (k k' : ℕ), k < k' → k' < ms.length →
    mOff ms k + (ms.getD k mspec0).gath.length ≤ mOff ms k'
  | [], _, _, _, h => by simp at h
  | S :: Ss, 0, k' + 1, _, _ => by
    show 0 + S.gath.length ≤ S.gath.length + mOff Ss k'
    omega
  | S :: Ss, k + 1, k' + 1, h, h' => by
    have ih := mOff_mono Ss k k' (by omega) (by simpa using h')
    show S.gath.length + mOff Ss k + (Ss.getD k mspec0).gath.length ≤ S.gath.length + mOff Ss k'
    omega
  | S :: Ss, _, 0, h, _ => by omega

end Direct8.V2
end
end

-- ===================== Direct8.V2.MomE =====================
section


/-!
# Version 2, stage B of the moment blocks: a pair of coordinates of a point

* `win`: a function on the blocks of a row that is supported on the window of a Gram block;
* `pairF`: the polynomials of the blocks of the row of a pair (the directions in the window of the block, minus
  the trace in the block `0`); `flat_pairF`, `pairF_bnd`;
* `momPair_val`: the weighted sum over the blocks for one pair of coordinates of a point.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-! ## Windows -/

/-- a function on the blocks of a row, supported on the window `base, …, base + len - 1` -/
def win {α : Type} [Zero α] (base len : ℕ) (f : ℕ → α) (b : ℕ) : α :=
  if base ≤ b ∧ b < base + len then f (b - base) else 0

theorem sum_window {M : Type} [AddCommMonoid M] (f : ℕ → M) (base len n : ℕ) (h : base + len ≤ n) :
    ∑ b ∈ Finset.range n, win base len f b = ∑ e ∈ Finset.range len, f e := by
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range base, win base len f x = 0 :=
    Finset.sum_eq_zero (fun x hx => by
      have := Finset.mem_range.mp hx
      unfold win; rw [if_neg (by omega)])
  have h2 : ∑ x ∈ Finset.range rest, win base len f (base + len + x) = 0 :=
    Finset.sum_eq_zero (fun x _ => by unfold win; rw [if_neg (by omega)])
  have h3 : ∑ x ∈ Finset.range len, win base len f (base + x) = ∑ e ∈ Finset.range len, f e :=
    Finset.sum_congr rfl (fun x hx => by
      have := Finset.mem_range.mp hx
      unfold win; rw [if_pos (by omega), Nat.add_sub_cancel_left])
  rw [h1, h2, h3, zero_add, add_zero]

theorem sum_win_mul {R : Type} [CommRing R] (base len n : ℕ) (h : base + len ≤ n) (F c : ℕ → R) :
    ∑ b ∈ Finset.range n, win base len F b * c b = ∑ e ∈ Finset.range len, F e * c (base + e) := by
  rw [← sum_window (fun e => F e * c (base + e)) base len n h]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold win
  split_ifs with hb
  · show F (b - base) * c b = F (b - base) * c (base + (b - base))
    rw [show base + (b - base) = b by omega]
  · rw [zero_mul]

theorem eval_win (base len : ℕ) (F : ℕ → Polynomial ℤ) (b : ℕ) (x : ℤ) :
    (win base len F b).eval x = win base len (fun e => (F e).eval x) b := by
  unfold win
  split_ifs <;> simp

theorem win_at {α : Type} [Zero α] (base len : ℕ) (f : ℕ → α) (e : ℕ) (he : e < len) :
    win base len f (base + e) = f e := by
  unfold win
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

theorem win_out {α : Type} [Zero α] (base len : ℕ) (f : ℕ → α) (b : ℕ) (hb : b < base ∨ base + len ≤ b) :
    win base len f b = 0 := by
  unfold win
  rw [if_neg (by omega)]

/-! ## The flagged directions: the diagonal -/

theorem sum_flagged {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ (gath : List (ℕ × Bool)),
    ∑ e ∈ Finset.range gath.length, (if (gath.getD e (0, false)).2 = true then f (gath.getD e (0, false)).1 else 0) =
      ((flagged gath).map f).sum
  | [] => by simp [flagged]
  | a :: gath => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_flagged f gath]
    have hdef : flagged (a :: gath) = cond a.2 (a.1 :: flagged gath) (flagged gath) := rfl
    rw [hdef]
    cases a.2
    · simp
    · simp only [cond_true, List.map_cons, List.sum_cons, if_true]
      rw [add_comm]

theorem sum_diagSrc {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ∀ (c i : ℕ),
    ((diagSrc n c i).map f).sum = ∑ j ∈ Finset.range c, f ((i + j) * (n + 1))
  | 0, _ => by simp [diagSrc]
  | c + 1, i => by
    have hdef : diagSrc n (c + 1) i = Nat.mul i (n + 1) :: diagSrc n c (i + 1) := rfl
    rw [hdef, List.map_cons, List.sum_cons, sum_diagSrc f n c (i + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show i + 1 + j = i + (j + 1) by ring]

theorem natListEq_eq : ∀ (l1 l2 : List ℕ), natListEq l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [natListEq] at h
  | _ :: _, [], h => by simp [natListEq] at h
  | a :: l1, b :: l2, h => by
    have h' : (Nat.beq a b && natListEq l1 l2) = true := h
    rw [Bool.and_eq_true] at h'
    rw [Nat.eq_of_beq_eq_true h'.1, natListEq_eq l1 l2 h'.2]

/-- the sum over the flagged directions of a moment block: the diagonal entries -/
theorem MOk.sum_flag {c : Ctx} {sh : Shp} {cert : Cert2} {IR2 A : TM} {cts : List TM} {k : ℕ} {S : MSpec}
    (h : MOk c sh cert IR2 A cts k S) {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ e ∈ Finset.range S.gath.length, (if (S.gath.getD e (0, false)).2 = true then f (S.gath.getD e (0, false)).1 else 0) =
      ∑ i ∈ Finset.range S.n, f (i * (S.n + 1)) := by
  rw [sum_flagged, natListEq_eq _ _ h.flag, sum_diagSrc]
  simp only [Nat.zero_add]

/-! ## The polynomials of the blocks of the row of a pair -/

/-- the polynomials of the blocks of the row of the pair `(U, V)` of a moment block -/
def pairF (W hs cb : ℕ) (Sp : MSpec) (base : ℕ) (U V : ℤ) (b : ℕ) : Polynomial ℤ :=
  win base Sp.gath.length (fun e => ppol W hs cb Sp U V (Sp.gath.getD e (0, false)).1) b -
    (if b = 0 then ∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then
      ppol W hs cb Sp U V (Sp.gath.getD e (0, false)).1 else 0) else 0)

theorem ppol_comm (W hs cb : ℕ) (Sp : MSpec) (U V : ℤ) (s : ℕ) : ppol W hs cb Sp U V s = ppol W hs cb Sp V U s := by
  unfold ppol
  ring

theorem pairF_comm (W hs cb : ℕ) (Sp : MSpec) (base : ℕ) (U V : ℤ) (b : ℕ) :
    pairF W hs cb Sp base U V b = pairF W hs cb Sp base V U b := by
  unfold pairF
  simp only [ppol_comm W hs cb Sp U V]

/-- the value of the row of a pair -/
theorem flat_pairF (W g hs cb : ℕ) (Sp : MSpec) (base n : ℕ) (hbase : 1 ≤ base) (hn : base + Sp.gath.length ≤ n)
    (U V : ℤ) :
    (flat g n (pairF W hs cb Sp base U V)).eval (2 ^ W) =
      (∑ e ∈ Finset.range Sp.gath.length,
          (ppol W hs cb Sp U V (Sp.gath.getD e (0, false)).1).eval (2 ^ W) * 2 ^ (W * g * (base + e))) -
        ∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then
          (ppol W hs cb Sp U V (Sp.gath.getD e (0, false)).1).eval (2 ^ W) else 0) := by
  have hnpos : 0 < n := by omega
  rw [eval_flat]
  have h1 : ∀ b ∈ Finset.range n, (pairF W hs cb Sp base U V b).eval (2 ^ W) * (2 ^ (W * g)) ^ b =
      win base Sp.gath.length (fun e => (ppol W hs cb Sp U V (Sp.gath.getD e (0, false)).1).eval (2 ^ W)) b *
          (2 ^ (W * g)) ^ b -
        (if b = 0 then ∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then
          (ppol W hs cb Sp U V (Sp.gath.getD e (0, false)).1).eval (2 ^ W) else 0) else 0) := by
    intro b _
    unfold pairF
    rw [eval_sub, eval_win, sub_mul]
    congr 1
    split_ifs with hb
    · subst hb
      rw [pow_zero, mul_one, eval_finsetSum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> simp
    · simp
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, sum_win_mul base Sp.gath.length n hn]
  congr 1
  · refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← pow_mul]
  · rw [Finset.sum_ite_eq' (Finset.range n) 0, if_pos (Finset.mem_range.mpr hnpos)]

/-- the trace of a pair: the sum of the diagonal product polynomials -/
theorem trace_coeff {hs : ℕ} {cb : ℕ} {Sp : MSpec} (hn : 0 < Sp.n)
    (hP : ∀ m j, Deg hs (mP W hs cb Sp m j)) (U V : ℤ) (sU sV : ℕ)
    (hU : ∑ j ∈ Finset.range Sp.n, nrm hs (mPhi W hs cb Sp U j) ≤ sU)
    (hV : ∑ j ∈ Finset.range Sp.n, nrm hs (mPhi W hs cb Sp V j) ≤ sV) (t : ℕ) :
    ((∑ i ∈ Finset.range Sp.n, ppol W hs cb Sp U V (i * (Sp.n + 1))).coeff t).natAbs ≤ 2 * (sU * sV) := by
  have hdeg := fun (U : ℤ) (j : ℕ) => mPhi_deg hP U j
  have hidx : ∀ i, i < Sp.n → (i * (Sp.n + 1)) % Sp.n = i ∧ (i * (Sp.n + 1)) / Sp.n = i := by
    intro i hi
    have e : i * (Sp.n + 1) = Sp.n * i + i := by ring
    rw [e]
    exact ⟨by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi,
      by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi, Nat.add_zero]⟩
  have hterm : ∀ i ∈ Finset.range Sp.n, ((ppol W hs cb Sp U V (i * (Sp.n + 1))).coeff t).natAbs ≤
      2 * (nrm hs (mPhi W hs cb Sp U i) * nrm hs (mPhi W hs cb Sp V i)) := by
    intro i hi
    obtain ⟨e1, e2⟩ := hidx i (Finset.mem_range.mp hi)
    unfold ppol
    rw [e1, e2, coeff_add]
    have cb1 : ∀ (P Q : Polynomial ℤ), Deg hs P → Deg hs Q → ((P * Q).coeff t).natAbs ≤ nrm hs P * nrm hs Q := by
      intro P Q hPd hQd
      exact natAbs_coeff_mul_le hPd (nrm hs Q) (fun i => by
        by_cases hi : i < hs
        · exact natAbs_coeff_le_nrm _ hi
        · rw [hQd i (by omega)]; exact Nat.zero_le _) t
    have a1 := cb1 _ _ (hdeg U i) (hdeg V i)
    have a2 := cb1 _ _ (hdeg V i) (hdeg U i)
    rw [Nat.mul_comm (nrm hs (mPhi W hs cb Sp V i))] at a2
    have := Int.natAbs_add_le ((mPhi W hs cb Sp U i * mPhi W hs cb Sp V i).coeff t)
      ((mPhi W hs cb Sp V i * mPhi W hs cb Sp U i).coeff t)
    omega
  rw [finsetSum_coeff]
  refine le_trans (Int.natAbs_sum_le _ _) (le_trans (Finset.sum_le_sum hterm) ?_)
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left 2 (le_trans ?_ (Nat.mul_le_mul hU hV))
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  exact Finset.single_le_sum (f := fun j => nrm hs (mPhi W hs cb Sp U i) * nrm hs (mPhi W hs cb Sp V j))
    (fun _ _ => Nat.zero_le _) hi

/-- the degrees and the coefficients of the blocks of the row of a pair -/
theorem pairF_bnd {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g + 1)
    {IR2 A : TM} {cts : List TM} (k : ℕ) (Sp : MSpec)
    (hM : MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp) (base n : ℕ) (hbase : 1 ≤ base)
    (U V : ℤ) (hU : U.natAbs ≤ cert.cube) (hV : V.natAbs ≤ cert.cube) :
    Bnd g n (pairF W (N + 1) cert.cb Sp base U V)
      (2 * ((mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp).sphi *
        (mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k Sp).sphi)) := by
  have hdig := fun m => hM.digits m
  simp only [mkShp_W, mk_m] at hdig
  have hP : ∀ m j, Deg (N + 1) (mP W (N + 1) cert.cb Sp m j) := fun m j => rowP_deg hcb _ (hdig m).2 j
  have hnU := mPhi_nrm cert hcb (by omega) k Sp hM U hU
  have hnV := mPhi_nrm cert hcb (by omega) k Sp hM V hV
  have hsrc : ∀ e, e < Sp.gath.length → (Sp.gath.getD e (0, false)).1 < Sp.n * Sp.n := by
    intro e he
    exact srcOkM_spec _ _ hM.src _ (by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem _)
  rcases Nat.eq_zero_or_pos Sp.gath.length with hlen0 | hlenpos
  · -- no directions: all blocks vanish
    have hz : ∀ b, pairF W (N + 1) cert.cb Sp base U V b = 0 := by
      intro b
      unfold pairF win
      rw [hlen0]
      simp
    exact ⟨fun b _ => by rw [hz b]; exact Deg.zero _, fun b _ t => by rw [hz b]; simp⟩
  have hnpos : 0 < Sp.n := by
    rcases Nat.eq_zero_or_pos Sp.n with h0 | h
    · exfalso
      have := hsrc 0 hlenpos
      rw [h0] at this
      simp at this
    · exact h
  have hb := ppol_bnd (W := W) (g := g) (hs := N + 1) (cb := cert.cb) (Sp := Sp) (by omega) hnpos hP U V _ _ hnU hnV
  have htr : (∑ e ∈ Finset.range Sp.gath.length, (if (Sp.gath.getD e (0, false)).2 = true then
      ppol W (N + 1) cert.cb Sp U V (Sp.gath.getD e (0, false)).1 else 0)) =
      ∑ i ∈ Finset.range Sp.n, ppol W (N + 1) cert.cb Sp U V (i * (Sp.n + 1)) :=
    hM.sum_flag (fun s => ppol W (N + 1) cert.cb Sp U V s)
  have hdiag : ∀ i, i < Sp.n → i * (Sp.n + 1) < Sp.n * Sp.n := by
    intro i hi
    have : i * (Sp.n + 1) = i * Sp.n + i := by ring
    rw [this]
    have h1 : (i + 1) * Sp.n ≤ Sp.n * Sp.n := Nat.mul_le_mul_right _ hi
    have h2 : (i + 1) * Sp.n = i * Sp.n + Sp.n := by ring
    omega
  refine ⟨fun b _ => ?_, fun b _ t => ?_⟩
  · unfold pairF
    refine Deg.sub ?_ ?_
    · unfold win
      split_ifs with hw
      · exact hb.deg _ (hsrc _ (by omega))
      · exact Deg.zero _
    · split_ifs
      · rw [htr]
        exact Deg.sum _ _ (fun i hi => hb.deg _ (hdiag i (Finset.mem_range.mp hi)))
      · exact Deg.zero _
  · unfold pairF
    by_cases hb0 : b = 0
    · subst hb0
      rw [win_out _ _ _ _ (Or.inl (by omega)), if_pos rfl, zero_sub, coeff_neg, Int.natAbs_neg, htr]
      exact trace_coeff hnpos hP U V _ _ hnU hnV t
    · rw [if_neg hb0, sub_zero]
      unfold win
      split_ifs with hw
      · exact hb.coef _ (hsrc _ (by omega)) t
      · simp

/-! ## The weights of a pair of coordinates -/

/-- `qb = 8 Y_c - Y_a Y_b` as a residue modulo `2^128` -/
def qbOf (ia ib ic : ℕ) : ℕ := msubL (mmulL 8 (msubL ic 8)) (mmulL (msubL ia 8) (msubL ib 8))

/-- `aa = (64 - Y_a²)(64 - Y_b²)` as a residue modulo `2^128` -/
def aaOf (ia ib : ℕ) : ℕ :=
  mmulL (msubL 64 (mmulL (msubL ia 8) (msubL ia 8))) (msubL 64 (mmulL (msubL ib 8) (msubL ib 8)))

def qbI (ia ib ic : ℕ) : ℤ := 8 * ((ic : ℤ) - 8) - ((ia : ℤ) - 8) * ((ib : ℤ) - 8)

def aaI (ia ib : ℕ) : ℤ := (64 - ((ia : ℤ) - 8) * ((ia : ℤ) - 8)) * (64 - ((ib : ℤ) - 8) * ((ib : ℤ) - 8))

theorem resL_small (i : ℕ) (hi : i ≤ 18) : ResL i (i : ℤ) := ResL.ofNat (by omega)

theorem resL_Y (i : ℕ) (hi : i ≤ 18) : ResL (msubL i 8) ((i : ℤ) - 8) :=
  ((resL_small i hi).sub (ResL.ofNat (n := 8) (by norm_num))).congr (by push_cast; ring)

theorem resL_qb (ia ib ic : ℕ) (ha : ia ≤ 18) (hb : ib ≤ 18) (hc : ic ≤ 18) : ResL (qbOf ia ib ic) (qbI ia ib ic) :=
  ((((ResL.ofNat (n := 8) (by norm_num)).mul (resL_Y ic hc)).sub ((resL_Y ia ha).mul (resL_Y ib hb)))).congr
    (by unfold qbI; push_cast; ring)

theorem resL_aa (ia ib : ℕ) (ha : ia ≤ 18) (hb : ib ≤ 18) : ResL (aaOf ia ib) (aaI ia ib) :=
  ((((ResL.ofNat (n := 64) (by norm_num)).sub ((resL_Y ia ha).mul (resL_Y ia ha))).mul
    ((ResL.ofNat (n := 64) (by norm_num)).sub ((resL_Y ib hb).mul (resL_Y ib hb))))).congr
    (by unfold aaI; push_cast; ring)

/-- `|qb| ≤ 8 R + R²` at the points with the coordinates `Y ∈ {-8, …, R}` -/
theorem qbI_abs (ia ib ic Rc : ℕ) (h8 : 8 ≤ Rc) (ha : ia ≤ 8 + Rc) (hb : ib ≤ 8 + Rc) (hc : ic ≤ 8 + Rc) :
    |qbI ia ib ic| ≤ 8 * (Rc : ℤ) + (Rc : ℤ) * (Rc : ℤ) := by
  unfold qbI
  exact abs_sub_le' (abs_mul_le' (show |(8 : ℤ)| ≤ 8 by norm_num) (abs_idx ic Rc h8 hc))
    (abs_mul_le' (abs_idx ia Rc h8 ha) (abs_idx ib Rc h8 hb))

theorem qbI_abs180 (ia ib ic : ℕ) (ha : ia ≤ 18) (hb : ib ≤ 18) (hc : ic ≤ 18) : |qbI ia ib ic| ≤ 180 := by
  have := qbI_abs ia ib ic 10 (by norm_num) ha hb hc
  norm_num at this
  exact this

/-- `|64 - Y²| ≤ 64` for `Y ∈ {-8, …, 10}` -/
theorem dY_abs (i : ℕ) (hi : i ≤ 18) : |64 - ((i : ℤ) - 8) * ((i : ℤ) - 8)| ≤ 64 := by
  have h1 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
  have h1' : (i : ℤ) ≤ 18 := by exact_mod_cast hi
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg h1 (sub_nonneg.mpr h1')]
  · nlinarith [mul_self_nonneg ((i : ℤ) - 8)]

theorem aaI_bounds (ia ib : ℕ) (ha : ia ≤ 18) (hb : ib ≤ 18) : |aaI ia ib| ≤ 4096 := by
  unfold aaI
  have := abs_mul_le' (dY_abs ia ha) (dY_abs ib hb)
  linarith

theorem momPair_eq (tab : List (List PairE)) (ia ib ic : ℕ) (a : MA) :
    momPair tab ia ib ic a =
      momE ((tab.getD (cond (Nat.ble ia ib) ia ib) []).getD (cond (Nat.ble ia ib) (Nat.sub ib ia) (Nat.sub ia ib)) ⟨[], 0⟩)
        (qbOf ia ib ic) (aaOf ia ib) a := rfl

theorem list_sum_getD (L : List ℕ) : sumN L = ∑ i ∈ Finset.range L.length, L.getD i 0 := by
  rw [sumN_eq]
  conv_lhs => rw [list_eq_range_getD L 0]
  exact list_sum_range (fun i => L.getD i 0) L.length

/-- **One pair of coordinates of a point**: the weighted sum over the blocks and the sum of the rows. -/
theorem momPair_val (sh : Shp) (twoK : ℕ) (Ms : List MP) (hlen : Ms.length < 12) (ia ib ic : ℕ) (ha : ia ≤ 18)
    (hb : ib ≤ 18) (hc : ic ≤ 18) (a : MA) (lo hi : ℕ)
    (hlh : (ia ≤ ib ∧ lo = ia ∧ hi = ib) ∨ (ib < ia ∧ lo = ib ∧ hi = ia)) :
    ((momPair (pairTab sh twoK Ms 19 0) ia ib ic a).acc : ℤ) = (a.acc : ℤ) + ∑ k ∈ Finset.range Ms.length,
        ((pairRows sh twoK lo hi Ms).getD k 0 : ℤ) *
          (3072 * qZ (qbI ia ib ic) (aaI ia ib) k + 170141183460469231731687303715884105728) ∧
    ((momPair (pairTab sh twoK Ms 19 0) ia ib ic a).cs : ℤ) =
      (a.cs : ℤ) + ∑ k ∈ Finset.range Ms.length, ((pairRows sh twoK lo hi Ms).getD k 0 : ℤ) := by
  have hrl : (pairRows sh twoK lo hi Ms).length = Ms.length := by rw [pairRows_eq, List.length_map]
  have hentry : (((pairTab sh twoK Ms 19 0).getD (cond (Nat.ble ia ib) ia ib) []).getD
      (cond (Nat.ble ia ib) (Nat.sub ib ia) (Nat.sub ia ib)) ⟨[], 0⟩ : PairE) =
      ⟨pairRows sh twoK lo hi Ms, sumN (pairRows sh twoK lo hi Ms)⟩ := by
    rcases hlh with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    · rw [(ble_true_iff _ _).mpr h1]
      exact tab_getD sh twoK Ms lo hi h1 hb
    · rw [(ble_false_iff _ _).mpr h1]
      exact tab_getD sh twoK Ms lo hi h1.le ha
  rw [momPair_eq, hentry]
  have hqb := resL_qb ia ib ic ha hb hc
  have haa := resL_aa ia ib ha hb
  have hqb2 : ResL (mmulL 2 (qbOf ia ib ic)) (2 * qbI ia ib ic) :=
    ((ResL.ofNat (n := 2) (by norm_num)).mul hqb).congr (by push_cast; ring)
  have a1 := aaI_bounds ia ib ha hb
  have hval := momAcc_val hqb2 haa (pairRows sh twoK lo hi Ms) 0 1 (qbOf ia ib ic) a.acc
    ((ResL.ofNat (n := 1) (by norm_num)).congr (by simp [qZ])) (hqb.congr rfl)
    (fun k hk => qZ_small _ _ (qbI_abs180 ia ib ic ha hb hc) a1 k (by rw [hrl] at hk; omega))
  constructor
  · show ((momAccR (mmulL 2 (qbOf ia ib ic)) (aaOf ia ib) (pairRows sh twoK lo hi Ms) 1 (qbOf ia ib ic) a.acc : ℕ) : ℤ) = _
    rw [momAccR_eq, hval, hrl]
    simp only [Nat.zero_add]
  · show ((Nat.add a.cs (sumN (pairRows sh twoK lo hi Ms)) : ℕ) : ℤ) = _
    rw [list_sum_getD, hrl]
    show ((a.cs + ∑ i ∈ Finset.range Ms.length, (pairRows sh twoK lo hi Ms).getD i 0 : ℕ) : ℤ) = _
    push_cast
    rfl

end Direct8.V2
end
end

-- ===================== Direct8.V2.MomF =====================
section


/-!
# Version 2, stage B of the moment blocks: the row of the pairs of a point

* `round_core`: a residue with the value of a row plus the bias, masked and rounded, is the biased number of the
  rounded row; `cast_round_row`: its value;
* `MSet`: the facts of the flags of all moment blocks;
* `pairRow_k`: the rows of the table of the pairs;
* `momF`: the polynomials of the blocks of the three pairs of a point; `mom_congr`: the weighted sums of the
  checker have their value; `momRow_spec`: the rounded row.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8 Blueprint.Thomson.Finite Blueprint.Thomson Polynomial

set_option maxRecDepth 100000

variable {N S B W : ℕ}

/-! ## Rows: sums, rounding -/

theorem flat_add (g n : ℕ) (P Q : ℕ → Polynomial ℤ) :
    flat g n (fun b => P b + Q b) = flat g n P + flat g n Q := by
  unfold flat
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem Bnd.add {g n : ℕ} {P Q : ℕ → Polynomial ℤ} {B1 B2 : ℕ} (hP : Bnd g n P B1) (hQ : Bnd g n Q B2) :
    Bnd g n (fun b => P b + Q b) (B1 + B2) :=
  ⟨fun k hk => (hP.deg k hk).add (hQ.deg k hk), fun k hk t => by
    rw [coeff_add]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (hP.coef k hk t) (hQ.coef k hk t))⟩

/-- a weighted sum of rows -/
theorem Bnd.wsum {g n M : ℕ} {P : ℕ → ℕ → Polynomial ℤ} {Bd : ℕ → ℕ} (w : ℕ → ℤ) (wb : ℕ → ℕ)
    (hP : ∀ k, k < M → Bnd g n (P k) (Bd k)) (hw : ∀ k, k < M → (w k).natAbs ≤ wb k) :
    Bnd g n (fun b => ∑ k ∈ Finset.range M, C (w k) * P k b) (∑ k ∈ Finset.range M, wb k * Bd k) :=
  ⟨fun b hb => Deg.sum _ _ (fun k hk => ((hP k (Finset.mem_range.mp hk)).deg b hb).C_mul _), fun b hb t => by
    rw [finsetSum_coeff]
    refine le_trans (Int.natAbs_sum_le _ _) (Finset.sum_le_sum (fun k hk => ?_))
    rw [coeff_C_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul (hw k (Finset.mem_range.mp hk)) ((hP k (Finset.mem_range.mp hk)).coef b hb t)⟩

theorem rnd_flat {g n : ℕ} {P : ℕ → Polynomial ℤ} (hP : ∀ k, k < n → Deg g (P k)) (r : ℕ) :
    rnd r (flat g n P) = flat g n (fun b => rnd r (P b)) := by
  ext t
  rw [coeff_rnd]
  have hdeg' : ∀ k, k < n → Deg g (rnd r (P k)) := fun k hk => (hP k hk).rnd r
  by_cases ht : t < g * n
  · rw [coeff_flat_div hP t ht, coeff_flat_div hdeg' t ht, coeff_rnd]
  · rw [Deg.flat hP t (by omega), Deg.flat hdeg' t (by omega)]
    simp

/-- **A residue with the value of a row plus the bias, masked and rounded.** -/
theorem round_core {g r n K : ℕ} (hr : r + 1 ≤ W) (hK : W * (g * n) ≤ K) {F : ℕ → Polynomial ℤ} {Bd : ℕ}
    (hF : Bnd g n F Bd) (hB : Bd < 2 ^ (W - 1)) (V : ℕ)
    (hV : (V : ℤ) ≡ (flat g n F).eval (2 ^ W) + ((biasOf W (g * n) : ℕ) : ℤ) [ZMOD 2 ^ K]) :
    Nat.shiftRight (Nat.land (Nat.land V (2 ^ K - 1)) ((2 ^ W - 2 ^ r) * ones W (g * n))) r =
      enc W (2 ^ (W - 1 - r)) (g * n) (fun t => (flat g n F).coeff t / 2 ^ r) := by
  have hW : 1 ≤ W := by omega
  have hin := hF.inR hW hB
  have hb : ((biasOf W (g * n) : ℕ) : ℤ) = 2 ^ (W - 1) * (ones W (g * n) : ℤ) := by
    show ((2 ^ (W - 1) * ones W (g * n) : ℕ) : ℤ) = _
    push_cast; rfl
  rw [hb, ← (Deg.flat hF.deg).eval] at hV
  have h1 := enc_of_modEq (by omega) hK (2 ^ (W - 1)) (flat g n F).coeff hin V hV
  have h2 : Nat.land V (2 ^ K - 1) = V % 2 ^ K := Nat.and_two_pow_sub_one_eq_mod V K
  rw [h2, h1]
  exact enc_round hr (le_refl _) hin

/-- the value of a rounded row -/
theorem cast_round_row {g r n : ℕ} (hr : r + 1 ≤ W) {F : ℕ → Polynomial ℤ} {Bd : ℕ} (hF : Bnd g n F Bd)
    (hB : Bd < 2 ^ (W - 1)) :
    ((enc W (2 ^ (W - 1 - r)) (g * n) (fun t => (flat g n F).coeff t / 2 ^ r) : ℕ) : ℤ) =
      (flat g n (fun b => rnd r (F b))).eval (2 ^ W) + (((2 ^ (W - 1) * ones W (g * n)) >>> r : ℕ) : ℤ) := by
  have h := cast_rounded (W := W) (g := g * n) (r := r) hr (Q := flat g n F) (B := Bd) (Deg.flat hF.deg)
    (fun t => by
      by_cases ht : t < g * n
      · exact hF.flat_natAbs t ht
      · rw [Deg.flat hF.deg t (by omega)]; simp) hB
  rw [h, rnd_flat hF.deg]

theorem land_mask_modEq' (K a : ℕ) : ((Nat.land a (2 ^ K - 1) : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD 2 ^ K] :=
  land_mask_modEq K a

/-! ## The facts of the flags of all moment blocks -/

/-- the prepared moment block `k` of the certificate -/
def mB (N S B W g r : ℕ) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) : MB :=
  mblock (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k (cert.ms.getD k mspec0)

/-- the data of the moment blocks for the rows of the pairs -/
def mMs (N S B W g r : ℕ) (cert : Cert2) (IR2 A : TM) (cts : List TM) : List MP :=
  mpairs (mkShp W g r) cert.ms (mblocks (mkCtx N S B W) (mkShp W g r) cert IR2 A cts cert.ms 0) 1

/-- the bits of the modulus of the rows of the moment blocks -/
def KMof (W g : ℕ) (cert : Cert2) : ℕ := W * (nMom cert.ms * g + 1)

structure MSet (N S B W g r : ℕ) (cert : Cert2) (IR2 A : TM) (cts : List TM) : Prop where
  ok : ∀ k, k < cert.ms.length → MOk (mkCtx N S B W) (mkShp W g r) cert IR2 A cts k (cert.ms.getD k mspec0)
  len : cert.ms.length < 12
  sp : ∀ k, k < cert.ms.length →
    2 * ((mB N S B W g r cert IR2 A cts k).sphi * (mB N S B W g r cert IR2 A cts k).sphi) < 2 ^ (W - 1)
  /-- the coordinates of the points: `Y ∈ {-8, …, cube}`, `8 ≤ cube ≤ 10` -/
  c8 : 8 ≤ cert.cube
  c10 : cert.cube ≤ 10

theorem length_mMs (N S B W g r : ℕ) (cert : Cert2) (IR2 A : TM) (cts : List TM) :
    (mMs N S B W g r cert IR2 A cts).length = cert.ms.length :=
  length_mpairs _ _ _ _ (length_mblocks _ _ _ _ _ _ _ _)

theorem getD_mMs (N S B W g r : ℕ) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : ℕ) (hk : k < cert.ms.length) :
    (mMs N S B W g r cert IR2 A cts).getD k mp0 =
      mpOf (mkShp W g r) (cert.ms.getD k mspec0) (mB N S B W g r cert IR2 A cts k) (1 + mOff cert.ms k) := by
  unfold mMs mB
  rw [getD_mpairs _ _ _ _ k (length_mblocks _ _ _ _ _ _ _ _) hk, getD_mblocks _ _ _ _ _ _ _ _ k hk, Nat.zero_add]

theorem nMom_eq (ms : List MSpec) : nMom ms = 1 + sumN (ms.map (fun S => S.gath.length)) := rfl

/-- the window of a moment block lies in the blocks of the moment directions -/
theorem mwin_le (ms : List MSpec) (k : ℕ) (hk : k < ms.length) :
    1 + mOff ms k + (ms.getD k mspec0).gath.length ≤ nMom ms := by
  have := mOff_le ms k hk
  rw [nMom_eq]
  omega

/-- **The row of the pair `(lo, hi)` of the block `k` in the table.** -/
theorem pairRow_k {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g + 1)
    {IR2 A : TM} {cts : List TM} (hS : MSet N S B W g r cert IR2 A cts) (k : ℕ) (hk : k < cert.ms.length)
    (lo hi : ℕ) (hlo : lo ≤ 8 + cert.cube) (hhi : hi ≤ 8 + cert.cube) :
    (pairRows (mkShp W g r) (2 ^ KMof W g cert) lo hi (mMs N S B W g r cert IR2 A cts)).getD k 0 <
        2 ^ KMof W g cert ∧
    (((pairRows (mkShp W g r) (2 ^ KMof W g cert) lo hi (mMs N S B W g r cert IR2 A cts)).getD k 0 : ℕ) : ℤ) ≡
      (flat g (nMom cert.ms) (pairF W (N + 1) cert.cb (cert.ms.getD k mspec0) (1 + mOff cert.ms k)
        ((lo : ℤ) - 8) ((hi : ℤ) - 8))).eval (2 ^ W) [ZMOD 2 ^ KMof W g cert] := by
  have hwin := mwin_le cert.ms k hk
  rw [pairRows_eq, getD_map' _ _ k mp0 0 (by rw [length_mMs]; exact hk), getD_mMs _ _ _ _ _ _ _ _ _ _ k hk]
  have hK : W * g * (1 + mOff cert.ms k + (cert.ms.getD k mspec0).gath.length) + W ≤ KMof W g cert := by
    unfold KMof
    have h1 : W * g * (1 + mOff cert.ms k + (cert.ms.getD k mspec0).gath.length) ≤ W * g * nMom cert.ms :=
      Nat.mul_le_mul_left _ hwin
    have h2 : W * (nMom cert.ms * g + 1) = W * g * nMom cert.ms + W := by ring
    omega
  obtain ⟨h1, h2⟩ := pairRow_spec cert hcb hgs k (cert.ms.getD k mspec0) (hS.ok k hk) (hS.sp k hk)
    (1 + mOff cert.ms k) (KMof W g cert) (by omega) hK hS.c8 hS.c10 lo hi hlo hhi
  refine ⟨h1, ?_⟩
  rw [flat_pairF W g (N + 1) cert.cb _ _ _ (by omega) hwin]
  exact h2

/-! ## The polynomials of the blocks of a point -/

/-- the blocks of one pair of coordinates of a point, weighted with the numerators of the kernels -/
def pairW (W hs cb : ℕ) (ms : List MSpec) (ia ib ic : ℕ) (b : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range ms.length, C (3072 * qZ (qbI ia ib ic) (aaI ia ib) k) *
    pairF W hs cb (ms.getD k mspec0) (1 + mOff ms k) ((ia : ℤ) - 8) ((ib : ℤ) - 8) b

/-- the blocks of the three pairs of coordinates of a point -/
def momF (W hs cb : ℕ) (ms : List MSpec) (i0 i1 i2 : ℕ) (b : ℕ) : Polynomial ℤ :=
  pairW W hs cb ms i0 i1 i2 b + pairW W hs cb ms i0 i2 i1 b + pairW W hs cb ms i1 i2 i0 b

theorem flat_pairW (W g hs cb : ℕ) (ms : List MSpec) (n ia ib ic : ℕ) :
    (flat g n (pairW W hs cb ms ia ib ic)).eval (2 ^ W) = ∑ k ∈ Finset.range ms.length,
      3072 * qZ (qbI ia ib ic) (aaI ia ib) k *
        (flat g n (pairF W hs cb (ms.getD k mspec0) (1 + mOff ms k) ((ia : ℤ) - 8) ((ib : ℤ) - 8))).eval (2 ^ W) := by
  unfold pairW
  rw [← flat_sum_mul (fun k => C (3072 * qZ (qbI ia ib ic) (aaI ia ib) k))
    (fun k => pairF W hs cb (ms.getD k mspec0) (1 + mOff ms k) ((ia : ℤ) - 8) ((ib : ℤ) - 8)), eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [eval_mul, eval_C]

/-- **One pair of coordinates**: the weighted sum minus `2^127` times the sum of the rows. -/
theorem pair_congr {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g + 1)
    {IR2 A : TM} {cts : List TM} (hS : MSet N S B W g r cert IR2 A cts) (ia ib ic : ℕ) (ha : ia ≤ 8 + cert.cube)
    (hb : ib ≤ 8 + cert.cube) (hc : ic ≤ 8 + cert.cube) (a : MA) :
    ((momPair (pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0) ia ib ic a).acc : ℤ) -
        170141183460469231731687303715884105728 *
          ((momPair (pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0) ia ib ic a).cs : ℤ) ≡
      ((a.acc : ℤ) - 170141183460469231731687303715884105728 * (a.cs : ℤ)) +
        (flat g (nMom cert.ms) (pairW W (N + 1) cert.cb cert.ms ia ib ic)).eval (2 ^ W) [ZMOD 2 ^ KMof W g cert] := by
  have hlen : (mMs N S B W g r cert IR2 A cts).length < 12 := by rw [length_mMs]; exact hS.len
  have main : ∀ (lo hi : ℕ), ((ia ≤ ib ∧ lo = ia ∧ hi = ib) ∨ (ib < ia ∧ lo = ib ∧ hi = ia)) → lo ≤ 8 + cert.cube → hi ≤ 8 + cert.cube →
      ((momPair (pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0) ia ib ic a).acc : ℤ) -
        170141183460469231731687303715884105728 *
          ((momPair (pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0) ia ib ic a).cs : ℤ) ≡
      ((a.acc : ℤ) - 170141183460469231731687303715884105728 * (a.cs : ℤ)) +
        ∑ k ∈ Finset.range cert.ms.length, 3072 * qZ (qbI ia ib ic) (aaI ia ib) k *
          (flat g (nMom cert.ms) (pairF W (N + 1) cert.cb (cert.ms.getD k mspec0) (1 + mOff cert.ms k)
            ((lo : ℤ) - 8) ((hi : ℤ) - 8))).eval (2 ^ W) [ZMOD 2 ^ KMof W g cert] := by
    intro lo hi hlh hlo hhi
    obtain ⟨v1, v2⟩ := momPair_val (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) hlen
      ia ib ic (by have := hS.c10; omega) (by have := hS.c10; omega) (by have := hS.c10; omega) a lo hi hlh
    rw [v1, v2, length_mMs]
    have e : (a.acc : ℤ) + ∑ k ∈ Finset.range cert.ms.length,
          ((pairRows (mkShp W g r) (2 ^ KMof W g cert) lo hi (mMs N S B W g r cert IR2 A cts)).getD k 0 : ℤ) *
            (3072 * qZ (qbI ia ib ic) (aaI ia ib) k + 170141183460469231731687303715884105728) -
        170141183460469231731687303715884105728 * ((a.cs : ℤ) + ∑ k ∈ Finset.range cert.ms.length,
          ((pairRows (mkShp W g r) (2 ^ KMof W g cert) lo hi (mMs N S B W g r cert IR2 A cts)).getD k 0 : ℤ)) =
        ((a.acc : ℤ) - 170141183460469231731687303715884105728 * (a.cs : ℤ)) +
          ∑ k ∈ Finset.range cert.ms.length, 3072 * qZ (qbI ia ib ic) (aaI ia ib) k *
            ((pairRows (mkShp W g r) (2 ^ KMof W g cert) lo hi (mMs N S B W g r cert IR2 A cts)).getD k 0 : ℤ) := by
      have : ∀ (x y : ℤ) (s1 s2 s3 : ℤ), s1 - s2 = s3 → x + s1 - (170141183460469231731687303715884105728 * y + s2) =
          x - 170141183460469231731687303715884105728 * y + s3 := fun x y s1 s2 s3 h => by rw [← h]; ring
      rw [mul_add, Finset.mul_sum]
      apply this
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [e]
    refine Int.ModEq.add_left _ ?_
    refine Int.ModEq.sum (fun k hk => ?_)
    exact Int.ModEq.mul_left _ (pairRow_k cert hcb hgs hS k (Finset.mem_range.mp hk) lo hi hlo hhi).2
  rw [flat_pairW]
  rcases Nat.lt_or_ge ib ia with h | h
  · have := main ib ia (Or.inr ⟨h, rfl, rfl⟩) hb ha
    refine this.trans (Int.ModEq.add_left _ (Int.ModEq.sum (fun k _ => ?_)))
    have e : pairF W (N + 1) cert.cb (cert.ms.getD k mspec0) (1 + mOff cert.ms k) ((ib : ℤ) - 8) ((ia : ℤ) - 8) =
        pairF W (N + 1) cert.cb (cert.ms.getD k mspec0) (1 + mOff cert.ms k) ((ia : ℤ) - 8) ((ib : ℤ) - 8) :=
      funext (fun b => pairF_comm _ _ _ _ _ _ _ b)
    rw [e]
  · exact main ia ib (Or.inl ⟨h, rfl, rfl⟩) ha hb

/-- **The three pairs of a point**: the value of the sums of the checker. -/
theorem mom_congr {g r : ℕ} (cert : Cert2) (hcb : cert.cb + 2 ≤ W) (hgs : 2 * (N + 1) ≤ g + 1)
    {IR2 A : TM} {cts : List TM} (hS : MSet N S B W g r cert IR2 A cts) (i0 i1 i2 : ℕ) (h0 : i0 ≤ 8 + cert.cube)
    (h1 : i1 ≤ 8 + cert.cube) (h2 : i2 ≤ 8 + cert.cube) (tab : List (List PairE))
    (htab : tab = pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0) :
    ((momPair tab i1 i2 i0 (momPair tab i0 i2 i1 (momPair tab i0 i1 i2 ⟨0, 0⟩))).acc : ℤ) -
        170141183460469231731687303715884105728 *
          ((momPair tab i1 i2 i0 (momPair tab i0 i2 i1 (momPair tab i0 i1 i2 ⟨0, 0⟩))).cs : ℤ) ≡
      (flat g (nMom cert.ms) (momF W (N + 1) cert.cb cert.ms i0 i1 i2)).eval (2 ^ W) [ZMOD 2 ^ KMof W g cert] := by
  subst htab
  have c1 := pair_congr cert hcb hgs hS i0 i1 i2 h0 h1 h2 ⟨0, 0⟩
  have c2 := pair_congr cert hcb hgs hS i0 i2 i1 h0 h2 h1
    (momPair (pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0) i0 i1 i2 ⟨0, 0⟩)
  have c3 := pair_congr cert hcb hgs hS i1 i2 i0 h1 h2 h0
    (momPair (pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0) i0 i2 i1
      (momPair (pairTab (mkShp W g r) (2 ^ KMof W g cert) (mMs N S B W g r cert IR2 A cts) 19 0) i0 i1 i2 ⟨0, 0⟩))
  have z1 : (((⟨0, 0⟩ : MA).acc : ℕ) : ℤ) - 170141183460469231731687303715884105728 * (((⟨0, 0⟩ : MA).cs : ℕ) : ℤ) = 0 := by
    show ((0 : ℕ) : ℤ) - 170141183460469231731687303715884105728 * ((0 : ℕ) : ℤ) = 0
    norm_num
  rw [z1, zero_add] at c1
  have e : (flat g (nMom cert.ms) (momF W (N + 1) cert.cb cert.ms i0 i1 i2)).eval (2 ^ W) =
      (flat g (nMom cert.ms) (pairW W (N + 1) cert.cb cert.ms i0 i1 i2)).eval (2 ^ W) +
        (flat g (nMom cert.ms) (pairW W (N + 1) cert.cb cert.ms i0 i2 i1)).eval (2 ^ W) +
        (flat g (nMom cert.ms) (pairW W (N + 1) cert.cb cert.ms i1 i2 i0)).eval (2 ^ W) := by
    unfold momF
    rw [flat_add, flat_add, eval_add, eval_add]
  rw [e]
  exact c3.trans ((c2.trans (c1.add_right _)).add_right _)

end Direct8.V2
end
end

-- ===================== AllS.Units.N_FI.N_image_equality.N_vanishing_features =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def VanishingFeaturesContract : Prop := ∀ n N : ℕ,
  ∀ W : Matrix (Fin n) (Fin n) ℝ,W.PosDef → ∀ w : Fin N → ℝ,
  ∀ v : Fin N → Fin n → ℝ,(∀ t,0 ≤ w t) →
  (∑ t,w t*dotProduct (v t) (W.mulVec (v t)))=0 → ∀ t,w t=0 ∨ v t=0

theorem image_equality_vanishing_features : VanishingFeaturesContract := by
  intro n N W hW w v hw hsum t
  have hn (r : Fin N) : 0 ≤ w r*dotProduct (v r) (W.mulVec (v r)) :=
    mul_nonneg (hw r) (by simpa only [star_trivial] using hW.posSemidef.dotProduct_mulVec_nonneg (v r))
  have hz : w t*dotProduct (v t) (W.mulVec (v t))=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun r hr => hn r)).mp hsum t (Finset.mem_univ _)
  by_cases hwt : w t=0
  · exact Or.inl hwt
  · right
    by_contra hvt
    have hwpos : 0<w t := lt_of_le_of_ne (hw t) (Ne.symm hwt)
    have hvpos : 0<dotProduct (v t) (W.mulVec (v t)) := by
      simpa only [star_trivial] using hW.dotProduct_mulVec_pos hvt
    exact (ne_of_gt (mul_pos hwpos hvpos)) hz

#check image_equality_vanishing_features
#print axioms image_equality_vanishing_features
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_image_equality.N_arbitrary_grams =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

theorem weightedOuterRep_eq_zero_of_strict_pairing {n : ℕ}
    (W M : Matrix (Fin n) (Fin n) ℝ) (hW : W.PosDef)
    (hM : WeightedOuterRep M) (hz : gramMatrixPairing W M=0) : M=0 := by
  obtain ⟨N,w,v,hw,hrep⟩ := hM
  have hsum : (∑ t,w t*dotProduct (v t) (W.mulVec (v t)))=0 := by
    rw [hrep,gramMatrixPairing_sum] at hz
    simpa only [gramMatrixPairing_smul,gramMatrixPairing_outer] using hz
  have hvan := image_equality_vanishing_features n N W hW w v hw hsum
  rw [hrep]
  apply Finset.sum_eq_zero
  intro t ht
  rcases hvan t with ht | ht
  · simp [ht]
  · ext i j
    simp [ht,Matrix.vecMulVec,Matrix.of_apply]

def ArbitraryGramsContract : Prop := ∀ s a D m,∀ h : Certificate s a D m,
  ∀ Y : Configuration,IsConfiguration Y → E s Y=E s (X a) →
  ∀ p : MomentPivots (D/2),∀ β : ℝ,∀ W : GramFamily (D/2),
  (∀ b,(W.val b).PosDef) → gramPoly a (D/2) p W=normalizedTarget s a β m →
  ∀ V : GramFamily (D/2),distinctPolySum Y (gramPoly a (D/2) p V)=0

theorem equality_block_moment_zero {s a : ℝ} {D : ℕ} {m : Fin 5 → ℕ}
    (h : Certificate s a D m) (Y : Configuration) (hY : IsConfiguration Y)
    (he : E s Y=E s (X a)) (p : MomentPivots (D/2)) (β : ℝ) (W : GramFamily (D/2))
    (hW : ∀ b,(W.val b).PosDef) (hpoly : gramPoly a (D/2) p W=normalizedTarget s a β m)
    (b : GramBlock (D/2)) : gramBlockMoment Y a (D/2) p b=0 :=
  weightedOuterRep_eq_zero_of_strict_pairing _ _ (hW b)
    (moment_pos_weighted_outer_products Y hY.1 a (D/2) p b)
    (equality_block_pairing_zero h Y hY he p β W hW hpoly b)











end Blueprint.Thomson.Finite
end
end
