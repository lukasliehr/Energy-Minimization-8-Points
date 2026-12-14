import ThomsonNegative.Compact.Packed.Comp
import ThomsonNegative.Compact.Target.Kernel
import ThomsonNegative.Geometry.All
import ThomsonNegative.Analytic.All
import ThomsonNegative.Compact.Target.CellKernel
import ThomsonNegative.Compact.Packed.InputSound
import ThomsonNegative.Compact.Target.Cells.Q01
import ThomsonNegative.Compact.Target.Cells.Q03
import ThomsonNegative.Compact.Target.Cells.Q05
import ThomsonNegative.Compact.Target.Cells.Q07
import ThomsonNegative.Compact.Target.Cells.Q09

/-! Amalgamation (`tools/pilot/merge.py`) of 11 modules, in this order:
  ThomsonNegative.Compact.Target.Table
  ThomsonNegative.Compact.Target.SeriesSound
  ThomsonNegative.Compact.Target.RootSound
  ThomsonNegative.Compact.Target.JetsSound
  ThomsonNegative.Compact.Target.JetsBridge
  ThomsonNegative.Compact.Target.BuildRootSound
  ThomsonNegative.Compact.Target.SourceData
  ThomsonNegative.Compact.Target.TableAssembly
  ThomsonNegative.Compact.Target.Sound
  ThomsonNegative.Compact.Target.CellSound
  ThomsonNegative.Compact.Target.ScalarCells
-/

-- ===================== ThomsonNegative.Compact.Target.Table =====================
section


/-!
# Soundness of the packed confluent table and the Newton → monomial conversion

Against the old definitions `confluentTable` (column recursion) and `sourceNewtonHorner`, for abstract nodes
`xs t l` (labels `l < 4`), expanded node sequence `zE t k = xs t (labels k)`, jets `J t k x`.
-/

namespace ThomsonNegative.Compact.Target
open ThomsonNegative.Compact.Packed ThomsonNegative.Geometry

variable {N S B W : ℕ}

/-- `T` encloses `f` once its flag is set -/
def EOK (c : Ctx) (T : TM) (f : ℝ → ℝ) : Prop := T.ok = true → Encl c T f

theorem EOK.congr {c : Ctx} {T : TM} {f g : ℝ → ℝ} (h : EOK c T f)
    (hfg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, f t = g t) : EOK c T g := fun hok => (h hok).congr hfg

theorem EOK.of_encl {c : Ctx} {T : TM} {f : ℝ → ℝ} (h : Encl c T f) : EOK c T f := fun _ => h

theorem add_eok {c : Ctx} {A B' : TM} {f g : ℝ → ℝ} (hA : EOK c A f) (hB : EOK c B' g)
    (hc : c = mkCtx N S B W) : EOK c (add c A B') (fun t => f t + g t) := by
  subst hc
  intro hok
  exact add_sound (hA (add_ok hok).1) (hB (add_ok hok).2) hok

theorem neg_eok {c : Ctx} {A : TM} {f : ℝ → ℝ} (hA : EOK c A f) (hc : c = mkCtx N S B W) :
    EOK c (neg c A) (fun t => -f t) := by
  subst hc
  intro hok
  exact neg_sound (hA hok)

theorem mul_eok (hg : Good N S B W) {A B' : TM} {f g : ℝ → ℝ} (hA : EOK (mkCtx N S B W) A f)
    (hB : EOK (mkCtx N S B W) B' g) : EOK (mkCtx N S B W) (mul (mkCtx N S B W) A B') (fun t => f t * g t) := by
  intro hok
  exact mul_sound hg (hA (mul_ok hok).1) (hB (mul_ok hok).2) hok

theorem refresh_eok (hg : Good N S B W) {A : TM} {f : ℝ → ℝ} (hA : EOK (mkCtx N S B W) A f) :
    EOK (mkCtx N S B W) (refresh (mkCtx N S B W) A) f := fun hok => refresh_sound hg (hA hok)

theorem divR_ok {c : Ctx} {F G Rc : TM} (h : (divR c F G Rc).ok = true) :
    F.ok = true ∧ G.ok = true ∧ Rc.ok = true := by
  have e : (divR c F G Rc).ok = ((refresh c (polyOnly (mul c (refresh c F) Rc))).ok &&
      (add c (refresh c F) (neg c (mul c G (refresh c (polyOnly (mul c (refresh c F) Rc)))))).ok && Rc.ok) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  have h1 : (mul c (refresh c F) Rc).ok = true := h.1.1
  have h2 := add_ok h.1.2
  have h3 : (mul c G (refresh c (polyOnly (mul c (refresh c F) Rc)))).ok = true := h2.2
  exact ⟨(mul_ok h1).1, (mul_ok h3).1, h.2⟩

/-! ## The table -/

/-- hypotheses on the data of the table -/
structure TabCtx (c : Ctx) (Vs Hs Gs : List (List TM)) (labels : List ℕ) (zE : ℝ → ℕ → ℝ)
    (xs : ℝ → ℕ → ℝ) (J : ℝ → ℕ → ℝ → ℝ) (μ : ℕ → ℕ) : Prop where
  lab_lt : ∀ k < labels.length, labels.getD k 0 < 4
  hz : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ k < labels.length, zE t k = xs t (labels.getD k 0)
  inj : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ h l, h < 4 → l < 4 → xs t h = xs t l → h = l
  group : ∀ i j, i < j → j < labels.length → labels.getD i 0 = labels.getD j 0 → j - i < μ (labels.getD i 0)
  mu_pos : ∀ k < labels.length, 0 < μ (labels.getD k 0)
  hV : ∀ l k, l < 4 → k < μ l →
    EOK c ((Vs.getD l []).getD k zeroTM) (fun t => J t k (xs t l) / (k.factorial : ℝ))
  hH : ∀ h l, h < 4 → l < 4 → h ≠ l → EOK c ((Hs.getD h []).getD l zeroTM) (fun t => xs t h - xs t l)
  hG : ∀ h l, h < 4 → l < 4 → h ≠ l → ((Gs.getD h []).getD l zeroTM).ok = true →
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, xs t h - xs t l ≠ 0) ∧
      Encl c ((Gs.getD h []).getD l zeroTM) (fun t => (xs t h - xs t l)⁻¹)

theorem getD_eq_get {α : Type*} (L : List α) (i : ℕ) (d : α) (h : i < L.length) : L.getD i d = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem colStep_sound (hg : Good N S B W) {Vs Hs Gs : List (List TM)} {labels : List ℕ}
    {zE xs : ℝ → ℕ → ℝ} {J : ℝ → ℕ → ℝ → ℝ} {μ : ℕ → ℕ}
    (H : TabCtx (mkCtx N S B W) Vs Hs Gs labels zE xs J μ) (k : ℕ) :
    ∀ (col : List TM) (st : ℕ), st + k + col.length ≤ labels.length →
      (∀ i < col.length, EOK (mkCtx N S B W) (col.getD i zeroTM) (fun t => confluentTable (zE t) (J t) k (st + i))) →
      ∀ i, i + 1 < col.length →
        EOK (mkCtx N S B W) ((colStep (mkCtx N S B W) Vs Hs Gs k (labels.drop st) (labels.drop (st + k + 1)) col).getD i zeroTM)
          (fun t => confluentTable (zE t) (J t) (k + 1) (st + i))
  | [], _, _, _, i, hi => absurd hi (by simp)
  | [_], _, _, _, i, hi => absurd hi (by simp)
  | x :: y :: rest, st, hlen, hcol, i, hi => by
    have hlen' : st + k + (rest.length + 2) ≤ labels.length := by simpa using hlen
    have hst : st < labels.length := by omega
    have hsk : st + k + 1 < labels.length := by omega
    rw [List.drop_eq_getElem_cons hst, List.drop_eq_getElem_cons hsk]
    have e : colStep (mkCtx N S B W) Vs Hs Gs k (labels[st] :: labels.drop (st + 1))
        (labels[st + k + 1] :: labels.drop (st + k + 1 + 1)) (x :: y :: rest) =
        cond (Nat.beq labels[st + k + 1] labels[st]) ((Vs.getD labels[st] []).getD (k + 1) zeroTM)
          (divR (mkCtx N S B W) (add (mkCtx N S B W) y (neg (mkCtx N S B W) x))
            ((Hs.getD labels[st + k + 1] []).getD labels[st] zeroTM)
            ((Gs.getD labels[st + k + 1] []).getD labels[st] zeroTM)) ::
          colStep (mkCtx N S B W) Vs Hs Gs k (labels.drop (st + 1)) (labels.drop (st + k + 1 + 1)) (y :: rest) := rfl
    rw [e]
    cases i with
    | zero =>
      rw [List.getD_cons_zero]
      have hl := H.lab_lt st hst
      have hh := H.lab_lt (st + k + 1) hsk
      rw [getD_eq_get labels st 0 hst] at hl
      rw [getD_eq_get labels (st + k + 1) 0 hsk] at hh
      by_cases heq : labels[st + k + 1] = labels[st]
      · -- confluent: the jet `J (k+1)/(k+1)!` at the common node
        have hb : Nat.beq labels[st + k + 1] labels[st] = true := by rw [heq]; exact Nat.beq_refl _
        rw [hb, cond_true]
        have hgrp := H.group st (st + k + 1) (by omega) hsk
          (by rw [getD_eq_get labels st 0 hst, getD_eq_get labels (st + k + 1) 0 hsk]; exact heq.symm)
        rw [getD_eq_get labels st 0 hst] at hgrp
        have hk1 : k + 1 < μ labels[st] := by omega
        refine (H.hV labels[st] (k + 1) hl hk1).congr (fun t ht => ?_)
        have hz1 := H.hz t ht st hst
        have hz2 := H.hz t ht (st + k + 1) hsk
        rw [getD_eq_get labels st 0 hst] at hz1
        rw [getD_eq_get labels (st + k + 1) 0 hsk, heq] at hz2
        show J t (k + 1) (xs t labels[st]) / ((k + 1).factorial : ℝ) = confluentTable (zE t) (J t) (k + 1) st
        rw [confluentTable, if_pos (by rw [hz1, hz2]), hz1]
      · have hb : Nat.beq labels[st + k + 1] labels[st] = false := by
          cases h : Nat.beq labels[st + k + 1] labels[st]
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) heq
        rw [hb, cond_false]
        intro hok
        obtain ⟨hFok, _, hRok⟩ := divR_ok hok
        obtain ⟨hne, hRc⟩ := H.hG _ _ hh hl heq hRok
        have hx := hcol 0 (by simp)
        have hy := hcol 1 (by simp)
        simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy
        have hF := add_eok hy (neg_eok hx rfl) rfl hFok
        have hHh := H.hH _ _ hh hl heq (divR_ok hok).2.1
        refine (divR_sound hg hF hHh hRc hne hok).congr (fun t ht => ?_)
        have hz1 := H.hz t ht st hst
        have hz2 := H.hz t ht (st + k + 1) hsk
        rw [getD_eq_get labels st 0 hst] at hz1
        rw [getD_eq_get labels (st + k + 1) 0 hsk] at hz2
        have hneq : zE t (st + k + 1) ≠ zE t st := by
          rw [hz1, hz2]; intro h; exact heq (H.inj t ht _ _ hh hl h)
        show (confluentTable (zE t) (J t) k (st + 1) + -confluentTable (zE t) (J t) k st) /
            (xs t labels[st + k + 1] - xs t labels[st]) = confluentTable (zE t) (J t) (k + 1) st
        rw [confluentTable, if_neg hneq, hz1, hz2]
        ring
    | succ i =>
      rw [List.getD_cons_succ]
      have IH := colStep_sound hg H k (y :: rest) (st + 1) (by simp at hlen ⊢; omega)
        (fun j hj => by
          have := hcol (j + 1) (by simp at hj ⊢; omega)
          simp only [List.getD_cons_succ] at this
          exact this.congr (fun t _ => by rw [show st + (j + 1) = st + 1 + j by omega]))
        i (by simp at hi ⊢; omega)
      rw [show st + 1 + k + 1 = st + k + 1 + 1 by omega] at IH
      exact IH.congr (fun t _ => by rw [show st + 1 + i = st + (i + 1) by omega])

theorem colStep_length (c : Ctx) (Vs Hs Gs : List (List TM)) (k : ℕ) :
    ∀ (col : List TM) (ls hs : List ℕ), col.length ≤ ls.length + 1 → col.length ≤ hs.length + 1 →
      (colStep c Vs Hs Gs k ls hs col).length = col.length - 1
  | [], ls, hs, _, _ => by cases ls <;> cases hs <;> rfl
  | [_], ls, hs, _, _ => by
    cases ls <;> cases hs <;> rfl
  | x :: y :: rest, l :: ls, h :: hs, h1, h2 => by
    have := colStep_length c Vs Hs Gs k (y :: rest) ls hs (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)
    show (_ :: colStep c Vs Hs Gs k ls hs (y :: rest)).length = _
    rw [List.length_cons, this]
    simp
  | x :: y :: rest, [], _, h1, _ => by simp at h1
  | x :: y :: rest, _ :: _, [], _, h2 => by simp at h2

theorem newtonCoeffs_sound (hg : Good N S B W) {Vs Hs Gs : List (List TM)} {labels : List ℕ}
    {zE xs : ℝ → ℕ → ℝ} {J : ℝ → ℕ → ℝ → ℝ} {μ : ℕ → ℕ}
    (H : TabCtx (mkCtx N S B W) Vs Hs Gs labels zE xs J μ) :
    ∀ (r k : ℕ) (col : List TM), col.length + k = labels.length → r + k ≤ labels.length →
      (∀ i < col.length, EOK (mkCtx N S B W) (col.getD i zeroTM) (fun t => confluentTable (zE t) (J t) k i)) →
      ∀ i < r, EOK (mkCtx N S B W) ((newtonCoeffs (mkCtx N S B W) Vs Hs Gs labels r k col).getD i zeroTM)
        (fun t => confluentTable (zE t) (J t) (k + i) 0)
  | 0, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | r + 1, k, col, hlen, hr, hcol, i, hi => by
    have e : newtonCoeffs (mkCtx N S B W) Vs Hs Gs labels (r + 1) k col = col.headD zeroTM ::
        newtonCoeffs (mkCtx N S B W) Vs Hs Gs labels r (k + 1)
          (colStep (mkCtx N S B W) Vs Hs Gs k labels (labels.drop (k + 1)) col) := rfl
    rw [e]
    cases i with
    | zero =>
      rw [List.getD_cons_zero]
      have hpos : 0 < col.length := by omega
      have h0 := hcol 0 hpos
      have hh : col.headD zeroTM = col.getD 0 zeroTM := by
        cases col with
        | nil => simp at hpos
        | cons a l => rfl
      rw [hh]
      exact h0
    | succ i =>
      rw [List.getD_cons_succ]
      have hcl := colStep_length (mkCtx N S B W) Vs Hs Gs k col labels (labels.drop (k + 1))
        (by omega) (by simp; omega)
      have hcol' : ∀ j < (colStep (mkCtx N S B W) Vs Hs Gs k labels (labels.drop (k + 1)) col).length,
          EOK (mkCtx N S B W) ((colStep (mkCtx N S B W) Vs Hs Gs k labels (labels.drop (k + 1)) col).getD j zeroTM)
            (fun t => confluentTable (zE t) (J t) (k + 1) j) := by
        intro j hj
        rw [hcl] at hj
        have := colStep_sound hg H k col 0 (by omega)
          (fun i hi => (hcol i hi).congr (fun t _ => by rw [Nat.zero_add])) j (by omega)
        simp only [Nat.zero_add, List.drop_zero] at this
        exact this
      have IH := newtonCoeffs_sound hg H r (k + 1) _ (by rw [hcl]; omega) (by omega) hcol' i (by omega)
      exact IH.congr (fun t _ => by rw [show k + 1 + i = k + (i + 1) by omega])

/-! ## Newton → monomial -/

theorem coeff_horner_zero (c x : ℝ) (P : Polynomial ℝ) :
    (Polynomial.C c + (Polynomial.X - Polynomial.C x) * P).coeff 0 = c - x * P.coeff 0 := by
  simp [sub_mul, Polynomial.coeff_C]
  ring

theorem coeff_horner_succ (c x : ℝ) (P : Polynomial ℝ) (i : ℕ) :
    (Polynomial.C c + (Polynomial.X - Polynomial.C x) * P).coeff (i + 1) = P.coeff i - x * P.coeff (i + 1) := by
  simp [sub_mul, Polynomial.coeff_X_mul]

theorem timesNode_eok (hg : Good N S B W) {x p : TM} {xf pf : ℝ → ℝ} {neg1 : Bool}
    (hx : EOK (mkCtx N S B W) x xf) (hp : EOK (mkCtx N S B W) p pf)
    (hneg : neg1 = true → ∀ t ∈ Set.Icc (-1 : ℝ) 1, xf t = -1) :
    EOK (mkCtx N S B W) (timesNode (mkCtx N S B W) x neg1 p) (fun t => xf t * pf t) := by
  cases neg1
  · exact mul_eok hg hx hp
  · exact (neg_eok hp rfl).congr (fun t ht => by rw [hneg rfl t ht]; ring)

theorem hrest_sound (hg : Good N S B W) {x : TM} {xf : ℝ → ℝ} {neg1 : Bool}
    (hx : EOK (mkCtx N S B W) x xf) (hneg : neg1 = true → ∀ t ∈ Set.Icc (-1 : ℝ) 1, xf t = -1)
    (Pf : ℝ → Polynomial ℝ) :
    ∀ (L : List TM) (o : ℕ), (∀ i < L.length, EOK (mkCtx N S B W) (L.getD i zeroTM) (fun t => (Pf t).coeff (o + i))) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, (Pf t).coeff (o + L.length) = 0) →
      (hrest (mkCtx N S B W) x neg1 L).length = L.length ∧
      ∀ i < L.length, EOK (mkCtx N S B W) ((hrest (mkCtx N S B W) x neg1 L).getD i zeroTM)
        (fun t => (Pf t).coeff (o + i) - xf t * (Pf t).coeff (o + i + 1))
  | [], _, _, _ => ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | [p], o, hL, hz => by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    refine (hL 0 (by simp)).congr (fun t ht => ?_)
    have := hz t ht
    simp only [List.length_singleton] at this
    simp [this]
  | p :: q :: rest, o, hL, hz => by
    have e : hrest (mkCtx N S B W) x neg1 (p :: q :: rest) =
        refresh (mkCtx N S B W) (add (mkCtx N S B W) p (neg (mkCtx N S B W) (timesNode (mkCtx N S B W) x neg1 q))) ::
          hrest (mkCtx N S B W) x neg1 (q :: rest) := rfl
    have IH := hrest_sound hg hx hneg Pf (q :: rest) (o + 1)
      (fun i hi => by
        have := hL (i + 1) (by simp at hi ⊢; omega)
        simp only [List.getD_cons_succ] at this
        exact this.congr (fun t _ => by rw [show o + (i + 1) = o + 1 + i by omega]))
      (fun t ht => by
        have := hz t ht
        simp only [List.length_cons] at this ⊢
        rw [show o + 1 + (rest.length + 1) = o + (rest.length + 1 + 1) by omega]; exact this)
    rw [e]
    refine ⟨by simp [IH.1], fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [List.getD_cons_zero]
      have hp := hL 0 (by simp)
      have hq := hL 1 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hp hq
      refine (refresh_eok hg (add_eok hp (neg_eok (timesNode_eok hg hx hq hneg) rfl) rfl)).congr (fun t _ => ?_)
      show (Pf t).coeff (o + 0) + -(xf t * (Pf t).coeff (o + 1)) = (Pf t).coeff (o + 0) - xf t * (Pf t).coeff (o + 0 + 1)
      ring_nf
    | succ i =>
      rw [List.getD_cons_succ]
      exact (IH.2 i (by simp at hi ⊢; omega)).congr (fun t _ => by
        rw [show o + 1 + i = o + (i + 1) by omega])

theorem hstep_sound (hg : Good N S B W) {x ci : TM} {xf cf : ℝ → ℝ} {neg1 : Bool}
    (hx : EOK (mkCtx N S B W) x xf) (hneg : neg1 = true → ∀ t ∈ Set.Icc (-1 : ℝ) 1, xf t = -1)
    (hc : EOK (mkCtx N S B W) ci cf) (Pf : ℝ → Polynomial ℝ) (L : List TM)
    (hL : ∀ i < L.length, EOK (mkCtx N S B W) (L.getD i zeroTM) (fun t => (Pf t).coeff i))
    (hz : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i, L.length ≤ i → (Pf t).coeff i = 0) :
    (hstep (mkCtx N S B W) x neg1 ci L).length = L.length + 1 ∧
    (∀ i < L.length + 1, EOK (mkCtx N S B W) ((hstep (mkCtx N S B W) x neg1 ci L).getD i zeroTM)
      (fun t => (Polynomial.C (cf t) + (Polynomial.X - Polynomial.C (xf t)) * Pf t).coeff i)) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i, L.length + 1 ≤ i →
      (Polynomial.C (cf t) + (Polynomial.X - Polynomial.C (xf t)) * Pf t).coeff i = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · cases L with
    | nil => rfl
    | cons p ps =>
      have := (hrest_sound hg hx hneg Pf (p :: ps) 0 (fun i hi => (hL i hi).congr (fun t _ => by rw [Nat.zero_add]))
        (fun t ht => by rw [Nat.zero_add]; exact hz t ht _ le_rfl)).1
      show (_ :: hrest (mkCtx N S B W) x neg1 (p :: ps)).length = _
      rw [List.length_cons, this]
  · intro i hi
    cases L with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      refine hc.congr (fun t ht => ?_)
      show cf t = _
      rw [coeff_horner_zero, hz t ht 0 (by simp), mul_zero, sub_zero]
    | cons p ps =>
      have HR := hrest_sound hg hx hneg Pf (p :: ps) 0 (fun i hi => (hL i hi).congr (fun t _ => by rw [Nat.zero_add]))
        (fun t ht => by rw [Nat.zero_add]; exact hz t ht _ le_rfl)
      have e : hstep (mkCtx N S B W) x neg1 ci (p :: ps) =
          refresh (mkCtx N S B W) (add (mkCtx N S B W) ci (neg (mkCtx N S B W) (timesNode (mkCtx N S B W) x neg1 p))) ::
            hrest (mkCtx N S B W) x neg1 (p :: ps) := rfl
      rw [e]
      cases i with
      | zero =>
        rw [List.getD_cons_zero]
        have hp := hL 0 (by simp)
        simp only [List.getD_cons_zero] at hp
        refine (refresh_eok hg (add_eok hc (neg_eok (timesNode_eok hg hx hp hneg) rfl) rfl)).congr (fun t _ => ?_)
        rw [coeff_horner_zero]; ring
      | succ i =>
        rw [List.getD_cons_succ]
        refine (HR.2 i (by simp at hi ⊢; omega)).congr (fun t _ => ?_)
        rw [coeff_horner_succ, Nat.zero_add]
  · intro t ht i hi
    cases i with
    | zero => simp at hi
    | succ i =>
      rw [coeff_horner_succ, hz t ht i (by omega), hz t ht (i + 1) (by omega), mul_zero, sub_zero]

/-- `SNH t r st` -/
noncomputable def snh (zE : ℝ → ℕ → ℝ) (J : ℝ → ℕ → ℝ → ℝ) (t : ℝ) (r st : ℕ) : Polynomial ℝ :=
  sourceNewtonHorner (zE t) (fun i => confluentTable (zE t) (J t) i 0) r st

theorem hornerN_sound (hg : Good N S B W) {Vs Hs Gs : List (List TM)} {labels : List ℕ}
    {zE xs : ℝ → ℕ → ℝ} {J : ℝ → ℕ → ℝ → ℝ} {μ : ℕ → ℕ}
    (H : TabCtx (mkCtx N S B W) Vs Hs Gs labels zE xs J μ) {Xs : List TM}
    (hX : ∀ l < 4, EOK (mkCtx N S B W) (Xs.getD l zeroTM) (fun t => xs t l))
    (h4 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, xs t 4 = -1) (cs : List TM) (hcl : cs.length = labels.length)
    (hcs : ∀ i < labels.length, EOK (mkCtx N S B W) (cs.getD i zeroTM) (fun t => confluentTable (zE t) (J t) i 0)) :
    ∀ (r : ℕ), r ≤ labels.length →
      (hornerN (mkCtx N S B W) Xs (labels.drop (labels.length - r)) (cs.drop (labels.length - r))).length = r ∧
      (∀ i < r, EOK (mkCtx N S B W)
        ((hornerN (mkCtx N S B W) Xs (labels.drop (labels.length - r)) (cs.drop (labels.length - r))).getD i zeroTM)
        (fun t => (snh zE J t r (labels.length - r)).coeff i)) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i, r ≤ i → (snh zE J t r (labels.length - r)).coeff i = 0)
  | 0, _ => by
    rw [Nat.sub_zero, List.drop_length, List.drop_of_length_le (by omega)]
    refine ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun t _ i _ => ?_⟩
    simp [snh, sourceNewtonHorner]
  | r + 1, hr => by
    have IH := hornerN_sound hg H hX h4 cs hcl hcs r (by omega)
    set st := labels.length - (r + 1) with hst
    have hst1 : labels.length - r = st + 1 := by omega
    rw [hst1] at IH
    have hlt : st < labels.length := by omega
    have hlt' : st < cs.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hlt']
    have e : hornerN (mkCtx N S B W) Xs (labels[st] :: labels.drop (st + 1)) (cs[st] :: cs.drop (st + 1)) =
        hstep (mkCtx N S B W) (Xs.getD labels[st] zeroTM) (Nat.beq labels[st] 4) cs[st]
          (hornerN (mkCtx N S B W) Xs (labels.drop (st + 1)) (cs.drop (st + 1))) := rfl
    rw [e]
    have hl := H.lab_lt st hlt
    rw [getD_eq_get labels st 0 hlt] at hl
    have hneg : Nat.beq labels[st] 4 = true → ∀ t ∈ Set.Icc (-1 : ℝ) 1, xs t labels[st] = -1 := by
      intro hb t ht
      rw [Nat.eq_of_beq_eq_true hb]; exact h4 t ht
    have hci : EOK (mkCtx N S B W) cs[st] (fun t => confluentTable (zE t) (J t) st 0) := by
      have := hcs st hlt
      rwa [getD_eq_get cs st zeroTM hlt'] at this
    have HS := hstep_sound hg (hX labels[st] hl) hneg hci (fun t => snh zE J t r (st + 1)) _
      (fun i hi => IH.2.1 i (by rw [IH.1] at hi; exact hi))
      (fun t ht i hi => IH.2.2 t ht i (by rw [IH.1] at hi; exact hi))
    have hsnh : ∀ t ∈ Set.Icc (-1 : ℝ) 1, snh zE J t (r + 1) st = Polynomial.C (confluentTable (zE t) (J t) st 0) +
        (Polynomial.X - Polynomial.C (xs t labels[st])) * snh zE J t r (st + 1) := by
      intro t ht
      have hz := H.hz t ht st hlt
      rw [getD_eq_get labels st 0 hlt] at hz
      simp only [snh, sourceNewtonHorner, hz]
    rw [IH.1] at HS
    refine ⟨HS.1, fun i hi => (HS.2.1 i hi).congr (fun t ht => by rw [hsnh t ht]), fun t ht i hi => ?_⟩
    rw [hsnh t ht]
    exact HS.2.2 t ht i hi

end ThomsonNegative.Compact.Target

end

-- ===================== ThomsonNegative.Compact.Target.SeriesSound =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Compact.Target
open ThomsonNegative.Compact.Packed

variable {N S B W : ℕ}

theorem radd_eok (hg : Good N S B W) {A B' : TM} {f g : ℝ → ℝ}
    (hA : EOK (mkCtx N S B W) A f) (hB : EOK (mkCtx N S B W) B' g) :
    EOK (mkCtx N S B W) (radd (mkCtx N S B W) A B') (fun t => f t+g t) :=
  refresh_eok hg (add_eok hA hB rfl)

theorem rmul_eok (hg : Good N S B W) {A B' : TM} {f g : ℝ → ℝ}
    (hA : EOK (mkCtx N S B W) A f) (hB : EOK (mkCtx N S B W) B' g) :
    EOK (mkCtx N S B W) (rmul (mkCtx N S B W) A B') (fun t => f t*g t) :=
  refresh_eok hg (mul_eok hg hA hB)

theorem smul_eok (hg : Good N S B W) {A : TM} {f : ℝ → ℝ}
    (hA : EOK (mkCtx N S B W) A f) (ng : Bool) (mag err : ℕ) (z : ℝ)
    (hz : |z-(if ng then -(mag:ℝ) else mag)/2^S| ≤ (err:ℝ)/2^S) :
    EOK (mkCtx N S B W) (smul (mkCtx N S B W) ng mag err A) (fun t => z*f t) := by
  intro hok
  exact smul_sound hg (hA (smul_ok hok)) ng mag err z hz hok

theorem rdiv_eok (hg : Good N S B W) {A : TM} {f : ℝ → ℝ}
    (hA : EOK (mkCtx N S B W) A f) (n : ℕ) :
    EOK (mkCtx N S B W) (rdiv (mkCtx N S B W) A n) (fun t => f t/n) := by
  have he := ratMag_err (N:=N) (S:=S) (B:=B) (W:=W) (false,1,n)
  simp only [qval, Bool.false_eq_true, ↓reduceIte, Nat.cast_one] at he
  exact (refresh_eok hg (smul_eok hg hA false (ratMag (mkCtx N S B W) 1 n) 1 (1/n)
    (by simpa using he))).congr (fun t _ => by ring)

theorem addNat_eok (hg : Good N S B W) {A : TM} {f : ℝ → ℝ}
    (hA : EOK (mkCtx N S B W) A f) (n : ℕ) :
    EOK (mkCtx N S B W) (addNat (mkCtx N S B W) A n) (fun t => f t+n) := by
  intro hok
  have hκ : |(n:ℝ)-((n*2^S:ℕ):ℝ)/2^S| ≤ (0:ℝ)/2^S := by
    push_cast
    simp
  exact addC_sound (hA (addC_ok hok)) false (n*2^S) 0 n (by simpa using hκ) hok hg

theorem half_scalar (hS : 1 ≤ S) : ((2^(S-1):ℕ):ℝ)/2^S = (1:ℝ)/2 := by
  norm_cast
  push_cast
  have he : S=(S-1)+1 := by omega
  conv_lhs => rw [he]
  rw [show S-1+1-1=S-1 by omega,pow_succ]
  field_simp

theorem half_eok (hg : Good N S B W) (hS : 1 ≤ S) {A : TM} {f : ℝ → ℝ}
    (hA : EOK (mkCtx N S B W) A f) :
    EOK (mkCtx N S B W) (half (mkCtx N S B W) A) (fun t => f t/2) := by
  have he : |(1:ℝ)/2-((2^(S-1):ℕ):ℝ)/2^S| ≤ (0:ℝ)/2^S := by
    rw [half_scalar hS]; simp
  exact (refresh_eok hg (smul_eok hg hA false (2^(S-1)) 0 (1/2)
    (by simpa using he))).congr (fun t _ => by ring)

/-- Both accumulated partial sums and the next slope term share one recurrence. -/
theorem seriesEvaluate_eok (hg : Good N S B W) {Q X : TM} {q x : ℝ → ℝ}
    (hq : EOK (mkCtx N S B W) Q q) (hx : EOK (mkCtx N S B W) X x) (n : ℕ) :
    EOK (mkCtx N S B W) (seriesEvaluate (mkCtx N S B W) Q X n).term
      (fun t => slopeCoeff (q t) n*(x t)^(n+1)) ∧
    EOK (mkCtx N S B W) (seriesEvaluate (mkCtx N S B W) Q X n).value
      (fun t => auxPartial (q t) (x t) n) ∧
    EOK (mkCtx N S B W) (seriesEvaluate (mkCtx N S B W) Q X n).slope
      (fun t => slopePartial (q t) (x t) n) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · simpa [seriesEvaluate,slopeCoeff,seriesCoeff] using hx
    · exact (EOK.of_encl zero_sound).congr (fun t _ => by simp [auxPartial])
    · exact (EOK.of_encl zero_sound).congr (fun t _ => by simp [slopePartial])
  | succ n ih =>
    let U := rdiv (mkCtx N S B W)
      (rmul (mkCtx N S B W) (seriesEvaluate (mkCtx N S B W) Q X n).term X) (n+2)
    have hu : EOK (mkCtx N S B W) U (fun t => seriesCoeff (q t) n*(x t)^(n+2)) := by
      apply (rdiv_eok hg (rmul_eok hg ih.1 hx) (n+2)).congr
      intro t _
      unfold slopeCoeff
      push_cast
      rw [show n+2=n+1+1 by omega,pow_succ]
      have hn : (n:ℝ)+2 ≠ 0 := by positivity
      field_simp [hn]
      simp only [pow_succ]
      ring
    refine ⟨?_,?_,?_⟩
    · apply (rmul_eok hg hu (addNat_eok hg hq (n+1))).congr
      intro t _
      simp only [slopeCoeff,seriesCoeff,Nat.cast_add,Nat.cast_one]
      have hn : (n:ℝ)+3 ≠ 0 := by positivity
      field_simp [hn]
      ring
    · apply (radd_eok hg ih.2.1 hu).congr
      intro t _
      simp only [auxPartial,Finset.sum_range_succ]
    · apply (radd_eok hg ih.2.2 ih.1).congr
      intro t _
      simp only [slopePartial,Finset.sum_range_succ]

theorem scaled_divUp_bound (a d s : ℕ) (hd : 0 < d) (hs : 0 < s) :
    (a:ℝ)/d ≤ (divUp (s*a) d:ℝ)/s := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have h := le_ceil_div (s*a) d hd
  change ((s*a:ℕ):ℝ)/d ≤ (divUp (s*a) d:ℝ) at h
  have h' := (div_le_iff₀ hd').mp h
  apply (div_le_div_iff₀ hd' hs').2
  push_cast at h'
  nlinarith

theorem slopeTail_bound (n rnum rden : ℕ) (hr : rnum < rden) :
    ((rnum:ℝ)/rden)^(n+1)/(1-(rnum:ℝ)/rden) ≤
      (slopeTail (mkCtx N S B W) n rnum rden:ℝ)/2^S := by
  have hd : 0 < rden := by omega
  have he : 0 < rden-rnum := by omega
  have hd' : (rden:ℝ) ≠ 0 := by positivity
  have he' : (rden:ℝ)-(rnum:ℝ) ≠ 0 := by
    have h : (rnum:ℝ)<rden := by exact_mod_cast hr
    linarith
  have h := scaled_divUp_bound (rnum^(n+1)) (rden^n*(rden-rnum)) (2^S)
    (by positivity) (by positivity)
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_sub hr.le,Nat.cast_ofNat] at h
  change _ ≤ (slopeTail (mkCtx N S B W) n rnum rden:ℝ)/2^S at h
  convert h using 1
  push_cast [Nat.cast_sub hr.le]
  rw [div_pow]
  field_simp [hd',he']
  rw [pow_succ]
  ring

theorem valueTail_bound (n rnum rden : ℕ) (hr : rnum < rden) :
    ((rnum:ℝ)/rden)^(n+2)/((n+2)*(1-(rnum:ℝ)/rden)) ≤
      (valueTail (mkCtx N S B W) n rnum rden:ℝ)/2^S := by
  have hd : 0 < rden := by omega
  have he : 0 < rden-rnum := by omega
  have hd' : (rden:ℝ) ≠ 0 := by positivity
  have he' : (rden:ℝ)-(rnum:ℝ) ≠ 0 := by
    have h : (rnum:ℝ)<rden := by exact_mod_cast hr
    linarith
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  have h := scaled_divUp_bound (rnum^(n+2)) ((n+2)*rden^(n+1)*(rden-rnum)) (2^S)
    (by positivity) (by positivity)
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_sub hr.le,Nat.cast_add,Nat.cast_ofNat] at h
  change _ ≤ (valueTail (mkCtx N S B W) n rnum rden:ℝ)/2^S at h
  convert h using 1
  push_cast [Nat.cast_sub hr.le]
  rw [div_pow]
  field_simp [hd',he',hn]
  simp only [pow_succ]
  ring

theorem positivePair_eok (hg : Good N S B W) {Q X : TM} {q x : ℝ → ℝ}
    (hq : EOK (mkCtx N S B W) Q q) (hx : EOK (mkCtx N S B W) X x)
    (n rnum rden : ℕ) (hr : rnum < rden)
    (hqdom : ∀ t ∈ Set.Icc (-1:ℝ) 1, q t ∈ Set.Icc (0:ℝ) 1)
    (hxdom : ∀ t ∈ Set.Icc (-1:ℝ) 1, x t ∈ Set.Icc (0:ℝ) ((rnum:ℝ)/rden)) :
    EOK (mkCtx N S B W) (positivePair (mkCtx N S B W) Q X n rnum rden).value
      (fun t => auxSeries (q t) (x t)) ∧
    EOK (mkCtx N S B W) (positivePair (mkCtx N S B W) Q X n rnum rden).slope
      (fun t => slopeSeries (q t) (x t)) := by
  have hd : (0:ℝ)<rden := by exact_mod_cast (show 0<rden by omega)
  have hρ : (rnum:ℝ)/rden < 1 := (div_lt_one hd).2 (by exact_mod_cast hr)
  have hpart := seriesEvaluate_eok hg hq hx n
  constructor
  · intro hok
    have hbase : (seriesEvaluate (mkCtx N S B W) Q X n).value.ok = true := by
      change ((seriesEvaluate (mkCtx N S B W) Q X n).value.ok && Nat.blt rnum rden) = true at hok
      simp only [Bool.and_eq_true] at hok
      exact hok.1
    have hv := widen_sound (valueTail (mkCtx N S B W) n rnum rden) (hpart.2.1 hbase)
      (g:=fun t => auxSeries (q t) (x t)) (by
        intro t ht
        have htX := hxdom t ht
        have hx1 : x t < 1 := htX.2.trans_lt hρ
        have hs := auxSeries_tail (q t) (x t) (hqdom t ht) ⟨htX.1,hx1⟩ n
        rw [abs_of_nonneg hs.1]
        refine hs.2.trans ((?_ : (x t)^(n+2)/((n+2)*(1-x t)) ≤
            ((rnum:ℝ)/rden)^(n+2)/((n+2)*(1-(rnum:ℝ)/rden))).trans
          (valueTail_bound (N:=N) (S:=S) (B:=B) (W:=W) n rnum rden hr))
        gcongr <;> linarith [htX.1,htX.2])
    exact hv.of_fields rfl rfl rfl rfl
  · intro hok
    have hbase : (seriesEvaluate (mkCtx N S B W) Q X n).slope.ok = true := by
      change ((seriesEvaluate (mkCtx N S B W) Q X n).slope.ok && Nat.blt rnum rden) = true at hok
      simp only [Bool.and_eq_true] at hok
      exact hok.1
    have hv := widen_sound (slopeTail (mkCtx N S B W) n rnum rden) (hpart.2.2 hbase)
      (g:=fun t => slopeSeries (q t) (x t)) (by
        intro t ht
        have htX := hxdom t ht
        have hx1 : x t < 1 := htX.2.trans_lt hρ
        have hs := slopeSeries_tail (q t) (x t) (hqdom t ht) ⟨htX.1,hx1⟩ n
        rw [abs_of_nonneg hs.1]
        refine hs.2.trans ((?_ : (x t)^(n+1)/(1-x t) ≤
            ((rnum:ℝ)/rden)^(n+1)/(1-(rnum:ℝ)/rden)).trans
          (slopeTail_bound (N:=N) (S:=S) (B:=B) (W:=W) n rnum rden hr))
        gcongr <;> linarith [htX.1,htX.2])
    exact hv.of_fields rfl rfl rfl rfl

#print axioms seriesEvaluate_eok
#print axioms positivePair_eok
end ThomsonNegative.Compact.Target
end
end

-- ===================== ThomsonNegative.Compact.Target.RootSound =====================
section


noncomputable section
namespace ThomsonNegative.Compact.Target
open ThomsonNegative.Compact.Packed
variable {N S B W : ℕ}

theorem ir2TM_sound (hg : Good N S B W) (r2 : ℕ) (hok : (ir2TM (mkCtx N S B W) r2).ok = true) :
    Encl (mkCtx N S B W) (ir2TM (mkCtx N S B W) r2) (fun _ => (Real.sqrt 2)⁻¹) := by
  have hokE : (ir2TM (mkCtx N S B W) r2).ok = ((constTM (mkCtx N S B W) false r2 1).ok && Nat.ble 1 S &&
      Nat.ble (r2 * r2) (2 ^ (2 * S - 1)) && Nat.blt (2 ^ (2 * S - 1)) ((r2 + 1) * (r2 + 1))) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨hc, hS⟩, h1⟩, h2⟩ := hok
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  have hX : ((2 ^ (2 * S - 1) : ℕ) : ℝ) = (2 ^ S) ^ 2 / 2 := by
    rw [show (2 : ℝ) ^ S = 2 ^ S from rfl, ← pow_mul, show S * 2 = (2 * S - 1) + 1 by omega, pow_succ]
    push_cast; ring
  have hkap : (Real.sqrt 2)⁻¹ = Real.sqrt 2⁻¹ := (Real.sqrt_inv 2).symm
  have hu0 : (0 : ℝ) ≤ (r2 : ℝ) / 2 ^ S := by positivity
  have hu2 : ((r2 : ℝ) / 2 ^ S) ^ 2 ≤ 2⁻¹ := by
    have : ((r2 * r2 : ℕ) : ℝ) ≤ ((2 ^ (2 * S - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [hX] at this
    push_cast at this
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  have hv2 : 2⁻¹ < (((r2 : ℝ) + 1) / 2 ^ S) ^ 2 := by
    have : ((2 ^ (2 * S - 1) : ℕ) : ℝ) < (((r2 + 1) * (r2 + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [hX] at this
    push_cast at this
    rw [div_pow, lt_div_iff₀ (by positivity)]
    nlinarith
  have hlo : (r2 : ℝ) / 2 ^ S ≤ (Real.sqrt 2)⁻¹ := by
    rw [hkap]
    calc (r2 : ℝ) / 2 ^ S = Real.sqrt (((r2 : ℝ) / 2 ^ S) ^ 2) := (Real.sqrt_sq hu0).symm
      _ ≤ Real.sqrt 2⁻¹ := Real.sqrt_le_sqrt hu2
  have hhi : (Real.sqrt 2)⁻¹ < ((r2 : ℝ) + 1) / 2 ^ S := by
    rw [hkap]
    calc Real.sqrt 2⁻¹ < Real.sqrt ((((r2 : ℝ) + 1) / 2 ^ S) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hv2
      _ = ((r2 : ℝ) + 1) / 2 ^ S := Real.sqrt_sq (by positivity)
  have hpos : (0 : ℝ) < 1 / 2 ^ S := by positivity
  refine (constTM_sound hg false r2 1 ((Real.sqrt 2)⁻¹) ?_ ?_).of_fields rfl rfl rfl rfl
  · simp only [Bool.false_eq_true, if_false, Nat.cast_one]
    rw [abs_le]
    constructor
    · linarith
    · rw [add_div] at hhi; linarith
  · exact hc


theorem addC_eok (hg : Good N S B W) {A : TM} {f : ℝ → ℝ}
    (hA : EOK (mkCtx N S B W) A f) (ng : Bool) (mag err : ℕ) (z : ℝ)
    (hz : |z-(if ng then -(mag:ℝ) else mag)/2^S| ≤ (err:ℝ)/2^S) :
    EOK (mkCtx N S B W) (addC (mkCtx N S B W) ng mag err A) (fun t => f t+z) := by
  intro hok
  exact addC_sound (hA (addC_ok hok)) ng mag err z hz hok hg

theorem oneSub_eok (hg : Good N S B W) {A : TM} {f : ℝ → ℝ}
    (hA : EOK (mkCtx N S B W) A f) :
    EOK (mkCtx N S B W) (refresh (mkCtx N S B W)
      (addC (mkCtx N S B W) false (mkCtx N S B W).twoS 0 (neg (mkCtx N S B W) A)))
      (fun t => 1-f t) := by
  apply (refresh_eok hg (addC_eok hg (neg_eok hA rfl) false (2^S) 0 1 (by simp))).congr
  intro t _; ring

theorem proposalTube_sound (hg : Good N S B W) {P : TM} {p : ℝ → ℝ}
    (hP : Encl (mkCtx N S B W) P p)
    (hok : proposalTubeOK (mkCtx N S B W) P = true) :
    ∀ t ∈ Set.Icc (-1:ℝ) 1, p t ∈ Set.Ioo (5/16:ℝ) (1/3) := by
  have hb : (proposalTube (mkCtx N S B W) P).ok = true ∧
      Nat.mul 96 (rangeX (mkCtx N S B W) (proposalTube (mkCtx N S B W) P)) < 2^S := by
    simpa only [proposalTubeOK,Bool.and_eq_true,Nat.blt_eq,mk_twoS] using hok
  have hc := ratMag_err (N:=N) (S:=S) (B:=B) (W:=W) (true,31,96)
  have hh := addC_sound hP true (ratMag (mkCtx N S B W) 31 96) 1 (-(31/96:ℝ))
    (by simpa [qval] using hc) hb.1 hg
  have hr := rangeX_sound hg hh
  have hpos : (0:ℝ)<2^S := by positivity
  have hb' : (96:ℝ)*(rangeX (mkCtx N S B W) (proposalTube (mkCtx N S B W) P):ℝ) < 2^S := by
    exact_mod_cast hb.2
  have hsmall : (rangeX (mkCtx N S B W) (proposalTube (mkCtx N S B W) P):ℝ)/2^S < 1/96 := by
    apply (div_lt_iff₀ hpos).2
    linarith
  intro t ht
  have h := (hr t ht).trans_lt hsmall
  rw [abs_lt] at h
  constructor <;> linarith

/-- On cell endpoints outside the requested open q interval, use the proposed
height itself. This keeps the generic packed semantics on all of `[-1,1]`. -/
def extendedHeight (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < q t ∧ q t < 1 then aStar (2*q t-2) else p t

theorem extendedHeight_interior (q p : ℝ → ℝ) (t : ℝ)
    (hq : q t ∈ Set.Ioo (0:ℝ) 1) :
    extendedHeight q p t = aStar (2*q t-2) := by
  simp [extendedHeight,hq.1,hq.2]

theorem extendedHeight_range (q p : ℝ → ℝ)
    (hp : ∀ t ∈ Set.Icc (-1:ℝ) 1, p t ∈ Set.Ioo (5/16:ℝ) (1/3)) :
    ∀ t ∈ Set.Icc (-1:ℝ) 1, extendedHeight q p t ∈ Set.Ioo (5/16:ℝ) (1/3) := by
  intro t ht
  by_cases hq : 0<q t ∧ q t<1
  · simpa [extendedHeight,hq] using aStar_negative_range (q t) ⟨hq.1,hq.2.le⟩
  · simpa [extendedHeight,hq] using hp t ht

theorem extendedHeight_error (hg : Good N S B W) {R : TM} {q p r : ℝ → ℝ}
    (hR : Encl (mkCtx N S B W) R r)
    (hp : ∀ t ∈ Set.Icc (-1:ℝ) 1, p t ∈ Set.Ioo (5/16:ℝ) (1/3))
    (hr : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0<q t ∧ q t<1 → r t=seriesRoot (q t) (p t)) :
    ∀ t ∈ Set.Icc (-1:ℝ) 1,
      |extendedHeight q p t-p t| ≤ (divUp (rangeX (mkCtx N S B W) R) 96:ℝ)/2^S := by
  have hrange := rangeX_sound hg hR
  have hceil := le_ceil_div (rangeX (mkCtx N S B W) R) 96 (by norm_num)
  have hscale : (0:ℝ)<2^S := by positivity
  intro t ht
  by_cases hq : 0<q t ∧ q t<1
  · rw [extendedHeight,if_pos hq]
    have h := aStar_residual_error (q t) (p t) ⟨hq.1,hq.2.le⟩
      ⟨by linarith [(hp t ht).1],(hp t ht).2.le⟩
    rw [← hr t ht hq] at h
    calc
      _ ≤ |r t|/96 := h
      _ ≤ ((rangeX (mkCtx N S B W) R:ℝ)/2^S)/96 := div_le_div_of_nonneg_right (hrange t ht) (by norm_num)
      _ = ((rangeX (mkCtx N S B W) R:ℝ)/96)/2^S := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hceil hscale.le
  · simp only [extendedHeight,if_neg hq,sub_self,abs_zero]
    positivity

theorem extendedHeight_sound (hg : Good N S B W) {P R : TM} {q p r : ℝ → ℝ}
    (hP : Encl (mkCtx N S B W) P p) (hR : Encl (mkCtx N S B W) R r)
    (hp : ∀ t ∈ Set.Icc (-1:ℝ) 1, p t ∈ Set.Ioo (5/16:ℝ) (1/3))
    (hr : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0<q t ∧ q t<1 → r t=seriesRoot (q t) (p t)) :
    Encl (mkCtx N S B W) (widen P (divUp (rangeX (mkCtx N S B W) R) 96))
      (extendedHeight q p) :=
  widen_sound _ hP (extendedHeight_error hg hR hp hr)

#print axioms ir2TM_sound
#print axioms proposalTube_sound
#print axioms extendedHeight_sound
end ThomsonNegative.Compact.Target
end
end

-- ===================== ThomsonNegative.Compact.Target.JetsSound =====================
section


noncomputable section
namespace ThomsonNegative.Compact.Target
open ThomsonNegative.Compact.Packed
variable {N S B W : ℕ}

def lowC (a : ℝ) : ℝ := (1-a)*((Real.sqrt 2)⁻¹+1)-1
def lowD (a : ℝ) : ℝ := (1-a)*(1-(Real.sqrt 2)⁻¹)/2
def contactX (a : ℝ) : Fin 4 → ℝ :=
  ![(1+a)/2,a,(1+lowC a)/2,lowD a]

def rawValue (q a : ℝ) : Fin 4 → ℝ :=
  let H := auxSeries q (1/2)
  let J := slopeSeries q (1/2)
  let B := auxSeries q a
  let C := auxSeries q (lowC a)
  let D := auxSeries q (lowD a)
  let W := q*J+1
  ![H+(a/2)*J+(W/2)*B,B,H+(lowC a/2)*J+(W/2)*C,D]

def rawSlope (q a : ℝ) : Fin 4 → ℝ :=
  let J := slopeSeries q (1/2)
  let S := slopeSeries q a
  let T := slopeSeries q (lowC a)
  let U := slopeSeries q (lowD a)
  let W := q*J+1
  ![J+W*S,S,J+W*T,U]

theorem inverse_sqrt_two_bounds : (2:ℝ)/3 ≤ (Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹ ≤ (3:ℝ)/4 := by
  have hs : (0:ℝ)<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2)^2=(2:ℝ) := Real.sq_sqrt (by norm_num)
  rw [inv_eq_one_div]
  constructor
  · apply (le_div_iff₀ hs).2; nlinarith
  · apply (div_le_iff₀ hs).2; nlinarith

theorem low_arguments_domain (a : ℝ) (ha : a ∈ Set.Icc (5/16:ℝ) (1/3)) :
    a ∈ Set.Icc (0:ℝ) (1/3) ∧ lowC a ∈ Set.Icc (0:ℝ) (17/64) ∧
      lowD a ∈ Set.Icc (0:ℝ) (1/8) := by
  obtain ⟨hr0,hr1⟩ := inverse_sqrt_two_bounds
  have h1 : (2:ℝ)/3 ≤ 1-a := by linarith [ha.2]
  have h2 : 1-a ≤ (11:ℝ)/16 := by linarith [ha.1]
  have hc0 := mul_le_mul h1 (show (5:ℝ)/3 ≤ (Real.sqrt 2)⁻¹+1 by linarith)
    (by norm_num : (0:ℝ)≤5/3) (by linarith : 0≤1-a)
  have hc1 := mul_le_mul h2 (show (Real.sqrt 2)⁻¹+1 ≤ (7:ℝ)/4 by linarith)
    (by linarith : 0≤(Real.sqrt 2)⁻¹+1) (by norm_num : (0:ℝ)≤11/16)
  have hd0 : 0 ≤ (1-a)*(1-(Real.sqrt 2)⁻¹) := mul_nonneg (by linarith) (by linarith)
  have hd1 := mul_le_mul h2 (show 1-(Real.sqrt 2)⁻¹ ≤ (1:ℝ)/3 by linarith)
    (by linarith : 0≤1-(Real.sqrt 2)⁻¹) (by norm_num : (0:ℝ)≤11/16)
  refine ⟨⟨by linarith [ha.1],ha.2⟩,?_,?_⟩
  · unfold lowC; constructor <;> nlinarith
  · unfold lowD; constructor <;> nlinarith

theorem contactX_domain (a : ℝ) (ha : a ∈ Set.Icc (5/16:ℝ) (1/3)) (i : Fin 4) :
    contactX a i ∈ Set.Icc (0:ℝ) (2/3) := by
  obtain ⟨hb,hc,hd⟩ := low_arguments_domain a ha
  fin_cases i
  · change (1+a)/2 ∈ Set.Icc (0:ℝ) (2/3)
    constructor <;> linarith [hb.1,hb.2]
  · change a ∈ Set.Icc (0:ℝ) (2/3)
    constructor <;> linarith [hb.1,hb.2]
  · change (1+lowC a)/2 ∈ Set.Icc (0:ℝ) (2/3)
    constructor <;> linarith [hc.1,hc.2]
  · change lowD a ∈ Set.Icc (0:ℝ) (2/3)
    constructor <;> linarith [hd.1,hd.2]

theorem const_eok (hg : Good N S B W) (ng : Bool) (mag err : ℕ) (z : ℝ)
    (hz : |z-(if ng then -(mag:ℝ) else mag)/2^S| ≤ (err:ℝ)/2^S) :
    EOK (mkCtx N S B W) (constTM (mkCtx N S B W) ng mag err) (fun _ => z) :=
  fun hok => constTM_sound hg ng mag err z hz hok

theorem proposedJets_eok (hg : Good N S B W) (hS : 1≤S) {Q P IR : TM} {q a : ℝ → ℝ}
    (hQ : EOK (mkCtx N S B W) Q q) (hP : EOK (mkCtx N S B W) P a)
    (hIR : EOK (mkCtx N S B W) IR (fun _ => (Real.sqrt 2)⁻¹))
    (hq : ∀ t ∈ Set.Icc (-1:ℝ) 1, q t ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ t ∈ Set.Icc (-1:ℝ) 1, a t ∈ Set.Icc (5/16:ℝ) (1/3))
    (p : Parameters) (i : Fin 4) :
    EOK (mkCtx N S B W) ((proposedJets (mkCtx N S B W) Q P IR p).getD i.val zeroPair).value
      (fun t => rawValue (q t) (a t) i) ∧
    EOK (mkCtx N S B W) ((proposedJets (mkCtx N S B W) Q P IR p).getD i.val zeroPair).slope
      (fun t => rawSlope (q t) (a t) i) := by
  let c := mkCtx N S B W
  let oneMinus := refresh c (addC c false c.twoS 0 (neg c P))
  let plus := refresh c (addC c false c.twoS 0 IR)
  let minus := refresh c (addC c false c.twoS 0 (neg c IR))
  let yc := refresh c (addC c true c.twoS 0 (rmul c oneMinus plus))
  let xd := half c (rmul c oneMinus minus)
  have hOne : EOK c oneMinus (fun t => 1-a t) := oneSub_eok hg hP
  have hPlus : EOK c plus (fun _ => (Real.sqrt 2)⁻¹+1) :=
    refresh_eok hg (addC_eok hg hIR false (2^S) 0 1 (by simp))
  have hMinus : EOK c minus (fun _ => 1-(Real.sqrt 2)⁻¹) := oneSub_eok hg hIR
  have hYC : EOK c yc (fun t => lowC (a t)) := by
    apply (refresh_eok hg (addC_eok hg (rmul_eok hg hOne hPlus) true (2^S) 0 (-1) (by simp))).congr
    intro t _; dsimp [lowC]; ring
  have hXD : EOK c xd (fun t => lowD (a t)) := half_eok hg hS (rmul_eok hg hOne hMinus)
  have hHalf : EOK c (constTM c false (2^(S-1)) 0) (fun _ => (1:ℝ)/2) := by
    apply const_eok hg false (2^(S-1)) 0 (1/2)
    simpa using (show |(1:ℝ)/2-((2^(S-1):ℕ):ℝ)/2^S| ≤ (0:ℝ)/2^S by rw [half_scalar hS]; simp)
  have HJ := positivePair_eok hg hQ hHalf p.anchorTerms 1 2 (by omega) hq (fun t ht => by norm_num)
  have BS := positivePair_eok hg hQ hP p.heightTerms 1 3 (by omega) hq
    (fun t ht => by simpa using (low_arguments_domain (a t) (ha t ht)).1)
  have CT := positivePair_eok hg hQ hYC p.reducedCTerms 17 64 (by omega) hq
    (fun t ht => by simpa using (low_arguments_domain (a t) (ha t ht)).2.1)
  have DU := positivePair_eok hg hQ hXD p.reducedDTerms 1 8 (by omega) hq
    (fun t ht => by simpa using (low_arguments_domain (a t) (ha t ht)).2.2)
  have hW := addC_eok hg (rmul_eok hg hQ HJ.2) false (2^S) 0 1 (by simp)
  have hVA := radd_eok hg (radd_eok hg HJ.1 (rmul_eok hg (half_eok hg hS hP) HJ.2))
    (rmul_eok hg (half_eok hg hS hW) BS.1)
  have hSA := radd_eok hg HJ.2 (rmul_eok hg hW BS.2)
  have hVC := radd_eok hg (radd_eok hg HJ.1 (rmul_eok hg (half_eok hg hS hYC) HJ.2))
    (rmul_eok hg (half_eok hg hS hW) CT.1)
  have hSC := radd_eok hg HJ.2 (rmul_eok hg hW CT.2)
  fin_cases i
  · exact ⟨hVA,hSA⟩
  · exact BS
  · exact ⟨hVC,hSC⟩
  · exact DU

#print axioms proposedJets_eok
end ThomsonNegative.Compact.Target
end
end

-- ===================== ThomsonNegative.Compact.Target.JetsBridge =====================
section


noncomputable section
namespace ThomsonNegative.Compact.Target
open ThomsonNegative.Compact.Packed
variable {N S B W : ℕ}

theorem inverse_sqrt_two_eq : (Real.sqrt 2)⁻¹=(Real.sqrt 2)/2 := by
  have hs : Real.sqrt (2:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs2 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  field_simp [hs]
  nlinarith

theorem contactX_eq_arguments (a : ℝ) :
    contactX a = ![(1+a)/2,a,(1-a)*(2+Real.sqrt 2)/4,(1-a)*(2-Real.sqrt 2)/4] := by
  funext i
  fin_cases i <;> dsimp [contactX,lowC,lowD] <;> simp only [inverse_sqrt_two_eq] <;> ring

theorem contactX_lipschitz (a b : ℝ) (i : Fin 4) : |contactX a i-contactX b i| ≤ |a-b| := by
  have h := contact_argument_lipschitz a b
  rw [contactX_eq_arguments,contactX_eq_arguments]
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem auxSeries_eq_normalized (q x : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Ico (0:ℝ) 1) : auxSeries q x=normalizedAux q x := by
  exact (normalizedAux_hasSum q x hq (by rw [abs_of_nonneg hx.1]; exact hx.2)).tsum_eq

theorem slopeSeries_eq_auxSlope (q x : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Ico (0:ℝ) 1) : slopeSeries q x=auxSlope q x :=
  (auxSlope_eq_slopeSeries q x hq.1.ne' (by rw [abs_of_nonneg hx.1]; exact hx.2)).symm

theorem rawJets_interior (q a : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : a ∈ Set.Icc (5/16:ℝ) (1/3)) (i : Fin 4) :
    rawValue q a i=normalizedAux q (contactX a i) ∧
      rawSlope q a i=auxSlope q (contactX a i) := by
  obtain ⟨hb,hc,hd⟩ := low_arguments_domain a ha
  have hH := auxSeries_eq_normalized q (1/2) hq (by norm_num)
  have hJ := slopeSeries_eq_auxSlope q (1/2) hq (by norm_num)
  have hB := auxSeries_eq_normalized q a hq ⟨hb.1,by linarith [hb.2]⟩
  have hS := slopeSeries_eq_auxSlope q a hq ⟨hb.1,by linarith [hb.2]⟩
  have hC := auxSeries_eq_normalized q (lowC a) hq ⟨hc.1,by linarith [hc.2]⟩
  have hT := slopeSeries_eq_auxSlope q (lowC a) hq ⟨hc.1,by linarith [hc.2]⟩
  have hD := auxSeries_eq_normalized q (lowD a) hq ⟨hd.1,by linarith [hd.2]⟩
  have hU := slopeSeries_eq_auxSlope q (lowD a) hq ⟨hd.1,by linarith [hd.2]⟩
  fin_cases i
  · constructor
    · change auxSeries q (1/2)+(a/2)*slopeSeries q (1/2)+
        ((q*slopeSeries q (1/2)+1)/2)*auxSeries q a=normalizedAux q ((1+a)/2)
      rw [hH,hJ,hB,normalizedAux_half_recenter q a hq (by linarith [hb.2])]
      ring
    · change slopeSeries q (1/2)+(q*slopeSeries q (1/2)+1)*slopeSeries q a=auxSlope q ((1+a)/2)
      rw [hJ,hS,auxSlope_half_recenter q a hq.1.ne' (by linarith [hb.2])]
      ring
  · exact ⟨hB,hS⟩
  · constructor
    · change auxSeries q (1/2)+(lowC a/2)*slopeSeries q (1/2)+
        ((q*slopeSeries q (1/2)+1)/2)*auxSeries q (lowC a)=normalizedAux q ((1+lowC a)/2)
      rw [hH,hJ,hC,normalizedAux_half_recenter q (lowC a) hq (by linarith [hc.2])]
      ring
    · change slopeSeries q (1/2)+(q*slopeSeries q (1/2)+1)*slopeSeries q (lowC a)=auxSlope q ((1+lowC a)/2)
      rw [hJ,hT,auxSlope_half_recenter q (lowC a) hq.1.ne' (by linarith [hc.2])]
      ring
  · exact ⟨hD,hU⟩

theorem rawValue_lipschitz (q a b : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : a ∈ Set.Icc (5/16:ℝ) (1/3)) (hb : b ∈ Set.Icc (5/16:ℝ) (1/3)) (i : Fin 4) :
    |rawValue q a i-rawValue q b i| ≤ 2*|a-b| := by
  rw [(rawJets_interior q a hq ha i).1,(rawJets_interior q b hq hb i).1]
  exact (normalizedAux_lipschitz q _ _ hq (contactX_domain a ha i) (contactX_domain b hb i)).trans
    (mul_le_mul_of_nonneg_left (contactX_lipschitz a b i) (by norm_num))

theorem rawSlope_lipschitz (q a b : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : a ∈ Set.Icc (5/16:ℝ) (1/3)) (hb : b ∈ Set.Icc (5/16:ℝ) (1/3)) (i : Fin 4) :
    |rawSlope q a i-rawSlope q b i| ≤ 9*|a-b| := by
  rw [(rawJets_interior q a hq ha i).2,(rawJets_interior q b hq hb i).2]
  exact (auxSlope_lipschitz q _ _ ⟨hq.1,hq.2.le⟩ (contactX_domain a ha i) (contactX_domain b hb i)).trans
    (mul_le_mul_of_nonneg_left (contactX_lipschitz a b i) (by norm_num))

theorem cachedValue_sound {q p : ℝ → ℝ} {V : TM} (ε : ℕ)
    (hV : Encl (mkCtx N S B W) V (fun t => rawValue (q t) (p t) i))
    (hp : ∀ t ∈ Set.Icc (-1:ℝ) 1, p t ∈ Set.Ioo (5/16:ℝ) (1/3))
    (he : ∀ t ∈ Set.Icc (-1:ℝ) 1, |extendedHeight q p t-p t| ≤ (ε:ℝ)/2^S) :
    Encl (mkCtx N S B W) (widen V (2*ε))
      (fun t => rawValue (q t) (extendedHeight q p t) i) := by
  apply widen_sound _ hV
  intro t ht
  by_cases hq : 0<q t ∧ q t<1
  · have h := rawValue_lipschitz (q t) _ _ hq
      ⟨(extendedHeight_range q p hp t ht).1.le,(extendedHeight_range q p hp t ht).2.le⟩
      ⟨(hp t ht).1.le,(hp t ht).2.le⟩ i
    calc
      _ ≤ 2*|extendedHeight q p t-p t| := h
      _ ≤ 2*((ε:ℝ)/2^S) := mul_le_mul_of_nonneg_left (he t ht) (by norm_num)
      _ = _ := by simp only [mk_S]; push_cast; ring
  · simp only [extendedHeight,if_neg hq,sub_self,abs_zero,mk_S]
    positivity

theorem cachedSlope_sound {q p : ℝ → ℝ} {V : TM} (ε : ℕ)
    (hV : Encl (mkCtx N S B W) V (fun t => rawSlope (q t) (p t) i))
    (hp : ∀ t ∈ Set.Icc (-1:ℝ) 1, p t ∈ Set.Ioo (5/16:ℝ) (1/3))
    (he : ∀ t ∈ Set.Icc (-1:ℝ) 1, |extendedHeight q p t-p t| ≤ (ε:ℝ)/2^S) :
    Encl (mkCtx N S B W) (widen V (9*ε))
      (fun t => rawSlope (q t) (extendedHeight q p t) i) := by
  apply widen_sound _ hV
  intro t ht
  by_cases hq : 0<q t ∧ q t<1
  · have h := rawSlope_lipschitz (q t) _ _ hq
      ⟨(extendedHeight_range q p hp t ht).1.le,(extendedHeight_range q p hp t ht).2.le⟩
      ⟨(hp t ht).1.le,(hp t ht).2.le⟩ i
    calc
      _ ≤ 9*|extendedHeight q p t-p t| := h
      _ ≤ 9*((ε:ℝ)/2^S) := mul_le_mul_of_nonneg_left (he t ht) (by norm_num)
      _ = _ := by simp only [mk_S]; push_cast; ring
  · simp only [extendedHeight,if_neg hq,sub_self,abs_zero,mk_S]
    positivity

def rawRoot (q a : ℝ) : ℝ :=
  16*(rawSlope q a 0+rawSlope q a 1-((Real.sqrt 2)⁻¹+1)*rawSlope q a 2-
    (1-(Real.sqrt 2)⁻¹)*rawSlope q a 3)

theorem rawRoot_interior (q a : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : a ∈ Set.Icc (5/16:ℝ) (1/3)) : rawRoot q a=seriesRoot q a := by
  unfold rawRoot
  rw [(rawJets_interior q a hq ha 0).2,(rawJets_interior q a hq ha 1).2,
    (rawJets_interior q a hq ha 2).2,(rawJets_interior q a hq ha 3).2]
  rw [contactX_eq_arguments]
  change 16*(auxSlope q ((1+a)/2)+auxSlope q a-
    ((Real.sqrt 2)⁻¹+1)*auxSlope q ((1-a)*(2+Real.sqrt 2)/4)-
    (1-(Real.sqrt 2)⁻¹)*auxSlope q ((1-a)*(2-Real.sqrt 2)/4))=seriesRoot q a
  rw [inverse_sqrt_two_eq]
  unfold seriesRoot
  ring

theorem rootFromJets_eok (hg : Good N S B W) {IR : TM} {q a : ℝ → ℝ}
    (hIR : EOK (mkCtx N S B W) IR (fun _ => (Real.sqrt 2)⁻¹))
    (jets : List JetPair)
    (hjets : ∀ i : Fin 4, EOK (mkCtx N S B W) (jets.getD i.val zeroPair).slope
      (fun t => rawSlope (q t) (a t) i)) :
    EOK (mkCtx N S B W) (rootFromJets (mkCtx N S B W) IR jets)
      (fun t => rawRoot (q t) (a t)) := by
  have hPlus := refresh_eok hg (addC_eok hg hIR false (2^S) 0 1 (by simp))
  have hMinus := oneSub_eok hg hIR
  have hZ := radd_eok hg (hjets 0) (hjets 1)
  have hZ := radd_eok hg hZ (neg_eok (rmul_eok hg hPlus (hjets 2)) rfl)
  have hZ := radd_eok hg hZ (neg_eok (rmul_eok hg hMinus (hjets 3)) rfl)
  have hs : |(16:ℝ)-((16*2^S:ℕ):ℝ)/2^S| ≤ (0:ℝ)/2^S := by
    push_cast; simp
  apply (refresh_eok hg (smul_eok hg hZ false (16*2^S) 0 16 (by simpa using hs))).congr
  intro t _
  unfold rawRoot
  ring

#print axioms rawJets_interior
#print axioms cachedValue_sound
#print axioms cachedSlope_sound
#print axioms rootFromJets_eok
end ThomsonNegative.Compact.Target
end
end

-- ===================== ThomsonNegative.Compact.Target.BuildRootSound =====================
section


noncomputable section
namespace ThomsonNegative.Compact.Target
open ThomsonNegative.Compact.Packed
variable {N S B W : ℕ}

theorem getD_map_lt {α β : Type*} (f : α → β) (L : List α) (i : ℕ)
    (da : α) (db : β) (hi : i<L.length) : (L.map f).getD i db=f (L.getD i da) := by
  rw [getD_eq_get _ _ _ (by simpa using hi),getD_eq_get _ _ _ hi]
  simp

theorem allJetsOK_getD {L : List JetPair} (h : allJetsOK L=true) (i : ℕ) (hi : i<L.length) :
    (L.getD i zeroPair).value.ok=true ∧ (L.getD i zeroPair).slope.ok=true := by
  induction L generalizing i with
  | nil => simp at hi
  | cons J js ih =>
    simp only [allJetsOK,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by simpa using hi)

theorem allJetsOK_widen (L : List JetPair) (ε : ℕ) :
    allJetsOK (L.map (fun J => JetPair.mk (widen J.value (Nat.mul 2 ε))
      (widen J.slope (Nat.mul 9 ε))))=allJetsOK L := by
  induction L with
  | nil => rfl
  | cons J js ih => simp only [List.map_cons,allJetsOK,ih]; rfl

theorem build_flags {c : Ctx} {Q P : TM} {ir2 : ℕ} {p : Parameters}
    (h : (build c Q P ir2 p).ok=true) :
    1≤c.S ∧ (ir2TM c ir2).ok=true ∧ Q.ok=true ∧ P.ok=true ∧
      (build c Q P ir2 p).rootResidual.ok=true ∧ proposalTubeOK c P=true ∧
      allJetsOK (proposedJets c Q P (ir2TM c ir2) p)=true ∧
      allOK (build c Q P ir2 p).coefficients=true := by
  simpa only [build,Bool.and_eq_true,Nat.ble_eq,allJetsOK_widen,and_assoc] using h

/-- Root semantics for the complete executable constructor. The endpoint
extension is explicit and agrees with `aStar` at every requested q. -/
theorem build_root_sound (hg : Good N S B W) {Q P : TM} {q p : ℝ → ℝ}
    (hQ : Encl (mkCtx N S B W) Q q) (hP : Encl (mkCtx N S B W) P p)
    (hq : ∀ t ∈ Set.Icc (-1:ℝ) 1, q t ∈ Set.Icc (0:ℝ) 1)
    (ir2 : ℕ) (par : Parameters) (hok : (build (mkCtx N S B W) Q P ir2 par).ok=true) :
    (∀ t ∈ Set.Icc (-1:ℝ) 1, p t ∈ Set.Ioo (5/16:ℝ) (1/3)) ∧
    Encl (mkCtx N S B W) (build (mkCtx N S B W) Q P ir2 par).rootResidual
      (fun t => rawRoot (q t) (p t)) ∧
    (∀ t ∈ Set.Icc (-1:ℝ) 1, |extendedHeight q p t-p t| ≤
      ((build (mkCtx N S B W) Q P ir2 par).rootError:ℝ)/2^S) ∧
    Encl (mkCtx N S B W) (build (mkCtx N S B W) Q P ir2 par).height (extendedHeight q p) := by
  obtain ⟨hS,hIR,hQok,hPok,hRok,htube,hJok,hCok⟩ := build_flags hok
  have hp := proposalTube_sound hg hP htube
  have hI : EOK (mkCtx N S B W) (ir2TM (mkCtx N S B W) ir2) (fun _ => (Real.sqrt 2)⁻¹) :=
    fun h => ir2TM_sound hg ir2 h
  have hJ := proposedJets_eok hg hS (EOK.of_encl hQ) (EOK.of_encl hP) hI hq
    (fun t ht => ⟨(hp t ht).1.le,(hp t ht).2.le⟩) par
  have hR := rootFromJets_eok hg hI (proposedJets (mkCtx N S B W) Q P (ir2TM (mkCtx N S B W) ir2) par)
    (fun i => (hJ i).2) hRok
  have hm (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) (hi : 0<q t ∧ q t<1) :
      rawRoot (q t) (p t)=seriesRoot (q t) (p t) :=
    rawRoot_interior (q t) (p t) hi ⟨(hp t ht).1.le,(hp t ht).2.le⟩
  exact ⟨hp,hR,extendedHeight_error hg hR hp hm,extendedHeight_sound hg hP hR hp hm⟩

theorem build_jets_getD (c : Ctx) (Q P : TM) (ir2 : ℕ) (par : Parameters) (i : Fin 4) :
    (build c Q P ir2 par).jets.getD i.val zeroPair=
      JetPair.mk (widen ((proposedJets c Q P (ir2TM c ir2) par).getD i.val zeroPair).value
        (Nat.mul 2 (build c Q P ir2 par).rootError))
      (widen ((proposedJets c Q P (ir2TM c ir2) par).getD i.val zeroPair).slope
        (Nat.mul 9 (build c Q P ir2 par).rootError)) := by
  apply getD_map_lt
  simpa only [proposedJets,List.length_cons,List.length_nil] using i.isLt

/-- All four cached value/slope pairs enclose their explicit endpoint-extended
semantics. Interior matching with the potential is `rawJets_interior`. -/
theorem build_jets_sound (hg : Good N S B W) {Q P : TM} {q p : ℝ → ℝ}
    (hQ : Encl (mkCtx N S B W) Q q) (hP : Encl (mkCtx N S B W) P p)
    (hq : ∀ t ∈ Set.Icc (-1:ℝ) 1, q t ∈ Set.Icc (0:ℝ) 1)
    (ir2 : ℕ) (par : Parameters) (hok : (build (mkCtx N S B W) Q P ir2 par).ok=true)
    (i : Fin 4) :
    Encl (mkCtx N S B W) ((build (mkCtx N S B W) Q P ir2 par).jets.getD i.val zeroPair).value
      (fun t => rawValue (q t) (extendedHeight q p t) i) ∧
    Encl (mkCtx N S B W) ((build (mkCtx N S B W) Q P ir2 par).jets.getD i.val zeroPair).slope
      (fun t => rawSlope (q t) (extendedHeight q p t) i) := by
  obtain ⟨hS,hIR,hQok,hPok,hRok,htube,hJok,hCok⟩ := build_flags hok
  obtain ⟨hp,hR,he,hA⟩ := build_root_sound hg hQ hP hq ir2 par hok
  have hI : EOK (mkCtx N S B W) (ir2TM (mkCtx N S B W) ir2) (fun _ => (Real.sqrt 2)⁻¹) :=
    fun h => ir2TM_sound hg ir2 h
  have hJ := proposedJets_eok hg hS (EOK.of_encl hQ) (EOK.of_encl hP) hI hq
    (fun t ht => ⟨(hp t ht).1.le,(hp t ht).2.le⟩) par i
  have hj := allJetsOK_getD hJok i.val (by
    simpa only [proposedJets,List.length_cons,List.length_nil] using i.isLt)
  rw [build_jets_getD]
  exact ⟨cachedValue_sound (build (mkCtx N S B W) Q P ir2 par).rootError (hJ.1 hj.1) hp he,
    cachedSlope_sound (build (mkCtx N S B W) Q P ir2 par).rootError (hJ.2 hj.2) hp he⟩

#print axioms build_root_sound
#print axioms build_jets_sound
end ThomsonNegative.Compact.Target
end
end

-- ===================== ThomsonNegative.Compact.Target.SourceData =====================
section


noncomputable section
namespace ThomsonNegative.Compact.Target
open ThomsonNegative.Compact.Packed
variable {N S B W : ℕ}

def sourcePermutation : Equiv.Perm (Fin 4) := Equiv.swap 1 2
@[simp] theorem sourcePermutation_zero : sourcePermutation 0=0 := by decide
@[simp] theorem sourcePermutation_one : sourcePermutation 1=2 := by decide
@[simp] theorem sourcePermutation_two : sourcePermutation 2=1 := by decide
@[simp] theorem sourcePermutation_three : sourcePermutation 3=3 := by decide
def sourceContact (a : ℝ) : Fin 4 → ℝ := ![a,lowC a,2*a-1,2*lowD a-1]
def sourceContactNat (a : ℝ) (l : ℕ) : ℝ := if h : l<4 then sourceContact a ⟨l,h⟩ else -1
def sourceValue (q a : ℝ) (i : Fin 4) : ℝ := rawValue q a (sourcePermutation i)
def sourceSlope (q a : ℝ) (i : Fin 4) : ℝ := rawSlope q a (sourcePermutation i)/2

theorem sourceContact_eq_contacts (a : ℝ) :
    sourceContact a=Geometry.contacts a ∘ sourcePermutation := by
  funext i
  fin_cases i
  · change a=Geometry.contacts a (sourcePermutation 0)
    rw [sourcePermutation_zero]; rfl
  · change lowC a=Geometry.contacts a (sourcePermutation 1)
    rw [sourcePermutation_one]
    change lowC a = -a+(1-a)/Real.sqrt 2
    unfold lowC; rw [div_eq_mul_inv]; ring
  · change 2*a-1=Geometry.contacts a (sourcePermutation 2)
    rw [sourcePermutation_two]; rfl
  · change 2*lowD a-1=Geometry.contacts a (sourcePermutation 3)
    rw [sourcePermutation_three]
    change 2*lowD a-1= -a-(1-a)/Real.sqrt 2
    unfold lowD; rw [div_eq_mul_inv]; ring

theorem sourceContactX (a : ℝ) (i : Fin 4) :
    contactX a (sourcePermutation i)=(1+sourceContact a i)/2 := by
  fin_cases i
  · change contactX a (sourcePermutation 0)=(1+sourceContact a 0)/2
    rw [sourcePermutation_zero]; rfl
  · change contactX a (sourcePermutation 1)=(1+sourceContact a 1)/2
    rw [sourcePermutation_one]; rfl
  · change contactX a (sourcePermutation 2)=(1+sourceContact a 2)/2
    rw [sourcePermutation_two]
    change a=(1+(2*a-1))/2; ring
  · change contactX a (sourcePermutation 3)=(1+sourceContact a 3)/2
    rw [sourcePermutation_three]
    change lowD a=(1+(2*lowD a-1))/2; ring

theorem narrow_physical (a : ℝ) (ha : a ∈ Set.Ioo (5/16:ℝ) (1/3)) : Geometry.physical a := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hr := Real.sqrt_nonneg (2:ℝ)
  have hb : Real.sqrt (2:ℝ)<3/2 := by nlinarith
  have hi : Geometry.aInf < (5:ℝ)/16 := by
    unfold Geometry.aInf limitingHeight
    linarith
  exact ⟨hi.trans ha.1,ha.2⟩

theorem sourceContact_injective (a : ℝ) (ha : a ∈ Set.Ioo (5/16:ℝ) (1/3)) :
    Function.Injective (sourceContact a) := by
  rw [sourceContact_eq_contacts]
  exact (Geometry.contacts_injective a (narrow_physical a ha)).comp sourcePermutation.injective

def jetEntry (k : ℕ) (v s : ℝ) : ℝ := if k=0 then v else if k=1 then s else 0
def suppliedJet (q a : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if x=sourceContact a 0 then jetEntry k (sourceValue q a 0) (sourceSlope q a 0)
  else if x=sourceContact a 1 then jetEntry k (sourceValue q a 1) (sourceSlope q a 1)
  else if x=sourceContact a 2 then jetEntry k (sourceValue q a 2) (sourceSlope q a 2)
  else jetEntry k (sourceValue q a 3) (sourceSlope q a 3)

theorem suppliedJet_at (q a : ℝ) (hz : Function.Injective (sourceContact a)) (i : Fin 4) (k : ℕ) :
    suppliedJet q a k (sourceContact a i)=jetEntry k (sourceValue q a i) (sourceSlope q a i) := by
  fin_cases i <;> simp [suppliedJet,hz.eq_iff]

theorem suppliedJet_interior (q a : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : a ∈ Set.Ioo (5/16:ℝ) (1/3)) (i : Fin 4) (k : ℕ) (hk : k<2) :
    suppliedJet q a k (sourceContact a i)=Analytic.auxiliaryTJet q k (sourceContact a i) := by
  rw [suppliedJet_at q a (sourceContact_injective a ha)]
  have h := rawJets_interior q a hq ⟨ha.1.le,ha.2.le⟩ (sourcePermutation i)
  rw [sourceContactX] at h
  interval_cases k
  · simpa [jetEntry,sourceValue,Analytic.auxiliaryTJet,Analytic.auxiliaryJet,Analytic.auxiliaryT] using h.1
  · simpa [jetEntry,sourceSlope,Analytic.auxiliaryTJet,Analytic.auxiliaryJet,div_eq_mul_inv,mul_comm]
      using congrArg (fun x : ℝ => x/2) h.2

/-- Whole-cell semantic polynomial, with arbitrary but consistent endpoint
jets. On the requested open q interval it is exactly the analytic H7. -/
def semanticPolynomial (q a : ℝ) : Polynomial ℝ :=
  Geometry.sourceNewtonHorner (Geometry.doubleNode (sourceContact a))
    (fun i => Geometry.confluentTable (Geometry.doubleNode (sourceContact a)) (suppliedJet q a) i 0) 8 0

theorem semanticPolynomial_interior (q a : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : a ∈ Set.Ioo (5/16:ℝ) (1/3)) :
    semanticPolynomial q a=Geometry.hermiteH7 q (sourceContact a) := by
  have hz := sourceContact_injective a ha
  unfold semanticPolynomial
  rw [Geometry.sourceNewtonHorner_double_congr (sourceContact a) hz (suppliedJet q a)
    (Analytic.auxiliaryTJet q) (suppliedJet_interior q a hq ha)]
  exact Geometry.sourceNewtonHorner_hermiteH7 q (sourceContact a) hz

theorem sourceNodes_eok (hg : Good N S B W) {IR A : TM} {a : ℝ → ℝ}
    (hIR : EOK (mkCtx N S B W) IR (fun _ => (Real.sqrt 2)⁻¹))
    (hA : EOK (mkCtx N S B W) A a) (l : ℕ) (hl : l<4) :
    EOK (mkCtx N S B W) ((sourceNodes (mkCtx N S B W) IR A).getD l zeroTM)
      (fun t => sourceContactNat (a t) l) := by
  have hOne := addC_eok hg (neg_eok hA rfl) false (2^S) 0 1 (by simp)
  have hW := rmul_eok hg hIR hOne
  have h0 := refresh_eok hg hA
  have h1 := radd_eok hg (neg_eok hA rfl) hW
  have h2 := refresh_eok hg (addC_eok hg (add_eok hA hA rfl) true (2^S) 0 (-1) (by simp))
  have h3 := refresh_eok hg (neg_eok (add_eok hA hW rfl) rfl)
  interval_cases l
  · exact h0.congr (fun t _ => rfl)
  · apply h1.congr
    intro t _; dsimp [sourceContactNat,sourceContact,lowC]; ring
  · apply h2.congr
    intro t _; dsimp [sourceContactNat,sourceContact]; ring
  · apply h3.congr
    intro t _; dsimp [sourceContactNat,sourceContact,lowD]; ring

#print axioms semanticPolynomial_interior
#print axioms sourceNodes_eok
end ThomsonNegative.Compact.Target
end
end

-- ===================== ThomsonNegative.Compact.Target.TableAssembly =====================
section


noncomputable section
namespace ThomsonNegative.Compact.Target
open ThomsonNegative.Compact.Packed ThomsonNegative.Geometry
variable {N S B W : ℕ}

theorem sourceOrder_getD (i : Fin 4) :
    ([0,2,1,3] : List ℕ).getD i.val 0=(sourcePermutation i).val := by
  fin_cases i
  · change 0=(sourcePermutation 0).val; rw [sourcePermutation_zero]; rfl
  · change 2=(sourcePermutation 1).val; rw [sourcePermutation_one]; rfl
  · change 1=(sourcePermutation 2).val; rw [sourcePermutation_two]; rfl
  · change 3=(sourcePermutation 3).val; rw [sourcePermutation_three]; rfl

theorem grid4_getD {α : Type*} (f : ℕ → ℕ → α) (d : α) (h l : ℕ) (hh : h<4) (hl : l<4) :
    (((List.range 4).map (fun i => (List.range 4).map (f i))).getD h []).getD l d=f h l := by
  rw [getD_eq_get ((List.range 4).map (fun i => (List.range 4).map (f i))) h [] (by simpa using hh)]
  simp only [List.getElem_map,List.getElem_range]
  rw [getD_eq_get ((List.range 4).map (f h)) l d (by simpa using hl)]
  simp only [List.getElem_map,List.getElem_range]

theorem labels_length : labels.length=8 := rfl
theorem labels_getD (i : ℕ) (hi : i<8) : labels.getD i 0=i/2 := by
  interval_cases i <;> rfl

theorem newtonCoeffs_length (c : Ctx) (Vs Hs Gs : List (List TM)) (ls : List ℕ) :
    ∀ (r k : ℕ) (col : List TM), (newtonCoeffs c Vs Hs Gs ls r k col).length=r
  | 0,_,_ => rfl
  | r+1,k,col => by simp only [newtonCoeffs,List.length_cons,newtonCoeffs_length]

theorem invN_eok (hg : Good N S B W) {D : TM} {d : ℝ → ℝ}
    (hD : EOK (mkCtx N S B W) D d) (k tol : ℕ)
    (hok : (invN (mkCtx N S B W) k tol D).ok=true) :
    (∀ t ∈ Set.Icc (-1:ℝ) 1, d t≠0) ∧
      Encl (mkCtx N S B W) (invN (mkCtx N S B W) k tol D) (fun t => (d t)⁻¹) := by
  have hdok := (mul_ok (recip_ok hok).2).2
  exact invN_sound hg (hD hdok) k tol hok

/-- Generic assembly for the exact executable eight-condition confluent table.
The whole-cell semantic polynomial uses the supplied endpoint-safe jets. -/
theorem hermiteCoefficients_eok (hg : Good N S B W) (hS : 1≤S)
    (par : Parameters) (nodes : List TM) (jets : List JetPair) (q a : ℝ → ℝ)
    (ha : ∀ t ∈ Set.Icc (-1:ℝ) 1, a t ∈ Set.Ioo (5/16:ℝ) (1/3))
    (hX : ∀ l<4, EOK (mkCtx N S B W) (nodes.getD l zeroTM) (fun t => sourceContactNat (a t) l))
    (hJ : ∀ i : Fin 4,
      EOK (mkCtx N S B W) (jets.getD i.val zeroPair).value (fun t => rawValue (q t) (a t) i) ∧
      EOK (mkCtx N S B W) (jets.getD i.val zeroPair).slope (fun t => rawSlope (q t) (a t) i)) :
    (hermiteCoefficients (mkCtx N S B W) par nodes jets).length=8 ∧
      ∀ i<8, EOK (mkCtx N S B W) ((hermiteCoefficients (mkCtx N S B W) par nodes jets).getD i zeroTM)
        (fun t => (semanticPolynomial (q t) (a t)).coeff i) := by
  let c := mkCtx N S B W
  let Vs := ([0,2,1,3] : List ℕ).map (fun i => [(jets.getD i zeroPair).value,half c (jets.getD i zeroPair).slope])
  let Hs := (List.range 4).map (fun h => (List.range 4).map (fun l => radd c (nodes.getD h zeroTM) (neg c (nodes.getD l zeroTM))))
  let Gs := (List.range 4).map (fun h => (List.range 4).map (fun l =>
    if Nat.beq h l then zeroTM else invN c par.newtonFuel par.tolerance ((Hs.getD h []).getD l zeroTM)))
  let xs := fun t l => sourceContactNat (a t) l
  let zE := fun t => doubleNode (sourceContact (a t))
  let J := fun t => suppliedJet (q t) (a t)
  have hVs (l : ℕ) (hl : l<4) : Vs.getD l []=
      [(jets.getD (sourcePermutation ⟨l,hl⟩).val zeroPair).value,
        half c (jets.getD (sourcePermutation ⟨l,hl⟩).val zeroPair).slope] := by
    rw [getD_map_lt _ _ _ 0 [] (by simpa using hl)]
    rw [sourceOrder_getD ⟨l,hl⟩]
  have hV (l k : ℕ) (hl : l<4) (hk : k<2) :
      EOK c ((Vs.getD l []).getD k zeroTM) (fun t => J t k (xs t l)/(k.factorial:ℝ)) := by
    rw [hVs l hl]
    have hz (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) := sourceContact_injective (a t) (ha t ht)
    interval_cases k
    · apply (hJ (sourcePermutation ⟨l,hl⟩)).1.congr
      intro t ht
      simp only [J,xs,sourceContactNat,dif_pos hl,suppliedJet_at _ _ (hz t ht),jetEntry,ite_true,
        Nat.factorial_zero,Nat.cast_one,div_one,sourceValue]
    · apply (half_eok hg hS (hJ (sourcePermutation ⟨l,hl⟩)).2).congr
      intro t ht
      simp only [J,xs,sourceContactNat,dif_pos hl,suppliedJet_at _ _ (hz t ht),jetEntry,
        Nat.one_ne_zero,ite_false,ite_true,Nat.factorial_one,Nat.cast_one,div_one,sourceSlope]
  have hHs (h l : ℕ) (hh : h<4) (hl : l<4) :
      (Hs.getD h []).getD l zeroTM=radd c (nodes.getD h zeroTM) (neg c (nodes.getD l zeroTM)) :=
    grid4_getD _ _ h l hh hl
  have hH (h l : ℕ) (hh : h<4) (hl : l<4) :
      EOK c ((Hs.getD h []).getD l zeroTM) (fun t => xs t h-xs t l) := by
    rw [hHs h l hh hl]
    exact (radd_eok hg (hX h hh) (neg_eok (hX l hl) rfl)).congr (fun t _ => by ring)
  have hGs (h l : ℕ) (hh : h<4) (hl : l<4) (hne : h≠l) :
      (Gs.getD h []).getD l zeroTM=invN c par.newtonFuel par.tolerance ((Hs.getD h []).getD l zeroTM) := by
    rw [grid4_getD _ _ h l hh hl]
    have he : ¬Nat.beq h l=true := fun he => hne (Nat.eq_of_beq_eq_true he)
    simp [he]
  have hG (h l : ℕ) (hh : h<4) (hl : l<4) (hne : h≠l)
      (hok : ((Gs.getD h []).getD l zeroTM).ok=true) :
      (∀ t ∈ Set.Icc (-1:ℝ) 1, xs t h-xs t l≠0) ∧
        Encl c ((Gs.getD h []).getD l zeroTM) (fun t => (xs t h-xs t l)⁻¹) := by
    rw [hGs h l hh hl hne] at hok ⊢
    exact invN_eok hg (hH h l hh hl) par.newtonFuel par.tolerance hok
  have H : TabCtx c Vs Hs Gs labels zE xs J (fun _ => 2) := by
    refine ⟨?_,?_,?_,?_,?_,hV,?_,hG⟩
    · intro i hi
      rw [labels_length] at hi
      rw [labels_getD i hi]
      omega
    · intro t ht i hi
      rw [labels_length] at hi
      interval_cases i <;> rfl
    · intro t ht h l hh hl he
      simp only [xs,sourceContactNat,dif_pos hh,dif_pos hl] at he
      exact congrArg Fin.val (sourceContact_injective (a t) (ha t ht) he)
    · intro i j hij hj he
      rw [labels_length] at hj
      rw [labels_getD i (by omega),labels_getD j hj] at he
      omega
    · intro i hi; norm_num
    · intro h l hh hl hne; exact hH h l hh hl
  let col := labels.map (fun l => (Vs.getD l []).getD 0 zeroTM)
  let cs := newtonCoeffs c Vs Hs Gs labels 8 0 col
  have hcolLen : col.length=labels.length := List.length_map _
  have hcol : ∀ i<col.length, EOK c (col.getD i zeroTM)
      (fun t => confluentTable (zE t) (J t) 0 i) := by
    intro i hi
    have hi' : i<labels.length := by simpa [hcolLen] using hi
    rw [getD_map_lt _ _ _ 0 zeroTM hi']
    exact (hV (labels.getD i 0) 0 (H.lab_lt i hi') (by norm_num)).congr (fun t ht => by
      rw [confluentTable,H.hz t ht i hi']; norm_num)
  have hcs := newtonCoeffs_sound hg H 8 0 col (by rw [hcolLen]; omega) (by rw [labels_length]) hcol
  have hcsLen : cs.length=labels.length := by rw [newtonCoeffs_length,labels_length]
  have HH := hornerN_sound hg H hX (fun t ht => by simp [xs,sourceContactNat]) cs hcsLen
    (fun i hi => (hcs i (by simpa [labels_length] using hi)).congr (fun t _ => by rw [Nat.zero_add]))
    8 (by rw [labels_length])
  rw [labels_length,Nat.sub_self,List.drop_zero,List.drop_zero] at HH
  exact ⟨HH.1,fun i hi => (HH.2.1 i hi).congr (fun t _ => rfl)⟩

#print axioms hermiteCoefficients_eok
end ThomsonNegative.Compact.Target
end
end

-- ===================== ThomsonNegative.Compact.Target.Sound =====================
section


noncomputable section
namespace ThomsonNegative.Compact.Target
open ThomsonNegative.Compact.Packed
variable {N S B W : ℕ}

theorem allOK_getD {L : List TM} (h : allOK L=true) (i : ℕ) (hi : i<L.length) :
    (L.getD i zeroTM).ok=true := by
  induction L generalizing i with
  | nil => simp at hi
  | cons T ts ih =>
    simp only [allOK,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by simpa using hi)

/-- Soundness of every coefficient of the executable H7 target constructor.
The semantic polynomial is explicit; its interior identification with the
geometric H7 is `semanticPolynomial_at_root` below. -/
theorem build_coefficients_sound (hg : Good N S B W) {Q P : TM} {q p : ℝ → ℝ}
    (hQ : Encl (mkCtx N S B W) Q q) (hP : Encl (mkCtx N S B W) P p)
    (hq : ∀ t ∈ Set.Icc (-1:ℝ) 1, q t ∈ Set.Icc (0:ℝ) 1)
    (ir2 : ℕ) (par : Parameters) (hok : (build (mkCtx N S B W) Q P ir2 par).ok=true) :
    (build (mkCtx N S B W) Q P ir2 par).coefficients.length=8 ∧
      ∀ i<8, Encl (mkCtx N S B W) ((build (mkCtx N S B W) Q P ir2 par).coefficients.getD i zeroTM)
        (fun t => (semanticPolynomial (q t) (extendedHeight q p t)).coeff i) := by
  obtain ⟨hS,hIR,hQok,hPok,hRok,htube,hJok,hCok⟩ := build_flags hok
  obtain ⟨hp,hR,he,hA⟩ := build_root_sound hg hQ hP hq ir2 par hok
  have hI : EOK (mkCtx N S B W) (ir2TM (mkCtx N S B W) ir2) (fun _ => (Real.sqrt 2)⁻¹) :=
    fun h => ir2TM_sound hg ir2 h
  have hT := hermiteCoefficients_eok hg hS par
    (build (mkCtx N S B W) Q P ir2 par).nodes (build (mkCtx N S B W) Q P ir2 par).jets
    q (extendedHeight q p) (extendedHeight_range q p hp)
    (sourceNodes_eok hg hI (EOK.of_encl hA))
    (fun i => ⟨EOK.of_encl (build_jets_sound hg hQ hP hq ir2 par hok i).1,
      EOK.of_encl (build_jets_sound hg hQ hP hq ir2 par hok i).2⟩)
  have hlen : (build (mkCtx N S B W) Q P ir2 par).coefficients.length=8 := hT.1
  refine ⟨hlen,fun i hi => ?_⟩
  exact hT.2 i hi (allOK_getD hCok i (by rw [hlen]; exact hi))

theorem semanticPolynomial_at_root (q p : ℝ → ℝ) (t : ℝ)
    (hq : q t ∈ Set.Ioo (0:ℝ) 1) :
    semanticPolynomial (q t) (extendedHeight q p t)=
      Geometry.hermiteH7 (q t) (sourceContact (aStar (2*q t-2))) := by
  rw [extendedHeight_interior q p t hq]
  exact semanticPolynomial_interior (q t) _ hq
    (aStar_negative_range (q t) ⟨hq.1,hq.2.le⟩)





















#print axioms build_coefficients_sound

end ThomsonNegative.Compact.Target
end
end

-- ===================== ThomsonNegative.Compact.Target.CellSound =====================
section


noncomputable section
namespace ThomsonNegative.Compact.Target.Cells
open ThomsonNegative.Compact.Packed

def parameter (d : Data) (t : ℝ) : ℝ := d.centerNumerator/10+t/10
def proposed (d : Data) : ℝ → ℝ := poly context (heightInput d)
def heightFunction (d : Data) : ℝ → ℝ := extendedHeight (parameter d) (proposed d)
def polynomialFunction (d : Data) (t : ℝ) : Polynomial ℝ :=
  semanticPolynomial (parameter d t) (heightFunction d t)

theorem context_good : Good 10 384 448 1024 := by
  constructor <;> norm_num
  exact (show 11≤(2:ℕ)^4 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem gate_info {d : Data} (h : gate d=true) :
    1≤d.centerNumerator ∧ d.centerNumerator≤9 ∧ (result d).ok=true ∧
      sameTM (result d).height d.heightCheckpoint=true ∧
      sameList (result d).coefficients d.coefficientCheckpoints=true := by
  simpa only [gate,Bool.and_eq_true,Nat.ble_eq,and_assoc] using h

theorem small_ratMag (k : ℕ) (hk : k≤9) : ratMag context k 10<2^1024 := by
  change Nat.div (Nat.mul k (2^384)) 10<2^1024
  apply (Nat.div_lt_iff_lt_mul (by norm_num : 0<10)).2
  have hp : (2:ℕ)^384≤2^1024 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 := Nat.mul_lt_mul_of_pos_right (show k<10 by omega) (Nat.two_pow_pos 384)
  have h2 := Nat.mul_le_mul_left 10 hp
  change k*2^384<2^1024*10
  calc
    k*2^384 < 10*2^384 := h1
    _ ≤ 10*2^1024 := h2
    _ = 2^1024*10 := Nat.mul_comm _ _

theorem parameter_encl (d : Data) (hgate : gate d=true) :
    Encl context (parameterInput d) (parameter d) := by
  obtain ⟨hn0,hn1,hok,_,_⟩ := gate_info hgate
  have hQok := (build_flags hok).2.2.1
  let e0 : ℕ := if d.centerNumerator=5 then 0 else 1
  have hshape : parameterInput d=affineInput context (ratMag context d.centerNumerator 10)
      (ratMag context 1 10) (e0+1) := by
    unfold parameterInput
    by_cases h5 : d.centerNumerator=5 <;> simp [e0,h5]
  have hcenter : |(d.centerNumerator:ℝ)/10-(ratMag context d.centerNumerator 10:ℝ)/2^384| ≤ (e0:ℝ)/2^384 := by
    by_cases h5 : d.centerNumerator=5
    · have hh := half_scalar (S:=384) (by norm_num)
      norm_num only [Nat.reduceSub] at hh
      simp only [e0,if_pos h5,h5,centerFive_exact,Nat.cast_zero,Nat.cast_ofNat]
      change |(5:ℝ)/10-((2^383:ℕ):ℝ)/2^384| ≤ (0:ℝ)/2^384
      rw [hh]
      norm_num
    · have h := ratMag_err (N:=10) (S:=384) (B:=448) (W:=1024) (false,d.centerNumerator,10)
      simpa [e0,h5,qval,context] using h
  have hslope : |(1:ℝ)/10-(ratMag context 1 10:ℝ)/2^384| ≤ (1:ℝ)/2^384 := by
    simpa [qval,context] using ratMag_err (N:=10) (S:=384) (B:=448) (W:=1024) (false,1,10)
  rw [hshape] at hQok ⊢
  have h := affineInput_sound context_good _ _ e0 1 (d.centerNumerator/10) (1/10)
    (small_ratMag _ hn1) (small_ratMag 1 (by norm_num)) (by norm_num)
    hcenter (by simpa using hslope) hQok
  exact h.congr (fun t _ => by unfold parameter; ring)

theorem proposed_encl (d : Data) (hgate : gate d=true) :
    Encl context (heightInput d) (proposed d) := by
  have hok := (build_flags (gate_info hgate).2.2.1).2.2.2.1
  exact ofPQ_poly_sound context_good d.heightPositive d.heightNegative 0 hok

theorem parameter_domain (d : Data) (hgate : gate d=true) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    parameter d t ∈ Set.Icc (0:ℝ) 1 := by
  have hn0 : (1:ℝ)≤d.centerNumerator := by exact_mod_cast (gate_info hgate).1
  have hn1 : (d.centerNumerator:ℝ)≤9 := by exact_mod_cast (gate_info hgate).2.1
  unfold parameter
  constructor <;> linarith [ht.1,ht.2]

theorem sameTM_eq {x y : TM} (h : sameTM x y=true) : x=y := by
  cases x with
  | mk xv xa xs xe xo =>
    cases y with
    | mk yv ya ys ye yo =>
      have hh : xv=yv ∧ xa=ya ∧ xs=ys ∧ xe=ye ∧ xo=yo := by simpa [sameTM,and_assoc] using h
      rcases hh with ⟨rfl,rfl,rfl,rfl,rfl⟩; rfl

theorem sameList_eq {L R : List TM} (h : sameList L R=true) : L=R := by
  induction L generalizing R with
  | nil => cases R <;> simp_all [sameList]
  | cons x xs ih =>
    cases R with
    | nil => simp [sameList] at h
    | cons y ys =>
      simp only [sameList,Bool.and_eq_true] at h
      rw [sameTM_eq h.1,ih h.2]

theorem checkpoints (d : Data) (hgate : gate d=true) :
    (result d).height=d.heightCheckpoint ∧ (result d).coefficients=d.coefficientCheckpoints :=
  ⟨sameTM_eq (gate_info hgate).2.2.2.1,sameList_eq (gate_info hgate).2.2.2.2⟩

theorem height_encl (d : Data) (hgate : gate d=true) :
    Encl context d.heightCheckpoint (heightFunction d) := by
  rw [← (checkpoints d hgate).1]
  exact (build_root_sound context_good (parameter_encl d hgate) (proposed_encl d hgate)
    (parameter_domain d hgate) d.inverseSqrtTwo defaultParameters (gate_info hgate).2.2.1).2.2.2

theorem coefficient_encl (d : Data) (hgate : gate d=true) (i : ℕ) (hi : i<8) :
    Encl context (d.coefficientCheckpoints.getD i zeroTM) (fun t => (polynomialFunction d t).coeff i) := by
  rw [← (checkpoints d hgate).2]
  exact (build_coefficients_sound context_good (parameter_encl d hgate) (proposed_encl d hgate)
    (parameter_domain d hgate) d.inverseSqrtTwo defaultParameters (gate_info hgate).2.2.1).2 i hi

theorem height_range (d : Data) (hgate : gate d=true) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    heightFunction d t ∈ Set.Ioo (5/16:ℝ) (1/3) := by
  have hp := (build_root_sound context_good (parameter_encl d hgate) (proposed_encl d hgate)
    (parameter_domain d hgate) d.inverseSqrtTwo defaultParameters (gate_info hgate).2.2.1).1
  exact extendedHeight_range (parameter d) (proposed d) hp t ht

theorem interior_bridge (d : Data) (t : ℝ) (hq : parameter d t ∈ Set.Ioo (0:ℝ) 1) :
    heightFunction d t=aStar (2*parameter d t-2) ∧
    polynomialFunction d t=Geometry.hermiteH7 (parameter d t)
      (sourceContact (aStar (2*parameter d t-2))) :=
  ⟨extendedHeight_interior (parameter d) (proposed d) t hq,
    semanticPolynomial_at_root (parameter d) (proposed d) t hq⟩

#print axioms height_encl
#print axioms coefficient_encl
end ThomsonNegative.Compact.Target.Cells
end
end

-- ===================== ThomsonNegative.Compact.Target.ScalarCells =====================
section


/-! Uniform checked scalar interface for the five closed parameter cells.
At interior q values, the extended semantic height and polynomial are the
stationary height and the concrete degree-seven Hermite polynomial. -/
noncomputable section
namespace ThomsonNegative.Compact.Target.ScalarCells
open ThomsonNegative.Compact.Packed

def data : Fin 5 → Cells.Data :=
  ![Cells.Q01.data,Cells.Q03.data,Cells.Q05.data,Cells.Q07.data,Cells.Q09.data]
def parameter (i : Fin 5) : ℝ → ℝ := Cells.parameter (data i)
def proposed (i : Fin 5) : ℝ → ℝ := Cells.proposed (data i)
def heightCheckpoint (i : Fin 5) : TM := (data i).heightCheckpoint
def coefficientCheckpoint (i : Fin 5) (j : Fin 8) : TM :=
  (data i).coefficientCheckpoints.getD j.val zeroTM
def heightFunction (i : Fin 5) : ℝ → ℝ := Cells.heightFunction (data i)
def polynomialFunction (i : Fin 5) : ℝ → Polynomial ℝ := Cells.polynomialFunction (data i)

theorem checked (i : Fin 5) : Cells.gate (data i)=true := by
  fin_cases i
  · exact Cells.Q01.checked
  · exact Cells.Q03.checked
  · exact Cells.Q05.checked
  · exact Cells.Q07.checked
  · exact Cells.Q09.checked

theorem data_center (i : Fin 5) : (data i).centerNumerator=2*i.val+1 := by
  fin_cases i <;> rfl

theorem parameter_formula (i : Fin 5) (t : ℝ) :
    parameter i t=(2*(i.val:ℝ)+1+t)/10 := by
  unfold parameter Cells.parameter
  rw [data_center]
  push_cast
  ring




theorem height_encl (i : Fin 5) :
    Encl Cells.context (heightCheckpoint i) (heightFunction i) :=
  Cells.height_encl (data i) (checked i)

theorem coefficient_encl (i : Fin 5) (j : Fin 8) :
    Encl Cells.context (coefficientCheckpoint i j) (fun t => (polynomialFunction i t).coeff j.val) :=
  Cells.coefficient_encl (data i) (checked i) j.val j.isLt

theorem height_range (i : Fin 5) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    heightFunction i t ∈ Set.Ioo (5/16:ℝ) (1/3) :=
  Cells.height_range (data i) (checked i) t ht

theorem interior_bridge (i : Fin 5) (t : ℝ) (hq : parameter i t ∈ Set.Ioo (0:ℝ) 1) :
    heightFunction i t=aStar (2*parameter i t-2) ∧
    polynomialFunction i t=Geometry.hermiteH7 (parameter i t)
      (sourceContact (aStar (2*parameter i t-2))) :=
  Cells.interior_bridge (data i) t hq

theorem parameter_on_cell (i : Fin 5) (q : ℝ)
    (hq : q ∈ Set.Icc ((i.val:ℝ)/5) (((i.val:ℝ)+1)/5)) :
    ∃ t ∈ Set.Icc (-1:ℝ) 1, parameter i t=q := by
  refine ⟨10*q-(2*(i.val:ℝ)+1),?_,?_⟩
  · constructor <;> linarith [hq.1,hq.2]
  · rw [parameter_formula]; ring














#print axioms height_encl
#print axioms coefficient_encl
#print axioms interior_bridge

end ThomsonNegative.Compact.Target.ScalarCells
end
end
