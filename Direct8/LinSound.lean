import ThomsonCompact.Packed.Comp
import Direct8.Kernel


/-!
# Soundness of the fused linear combination `lin`

`lin c qs As` encloses `∑ σᵢ fᵢ` if `Aᵢ` encloses `fᵢ` and `σᵢ` is within one unit `2^-S` of `±qᵢ 2^-S`.
The proof follows `smul_sound`: the accumulator holds the exact combination at the scale `2^-2S`, and the single
rounding at the end is the rounding of `smul` (`round_signed`, `round_abs`).
-/

set_option autoImplicit false

namespace Direct8
open ThomsonCompact.Packed

variable {N S B W : ℕ}

theorem linGoR_eq (c : Ctx) : ∀ (qs : List Sc) (As : List TM) (a : Acc), linGoR c qs As a = linGo c qs As a
  | [], As, a => by cases As <;> rfl
  | _ :: _, [], _ => rfl
  | s :: qs, A :: As, a => by
    show linGoR c qs As (accStep c a s.1 s.2 A) = linGo c qs As (accStep c a s.1 s.2 A)
    exact linGoR_eq c qs As _

/-- The error of one term at the scale `2^-2S`. -/
theorem term_err {D σ f P s0 q sA eA : ℝ} (hD : 0 < D) (hF : |f - P / D| ≤ eA / D) (hP : |P| ≤ sA)
    (hs0 : |s0| = q) (hσ : |σ - s0 / D| ≤ 1 / D) (heA : 0 ≤ eA) :
    |σ * f - s0 * P / (D * D)| ≤ (q * eA + (sA + eA)) / (D * D) := by
  have hq0 : 0 ≤ q := hs0 ▸ abs_nonneg s0
  have hsA : 0 ≤ sA := (abs_nonneg P).trans hP
  have hσa : |σ| ≤ q / D + 1 / D := by
    have h1 : |s0 / D| = q / D := by rw [abs_div, hs0, abs_of_pos hD]
    calc |σ| = |s0 / D + (σ - s0 / D)| := by ring_nf
      _ ≤ |s0 / D| + |σ - s0 / D| := abs_add_le _ _
      _ ≤ q / D + 1 / D := by rw [h1]; linarith
  have key : σ * f - s0 * P / (D * D) = σ * (f - P / D) + (σ - s0 / D) * (P / D) := by
    field_simp
    ring
  have b1 : |σ * (f - P / D)| ≤ (q / D + 1 / D) * (eA / D) := by
    rw [abs_mul]
    exact mul_le_mul hσa hF (abs_nonneg _) ((abs_nonneg σ).trans hσa)
  have b2 : |(σ - s0 / D) * (P / D)| ≤ 1 / D * (sA / D) := by
    rw [abs_mul, abs_div, abs_of_pos hD]
    exact mul_le_mul hσ (div_le_div_of_nonneg_right hP hD.le) (by positivity) (by positivity)
  rw [key]
  calc |σ * (f - P / D) + (σ - s0 / D) * (P / D)|
      ≤ |σ * (f - P / D)| + |(σ - s0 / D) * (P / D)| := abs_add_le _ _
    _ ≤ (q / D + 1 / D) * (eA / D) + 1 / D * (sA / D) := add_le_add b1 b2
    _ = (q * eA + (sA + eA)) / (D * D) := by
      field_simp
      ring

/-- The invariant of the accumulator: the exact combination `z` at the scale `2^-2S` with the magnitude bounds
`γ`, and the function `F`. -/
structure AccInv (N S B W : ℕ) (a : Acc) (z : List ℤ) (γ : List ℕ) (F : ℝ → ℝ) : Prop where
  lz : z.length = N + 1
  lγ : γ.length = N + 1
  dom : Dom z γ
  hss : γ.sum = a.ss
  haa : a.aa = Nat.ofDigits (2 ^ W) γ
  hv : ((a.vp : ℤ) - a.vn) % 2 ^ (W * (2 * N + 1)) = horner (2 ^ W : ℤ) z % 2 ^ (W * (2 * N + 1))
  hF : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |F t - evalZ z t / (2 ^ S * 2 ^ S)| ≤ (a.ee : ℝ) / (2 ^ S * 2 ^ S)

theorem AccInv.init : AccInv N S B W ⟨0, 0, 0, 0, 0, true⟩ (List.replicate (N + 1) 0) (List.replicate (N + 1) 0)
    (fun _ => 0) where
  lz := by simp
  lγ := by simp
  dom := by
    intro k
    have h1 : (List.replicate (N + 1) (0 : ℤ)).getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
    have h2 : (List.replicate (N + 1) (0 : ℕ)).getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
    rw [h1, h2]; simp
  hss := by simp
  haa := by
    show (0 : ℕ) = _
    induction N + 1 with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, ← ih]; simp
  hv := by
    rw [horner_replicate_zero]
    simp
  hF := by
    intro t _
    have h : evalZ (List.replicate (N + 1) 0) t = 0 := by
      simp only [evalZ, List.map_replicate, Int.cast_zero]
      exact horner_replicate_zero t (N + 1)
    simp [h]

/-- One term. -/
theorem AccInv.step (hg : Good N S B W) {a : Acc} {z : List ℤ} {γ : List ℕ} {F : ℝ → ℝ}
    (h : AccInv N S B W a z γ F) (ng : Bool) (q : ℕ) {A : TM} {f : ℝ → ℝ} (hA : Encl (mkCtx N S B W) A f)
    (σ : ℝ) (hσ : |σ - (if ng then -(q : ℝ) else q) / 2 ^ S| ≤ 1 / 2 ^ S) :
    ∃ z' γ', AccInv N S B W (accStep (mkCtx N S B W) a ng q A) z' γ' (fun t => F t + σ * f t) := by
  obtain ⟨cs, al, hR, hf⟩ := hA
  have hlcs : cs.length = N + 1 := hR.lcs
  have hlal : al.length = N + 1 := hR.lal
  set s0 : ℤ := if ng then -(q : ℤ) else q with hs0
  have hs0abs : |s0| ≤ (q : ℤ) := by
    rw [hs0]
    split_ifs <;> simp
  refine ⟨addL z (scaleL s0 cs), addL γ (scaleL q al), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [length_addL, h.lz, length_scaleL, hlcs]; simp
  · rw [length_addL, h.lγ, length_scaleL, hlal]; simp
  · exact h.dom.addL (hR.dom.scaleL (x := s0) (y := q) hs0abs)
  · show _ = a.ss + q * A.s
    rw [sum_addL_nat, sum_scaleL_nat, h.hss, hR.hs]
  · show a.aa + A.a * q = _
    rw [ofDigits_addL, ofDigits_scaleL, h.haa, hR.ha]
    simp only [mk_W]
    ring
  · have hv := hR.hv
    simp only [mk_W, mk_K] at hv
    have hAv : ((A.v : ℤ)) ≡ horner (2 ^ W : ℤ) cs [ZMOD 2 ^ (W * (2 * N + 1))] := by
      show (A.v : ℤ) % _ = _ % _
      rw [hv, Int.emod_emod_of_dvd _ (dvd_refl _)]
    have hacc : ((a.vp : ℤ) - a.vn) ≡ horner (2 ^ W : ℤ) z [ZMOD 2 ^ (W * (2 * N + 1))] := h.hv
    rw [horner_addL, horner_scaleL]
    show (((accStep (mkCtx N S B W) a ng q A).vp : ℤ) - (accStep (mkCtx N S B W) a ng q A).vn) ≡ _ [ZMOD _]
    cases ng
    · have e1 : (((accStep (mkCtx N S B W) a false q A).vp : ℤ) - (accStep (mkCtx N S B W) a false q A).vn)
          = ((a.vp : ℤ) - a.vn) + q * A.v := by
        show (((a.vp + A.v * q : ℕ) : ℤ)) - a.vn = _
        push_cast
        ring
      rw [e1, hs0]
      simp only [Bool.false_eq_true, if_false]
      exact hacc.add (hAv.mul_left _)
    · have e1 : (((accStep (mkCtx N S B W) a true q A).vp : ℤ) - (accStep (mkCtx N S B W) a true q A).vn)
          = ((a.vp : ℤ) - a.vn) + -(q : ℤ) * A.v := by
        show ((a.vp : ℤ)) - ((a.vn + A.v * q : ℕ) : ℤ) = _
        push_cast
        ring
      rw [e1, hs0]
      simp only [if_true]
      exact hacc.add (hAv.mul_left _)
  · intro t ht
    have hta : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    have hD : (0 : ℝ) < 2 ^ S := by positivity
    have h1 := h.hF t ht
    have h2 := hf t ht
    simp only [mk_S] at h2
    have hP := abs_evalZ_le_s hR t hta
    have hs0r : |((s0 : ℤ) : ℝ)| = (q : ℝ) := by
      rw [hs0]
      split_ifs <;> simp
    have hσ' : |σ - ((s0 : ℤ) : ℝ) / 2 ^ S| ≤ 1 / 2 ^ S := by
      rw [hs0]
      split_ifs with hng
      · simpa [hng] using hσ
      · simpa [hng] using hσ
    have h3 := term_err hD h2 hP hs0r hσ' (by positivity)
    show |F t + σ * f t - evalZ (addL z (scaleL s0 cs)) t / (2 ^ S * 2 ^ S)|
      ≤ ((a.ee + (q * A.e + (A.s + A.e)) : ℕ) : ℝ) / (2 ^ S * 2 ^ S)
    rw [evalZ_addL, evalZ_scaleL]
    push_cast
    calc |F t + σ * f t - (evalZ z t + (s0 : ℝ) * evalZ cs t) / (2 ^ S * 2 ^ S)|
        = |(F t - evalZ z t / (2 ^ S * 2 ^ S)) + (σ * f t - (s0 : ℝ) * evalZ cs t / (2 ^ S * 2 ^ S))| := by ring_nf
      _ ≤ |F t - evalZ z t / (2 ^ S * 2 ^ S)| + |σ * f t - (s0 : ℝ) * evalZ cs t / (2 ^ S * 2 ^ S)| := abs_add_le _ _
      _ ≤ (a.ee : ℝ) / (2 ^ S * 2 ^ S) + ((q : ℝ) * A.e + ((A.s : ℝ) + A.e)) / (2 ^ S * 2 ^ S) := add_le_add h1 h3
      _ = ((a.ee : ℝ) + ((q : ℝ) * A.e + ((A.s : ℝ) + A.e))) / (2 ^ S * 2 ^ S) := by ring

/-- The rounding at the end. -/
theorem linFin_sound (hg : Good N S B W) {a : Acc} {z : List ℤ} {γ : List ℕ} {F : ℝ → ℝ}
    (h : AccInv N S B W a z γ F) (hok : (linFin (mkCtx N S B W) a).ok = true) :
    Encl (mkCtx N S B W) (linFin (mkCtx N S B W) a) F := by
  have hW1 := hg.W1
  have hokE : (linFin (mkCtx N S B W) a).ok =
      (a.ok && Nat.blt a.ss (2 ^ (2 * B)) && Nat.blt (linFin (mkCtx N S B W) a).s (2 ^ B)) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨⟨_, hss⟩, hs⟩ := hok
  have hlz := h.lz
  have hlγ := h.lγ
  set zz := z ++ List.replicate N 0 with hzz
  have hzlen : zz.length = 2 * N + 1 := by
    rw [hzz, List.length_append, hlz, List.length_replicate]; omega
  have hγsum : γ.sum < 2 ^ (2 * B) := h.hss ▸ hss
  have hγb : ∀ d ∈ γ, d < 2 ^ (2 * B) := fun d hd => (mem_le_sum hd).trans_lt hγsum
  have hzb : ∀ x ∈ zz, |x| < 2 ^ (2 * B) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have h1 := h.dom.abs_le_sum hx
      have h2 : ((γ.sum : ℕ) : ℤ) < 2 ^ (2 * B) := by exact_mod_cast hγsum
      linarith
    · rw [List.eq_of_mem_replicate hx]; simp
  set V := a.vp + (2 ^ (W * (2 * N + 1)) - (a.vn &&& (2 ^ (W * (2 * N + 1)) - 1))) with hV
  have hVmod : (V : ℤ) % 2 ^ (W * (2 * N + 1)) = horner (2 ^ W : ℤ) zz % 2 ^ (W * (2 * N + 1)) := by
    rw [hzz, horner_append_zeros, ← h.hv]
    have hle : a.vn &&& (2 ^ (W * (2 * N + 1)) - 1) ≤ 2 ^ (W * (2 * N + 1)) := by
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le
    rw [hV, Nat.cast_add, Nat.cast_sub hle, toZ_mod_mask]
    push_cast
    show ((a.vp : ℤ) + (2 ^ (W * (2 * N + 1)) - (a.vn : ℤ) % 2 ^ (W * (2 * N + 1))))
      ≡ (a.vp : ℤ) - a.vn [ZMOD 2 ^ (W * (2 * N + 1))]
    rw [Int.modEq_iff_dvd]
    refine ⟨-(1 + (a.vn : ℤ) / 2 ^ (W * (2 * N + 1))), ?_⟩
    have h3 := Int.emod_add_mul_ediv (a.vn : ℤ) (2 ^ (W * (2 * N + 1)))
    have e : (2 : ℤ) ^ (W * (2 * N + 1)) * -(1 + (a.vn : ℤ) / 2 ^ (W * (2 * N + 1)))
        = -2 ^ (W * (2 * N + 1)) - 2 ^ (W * (2 * N + 1)) * ((a.vn : ℤ) / 2 ^ (W * (2 * N + 1))) := by ring
    rw [e]
    linarith
  have hv := round_signed hg zz hzlen hzb V hVmod
  rw [hzz, take_append_left z _ (N + 1) hlz] at hv
  set csR := z.map (fun x => x / 2 ^ S) with hcsR
  have ha := round_abs hg γ hlγ hγb
  set alR := γ.map (fun g => (g + (2 ^ S - 1)) / 2 ^ S) with halR
  have hsumR : alR.sum ≤ γ.sum := sum_map_ceil_le S γ
  have hmodR : Nat.ofDigits (2 ^ W) alR % (2 ^ W - 1) = alR.sum :=
    ofDigits_mod_pred (by have := hg.BW; omega) alR (by have := hg.pow_lt; omega)
  have haR : (linFin (mkCtx N S B W) a).a = Nat.ofDigits (2 ^ W) alR := by
    show ((a.aa + (mkCtx N S B W).ceilAdd) &&& (mkCtx N S B W).rmask) >>> (mkCtx N S B W).S = _
    rw [h.haa]; exact ha
  have hsR : (linFin (mkCtx N S B W) a).s = alR.sum := by
    show (linFin (mkCtx N S B W) a).a % (mkCtx N S B W).modW = _
    rw [haR, mk_modW, hmodR]
  have hdomR : Dom csR alR := by
    have := dom_round S h.dom (N + 1)
    rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this
  refine ⟨csR, alR, ⟨?_, ?_, hv, haR, hdomR, hsR, hsR ▸ hs⟩, ?_⟩
  · rw [hcsR, List.length_map, hlz]; rfl
  · rw [halR, List.length_map, hlγ]; rfl
  · intro t ht
    have hta : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    have hD : (0 : ℝ) < 2 ^ S := by positivity
    have hDD : (0 : ℝ) < 2 ^ S * 2 ^ S := by positivity
    have h1 := h.hF t ht
    have hround := eval_round S t hta z
    rw [hlz] at hround
    have hcd := le_cdiv S a.ee
    push_cast at hround
    show |F t - evalZ csR t / 2 ^ S| ≤ ((cdiv S a.ee + (N + 1) : ℕ) : ℝ) / 2 ^ S
    push_cast
    have h2 : |evalZ z t / (2 ^ S * 2 ^ S) - evalZ csR t / 2 ^ S| ≤ ((N : ℝ) + 1) / 2 ^ S := by
      have e : evalZ z t / (2 ^ S * 2 ^ S) - evalZ csR t / 2 ^ S
          = (evalZ z t - 2 ^ S * evalZ csR t) / (2 ^ S * 2 ^ S) := by
        field_simp
      rw [e, abs_div, abs_of_pos hDD, div_le_div_iff₀ hDD hD]
      nlinarith [abs_nonneg (evalZ z t - 2 ^ S * evalZ csR t)]
    calc |F t - evalZ csR t / 2 ^ S|
        = |(F t - evalZ z t / (2 ^ S * 2 ^ S)) + (evalZ z t / (2 ^ S * 2 ^ S) - evalZ csR t / 2 ^ S)| := by ring_nf
      _ ≤ |F t - evalZ z t / (2 ^ S * 2 ^ S)| + |evalZ z t / (2 ^ S * 2 ^ S) - evalZ csR t / 2 ^ S| := abs_add_le _ _
      _ ≤ (a.ee : ℝ) / (2 ^ S * 2 ^ S) + ((N : ℝ) + 1) / 2 ^ S := add_le_add h1 h2
      _ = ((a.ee : ℝ) / 2 ^ S + ((N : ℝ) + 1)) / 2 ^ S := by
        field_simp
      _ ≤ ((cdiv S a.ee : ℝ) + ((N : ℝ) + 1)) / 2 ^ S := by
        apply div_le_div_of_nonneg_right _ hD.le
        linarith

/-- The terms of a combination with their meaning: scalar, model, real scalar, function. -/
abbrev Term := Sc × TM × ℝ × (ℝ → ℝ)

/-- A term is valid: the real scalar is within one unit of the scalar, and the model encloses the function. -/
def Term.Valid (N S B W : ℕ) (t : Term) : Prop :=
  |t.2.2.1 - (if t.1.1 then -(t.1.2 : ℝ) else t.1.2) / 2 ^ S| ≤ 1 / 2 ^ S ∧ Encl (mkCtx N S B W) t.2.1 t.2.2.2

theorem linGo_inv (hg : Good N S B W) : ∀ (ts : List Term), (∀ t ∈ ts, t.Valid N S B W) →
    ∀ (a : Acc) (z : List ℤ) (γ : List ℕ) (F : ℝ → ℝ), AccInv N S B W a z γ F →
      ∃ z' γ', AccInv N S B W (linGo (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1)) a) z' γ'
        (fun x => F x + (ts.map (fun t => t.2.2.1 * t.2.2.2 x)).sum)
  | [], _, a, z, γ, F, h => ⟨z, γ, by simpa [linGo] using h⟩
  | t :: ts, hts, a, z, γ, F, h => by
    obtain ⟨z1, γ1, h1⟩ := h.step hg t.1.1 t.1.2 (hts t (by simp)).2 t.2.2.1 (hts t (by simp)).1
    obtain ⟨z2, γ2, h2⟩ := linGo_inv hg ts (fun u hu => hts u (by simp [hu])) _ z1 γ1 _ h1
    refine ⟨z2, γ2, ?_⟩
    have e : (fun x => F x + ((t :: ts).map (fun t => t.2.2.1 * t.2.2.2 x)).sum)
        = (fun x => F x + t.2.2.1 * t.2.2.2 x + (ts.map (fun t => t.2.2.1 * t.2.2.2 x)).sum) := by
      funext x
      simp [add_assoc]
    rw [e]
    exact h2

/-- **Soundness of `lin`.** -/
theorem lin_sound (hg : Good N S B W) (ts : List Term) (hts : ∀ t ∈ ts, t.Valid N S B W)
    (hok : (lin (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1))).ok = true) :
    Encl (mkCtx N S B W) (lin (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1)))
      (fun x => (ts.map (fun t => t.2.2.1 * t.2.2.2 x)).sum) := by
  obtain ⟨z, γ, h⟩ := linGo_inv hg ts hts _ _ _ _ AccInv.init
  have e : lin (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1))
      = linFin (mkCtx N S B W) (linGo (mkCtx N S B W) (ts.map (·.1)) (ts.map (·.2.1)) ⟨0, 0, 0, 0, 0, true⟩) := by
    show linFin _ (linGoR _ _ _ _) = _
    rw [linGoR_eq]
  rw [e] at hok ⊢
  exact (linFin_sound hg h hok).congr (fun x _ => by simp)

end Direct8
