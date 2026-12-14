import AllS.Units.N_GI.N_variance_sharp.All
import AllS.Units.N_GI.N_variance_sharp.All1
import AllS.Units.N_GI.N_disphenoid.All
import MathPart
import Blueprint.All
import ThomsonCompact.Packed.Transc
import ThomsonCompact.Target.Core
import AllS.Units.N_GI.N_cube_k4_noE.All
import AllS.Units.N_GI.N_matching_delete.All
import AllS.Units.N_FI.N_newton_hermite.All
import AllS.Units.N_GI.N_contact_taylor.All
import ThomsonCompact.Target.Lift
import AllS.Units.N_FI.N_exclude_six.All
import AllS.Units.N_FI.N_quotient.All
import AllS.Units.N_FI.N_gram_map.All
import AllS.Units.N_FI.N_generic_moments.All
import Direct8.V2.Layout
import Direct8.V2.Runs
import AllS.Units.N_F.All
import Direct8.V2.LayoutTab
import Direct8.V2.TagLists

/-! Amalgamation (`tools/pilot/merge.py`) of 13 modules, in this order:
  ThomsonCompact.TailC.TailRange
  ThomsonCompact.Main.Bridge
  ThomsonCompact.Target.Psi
  ThomsonCompact.Target.Table
  AllS.Units.N_AI.N_scalar_models.HermiteAffineDataSupport
  AllS.Units.N_AI.N_scalar_models.BalancedPotentialSupport
  ThomsonCompact.Target.Sound
  Direct8.V2.Math
  Direct8.V2.Eval
  Direct8.V2.Real
  Direct8.V2.Feat
  Direct8.V2.LayoutLit
  Direct8.V2.ChebA
-/

-- ===================== ThomsonCompact.TailC.TailRange =====================
section


/-!
# TailC: the tail range from the compact certificates (workstream TC1)

Drop-in replacement of `Blueprint.Thomson.Tail.Implementation.tail_range_assemble` (old `N_tail_range.N_assemble`):
the same generic assembly `tail_range_of_tensor_certificates`, with the compact
`Boundary.boundary_sos_infeasible_compact` and `Centered.centered_quadratic_bound_four_compact` in place of the old
`boundary_sos_infeasible` and `centered_quadratic_bound_four`. The old `N_AI/N_boundary_arithmetic` products and the
136 `N_centered_quadratic.N_qentry_*` entry proofs are no longer imported (closure 9.150 GB → 0.875 GB of old oleans;
`TailC/PLAN.md`). The signed-mean and variance certificates are still the old ones (0.107 GB).
-/

namespace ThomsonCompact.TailC
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation

theorem tail_range_compact : TailRangeSpec :=
  tail_range_of_tensor_certificates Boundary.boundary_sos_infeasible_compact
    (fun q _ => Centered.centered_quadratic_bound_four_compact q) mean_cubic_absorption variance_cubic_absorption

#print axioms tail_range_compact

end ThomsonCompact.TailC

end

-- ===================== ThomsonCompact.Main.Bridge =====================
section


/-!
# Final bridge to the `Showcase.lean` target

The definitions in namespace `ThomsonCompact.Statement` below are copied verbatim from `Showcase.lean` (the target
file; there they live in namespace `Thomson`). The theorem `ThomsonCompact.Statement.all_s_of_cells` derives the exact
statement of `all_s_global_optimality` from the 30 finite cell
specifications, using the proven stationary root (`Blueprint.root_spec`), the proven cover (`Blueprint.finite_of_cells`)
and the proven tail s ≥ 97 (`ThomsonCompact.TailC.tail_range_compact`: the same `TailRangeSpec`, with the boundary SOS
and centered-quadratic certificates re-proved compactly). The final module only has to supply the 30 cells.
The `Blueprint.Thomson` definitions are byte-identical copies, so the two vocabularies agree by unfolding.
-/

noncomputable section
open Real
open scoped BigOperators

namespace ThomsonCompact.Statement

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Eight distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 8 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The energy `E_s`, summed over the 28 unordered pairs; `s = 0` is logarithmic.
For real exponents, `d ^ t` denotes the real power `Real.rpow d t`. -/
def E (s : ℝ) (Y : Fin 8 → Point) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
    if s = 0 then -log ‖Y i - Y j‖ else ‖Y i - Y j‖ ^ (-s)

/-- Congruence up to an orthogonal transformation and a permutation of the labels. -/
def Congruent (Y Z : Fin 8 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 8)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` attains the global minimum, and equality occurs exactly at its congruent copies. -/
def IsUniqueMinimizer (s : ℝ) (Z : Fin 8 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E s Z ≤ E s Y ∧ (E s Y = E s Z ↔ Congruent Y Z)

/-! ## The square antiprism and its optimal height -/

/-- `X(a)` consists of two squares at heights `±√a`, with relative rotation `π/4`.
Here `!₂[x, y, z]` is the Euclidean vector with coordinates `(x,y,z)`. -/
def X (a : ℝ) : Fin 8 → Point :=
  let r := √(1 - a)
  let h := √a
  let d := r / √2
  ![!₂[r, 0, h], !₂[0, r, h], !₂[-r, 0, h], !₂[0, -r, h],
    !₂[d, d, -h], !₂[-d, d, -h], !₂[-d, -d, -h], !₂[d, -d, -h]]

/-- The four squared distances in `X(a)`. -/
def dA (a : ℝ) : ℝ := 2 * (1 - a)
def dB (a : ℝ) : ℝ := 4 * (1 - a)
def dC (a : ℝ) : ℝ := 2 - √2 + (2 + √2) * a
def dD (a : ℝ) : ℝ := 2 + √2 + (2 - √2) * a

/-- The stationarity equation from the paper; `a` is the squared height. -/
def F (s a : ℝ) : ℝ :=
  let q := 1 + s / 2
  16 * dA a ^ (-q) + 16 * dB a ^ (-q)
    - 8 * (2 + √2) * dC a ^ (-q) - 8 * (2 - √2) * dD a ^ (-q)

/-- The all-exponent statement of `Showcase.lean` from the 30 finite cells (everything else is already proven). -/
theorem all_s_of_cells (hc : ∀ i : Fin 30, Blueprint.CellSpec i) :
    ∃ a : ℝ → ℝ,
      (∀ s ≥ (0 : ℝ), a s ∈ Set.Ioo 0 1 ∧
        ∀ b ∈ Set.Ioo (0 : ℝ) 1, F s b = 0 ↔ b = a s) ∧
      a 0 = (2 * √58 - 13) / 7 ∧
      ∀ s ≥ (0 : ℝ), IsUniqueMinimizer s (X (a s)) :=
  Blueprint.assemble Blueprint.root_spec (Blueprint.finite_of_cells hc)
    ThomsonCompact.TailC.tail_range_compact

end ThomsonCompact.Statement

#print axioms ThomsonCompact.Statement.all_s_of_cells
end
end

-- ===================== ThomsonCompact.Target.Psi =====================
section


/-!
# `Ψ(z) = (e^z - 1)/z` on packed TMs, and the node values `phi`, `E = d^(-s/2)`
-/

namespace ThomsonCompact.Target
open ThomsonCompact.Packed Finset

variable {N S B W : ℕ}

/-- `Ψ(z) = (e^z - 1)/z`, `Ψ(0) = 1` (entire) -/
noncomputable def Psi (z : ℝ) : ℝ := if z = 0 then 1 else (Real.exp z - 1) / z

theorem exp_eq_Psi (z : ℝ) : Real.exp z = 1 + z * Psi z := by
  unfold Psi
  split_ifs with h
  · subst h; simp
  · field_simp; ring

theorem Psi_two_mul (w : ℝ) : Psi (2 * w) = Psi w * (1 + w * Psi w / 2) := by
  by_cases hw : w = 0
  · subst hw; simp [Psi]
  · have h2 : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw
    have e2 : Real.exp (2 * w) = Real.exp w * Real.exp w := by rw [← Real.exp_add]; ring_nf
    unfold Psi
    rw [if_neg h2, if_neg hw, e2]
    field_simp
    ring

theorem sum_range_succ_div_factorial (x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) =
      1 + x * ∑ k ∈ Finset.range n, x ^ k / ((k + 1).factorial : ℝ) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

/-- the series remainder of `Ψ` -/
theorem Psi_series_bound {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    |Psi x - ∑ k ∈ Finset.range n, x ^ k / ((k + 1).factorial : ℝ)| ≤
      |x| ^ n * (((n + 2 : ℕ) : ℝ) / ((n + 1).factorial * (n + 1 : ℕ))) := by
  by_cases h0 : x = 0
  · subst h0
    have : ∑ k ∈ Finset.range n, (0 : ℝ) ^ k / ((k + 1).factorial : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [zero_pow hb]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    rw [this]
    simp [Psi, zero_pow (Nat.pos_iff_ne_zero.mp hn)]
  · have hb := Real.exp_bound hx (Nat.succ_pos n)
    rw [sum_range_succ_div_factorial] at hb
    have hxa : 0 < |x| := abs_pos.mpr h0
    have e : Psi x - ∑ k ∈ Finset.range n, x ^ k / ((k + 1).factorial : ℝ) =
        (Real.exp x - (1 + x * ∑ k ∈ Finset.range n, x ^ k / ((k + 1).factorial : ℝ))) / x := by
      unfold Psi
      rw [if_neg h0]
      field_simp
      ring
    rw [e, abs_div, div_le_iff₀ hxa]
    calc |Real.exp x - (1 + x * ∑ k ∈ Finset.range n, x ^ k / ((k + 1).factorial : ℝ))|
        ≤ |x| ^ (n + 1) * ((n + 1).succ / ((n + 1).factorial * (n + 1 : ℕ))) := hb
      _ = |x| ^ n * (((n + 2 : ℕ) : ℝ) / ((n + 1).factorial * (n + 1 : ℕ))) * |x| := by
          rw [pow_succ]; push_cast; ring

theorem evalQ_psiCoeffs (n : ℕ) (x : ℝ) :
    evalQ (psiCoeffs n) x = ∑ i ∈ Finset.range n, x ^ i / ((i + 1).factorial : ℝ) := by
  rw [psiCoeffs, evalQ_map_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [qval, Bool.false_eq_true, if_false, fact_eq, Nat.cast_one]
  ring

/-! ## Packed `Ψ` -/

theorem psiSeries_ok_arg {c : Ctx} {n : ℕ} {G0 : TM} (h : (psiSeries c n G0).ok = true) : G0.ok = true := by
  have e : (psiSeries c n G0).ok = ((hornerQ c (refresh c G0) (psiCoeffs n)).ok && G0.ok &&
      Nat.ble (Nat.add (refresh c G0).s (refresh c G0).e) c.twoS && Nat.blt 0 n) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

theorem psiSeries_sound (hg : Good N S B W) {G0 : TM} {g : ℝ → ℝ} (hG : Encl (mkCtx N S B W) G0 g) (n : ℕ)
    (hok : (psiSeries (mkCtx N S B W) n G0).ok = true) :
    Encl (mkCtx N S B W) (psiSeries (mkCtx N S B W) n G0) (fun t => Psi (g t)) := by
  have hG' := refresh_sound hg hG
  have hokE : (psiSeries (mkCtx N S B W) n G0).ok =
      ((hornerQ (mkCtx N S B W) (refresh (mkCtx N S B W) G0) (psiCoeffs n)).ok && G0.ok &&
        Nat.ble ((refresh (mkCtx N S B W) G0).s + (refresh (mkCtx N S B W) G0).e) (2 ^ S) &&
        Nat.blt 0 n) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨hP, _⟩, hr⟩, hn⟩ := hok
  have hPE := hornerQ_sound hg hG' (psiCoeffs n) hP
  set G := refresh (mkCtx N S B W) G0 with hGdef
  set r := G.s + G.e with hrdef
  have hfact : 0 < fact (n + 1) := by rw [fact_eq]; exact Nat.factorial_pos _
  have hD : 0 < (2 ^ S) ^ (n - 1) * fact (n + 1) * (n + 1) := by positivity
  have h2S : (0 : ℝ) < 2 ^ S := by positivity
  have hrem : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Psi (g t) - evalQ (psiCoeffs n) (g t)| ≤
      ((((r ^ n * (n + 2)) + ((2 ^ S) ^ (n - 1) * fact (n + 1) * (n + 1) - 1)) /
        ((2 ^ S) ^ (n - 1) * fact (n + 1) * (n + 1)) : ℕ) : ℝ) / 2 ^ (mkCtx N S B W).S := by
    intro t ht
    have hx : |g t| ≤ (r : ℝ) / 2 ^ S := range_sound hG' t ht
    have hr1 : (r : ℝ) / 2 ^ S ≤ 1 := by rw [div_le_one h2S]; exact_mod_cast hr
    have hb := Psi_series_bound (hx.trans hr1) hn
    rw [evalQ_psiCoeffs]
    refine hb.trans ?_
    have hpow : |g t| ^ n ≤ ((r : ℝ) / 2 ^ S) ^ n := pow_le_pow_left₀ (abs_nonneg _) hx n
    have hceil := le_ceil_div (r ^ n * (n + 2)) ((2 ^ S) ^ (n - 1) * fact (n + 1) * (n + 1)) hD
    have hpowS : ((2 : ℝ) ^ S) ^ n = ((2 : ℝ) ^ S) ^ (n - 1) * 2 ^ S := by
      rw [← pow_succ]; congr 1; omega
    have hf : (0 : ℝ) < ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      have := Nat.factorial_pos (n + 1)
      positivity
    calc |g t| ^ n * (((n + 2 : ℕ) : ℝ) / ((n + 1).factorial * (n + 1 : ℕ)))
        ≤ ((r : ℝ) / 2 ^ S) ^ n * (((n + 2 : ℕ) : ℝ) / ((n + 1).factorial * (n + 1 : ℕ))) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (((r ^ n * (n + 2) : ℕ) : ℝ) / (((2 ^ S) ^ (n - 1) * fact (n + 1) * (n + 1) : ℕ) : ℝ)) / 2 ^ S := by
          rw [fact_eq, div_pow, hpowS]
          push_cast
          field_simp
      _ ≤ _ := by
          simp only [mk_S]
          exact div_le_div_of_nonneg_right hceil h2S.le
  have hw := widen_sound _ hPE hrem
  exact hw.of_fields rfl rfl rfl rfl

theorem psiDouble_ok_arg {c : Ctx} : ∀ (k : ℕ) {w P : TM}, (psiDouble c k w P).ok = true → P.ok = true
  | 0, _, _, h => h
  | k + 1, w, P, h => by
    have h1 := psiDouble_ok_arg k h
    have h2 : (mul c P (addC c false c.twoS 0 (smul c false (Nat.pow 2 (Nat.sub c.S 1)) 0 (mul c w P)))).ok = true := h1
    exact (mul_ok h2).1

theorem psiDouble_sound (hg : Good N S B W) (hS : 1 ≤ S) :
    ∀ (k : ℕ) {w P : TM} {fw : ℝ → ℝ}, (w.ok = true → Encl (mkCtx N S B W) w fw) →
      Encl (mkCtx N S B W) P (fun t => Psi (fw t)) → (psiDouble (mkCtx N S B W) k w P).ok = true →
      Encl (mkCtx N S B W) (psiDouble (mkCtx N S B W) k w P) (fun t => Psi (2 ^ k * fw t))
  | 0, w, P, fw, _, hP, _ => hP.congr (fun t _ => by simp)
  | k + 1, w, P, fw, hw, hP, hok => by
    have hok' : (psiDouble (mkCtx N S B W) k (add (mkCtx N S B W) w w)
        (refresh (mkCtx N S B W) (mul (mkCtx N S B W) P (addC (mkCtx N S B W) false (mkCtx N S B W).twoS 0
          (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 (mul (mkCtx N S B W) w P)))))).ok = true := hok
    have hP'ok := psiDouble_ok_arg k hok'
    have hm : (mul (mkCtx N S B W) P (addC (mkCtx N S B W) false (mkCtx N S B W).twoS 0
        (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 (mul (mkCtx N S B W) w P)))).ok = true := hP'ok
    have hA : (addC (mkCtx N S B W) false (mkCtx N S B W).twoS 0
        (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 (mul (mkCtx N S B W) w P))).ok = true := (mul_ok hm).2
    have hSm : (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 (mul (mkCtx N S B W) w P)).ok = true := addC_ok hA
    have hwP : (mul (mkCtx N S B W) w P).ok = true := smul_ok hSm
    have hwE := hw (mul_ok hwP).1
    have e1 := mul_sound hg hwE hP hwP
    have e2 := smul_sound hg e1 false (2 ^ (S - 1)) 0 (1 / 2)
      (by simp only [Bool.false_eq_true, if_false, half_eq hS, sub_self, abs_zero]; positivity) hSm
    have e3 := addC_sound e2 false (2 ^ S) 0 1 (by simp) hA hg
    have e4 := refresh_sound hg (mul_sound hg hP e3 hm)
    have hP2 : Encl (mkCtx N S B W) (refresh (mkCtx N S B W) (mul (mkCtx N S B W) P
        (addC (mkCtx N S B W) false (mkCtx N S B W).twoS 0 (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0
          (mul (mkCtx N S B W) w P))))) (fun t => Psi (2 * fw t)) :=
      e4.congr (fun t _ => by rw [Psi_two_mul]; ring)
    have hw2 : (add (mkCtx N S B W) w w).ok = true → Encl (mkCtx N S B W) (add (mkCtx N S B W) w w) (fun t => 2 * fw t) :=
      fun h => (add_sound hwE hwE h).congr (fun t _ => by ring)
    have IH := psiDouble_sound hg hS k hw2 hP2 hok'
    exact IH.congr (fun t _ => by rw [pow_succ]; ring_nf)

theorem psiTM_sound (hg : Good N S B W) {Z : TM} {z : ℝ → ℝ} (hZ : Encl (mkCtx N S B W) Z z) (n j : ℕ)
    (hok : (psiTM (mkCtx N S B W) n j Z).ok = true) :
    Encl (mkCtx N S B W) (psiTM (mkCtx N S B W) n j Z) (fun t => Psi (z t)) := by
  have hokE : (psiTM (mkCtx N S B W) n j Z).ok = ((psiDouble (mkCtx N S B W) j
      (smul (mkCtx N S B W) false (2 ^ (S - j)) 0 Z)
      (psiSeries (mkCtx N S B W) n (smul (mkCtx N S B W) false (2 ^ (S - j)) 0 Z))).ok &&
      Nat.ble j S && Nat.ble 1 S) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨hR, hjS⟩, hS⟩ := hok
  have hser := psiDouble_ok_arg j hR
  have hw := psiSeries_ok_arg hser
  have hq : (((2 ^ (S - j) : ℕ) : ℝ)) / 2 ^ S = ((2 : ℝ) ^ j)⁻¹ := by
    rw [show (2 : ℝ) ^ S = 2 ^ (S - j) * 2 ^ j by rw [← pow_add, Nat.sub_add_cancel hjS]]
    push_cast
    field_simp
  have hwE := smul_sound hg hZ false (2 ^ (S - j)) 0 ((2 : ℝ) ^ j)⁻¹
    (by simp only [Bool.false_eq_true, if_false, hq, sub_self, abs_zero]; positivity)
  have hP := psiSeries_sound hg (hwE hw) n hser
  have hD := psiDouble_sound hg hS j hwE hP hR
  have hD' : Encl (mkCtx N S B W) (psiTM (mkCtx N S B W) n j Z)
      (fun t => Psi (2 ^ j * (((2 : ℝ) ^ j)⁻¹ * z t))) := hD.of_fields rfl rfl rfl rfl
  refine hD'.congr (fun t _ => ?_)
  congr 1
  field_simp

/-! ## `exp` with refreshed squarings -/

theorem sqIterR_ok {c : Ctx} : ∀ (j : ℕ) (H : TM), (sqIterR c j H).ok = true → H.ok = true
  | 0, _, h => h
  | j + 1, H, h => (mul_ok (show (mul c H H).ok = true from sqIterR_ok j (refresh c (mul c H H)) h)).1

theorem sqIterR_sound (hg : Good N S B W) : ∀ (j : ℕ) {H : TM} {h : ℝ → ℝ}, Encl (mkCtx N S B W) H h →
    (sqIterR (mkCtx N S B W) j H).ok = true →
      Encl (mkCtx N S B W) (sqIterR (mkCtx N S B W) j H) (fun t => h t ^ (2 ^ j))
  | 0, _, _, hH, _ => hH.congr (fun t _ => by simp)
  | j + 1, H, h, hH, hok => by
    have hm : (mul (mkCtx N S B W) H H).ok = true :=
      sqIterR_ok j (refresh (mkCtx N S B W) (mul (mkCtx N S B W) H H)) hok
    have hr := refresh_sound hg (mul_sound hg hH hH hm)
    have ih := sqIterR_sound hg j hr hok
    exact ih.congr (fun t _ => by rw [← sq, ← pow_mul, ← pow_succ'])

theorem expR_sound (hg : Good N S B W) {F : TM} {f : ℝ → ℝ} (hF : Encl (mkCtx N S B W) F f) (n j : ℕ)
    (hok : (expR (mkCtx N S B W) n j F).ok = true) :
    Encl (mkCtx N S B W) (expR (mkCtx N S B W) n j F) (fun t => Real.exp (f t)) := by
  have hokE : (expR (mkCtx N S B W) n j F).ok = ((sqIterR (mkCtx N S B W) j (refresh (mkCtx N S B W)
      (expSeries (mkCtx N S B W) n (smul (mkCtx N S B W) false (2 ^ (S - j)) 0 F)))).ok && Nat.ble j S) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨h1, hjS⟩ := hok
  have hser0 := sqIterR_ok j _ h1
  have hser : (expSeries (mkCtx N S B W) n (smul (mkCtx N S B W) false (2 ^ (S - j)) 0 F)).ok = true := hser0
  have hSm := expSeries_ok_arg hser
  have hq : (((2 ^ (S - j) : ℕ) : ℝ)) / 2 ^ S = ((2 : ℝ) ^ j)⁻¹ := by
    rw [show (2 : ℝ) ^ S = 2 ^ (S - j) * 2 ^ j by rw [← pow_add, Nat.sub_add_cancel hjS]]
    push_cast
    field_simp
  have hG0 := smul_sound hg hF false (2 ^ (S - j)) 0 ((2 : ℝ) ^ j)⁻¹
    (by simp only [Bool.false_eq_true, if_false, hq, sub_self, abs_zero]; positivity) hSm
  have hE := refresh_sound hg (expSeries_sound hg hG0 n hser)
  have hQ := sqIterR_sound hg j hE h1
  have hQ' : Encl (mkCtx N S B W) (expR (mkCtx N S B W) n j F)
      (fun t => Real.exp (((2 : ℝ) ^ j)⁻¹ * f t) ^ (2 ^ j)) := hQ.of_fields rfl rfl rfl rfl
  refine hQ'.congr (fun t _ => ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem expR_ok_arg {c : Ctx} {n j : ℕ} {F : TM} (h : (expR c n j F).ok = true) : F.ok = true := by
  have e : (expR c n j F).ok = ((sqIterR c j (refresh c (expSeries c n (smul c false (Nat.pow 2 (Nat.sub c.S j)) 0 F)))).ok &&
      Nat.ble j c.S) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  have h1 := sqIterR_ok j _ h.1
  have h2 : (expSeries c n (smul c false (Nat.pow 2 (Nat.sub c.S j)) 0 F)).ok = true := h1
  exact smul_ok (expSeries_ok_arg h2)

#print axioms psiTM_sound
#print axioms expR_sound

end ThomsonCompact.Target

end

-- ===================== ThomsonCompact.Target.Table =====================
section


/-!
# Soundness of the packed confluent table and the Newton → monomial conversion

Against the old definitions `confluentTable` (column recursion) and `sourceNewtonHorner`, for abstract nodes
`xs t l` (labels `l < 5`), expanded node sequence `zE t k = xs t (labels k)`, jets `J t k x`.
-/

namespace ThomsonCompact.Target
open ThomsonCompact.Packed Blueprint.Thomson.Finite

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
  lab_lt : ∀ k < labels.length, labels.getD k 0 < 5
  hz : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ k < labels.length, zE t k = xs t (labels.getD k 0)
  inj : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ h l, h < 5 → l < 5 → xs t h = xs t l → h = l
  group : ∀ i j, i < j → j < labels.length → labels.getD i 0 = labels.getD j 0 → j - i < μ (labels.getD i 0)
  mu_pos : ∀ k < labels.length, 0 < μ (labels.getD k 0)
  hV : ∀ l k, l < 5 → k < μ l →
    EOK c ((Vs.getD l []).getD k zeroTM) (fun t => J t k (xs t l) / (k.factorial : ℝ))
  hH : ∀ h l, h < 5 → l < 5 → h ≠ l → EOK c ((Hs.getD h []).getD l zeroTM) (fun t => xs t h - xs t l)
  hG : ∀ h l, h < 5 → l < 5 → h ≠ l → ((Gs.getD h []).getD l zeroTM).ok = true →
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
    (hX : ∀ l < 5, EOK (mkCtx N S B W) (Xs.getD l zeroTM) (fun t => xs t l))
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

end ThomsonCompact.Target

end

-- ===================== AllS.Units.N_AI.N_scalar_models.HermiteAffineDataSupport =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
















































end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_AI.N_scalar_models.BalancedPotentialSupport =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.CAP
open Blueprint.Thomson.Finite

def balancedMultiplier (c s : ℝ) : ℝ :=
  (s/c) * Real.exp (((s-c)/2) * Real.log (3/2))

def balancedShift (c s : ℝ) : ℝ :=
  Real.exp (((s-c)/2) * Real.log (3/2)) / c

def balancedJet (c s : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  balancedMultiplier c s * potentialJet s k t + if k = 0 then balancedShift c s else 0

theorem balancedMultiplier_pos (c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    0 < balancedMultiplier c s :=
  mul_pos (div_pos hs hc) (Real.exp_pos _)
















































#print axioms balancedMultiplier_pos



end Blueprint.CAP
end
end

-- ===================== ThomsonCompact.Target.Sound =====================
section


/-!
# Soundness of the H target models (milestones T1, T2)

`targetCoeffs_gen`: for the exponent model `sTM ≈ s` (`s ≥ 0` on the cell) and the height model `A ≈ aS ∘ s`,
output coefficient `j ≤ D` of `targetCoeffs` encloses `(C α + C β · hermitePolynomial (s t) (aS (s t)) m).coeff j`
for every profile with `Profile.Valid D m` and every jet mode (`α = alphaF`, `β = betaF`). Wrappers:
`targetU_sound` (unit balance, `targetCoeffsU`, `H_j`), `targetR_sound` (Riesz, `balancedMultiplier cR s · H_j`),
`Fin` forms `targetTMs_sound` (D12), `targetTMs14_sound` (D14), `targetTMsR_sound` (`hfunR`).
-/

namespace ThomsonCompact.Target
open ThomsonCompact.Packed Blueprint.Thomson.Finite

variable {N S B W : ℕ}

/-! ## Constants -/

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

theorem ln2TM_sound (hg : Good N S B W) (P : Par) (hok : (ln2TM (mkCtx N S B W) P).ok = true) :
    Encl (mkCtx N S B W) (ln2TM (mkCtx N S B W) P) (fun _ => Real.log 2) := by
  have hokE : (ln2TM (mkCtx N S B W) P).ok =
      ((constTM (mkCtx N S B W) false P.l2 (logConst (mkCtx N S B W) P.nE P.jE (2 * 2 ^ S) false P.l2).2).ok &&
        (logConst (mkCtx N S B W) P.nE P.jE (2 * 2 ^ S) false P.l2).1) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true] at hok
  have hL := logConst_sound hg P.nE P.jE (2 * 2 ^ S) false P.l2 hok.2
  have h2 : ((2 * 2 ^ S : ℕ) : ℝ) / 2 ^ S = 2 := by push_cast; field_simp
  rw [h2] at hL
  refine (constTM_sound hg false P.l2 _ (Real.log 2) ?_ hok.1).of_fields rfl rfl rfl rfl
  simpa [sdy] using hL

/-! ## Nodes -/

/-- node of label `l` (source order `[c0, c2, c1, c3, -1]`) -/
noncomputable def nodeF (a : ℝ) (l : ℕ) : ℝ := if h : l < 5 then sourceNodes a ⟨l, h⟩ else 0

theorem nodeF_0 (a : ℝ) : nodeF a 0 = a := by simp [nodeF, sourceNodes, contacts]
theorem nodeF_1 (a : ℝ) : nodeF a 1 = -a + (1 - a) / Real.sqrt 2 := by simp [nodeF, sourceNodes, contacts]
theorem nodeF_2 (a : ℝ) : nodeF a 2 = 2 * a - 1 := by simp [nodeF, sourceNodes, contacts]
theorem nodeF_3 (a : ℝ) : nodeF a 3 = -a - (1 - a) / Real.sqrt 2 := by simp [nodeF, sourceNodes, contacts]
theorem nodeF_4 (a : ℝ) : nodeF a 4 = -1 := by simp [nodeF, sourceNodes]

theorem sourceNodes_injective {a : ℝ} (ha : physical a) : Function.Injective (sourceNodes a) := by
  rw [sourceNodes_eq_canonical]
  exact (canonicalNodes_strictMono a ha).injective.comp sourceNodeOrder.injective

theorem nodeF_lt_one {a : ℝ} (ha : physical a) (l : ℕ) (hl : l < 5) : nodeF a l < 1 := by
  simp only [nodeF, dif_pos hl]
  rw [sourceNodes_eq_canonical]
  exact (canonicalNodes_bounds a ha _).2

theorem nodeF_inj {a : ℝ} (ha : physical a) (h l : ℕ) (hh : h < 5) (hl : l < 5) (he : nodeF a h = nodeF a l) :
    h = l := by
  simp only [nodeF, dif_pos hh, dif_pos hl] at he
  have := sourceNodes_injective ha he
  simpa using this

/-! ## EOK helpers and flag propagation -/

theorem addC_eok (hg : Good N S B W) {A : TM} {f : ℝ → ℝ} (hA : EOK (mkCtx N S B W) A f) (ng : Bool)
    (mag dq : ℕ) (κ : ℝ) (hκ : |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ S| ≤ (dq : ℝ) / 2 ^ S) :
    EOK (mkCtx N S B W) (addC (mkCtx N S B W) ng mag dq A) (fun t => f t + κ) :=
  fun hok => addC_sound (hA (addC_ok hok)) ng mag dq κ hκ hok hg

theorem smul_eok (hg : Good N S B W) {A : TM} {f : ℝ → ℝ} (hA : EOK (mkCtx N S B W) A f) (ng : Bool)
    (q dq : ℕ) (σ : ℝ) (hσ : |σ - (if ng then -(q : ℝ) else q) / 2 ^ S| ≤ (dq : ℝ) / 2 ^ S) :
    EOK (mkCtx N S B W) (smul (mkCtx N S B W) ng q dq A) (fun t => σ * f t) :=
  fun hok => smul_sound hg (hA (smul_ok hok)) ng q dq σ hσ hok

theorem const_eok (hg : Good N S B W) (ng : Bool) (mag dq : ℕ) (κ : ℝ)
    (hκ : |κ - (if ng then -(mag : ℝ) else mag) / 2 ^ S| ≤ (dq : ℝ) / 2 ^ S) :
    EOK (mkCtx N S B W) (constTM (mkCtx N S B W) ng mag dq) (fun _ => κ) :=
  fun hok => constTM_sound hg ng mag dq κ hκ hok

theorem invN_ok_arg {c : Ctx} {k tol : ℕ} {D : TM} (h : (invN c k tol D).ok = true) : D.ok = true :=
  (mul_ok (recip_ok h).2).2

theorem invN_eok (hg : Good N S B W) {D : TM} {d : ℝ → ℝ} (hD : EOK (mkCtx N S B W) D d) (k tol : ℕ)
    (hok : (invN (mkCtx N S B W) k tol D).ok = true) :
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, d t ≠ 0) ∧ Encl (mkCtx N S B W) (invN (mkCtx N S B W) k tol D) (fun t => (d t)⁻¹) :=
  invN_sound hg (hD (invN_ok_arg hok)) k tol hok

theorem logTM_ok_arg {c : Ctx} {n nE jE cmag : ℕ} {Lng : Bool} {Lmag : ℕ} {F : TM}
    (h : (logTM c n nE jE cmag Lng Lmag F).ok = true) : F.ok = true := by
  have e1 : (logTM c n nE jE cmag Lng Lmag F).ok = ((logTMc c n cmag Lng Lmag (logConst c nE jE cmag Lng Lmag).2 F).ok &&
      (logConst c nE jE cmag Lng Lmag).1) := rfl
  rw [e1] at h
  simp only [Bool.and_eq_true] at h
  have e2 : (logTMc c n cmag Lng Lmag (logConst c nE jE cmag Lng Lmag).2 F).ok =
      ((addC c Lng Lmag (logConst c nE jE cmag Lng Lmag).2 (log1pSeries c n (addC c true c.twoS 0
        (smul c false (Nat.div (Nat.mul c.twoS c.twoS) cmag) 1 F)))).ok && Nat.blt 0 cmag) := rfl
  have h1 := h.1
  rw [e2] at h1
  simp only [Bool.and_eq_true] at h1
  have h2 := addC_ok h1.1
  have e3 : (log1pSeries c n (addC c true c.twoS 0 (smul c false (Nat.div (Nat.mul c.twoS c.twoS) cmag) 1 F))).ok =
      ((mul c (refresh c (addC c true c.twoS 0 (smul c false (Nat.div (Nat.mul c.twoS c.twoS) cmag) 1 F)))
        (hornerQ c (refresh c (addC c true c.twoS 0 (smul c false (Nat.div (Nat.mul c.twoS c.twoS) cmag) 1 F)))
          (log1pCoeffs n))).ok &&
        Nat.blt (Nat.add (refresh c (addC c true c.twoS 0 (smul c false (Nat.div (Nat.mul c.twoS c.twoS) cmag) 1 F))).s
          (refresh c (addC c true c.twoS 0 (smul c false (Nat.div (Nat.mul c.twoS c.twoS) cmag) 1 F))).e) c.twoS &&
        Nat.blt 0 n) := rfl
  rw [e3] at h2
  simp only [Bool.and_eq_true] at h2
  have h3 : (addC c true c.twoS 0 (smul c false (Nat.div (Nat.mul c.twoS c.twoS) cmag) 1 F)).ok = true :=
    (mul_ok h2.1.1).1
  exact smul_ok (addC_ok h3)

theorem logTM_eok (hg : Good N S B W) {F : TM} {f : ℝ → ℝ} (hF : EOK (mkCtx N S B W) F f)
    (n nE jE cmag : ℕ) (Lng : Bool) (Lmag : ℕ) :
    EOK (mkCtx N S B W) (logTM (mkCtx N S B W) n nE jE cmag Lng Lmag F) (fun t => Real.log (f t)) :=
  fun hok => (logTM_sound hg (hF (logTM_ok_arg hok)) n nE jE cmag Lng Lmag hok).2

theorem psiTM_ok_arg {c : Ctx} {n j : ℕ} {Z : TM} (h : (psiTM c n j Z).ok = true) : Z.ok = true := by
  have e : (psiTM c n j Z).ok = ((psiDouble c j (smul c false (Nat.pow 2 (Nat.sub c.S j)) 0 Z)
      (psiSeries c n (smul c false (Nat.pow 2 (Nat.sub c.S j)) 0 Z))).ok && Nat.ble j c.S && Nat.ble 1 c.S) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  exact smul_ok (psiSeries_ok_arg (psiDouble_ok_arg j h.1.1))

/-! ## Node values `phi`, `E = d^(-s/2)` -/

theorem phi_eq_Psi (s x : ℝ) (hd : 0 < 2 - 2 * x) :
    phi s x = (-(1 / 2) * Real.log (2 - 2 * x)) * Psi (s * (-(1 / 2) * Real.log (2 - 2 * x))) := by
  unfold phi
  split_ifs with hs
  · subst hs; simp [Psi]
  · have hE : (2 - 2 * x) ^ (-s / 2) = Real.exp (s * (-(1 / 2) * Real.log (2 - 2 * x))) := by
      rw [Real.rpow_def_of_pos hd]; congr 1; ring
    rw [hE, exp_eq_Psi]
    field_simp
    ring

theorem phiE_eok (hg : Good N S B W) (hS : 1 ≤ S) (P : Par) {sTM Ld : TM} {s x : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sTM s) (hL : EOK (mkCtx N S B W) Ld (fun t => Real.log (2 - 2 * x t)))
    (hd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 2 - 2 * x t) :
    EOK (mkCtx N S B W) (phiE (mkCtx N S B W) P sTM Ld).1 (fun t => phi (s t) (x t)) ∧
    EOK (mkCtx N S B W) (phiE (mkCtx N S B W) P sTM Ld).2 (fun t => (2 - 2 * x t) ^ (-(s t) / 2)) := by
  have hl := smul_eok hg hL true (2 ^ (S - 1)) 0 (-(1 / 2))
    (by
      simp only [if_true]
      rw [neg_div, half_eq hS, sub_self, abs_zero]; positivity)
  have hz := mul_eok hg (EOK.of_encl hs) hl
  have hpsi : EOK (mkCtx N S B W) (psiTM (mkCtx N S B W) P.nP P.jP (mul (mkCtx N S B W) sTM
      (smul (mkCtx N S B W) true (2 ^ (S - 1)) 0 Ld)))
      (fun t => Psi (s t * (-(1 / 2) * Real.log (2 - 2 * x t)))) :=
    fun hok => psiTM_sound hg (hz (psiTM_ok_arg hok)) P.nP P.jP hok
  have hphi := mul_eok hg hl hpsi
  have hphi' : EOK (mkCtx N S B W) (phiE (mkCtx N S B W) P sTM Ld).1 (fun t => phi (s t) (x t)) :=
    hphi.congr (fun t ht => (phi_eq_Psi (s t) (x t) (hd t ht)).symm)
  refine ⟨hphi', ?_⟩
  cases hx : P.expE
  · have e : (phiE (mkCtx N S B W) P sTM Ld).2 = refresh (mkCtx N S B W) (addC (mkCtx N S B W) false
        (mkCtx N S B W).twoS 0 (mul (mkCtx N S B W) sTM (phiE (mkCtx N S B W) P sTM Ld).1)) := by
      show cond P.expE _ _ = _; rw [hx]; rfl
    rw [e]
    have hE := refresh_eok hg (addC_eok hg (mul_eok hg (EOK.of_encl hs) hphi') false (2 ^ S) 0 1 (by simp))
    refine hE.congr (fun t _ => ?_)
    rw [← potential_value_factor]
    ring
  · have e : (phiE (mkCtx N S B W) P sTM Ld).2 = powLR (mkCtx N S B W) P.nX P.jX Ld sTM := by
      show cond P.expE _ _ = _; rw [hx]; rfl
    rw [e]
    intro hok
    have hokE : (powLR (mkCtx N S B W) P.nX P.jX Ld sTM).ok = ((expR (mkCtx N S B W) P.nX P.jX
        (neg (mkCtx N S B W) (mul (mkCtx N S B W) (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 sTM) Ld))).ok &&
        Nat.ble 1 S) := rfl
    have hok1 := hok
    rw [hokE] at hok1
    simp only [Bool.and_eq_true] at hok1
    have hm0 := expR_ok_arg hok1.1
    have hm : (mul (mkCtx N S B W) (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 sTM) Ld).ok = true := hm0
    have hsm := smul_eok hg (EOK.of_encl hs) false (2 ^ (S - 1)) 0 (1 / 2)
      (by simp only [Bool.false_eq_true, if_false, half_eq hS, sub_self, abs_zero]; positivity)
    have hx2 := expR_sound hg (neg_sound (mul_eok hg hsm hL hm)) P.nX P.jX hok1.1
    have hx3 : Encl (mkCtx N S B W) (powLR (mkCtx N S B W) P.nX P.jX Ld sTM)
        (fun t => Real.exp (-(1 / 2 * s t * Real.log (2 - 2 * x t)))) := hx2.of_fields rfl rfl rfl rfl
    refine hx3.congr (fun t ht => ?_)
    rw [Real.rpow_def_of_pos (hd t ht)]
    congr 1
    ring

/-! ## Jets -/

theorem jet_one (s x : ℝ) (hd : 0 < 2 - 2 * x) :
    potentialJet s (0 + 1) x / ((0 + 1).factorial : ℝ) = (2 - 2 * x) ^ (-s / 2) * (2 - 2 * x)⁻¹ := by
  rw [Nat.zero_add, potentialJet_one, Nat.factorial_one, Nat.cast_one, div_one,
    show -1 - s / 2 = -s / 2 + (-1) by ring, Real.rpow_add hd, Real.rpow_neg_one]

theorem jet_succ (s x : ℝ) (hd : 0 < 2 - 2 * x) (k : ℕ) :
    potentialJet s (k + 1 + 1) x / ((k + 1 + 1).factorial : ℝ) =
      (1 / ((k + 1 : ℕ) + 1 : ℝ)) * ((potentialJet s (k + 1) x / ((k + 1).factorial : ℝ)) *
        (s + ((2 * (k + 1) : ℕ) : ℝ))) * (2 - 2 * x)⁻¹ := by
  simp only [potentialJet, jetCoeff_succ]
  have hr : (2 - 2 * x) ^ (-1 - ((k + 1 : ℕ) : ℝ) - s / 2) =
      (2 - 2 * x) ^ (-1 - (k : ℝ) - s / 2) * (2 - 2 * x)⁻¹ := by
    rw [show -1 - ((k + 1 : ℕ) : ℝ) - s / 2 = (-1 - (k : ℝ) - s / 2) + (-1) by push_cast; ring,
      Real.rpow_add hd, Real.rpow_neg_one]
  rw [hr, Nat.factorial_succ (k + 1)]
  push_cast
  field_simp

theorem jetTail_eok (hg : Good N S B W) {sTM Rd : TM} {s x κ : ℝ → ℝ} (hs : Encl (mkCtx N S B W) sTM s)
    (hR : EOK (mkCtx N S B W) Rd (fun t => (2 - 2 * x t)⁻¹)) (hd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 2 - 2 * x t) :
    ∀ (r k : ℕ) (V : TM), EOK (mkCtx N S B W) V
        (fun t => κ t * (potentialJet (s t) (k + 1) (x t) / ((k + 1).factorial : ℝ))) →
      ∀ i < r, EOK (mkCtx N S B W) ((jetTail (mkCtx N S B W) sTM Rd (k + 1) r V).getD i zeroTM)
        (fun t => κ t * (potentialJet (s t) (k + 1 + i) (x t) / ((k + 1 + i).factorial : ℝ)))
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | r + 1, k, V, hV, i, hi => by
    have e : jetTail (mkCtx N S B W) sTM Rd (k + 1) (r + 1) V = V :: jetTail (mkCtx N S B W) sTM Rd (k + 1 + 1) r
        (refresh (mkCtx N S B W) (smul (mkCtx N S B W) false (ratMag (mkCtx N S B W) 1 (k + 1 + 1)) 1
          (mul (mkCtx N S B W) (mul (mkCtx N S B W) V (addC (mkCtx N S B W) false (2 * (k + 1) * 2 ^ S) 0 sTM)) Rd))) := rfl
    rw [e]
    cases i with
    | zero => exact hV
    | succ i =>
      rw [List.getD_cons_succ]
      have hsk := addC_eok hg (EOK.of_encl hs) false (2 * (k + 1) * 2 ^ S) 0 ((2 * (k + 1) : ℕ) : ℝ)
        (by simp only [Bool.false_eq_true, if_false]; push_cast; rw [mul_div_assoc, div_self (by positivity)]; simp)
      have hm := mul_eok hg (mul_eok hg hV hsk) hR
      have hq := refresh_eok hg (smul_eok hg hm false (ratMag (mkCtx N S B W) 1 (k + 1 + 1)) 1 (1 / ((k + 1 : ℕ) + 1 : ℝ))
        (by
          have := ratMag_err (N := N) (S := S) (B := B) (W := W) (false, 1, k + 1 + 1)
          simpa [qval] using this))
      have hV' : EOK (mkCtx N S B W) (refresh (mkCtx N S B W) (smul (mkCtx N S B W) false (ratMag (mkCtx N S B W) 1 (k + 1 + 1)) 1
          (mul (mkCtx N S B W) (mul (mkCtx N S B W) V (addC (mkCtx N S B W) false (2 * (k + 1) * 2 ^ S) 0 sTM)) Rd)))
          (fun t => κ t * (potentialJet (s t) (k + 1 + 1) (x t) / ((k + 1 + 1).factorial : ℝ))) :=
        hq.congr (fun t ht => by rw [jet_succ (s t) (x t) (hd t ht) k]; ring)
      have IH := jetTail_eok hg hs hR hd r (k + 1) _ hV' i (by omega)
      exact IH.congr (fun t _ => by rw [show k + 1 + 1 + i = k + 1 + (i + 1) by omega])

theorem jetsTM_eok (hg : Good N S B W) {sTM phiT E Rd : TM} {s x : ℝ → ℝ} (hs : Encl (mkCtx N S B W) sTM s)
    (hphi : EOK (mkCtx N S B W) phiT (fun t => phi (s t) (x t)))
    (hE : EOK (mkCtx N S B W) E (fun t => (2 - 2 * x t) ^ (-(s t) / 2)))
    (hR : EOK (mkCtx N S B W) Rd (fun t => (2 - 2 * x t)⁻¹)) (hd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 2 - 2 * x t) :
    ∀ μ k, k < μ → EOK (mkCtx N S B W) ((jetsTM (mkCtx N S B W) sTM phiT E Rd μ).getD k zeroTM)
      (fun t => potentialJet (s t) k (x t) / (k.factorial : ℝ))
  | 0, k, hk => absurd hk (Nat.not_lt_zero _)
  | μ + 1, k, hk => by
    have e : jetsTM (mkCtx N S B W) sTM phiT E Rd (μ + 1) =
        phiT :: jetTail (mkCtx N S B W) sTM Rd (0 + 1) μ (mul (mkCtx N S B W) E Rd) := rfl
    rw [e]
    cases k with
    | zero =>
      rw [List.getD_cons_zero]
      exact hphi.congr (fun t _ => by simp)
    | succ k =>
      rw [List.getD_cons_succ]
      have h1 : EOK (mkCtx N S B W) (mul (mkCtx N S B W) E Rd)
          (fun t => (fun _ => (1 : ℝ)) t * (potentialJet (s t) (0 + 1) (x t) / ((0 + 1).factorial : ℝ))) :=
        (mul_eok hg hE hR).congr (fun t ht => by rw [jet_one (s t) (x t) (hd t ht)]; ring)
      exact (jetTail_eok hg hs hR hd μ 0 _ h1 k (by omega)).congr (fun t _ => by
        rw [Nat.zero_add, Nat.add_comm]; ring)

/-- jets of `W = α·E`: `[W, s W/d, …]` enclose `α·(1 + s·phi), α·s·J_k/k!` -/
theorem jetsW_eok (hg : Good N S B W) {sTM Wv Rd : TM} {s x α : ℝ → ℝ} (hs : Encl (mkCtx N S B W) sTM s)
    (hW : EOK (mkCtx N S B W) Wv (fun t => α t * (2 - 2 * x t) ^ (-(s t) / 2)))
    (hR : EOK (mkCtx N S B W) Rd (fun t => (2 - 2 * x t)⁻¹)) (hd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 2 - 2 * x t) :
    ∀ μ k, k < μ → EOK (mkCtx N S B W) ((jetsW (mkCtx N S B W) sTM Wv Rd μ).getD k zeroTM)
      (fun t => ((if k = 0 then α t else 0) + α t * s t * potentialJet (s t) k (x t)) / (k.factorial : ℝ))
  | 0, k, hk => absurd hk (Nat.not_lt_zero _)
  | μ + 1, k, hk => by
    have e : jetsW (mkCtx N S B W) sTM Wv Rd (μ + 1) =
        Wv :: jetTail (mkCtx N S B W) sTM Rd (0 + 1) μ
          (refresh (mkCtx N S B W) (mul (mkCtx N S B W) (mul (mkCtx N S B W) sTM Wv) Rd)) := rfl
    rw [e]
    cases k with
    | zero =>
      rw [List.getD_cons_zero]
      refine hW.congr (fun t _ => ?_)
      simp only [if_true, potentialJet_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [← potential_value_factor]
      ring
    | succ k =>
      rw [List.getD_cons_succ]
      have h1 : EOK (mkCtx N S B W) (refresh (mkCtx N S B W) (mul (mkCtx N S B W) (mul (mkCtx N S B W) sTM Wv) Rd))
          (fun t => (α t * s t) * (potentialJet (s t) (0 + 1) (x t) / ((0 + 1).factorial : ℝ))) :=
        (refresh_eok hg (mul_eok hg (mul_eok hg (EOK.of_encl hs) hW) hR)).congr (fun t ht => by
          rw [jet_one (s t) (x t) (hd t ht)]; ring)
      refine (jetTail_eok hg hs hR hd μ 0 _ h1 k (by omega)).congr (fun t _ => ?_)
      rw [Nat.zero_add, Nat.add_comm, if_neg (Nat.succ_ne_zero k)]
      ring

/-! ## Labels (= `profileLabel` of the source multiplicities) -/

/-- label of position `k` for block lengths `μ0 … μ4` -/
def lab5 (μ0 μ1 μ2 μ3 μ4 k : ℕ) : ℕ :=
  if k < μ0 then 0 else if k < μ0 + μ1 then 1 else if k < μ0 + μ1 + μ2 then 2 else
  if k < μ0 + μ1 + μ2 + μ3 then 3 else if k < μ0 + μ1 + μ2 + μ3 + μ4 then 4 else 0

theorem getD_rep_append (a : ℕ) (L : List ℕ) : ∀ (n k : ℕ),
    (List.replicate n a ++ L).getD k 0 = if k < n then a else L.getD (k - n) 0
  | 0, k => by simp
  | n + 1, 0 => by simp [List.replicate_succ]
  | n + 1, k + 1 => by
    rw [List.replicate_succ, List.cons_append, List.getD_cons_succ, getD_rep_append a L n k]
    by_cases h : k < n
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), show k + 1 - (n + 1) = k - n by omega]

theorem labelsOf_eq (μ0 μ1 μ2 μ3 μ4 : ℕ) : labelsOf [μ0, μ1, μ2, μ3, μ4] =
    List.replicate μ0 0 ++ (List.replicate μ1 1 ++ (List.replicate μ2 2 ++
      (List.replicate μ3 3 ++ (List.replicate μ4 4 ++ [])))) := by
  simp [labelsOf, List.append_assoc]

theorem labelsOf_getD (μ0 μ1 μ2 μ3 μ4 k : ℕ) :
    (labelsOf [μ0, μ1, μ2, μ3, μ4]).getD k 0 = lab5 μ0 μ1 μ2 μ3 μ4 k := by
  rw [labelsOf_eq]
  simp only [getD_rep_append, List.getD_nil]
  unfold lab5
  split_ifs <;> omega

theorem labelsOf_length (μ0 μ1 μ2 μ3 μ4 : ℕ) :
    (labelsOf [μ0, μ1, μ2, μ3, μ4]).length = μ0 + μ1 + μ2 + μ3 + μ4 := by
  simp [labelsOf]
  omega

theorem lab5_spec (μ0 μ1 μ2 μ3 μ4 k : ℕ) (hk : k < μ0 + μ1 + μ2 + μ3 + μ4) :
    (lab5 μ0 μ1 μ2 μ3 μ4 k = 0 ∧ k < μ0) ∨
    (lab5 μ0 μ1 μ2 μ3 μ4 k = 1 ∧ μ0 ≤ k ∧ k < μ0 + μ1) ∨
    (lab5 μ0 μ1 μ2 μ3 μ4 k = 2 ∧ μ0 + μ1 ≤ k ∧ k < μ0 + μ1 + μ2) ∨
    (lab5 μ0 μ1 μ2 μ3 μ4 k = 3 ∧ μ0 + μ1 + μ2 ≤ k ∧ k < μ0 + μ1 + μ2 + μ3) ∨
    (lab5 μ0 μ1 μ2 μ3 μ4 k = 4 ∧ μ0 + μ1 + μ2 + μ3 ≤ k) := by
  unfold lab5
  split_ifs <;> omega

/-! ## Assembly -/

theorem newtonCoeffs_length (c : Ctx) (Vs Hs Gs : List (List TM)) (labels : List ℕ) :
    ∀ (r k : ℕ) (col : List TM), (newtonCoeffs c Vs Hs Gs labels r k col).length = r
  | 0, _, _ => rfl
  | r + 1, k, col => by
    show (_ :: newtonCoeffs c Vs Hs Gs labels r (k + 1) _).length = _
    rw [List.length_cons, newtonCoeffs_length c Vs Hs Gs labels r]

theorem allOkL_getD : ∀ (L : List TM), allOkL L = true → ∀ j < L.length, (L.getD j zeroTM).ok = true
  | [], _, j, hj => absurd hj (by simp)
  | T :: L, h, j, hj => by
    have e : allOkL (T :: L) = (T.ok && allOkL L) := rfl
    rw [e] at h
    simp only [Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j => exact allOkL_getD L h.2 j (by simp at hj; omega)

theorem getD_map_lt {α β : Type*} (f : α → β) (L : List α) (i : ℕ) (d : α) (d' : β) (h : i < L.length) :
    (L.map f).getD i d' = f (L.getD i d) := by
  rw [getD_eq_get _ _ _ (by simpa using h), getD_eq_get _ _ _ h, List.getElem_map]

theorem profileLabel_lab5 (m : Fin 5 → ℕ) (k : ℕ) :
    ((profileLabel (m ∘ sourceNodeOrder) k : Fin 5) : ℕ) =
      if k < m 4 then 0 else if k < m 4 + m 3 then 1 else if k < m 4 + m 3 + m 2 then 2 else
      if k < m 4 + m 3 + m 2 + m 1 then 3 else 4 := by
  rw [profileLabel_val]
  rfl

theorem lab5_eq_profileLabel (m : Fin 5 → ℕ) (k : ℕ) (hk : k < m 4 + m 3 + m 2 + m 1 + m 0) :
    lab5 (m 4) (m 3) (m 2) (m 1) (m 0) k = ((profileLabel (m ∘ sourceNodeOrder) k : Fin 5) : ℕ) := by
  rw [profileLabel_lab5]
  unfold lab5
  split_ifs <;> omega

theorem ln32TM_sound (hg : Good N S B W) (hS : 1 ≤ S) (P : Par) (hok : (ln32TM (mkCtx N S B W) P).ok = true) :
    Encl (mkCtx N S B W) (ln32TM (mkCtx N S B W) P) (fun _ => Real.log (3 / 2)) := by
  have hokE : (ln32TM (mkCtx N S B W) P).ok =
      ((constTM (mkCtx N S B W) false P.l32 (logConst (mkCtx N S B W) P.nE P.jE (3 * 2 ^ (S - 1)) false P.l32).2).ok &&
        (logConst (mkCtx N S B W) P.nE P.jE (3 * 2 ^ (S - 1)) false P.l32).1) := rfl
  rw [hokE] at hok
  simp only [Bool.and_eq_true] at hok
  have hL := logConst_sound hg P.nE P.jE (3 * 2 ^ (S - 1)) false P.l32 hok.2
  have h2 : ((3 * 2 ^ (S - 1) : ℕ) : ℝ) / 2 ^ S = 3 / 2 := by
    rw [show (2 : ℝ) ^ S = 2 ^ (S - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hS]]
    push_cast; field_simp
  rw [h2] at hL
  refine (constTM_sound hg false P.l32 _ (Real.log (3 / 2)) ?_ hok.1).of_fields rfl rfl rfl rfl
  simpa [sdy] using hL

/-- the semantic weight `α` of the jets of mode `P.mode` (`0`; `2^-ek`; Riesz `exp(((s - c)/2) log(3/2))/c`) -/
noncomputable def alphaF (P : Par) (S : ℕ) (s : ℝ) : ℝ :=
  if P.mode = 0 then 0 else if P.mode = 1 then ((2 ^ (S - P.ek) : ℕ) : ℝ) / 2 ^ S
  else Real.exp (((s - P.cR) / 2) * Real.log (3 / 2)) / P.cR

/-- the semantic weight `β` (`1`, or `α·s`) -/
noncomputable def betaF (P : Par) (S : ℕ) (s : ℝ) : ℝ := if P.mode = 0 then 1 else alphaF P S s * s

theorem headW_eok (hg : Good N S B W) (hS : 1 ≤ S) (P : Par) (hP : P.mode ≠ 0) {sTM Ld E : TM} {s x : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sTM s) (hL : EOK (mkCtx N S B W) Ld (fun t => Real.log (2 - 2 * x t)))
    (hE : EOK (mkCtx N S B W) E (fun t => (2 - 2 * x t) ^ (-(s t) / 2)))
    (hd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 2 - 2 * x t) :
    EOK (mkCtx N S B W) (headW (mkCtx N S B W) P sTM Ld (ln32TM (mkCtx N S B W) P) E)
      (fun t => alphaF P S (s t) * (2 - 2 * x t) ^ (-(s t) / 2)) := by
  by_cases h1 : P.mode = 1
  · have e : headW (mkCtx N S B W) P sTM Ld (ln32TM (mkCtx N S B W) P) E =
        smul (mkCtx N S B W) false (2 ^ (S - P.ek)) 0 E := by
      show cond (Nat.beq P.mode 1) _ _ = _
      rw [h1]; rfl
    rw [e]
    refine (smul_eok hg hE false (2 ^ (S - P.ek)) 0 (((2 ^ (S - P.ek) : ℕ) : ℝ) / 2 ^ S)
      (by simp)).congr (fun t _ => ?_)
    simp [alphaF, h1]
  · have hb : Nat.beq P.mode 1 = false := by
      cases h : Nat.beq P.mode 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) h1
    have e : headW (mkCtx N S B W) P sTM Ld (ln32TM (mkCtx N S B W) P) E =
        smul (mkCtx N S B W) false (ratMag (mkCtx N S B W) 1 P.cR) 1 (expR (mkCtx N S B W) P.nB P.jB
          (add (mkCtx N S B W) (neg (mkCtx N S B W) (mul (mkCtx N S B W)
            (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 sTM) Ld))
            (mul (mkCtx N S B W) (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0
              (addC (mkCtx N S B W) true (P.cR * 2 ^ S) 0 sTM)) (ln32TM (mkCtx N S B W) P)))) := by
      show cond (Nat.beq P.mode 1) _ _ = _
      rw [hb]; rfl
    rw [e]
    have hhalf : ∀ {A : TM} {f : ℝ → ℝ}, EOK (mkCtx N S B W) A f →
        EOK (mkCtx N S B W) (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 A) (fun t => 1 / 2 * f t) :=
      fun hA => smul_eok hg hA false (2 ^ (S - 1)) 0 (1 / 2)
        (by simp only [Bool.false_eq_true, if_false, half_eq hS, sub_self, abs_zero]; positivity)
    have hc : EOK (mkCtx N S B W) (addC (mkCtx N S B W) true (P.cR * 2 ^ S) 0 sTM) (fun t => s t + -(P.cR : ℝ)) :=
      addC_eok hg (EOK.of_encl hs) true (P.cR * 2 ^ S) 0 (-(P.cR : ℝ))
        (by simp only [if_true]; push_cast; rw [neg_div, mul_div_assoc, div_self (by positivity)]; simp)
    have hL32 : EOK (mkCtx N S B W) (ln32TM (mkCtx N S B W) P) (fun _ => Real.log (3 / 2)) :=
      fun h => ln32TM_sound hg hS P h
    have harg := add_eok (neg_eok (mul_eok hg (hhalf (EOK.of_encl hs)) hL) rfl) (mul_eok hg (hhalf hc) hL32) rfl
    have hex : EOK (mkCtx N S B W) (expR (mkCtx N S B W) P.nB P.jB
        (add (mkCtx N S B W) (neg (mkCtx N S B W) (mul (mkCtx N S B W)
          (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0 sTM) Ld))
          (mul (mkCtx N S B W) (smul (mkCtx N S B W) false (2 ^ (S - 1)) 0
            (addC (mkCtx N S B W) true (P.cR * 2 ^ S) 0 sTM)) (ln32TM (mkCtx N S B W) P))))
        (fun t => Real.exp (-(1 / 2 * s t * Real.log (2 - 2 * x t)) +
          1 / 2 * (s t + -(P.cR : ℝ)) * Real.log (3 / 2))) :=
      fun h => expR_sound hg (harg (expR_ok_arg h)) P.nB P.jB h
    refine (smul_eok hg hex false (ratMag (mkCtx N S B W) 1 P.cR) 1 (1 / (P.cR : ℝ)) ?_).congr (fun t ht => ?_)
    · have := ratMag_err (N := N) (S := S) (B := B) (W := W) (false, 1, P.cR)
      simpa [qval] using this
    · simp only [alphaF, hP, h1, if_false]
      rw [Real.rpow_def_of_pos (hd t ht), Real.exp_add, div_eq_mul_inv, div_eq_mul_inv]
      ring_nf

theorem iter_deriv_add (k : ℕ) (f g : Polynomial ℝ) :
    Polynomial.derivative^[k] (f + g) = Polynomial.derivative^[k] f + Polynomial.derivative^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Polynomial.derivative_add, ih]

/-- Hermite interpolation is affine in the jets: `(α, 0, 0, …) + β·J ↦ α + β·H_J` -/
theorem profileHermite_affine (z : Fin 5 → ℝ) (m : Fin 5 → ℕ) (J : ℕ → ℝ → ℝ) (hz : Function.Injective z)
    (hm1 : 0 < ∑ i, m i) (α β : ℝ) :
    profileHermite z m (fun k x => (if k = 0 then α else 0) + β * J k x) =
      Polynomial.C α + Polynomial.C β * profileHermite z m J := by
  symm
  apply profileHermite_unique z m _ hz
  · have h1 := profileHermite_degree z m J
    have h0 : (Polynomial.C α).degree < ((∑ i, m i : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hm1)
    have h2 : (Polynomial.C β * profileHermite z m J).degree < ((∑ i, m i : ℕ) : WithBot ℕ) := by
      by_cases hβ : β = 0
      · rw [hβ, Polynomial.C_0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_C_mul hβ]; exact h1
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h0 h2)
  · intro i j hj
    have hJ := profileHermite_jets z m J hz i j hj
    unfold polynomialJets at hJ ⊢
    show _ = (if j = 0 then α else 0) + β * J j (z i)
    rw [iter_deriv_add, Polynomial.iterate_derivative_C_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, hJ]
    cases j with
    | zero => simp
    | succ j => rw [Polynomial.iterate_derivative_C (Nat.succ_pos j), Polynomial.eval_zero, if_neg (by omega : j + 1 ≠ 0)]

theorem beq_true_of {a b : ℕ} (h : a = b) : Nat.beq a b = true := by rw [h]; exact Nat.beq_refl b

theorem beq_false_of {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem allOkL_drop1 (L : List TM) (h : allOkL (L.drop 1) = true) (j : ℕ) (hj1 : 1 ≤ j) (hj : j < L.length) :
    (L.getD j zeroTM).ok = true := by
  cases L with
  | nil => simp at hj
  | cons T L =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [List.getD_cons_succ]
    exact allOkL_getD L h i (by simp at hj; omega)

/-- **Soundness of the H target models** (all jet modes): the packed target has `D + 1` entries and
coefficient `j ≤ D` encloses `(C α + C β · hermitePolynomial (s t) (aS (s t)) m).coeff j` with the mode weights
`α = alphaF`, `β = betaF` (mode 0: `α = 0, β = 1`; mode 1: `α = 2^-ek, β = α s`; mode 2 (Riesz):
`α = exp(((s - cR)/2) log(3/2))/cR`, `β = α s = balancedMultiplier cR s`). -/
theorem targetCoeffs_gen (hg : Good N S B W) (hS2 : 2 ≤ S) {sTM A : TM} {s : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sTM s) (hs0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ s t)
    (hA : Encl (mkCtx N S B W) A (fun t => aS (s t))) (P : Par) {D : ℕ} (m : Fin 5 → ℕ)
    (hm : Profile.Valid D m) :
    (targetCoeffs0 (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).length = D + 1 ∧
    ∀ j ≤ D, EOK (mkCtx N S B W) ((targetCoeffs0 (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).getD j zeroTM)
      (fun t => (Polynomial.C (alphaF P S (s t)) + Polynomial.C (betaF P S (s t)) *
        hermitePolynomial (s t) (aS (s t)) m).coeff j) := by
  have hS1 : 1 ≤ S := by omega
  have hD2 : (0 : ℝ) < 2 ^ S := by positivity
  -- names for the pipeline
  set μ := srcMult [m 0, m 1, m 2, m 3, m 4] with hμdef
  have hμ : μ = [m 4, m 3, m 2, m 1, m 0] := rfl
  set labels := labelsOf μ with hlabels
  set Xs := nodeTMs (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) A with hXs
  set Ds := Xs.map (distTM (mkCtx N S B W)) with hDs
  set L2 := ln2TM (mkCtx N S B W) P with hL2def
  set Lds := ldsOf (mkCtx N S B W) P L2 Ds with hLds
  set Rds := rdsOf (mkCtx N S B W) P Ds with hRds
  set Vs := vsOf (mkCtx N S B W) P sTM Lds Rds μ with hVs
  set Hs := hsOf (mkCtx N S B W) Xs with hHs
  set Gs := gsOf (mkCtx N S B W) P Hs with hGs
  set col0 := labels.map (fun l => (Vs.getD l []).getD 0 zeroTM) with hcol0def
  set cs := newtonCoeffs (mkCtx N S B W) Vs Hs Gs labels labels.length 0 col0 with hcs
  have hT : targetCoeffs0 (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A = hornerN (mkCtx N S B W) Xs labels cs := rfl
  rw [hT]
  -- semantic objects
  set a : ℝ → ℝ := fun t => aS (s t) with ha_def
  have hphys : ∀ t ∈ Set.Icc (-1 : ℝ) 1, physical (a t) := fun t ht => aS_physical (s t) (hs0 t ht)
  set xs : ℝ → ℕ → ℝ := fun t l => nodeF (a t) l with hxs
  have hd : ∀ l < 5, ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 2 - 2 * xs t l := by
    intro l hl t ht
    have := nodeF_lt_one (hphys t ht) l hl
    show 0 < 2 - 2 * nodeF (a t) l
    linarith
  have hlen5 : Xs.length = 5 := rfl
  -- constants
  have hI : EOK (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) (fun _ => (Real.sqrt 2)⁻¹) :=
    fun h => ir2TM_sound hg P.r2 h
  have hL2 : EOK (mkCtx N S B W) L2 (fun _ => Real.log 2) := fun h => ln2TM_sound hg P h
  have hAE : EOK (mkCtx N S B W) A a := EOK.of_encl hA
  -- nodes
  have hW : EOK (mkCtx N S B W) (mul (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) (oneSub (mkCtx N S B W) A))
      (fun t => (Real.sqrt 2)⁻¹ * (-(a t) + 1)) :=
    mul_eok hg hI (addC_eok hg (neg_eok hAE rfl) false (2 ^ S) 0 1 (by simp))
  have hX : ∀ l < 5, EOK (mkCtx N S B W) (Xs.getD l zeroTM) (fun t => xs t l) := by
    intro l hl
    interval_cases l
    · exact (refresh_eok hg hAE).congr (fun t _ => by simp [hxs, nodeF_0])
    · exact (refresh_eok hg (add_eok (neg_eok hAE rfl) hW rfl)).congr (fun t _ => by
        simp only [hxs, nodeF_1]; field_simp; ring)
    · exact (refresh_eok hg (addC_eok hg (add_eok hAE hAE rfl) true (2 ^ S) 0 (-1) (by simp))).congr
        (fun t _ => by simp only [hxs, nodeF_2]; ring)
    · exact (refresh_eok hg (neg_eok (add_eok hAE hW rfl) rfl)).congr (fun t _ => by
        simp only [hxs, nodeF_3]; field_simp; ring)
    · exact (refresh_eok hg (const_eok hg true (2 ^ S) 0 (-1) (by simp))).congr
        (fun t _ => by simp [hxs, nodeF_4])
  have h4 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, xs t 4 = -1 := fun t _ => nodeF_4 _
  -- distances
  have hDd : ∀ l < 5, EOK (mkCtx N S B W) (Ds.getD l zeroTM) (fun t => 2 - 2 * xs t l) := by
    intro l hl
    rw [getD_map_lt _ _ _ zeroTM _ (by rw [hlen5]; exact hl)]
    exact (refresh_eok hg (addC_eok hg (neg_eok (add_eok (hX l hl) (hX l hl) rfl) rfl) false (2 * 2 ^ S) 0 2
      (by simp))).congr (fun t _ => by ring)
  -- logs
  have hLd : ∀ l < 5, EOK (mkCtx N S B W) (Lds.getD l zeroTM) (fun t => Real.log (2 - 2 * xs t l)) := by
    intro l hl
    have hLA : EOK (mkCtx N S B W) (logTM (mkCtx N S B W) P.nL P.nE P.jE P.cA P.gA P.lA (Ds.getD 0 zeroTM))
        (fun t => Real.log (2 - 2 * xs t 0)) := logTM_eok hg (hDd 0 (by norm_num)) _ _ _ _ _ _
    interval_cases l
    · exact hLA
    · exact logTM_eok hg (hDd 1 (by norm_num)) _ _ _ _ _ _
    · refine (add_eok hLA hL2 rfl).congr (fun t ht => ?_)
      have h0 := hd 0 (by norm_num) t ht
      simp only [hxs, nodeF_0, nodeF_2] at h0 ⊢
      rw [← Real.log_mul h0.ne' two_ne_zero]
      congr 1; ring
    · exact logTM_eok hg (hDd 3 (by norm_num)) _ _ _ _ _ _
    · refine (add_eok hL2 hL2 rfl).congr (fun t _ => ?_)
      simp only [hxs, nodeF_4]
      rw [← Real.log_mul two_ne_zero two_ne_zero]
      norm_num
  -- reciprocal distances
  have hRd : ∀ l < 5, EOK (mkCtx N S B W) (Rds.getD l zeroTM) (fun t => (2 - 2 * xs t l)⁻¹) := by
    intro l hl
    have hRA : EOK (mkCtx N S B W) (invN (mkCtx N S B W) P.kN P.tol (Ds.getD 0 zeroTM))
        (fun t => (2 - 2 * xs t 0)⁻¹) := fun h => (invN_eok hg (hDd 0 (by norm_num)) _ _ h).2
    interval_cases l
    · exact hRA
    · exact fun h => (invN_eok hg (hDd 1 (by norm_num)) _ _ h).2
    · refine (smul_eok hg hRA false (2 ^ (S - 1)) 0 (1 / 2)
        (by simp only [Bool.false_eq_true, if_false, half_eq hS1, sub_self, abs_zero]; positivity)).congr
        (fun t _ => ?_)
      simp only [hxs, nodeF_0, nodeF_2]
      rw [show 2 - 2 * (2 * a t - 1) = 2 * (2 - 2 * a t) by ring, mul_inv]
      ring
    · exact fun h => (invN_eok hg (hDd 3 (by norm_num)) _ _ h).2
    · refine (const_eok hg false (2 ^ (S - 2)) 0 (1 / 4) ?_).congr (fun t _ => ?_)
      · simp only [Bool.false_eq_true, if_false]
        rw [show (2 : ℝ) ^ S = 2 ^ (S - 2) * 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hS2]]
        push_cast
        rw [show ((2 : ℝ) ^ (S - 2)) / (2 ^ (S - 2) * 4) = 1 / 4 by field_simp]
        simp
      · simp only [hxs, nodeF_4]; norm_num
  -- jets
  set J : ℝ → ℕ → ℝ → ℝ := fun t k x => (if k = 0 then alphaF P S (s t) else 0) +
    betaF P S (s t) * potentialJet (s t) k x with hJ
  have hVs : ∀ l < 5, Vs.getD l [] = cond (Nat.beq P.mode 0)
      (jetsTM (mkCtx N S B W) sTM (phiE (mkCtx N S B W) P sTM (Lds.getD l zeroTM)).1
        (phiE (mkCtx N S B W) P sTM (Lds.getD l zeroTM)).2 (Rds.getD l zeroTM) (μ.getD l 0))
      (jetsW (mkCtx N S B W) sTM (headW (mkCtx N S B W) P sTM (Lds.getD l zeroTM) (ln32TM (mkCtx N S B W) P)
        (phiE (mkCtx N S B W) P sTM (Lds.getD l zeroTM)).2) (Rds.getD l zeroTM) (μ.getD l 0)) := by
    intro l hl
    show ((List.range 5).map _).getD l [] = _
    rw [getD_map_lt _ _ _ 0 _ (by simpa using hl)]
    rw [getD_eq_get (List.range 5) l 0 (by simpa using hl), List.getElem_range]
  have hV : ∀ l k, l < 5 → k < μ.getD l 0 → EOK (mkCtx N S B W) ((Vs.getD l []).getD k zeroTM)
      (fun t => J t k (xs t l) / (k.factorial : ℝ)) := by
    intro l k hl hk
    rw [hVs l hl]
    obtain ⟨hphi, hE⟩ := phiE_eok hg hS1 P hs (hLd l hl) (hd l hl)
    by_cases h0 : P.mode = 0
    · rw [beq_true_of h0]
      refine (jetsTM_eok hg hs hphi hE (hRd l hl) (hd l hl) _ k hk).congr (fun t _ => ?_)
      simp only [hJ, alphaF, betaF, if_pos h0, ite_self, zero_add, one_mul]
    · rw [beq_false_of h0]
      refine (jetsW_eok hg hs (headW_eok hg hS1 P h0 hs (hLd l hl) hE (hd l hl)) (hRd l hl) (hd l hl) _ k hk).congr
        (fun t _ => ?_)
      simp only [hJ, betaF, if_neg h0]
  -- gaps
  have hrow : ∀ h < 5, (Hs.getD h []).length = 5 := by
    intro h hh
    show ((Xs.map (fun Xh => Xs.map (fun Xl => refresh (mkCtx N S B W) (add (mkCtx N S B W) Xh
      (neg (mkCtx N S B W) Xl))))).getD h []).length = 5
    rw [getD_map_lt _ _ _ zeroTM _ (by rw [hlen5]; exact hh), List.length_map, hlen5]
  have hHs : ∀ h l, h < 5 → l < 5 → (Hs.getD h []).getD l zeroTM =
      refresh (mkCtx N S B W) (add (mkCtx N S B W) (Xs.getD h zeroTM) (neg (mkCtx N S B W) (Xs.getD l zeroTM))) := by
    intro h l hh hl
    show ((Xs.map (fun Xh => Xs.map (fun Xl => refresh (mkCtx N S B W) (add (mkCtx N S B W) Xh
      (neg (mkCtx N S B W) Xl))))).getD h []).getD l zeroTM = _
    rw [getD_map_lt _ _ _ zeroTM _ (by rw [hlen5]; exact hh), getD_map_lt _ _ _ zeroTM _ (by rw [hlen5]; exact hl)]
  have hH : ∀ h l, h < 5 → l < 5 → h ≠ l →
      EOK (mkCtx N S B W) ((Hs.getD h []).getD l zeroTM) (fun t => xs t h - xs t l) := by
    intro h l hh hl _
    rw [hHs h l hh hl]
    exact (refresh_eok hg (add_eok (hX h hh) (neg_eok (hX l hl) rfl) rfl)).congr (fun t _ => by ring)
  have hGs : ∀ h l, h < 5 → l < 5 → (Gs.getD h []).getD l zeroTM =
      invN (mkCtx N S B W) P.kN P.tol ((Hs.getD h []).getD l zeroTM) := by
    intro h l hh hl
    show ((Hs.map (fun row => row.map (invN (mkCtx N S B W) P.kN P.tol))).getD h []).getD l zeroTM = _
    rw [getD_map_lt _ _ _ [] _ (by show h < (hsOf (mkCtx N S B W) Xs).length; simp [hsOf, hlen5, hh]),
      getD_map_lt _ _ _ zeroTM _ (by rw [hrow h hh]; exact hl)]
  have hG : ∀ h l, h < 5 → l < 5 → h ≠ l → ((Gs.getD h []).getD l zeroTM).ok = true →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, xs t h - xs t l ≠ 0) ∧
        Encl (mkCtx N S B W) ((Gs.getD h []).getD l zeroTM) (fun t => (xs t h - xs t l)⁻¹) := by
    intro h l hh hl hne hok'
    rw [hGs h l hh hl] at hok' ⊢
    exact invN_eok hg (hH h l hh hl hne) _ _ hok'
  -- labels
  have hlabD : ∀ k, labels.getD k 0 = lab5 (m 4) (m 3) (m 2) (m 1) (m 0) k :=
    fun k => labelsOf_getD (m 4) (m 3) (m 2) (m 1) (m 0) k
  have hn : labels.length = m 4 + m 3 + m 2 + m 1 + m 0 := labelsOf_length (m 4) (m 3) (m 2) (m 1) (m 0)
  have hμg : ∀ l, μ.getD l 0 = [m 4, m 3, m 2, m 1, m 0].getD l 0 := fun l => rfl
  set zE : ℝ → ℕ → ℝ := fun t k => expandedProfileNode (sourceNodes (a t)) (m ∘ sourceNodeOrder) k with hzE
  have H : TabCtx (mkCtx N S B W) Vs Hs Gs labels zE xs J (fun l => μ.getD l 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hV, hH, hG⟩
    · intro k _
      rw [hlabD]; unfold lab5; split_ifs <;> omega
    · intro t _ k hk
      rw [hn] at hk
      rw [hlabD, lab5_eq_profileLabel m k hk]
      show sourceNodes (a t) (profileLabel (m ∘ sourceNodeOrder) k) = nodeF (a t) _
      simp only [nodeF, dif_pos (profileLabel (m ∘ sourceNodeOrder) k).isLt, Fin.eta]
    · intro t ht h l hh hl he
      exact nodeF_inj (hphys t ht) h l hh hl he
    · intro i j hij hj he
      rw [hn] at hj
      rw [hlabD, hlabD] at he
      rw [hlabD, hμg]
      rcases lab5_spec (m 4) (m 3) (m 2) (m 1) (m 0) i (by omega) with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ |
        ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
      rcases lab5_spec (m 4) (m 3) (m 2) (m 1) (m 0) j hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ |
        ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ <;>
      rw [hi1] at he ⊢ <;> rw [hj1] at he <;> simp at he ⊢ <;> omega
    · intro k hk
      rw [hn] at hk
      rw [hlabD, hμg]
      rcases lab5_spec (m 4) (m 3) (m 2) (m 1) (m 0) k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ <;> rw [h1] <;> simp <;> omega
  -- the first column
  have hcol0 : ∀ i < col0.length, EOK (mkCtx N S B W) (col0.getD i zeroTM)
      (fun t => confluentTable (zE t) (J t) 0 i) := by
    intro i hi
    have hil : i < labels.length := by simpa [hcol0def] using hi
    rw [getD_map_lt _ _ _ 0 _ hil]
    have hl5 := H.lab_lt i hil
    have hpos := H.mu_pos i hil
    refine (hV _ 0 hl5 hpos).congr (fun t ht => ?_)
    show J t 0 (xs t (labels.getD i 0)) / ((0 : ℕ).factorial : ℝ) = confluentTable (zE t) (J t) 0 i
    rw [confluentTable, H.hz t ht i hil, Nat.factorial_zero, Nat.cast_one, div_one]
  have hc0len : col0.length = labels.length := by simp [hcol0def]
  have hcsE := newtonCoeffs_sound hg H labels.length 0 col0 (by rw [hc0len, Nat.add_zero]) (by omega) hcol0
  have hcsl : cs.length = labels.length := newtonCoeffs_length _ _ _ _ _ _ _ _
  have HN := hornerN_sound hg H hX h4 cs hcsl (fun i hi => (hcsE i hi).congr (fun t _ => by rw [Nat.zero_add]))
    labels.length le_rfl
  rw [Nat.sub_self, List.drop_zero, List.drop_zero] at HN
  -- the old Hermite polynomial
  have hsum : ∑ i, m i = D + 1 := hm.1
  rw [profile_total] at hsum
  have hbridge : ∀ t ∈ Set.Icc (-1 : ℝ) 1, snh zE J t labels.length 0 =
      Polynomial.C (alphaF P S (s t)) + Polynomial.C (betaF P S (s t)) * hermitePolynomial (s t) (aS (s t)) m := by
    intro t ht
    have hinj := sourceNodes_injective (hphys t ht)
    have hc := (hermite_constructor (sourceNodes (a t)) (m ∘ sourceNodeOrder) (J t) hinj).2.2.2.2
    have hs' : (∑ i, (m ∘ sourceNodeOrder) i) = labels.length := by
      rw [profile_total, hn]; rfl
    have hpos : 0 < ∑ i, (m ∘ sourceNodeOrder) i := by rw [hs']; omega
    have haff : profileHermite (sourceNodes (a t)) (m ∘ sourceNodeOrder) (J t) =
        Polynomial.C (alphaF P S (s t)) + Polynomial.C (betaF P S (s t)) *
          profileHermite (sourceNodes (a t)) (m ∘ sourceNodeOrder) (potentialJet (s t)) :=
      profileHermite_affine (sourceNodes (a t)) (m ∘ sourceNodeOrder) (potentialJet (s t)) hinj hpos _ _
    rw [hs'] at hc
    rw [← hermitePolynomial_source_order (s t) (a t) m (hphys t ht), ← haff, ← hc]
    rfl
  refine ⟨by rw [HN.1, hn]; omega, fun j hj => ?_⟩
  have hjn : j < labels.length := by rw [hn]; omega
  exact (HN.2.1 j hjn).congr (fun t ht => by rw [hbridge t ht])

theorem hrest_length (c : Ctx) (x : TM) (neg1 : Bool) : ∀ L : List TM, (hrest c x neg1 L).length = L.length
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => by
    show (_ :: hrest c x neg1 (q :: rest)).length = _
    rw [List.length_cons, hrest_length c x neg1 (q :: rest)]
    rfl

theorem hstep_length (c : Ctx) (x : TM) (neg1 : Bool) (ci : TM) :
    ∀ L : List TM, (hstep c x neg1 ci L).length = L.length + 1
  | [] => rfl
  | p :: ps => by
    show (_ :: hrest c x neg1 (p :: ps)).length = _
    rw [List.length_cons, hrest_length]

theorem hornerN_length (c : Ctx) (Xs : List TM) :
    ∀ (ls : List ℕ) (cs : List TM), cs.length = ls.length → (hornerN c Xs ls cs).length = ls.length
  | [], _, _ => rfl
  | _ :: _, [], h => absurd h (by simp)
  | l :: ls, ci :: cs, h => by
    show (hstep c (Xs.getD l zeroTM) (Nat.beq l 4) ci (hornerN c Xs ls cs)).length = _
    rw [hstep_length, hornerN_length c Xs ls cs (by simpa using h), List.length_cons]

/-- the pipeline has one entry per Hermite condition (no hypotheses) -/
theorem targetCoeffs0_length (c : Ctx) (P : Par) (m : Fin 5 → ℕ) (sTM A : TM) :
    (targetCoeffs0 c P [m 0, m 1, m 2, m 3, m 4] sTM A).length = m 4 + m 3 + m 2 + m 1 + m 0 := by
  show (hornerN c _ (labelsOf (srcMult [m 0, m 1, m 2, m 3, m 4])) (newtonCoeffs c _ _ _ _ _ 0 _)).length = _
  rw [hornerN_length _ _ _ _ (newtonCoeffs_length _ _ _ _ _ _ _ _)]
  exact labelsOf_length (m 4) (m 3) (m 2) (m 1) (m 0)

theorem targetCoeffsU0_length (c : Ctx) (P : Par) (m : Fin 5 → ℕ) (sTM A : TM) :
    (targetCoeffsU0 c P [m 0, m 1, m 2, m 3, m 4] sTM A).length = m 4 + m 3 + m 2 + m 1 + m 0 := by
  unfold targetCoeffsU0
  cases Nat.beq P.mode 1
  · simp only [cond_false]; exact targetCoeffs0_length c P m sTM A
  · simp only [cond_true, List.length_map]; exact targetCoeffs0_length c P m sTM A

/-- unit balance at a fixed order (modes 0, 1): coefficient `j ∈ [1, D]` of `targetCoeffsU0` encloses `H_j` -/
theorem targetU0_eok (hg : Good N S B W) (hS2 : 2 ≤ S) {sTM A : TM} {s : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sTM s) (hs0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ s t)
    (hA : Encl (mkCtx N S B W) A (fun t => aS (s t))) (P : Par) (hP : P.mode ≤ 1) {D : ℕ} (m : Fin 5 → ℕ)
    (hm : Profile.Valid D m) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ D) :
    EOK (mkCtx N S B W) ((targetCoeffsU0 (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).getD j zeroTM)
      (fun t => (hermitePolynomial (s t) (aS (s t)) m).coeff j) := by
  obtain ⟨hlen, hgen⟩ := targetCoeffs_gen hg hS2 hs hs0 hA P m hm
  intro hokj
  by_cases h1 : P.mode = 1
  · have e : targetCoeffsU0 (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A =
        (targetCoeffs0 (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).map (fun X => divR (mkCtx N S B W) X
          (smul (mkCtx N S B W) false (2 ^ (S - P.ek)) 0 sTM)
          (invN (mkCtx N S B W) P.kN P.tol (smul (mkCtx N S B W) false (2 ^ (S - P.ek)) 0 sTM))) := by
      show cond (Nat.beq P.mode 1) _ _ = _
      rw [beq_true_of h1]; rfl
    rw [e] at hokj ⊢
    have hjl : j < (targetCoeffs0 (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).length := by omega
    rw [getD_map_lt _ _ _ zeroTM _ hjl] at hokj ⊢
    obtain ⟨hFok, hGok, hRok⟩ := divR_ok hokj
    have hsS : EOK (mkCtx N S B W) (smul (mkCtx N S B W) false (2 ^ (S - P.ek)) 0 sTM)
        (fun t => (((2 ^ (S - P.ek) : ℕ) : ℝ) / 2 ^ S) * s t) :=
      smul_eok hg (EOK.of_encl hs) false _ 0 _ (by simp)
    have hIS := invN_eok hg hsS P.kN P.tol hRok
    refine (divR_sound hg (hgen j hj hFok) (hsS hGok) hIS.2 hIS.1 hokj).congr (fun t ht => ?_)
    have hst := hIS.1 t ht
    simp only [alphaF, betaF, if_neg (show P.mode ≠ 0 by omega), if_pos h1]
    rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (show j ≠ 0 by omega), zero_add, Polynomial.coeff_C_mul]
    exact mul_div_cancel_left₀ _ hst
  · have h0 : P.mode = 0 := by omega
    have e : targetCoeffsU0 (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A =
        targetCoeffs0 (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A := by
      show cond (Nat.beq P.mode 1) _ _ = _
      rw [beq_false_of h1]; rfl
    rw [e] at hokj ⊢
    refine (hgen j hj hokj).congr (fun t _ => ?_)
    simp only [alphaF, betaF, if_pos h0, Polynomial.C_0, Polynomial.C_1, zero_add, one_mul]

/-- Riesz balance at a fixed order (mode ≥ 2): coefficient `j ∈ [1, D]` of `targetCoeffs0` encloses
`balancedMultiplier cR (s t) · H_j` -/
theorem targetR0_eok (hg : Good N S B W) (hS2 : 2 ≤ S) {sTM A : TM} {s : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sTM s) (hs0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ s t)
    (hA : Encl (mkCtx N S B W) A (fun t => aS (s t))) (P : Par) (hP : 2 ≤ P.mode) {D : ℕ} (m : Fin 5 → ℕ)
    (hm : Profile.Valid D m) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ D) :
    EOK (mkCtx N S B W) ((targetCoeffs0 (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).getD j zeroTM)
      (fun t => Blueprint.CAP.balancedMultiplier (P.cR : ℝ) (s t) * (hermitePolynomial (s t) (aS (s t)) m).coeff j) := by
  obtain ⟨hlen, hgen⟩ := targetCoeffs_gen hg hS2 hs hs0 hA P m hm
  intro hokj
  refine (hgen j hj hokj).congr (fun t _ => ?_)
  simp only [alphaF, betaF, if_neg (show P.mode ≠ 0 by omega), if_neg (show P.mode ≠ 1 by omega),
    Blueprint.CAP.balancedMultiplier]
  rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (show j ≠ 0 by omega), zero_add, Polynomial.coeff_C_mul]
  ring

/-- the internal order `N + dN` (T3): an enclosure at the inner order, truncated, is an enclosure at order `N`
(the flag `innerOk` certifies `Good (N + dN)`) -/
theorem inner_trunc (hg : Good N S B W) (dN : ℕ) {T : TM} {f : ℝ → ℝ}
    (hin : Good (N + dN) S B W → EOK (mkCtx (N + dN) S B W) T f) :
    EOK (mkCtx N S B W) (truncTo (mkCtx (N + dN) S B W) (mkCtx N S B W) (innerOk (mkCtx N S B W) dN) T) f := by
  intro hok
  have hok' : (T.ok && innerOk (mkCtx N S B W) dN) = true := hok
  simp only [Bool.and_eq_true] at hok'
  have hb : N + dN + 1 ≤ 2 ^ B := Nat.le_of_ble_eq_true hok'.2
  have hg2 : Good (N + dN) S B W := ⟨hg.B1, hg.BW, hg.SW, hb⟩
  exact truncTo_sound hg2 (Nat.le_add_right N dN) _ (hin hg2 hok'.1)

/-- **Unit-balance targets** (modes 0, 1; `targetCoeffsU` runs at order `N + P.dN` and divides mode-1 coefficients
by `2^-ek s`): for `1 ≤ j ≤ D`, coefficient `j` encloses `(hermitePolynomial (s t) (aS (s t)) m).coeff j`. -/
theorem targetU_sound (hg : Good N S B W) (hS2 : 2 ≤ S) {sTM A : TM} {s : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sTM s) (hs0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ s t)
    (hA : Encl (mkCtx N S B W) A (fun t => aS (s t))) (P : Par) (hP : P.mode ≤ 1) {D : ℕ} (m : Fin 5 → ℕ)
    (hm : Profile.Valid D m)
    (hok : allOkL ((targetCoeffsU (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).drop 1) = true)
    (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ D) :
    Encl (mkCtx N S B W) ((targetCoeffsU (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).getD j zeroTM)
      (fun t => (hermitePolynomial (s t) (aS (s t)) m).coeff j) := by
  have e : targetCoeffsU (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A =
      (targetCoeffsU0 (mkCtx (N + P.dN) S B W) P [m 0, m 1, m 2, m 3, m 4]
        (liftTo (mkCtx N S B W) (mkCtx (N + P.dN) S B W) sTM) (liftTo (mkCtx N S B W) (mkCtx (N + P.dN) S B W) A)).map
        (truncTo (mkCtx (N + P.dN) S B W) (mkCtx N S B W) (innerOk (mkCtx N S B W) P.dN)) := rfl
  rw [e] at hok ⊢
  have hsum : ∑ i, m i = D + 1 := hm.1
  rw [profile_total] at hsum
  have hjl : j < (targetCoeffsU0 (mkCtx (N + P.dN) S B W) P [m 0, m 1, m 2, m 3, m 4]
      (liftTo (mkCtx N S B W) (mkCtx (N + P.dN) S B W) sTM)
      (liftTo (mkCtx N S B W) (mkCtx (N + P.dN) S B W) A)).length := by
    rw [targetCoeffsU0_length]; omega
  have hokj := allOkL_drop1 _ hok j hj1 (by rw [List.length_map]; exact hjl)
  rw [getD_map_lt _ _ _ zeroTM _ hjl] at hokj ⊢
  refine inner_trunc hg P.dN (fun hg2 => ?_) hokj
  have hN : N ≤ N + P.dN := Nat.le_add_right N P.dN
  exact targetU0_eok hg2 hS2 (liftTo_sound hg hN hs) hs0 (liftTo_sound hg hN hA) P hP m hm j hj1 hj

/-- **Riesz-balanced targets** (mode 2, `targetCoeffs` at order `N + P.dN`): for `1 ≤ j ≤ D`, coefficient `j`
encloses `balancedMultiplier cR (s t) · (hermitePolynomial (s t) (aS (s t)) m).coeff j`. -/
theorem targetR_sound (hg : Good N S B W) (hS2 : 2 ≤ S) {sTM A : TM} {s : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sTM s) (hs0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ s t)
    (hA : Encl (mkCtx N S B W) A (fun t => aS (s t))) (P : Par) (hP : 2 ≤ P.mode) {D : ℕ} (m : Fin 5 → ℕ)
    (hm : Profile.Valid D m)
    (hok : allOkL ((targetCoeffs (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).drop 1) = true)
    (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ D) :
    Encl (mkCtx N S B W) ((targetCoeffs (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).getD j zeroTM)
      (fun t => Blueprint.CAP.balancedMultiplier (P.cR : ℝ) (s t) * (hermitePolynomial (s t) (aS (s t)) m).coeff j) := by
  have e : targetCoeffs (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A =
      (targetCoeffs0 (mkCtx (N + P.dN) S B W) P [m 0, m 1, m 2, m 3, m 4]
        (liftTo (mkCtx N S B W) (mkCtx (N + P.dN) S B W) sTM) (liftTo (mkCtx N S B W) (mkCtx (N + P.dN) S B W) A)).map
        (truncTo (mkCtx (N + P.dN) S B W) (mkCtx N S B W) (innerOk (mkCtx N S B W) P.dN)) := rfl
  rw [e] at hok ⊢
  have hsum : ∑ i, m i = D + 1 := hm.1
  rw [profile_total] at hsum
  have hjl : j < (targetCoeffs0 (mkCtx (N + P.dN) S B W) P [m 0, m 1, m 2, m 3, m 4]
      (liftTo (mkCtx N S B W) (mkCtx (N + P.dN) S B W) sTM)
      (liftTo (mkCtx N S B W) (mkCtx (N + P.dN) S B W) A)).length := by
    rw [targetCoeffs0_length]; omega
  have hokj := allOkL_drop1 _ hok j hj1 (by rw [List.length_map]; exact hjl)
  rw [getD_map_lt _ _ _ zeroTM _ hjl] at hokj ⊢
  refine inner_trunc hg P.dN (fun hg2 => ?_) hokj
  have hN : N ≤ N + P.dN := Nat.le_add_right N P.dN
  exact targetR0_eok hg2 hS2 (liftTo_sound hg hN hs) hs0 (liftTo_sound hg hN hA) P hP m hm j hj1 hj

/-- **D12 form** (F2a statement): with `D12.hfun s m j x = (hermitePolynomial (s x) (aS (s x)) m).coeff (j+1)`,
`∀ j : Fin 12, Encl c (targetCoeffsU … |>.getD (j+1) zeroTM) (D12.hfun s m j)`. -/
theorem targetTMs_sound (hg : Good N S B W) (hS2 : 2 ≤ S) {sTM A : TM} {s : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sTM s) (hs0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ s t)
    (hA : Encl (mkCtx N S B W) A (fun t => aS (s t))) (P : Par) (hP : P.mode ≤ 1) (m : Fin 5 → ℕ)
    (hm : Profile.Valid 12 m)
    (hok : allOkL ((targetCoeffsU (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).drop 1) = true) (j : Fin 12) :
    Encl (mkCtx N S B W) ((targetCoeffsU (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (s x) (aS (s x)) m).coeff (j.val + 1)) :=
  targetU_sound hg hS2 hs hs0 hA P hP m hm hok (j.val + 1) (by omega) (by omega)

/-- **D14 form** (unit balance, `D = 14`). -/
theorem targetTMs14_sound (hg : Good N S B W) (hS2 : 2 ≤ S) {sTM A : TM} {s : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sTM s) (hs0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ s t)
    (hA : Encl (mkCtx N S B W) A (fun t => aS (s t))) (P : Par) (hP : P.mode ≤ 1) (m : Fin 5 → ℕ)
    (hm : Profile.Valid 14 m)
    (hok : allOkL ((targetCoeffsU (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).drop 1) = true) (j : Fin 14) :
    Encl (mkCtx N S B W) ((targetCoeffsU (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (s x) (aS (s x)) m).coeff (j.val + 1)) :=
  targetU_sound hg hS2 hs hs0 hA P hP m hm hok (j.val + 1) (by omega) (by omega)

/-- Riesz-balanced Hermite coefficient `j + 1` at exponent `s x`, normalization `β x = balancedMultiplier c (s x)`:
the D16/D18 analogue of `CoeffMap.D12.hfun` (`= β x · (hermitePolynomial (s x) (aS (s x)) m).coeff (j+1)`, the
summand of `CoeffMap.retained_target_sum` with this `β`). -/
noncomputable def hfunR (c : ℝ) (s : ℝ → ℝ) (m : Fin 5 → ℕ) {D : ℕ} (j : Fin D) (x : ℝ) : ℝ :=
  Blueprint.CAP.balancedMultiplier c (s x) * (hermitePolynomial (s x) (aS (s x)) m).coeff (j.val + 1)

/-- **Riesz form** (`D = 16, 18`): `∀ j : Fin D, Encl c (targetCoeffs … |>.getD (j+1) zeroTM) (hfunR P.cR s m j)`. -/
theorem targetTMsR_sound (hg : Good N S B W) (hS2 : 2 ≤ S) {sTM A : TM} {s : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sTM s) (hs0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ s t)
    (hA : Encl (mkCtx N S B W) A (fun t => aS (s t))) (P : Par) (hP : 2 ≤ P.mode) {D : ℕ} (m : Fin 5 → ℕ)
    (hm : Profile.Valid D m)
    (hok : allOkL ((targetCoeffs (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).drop 1) = true) (j : Fin D) :
    Encl (mkCtx N S B W) ((targetCoeffs (mkCtx N S B W) P [m 0, m 1, m 2, m 3, m 4] sTM A).getD (j.val + 1) zeroTM)
      (hfunR (P.cR : ℝ) s m j) :=
  targetR_sound hg hS2 hs hs0 hA P hP m hm hok (j.val + 1) (by omega) (by omega)

#print axioms targetCoeffs_gen
#print axioms targetU0_eok
#print axioms targetU_sound
#print axioms targetR_sound
#print axioms targetTMs_sound
#print axioms targetTMs14_sound
#print axioms targetTMsR_sound

end ThomsonCompact.Target

end

-- ===================== Direct8.V2.Math =====================
section


/-!
# Version 2: the certificate from a system of linear equations

`certificate_of_system`: factors `L_b`, 100 symmetric directions `D_j`, 100 linear functionals and a left
witness of the system of the corrections give the certificate of the existing proof, with the Gram family
`W_b = L_b (1 + ∑ c_j D_j) L_b^T`. No checker here: this is the mathematical statement that the kernel check
has to establish.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open Blueprint.Thomson.Finite

/-- the Gram polynomial of a family of matrices that need not be symmetric -/
def gramPolyM (a : ℝ) (d : ℕ) (p : MomentPivots d) (M : GramMatrices d) : Poly3 :=
  ∑ b : GramBlock d, ∑ i, ∑ j, MvPolynomial.C (M b i j) * gramKernel a d p b i j

theorem gramPoly_eq (a : ℝ) (d : ℕ) (p : MomentPivots d) (W : GramFamily d) :
    gramPoly a d p W = gramPolyM a d p W.val := rfl

theorem gramPolyM_add (a : ℝ) (d : ℕ) (p : MomentPivots d) (M N : GramMatrices d) :
    gramPolyM a d p (M + N) = gramPolyM a d p M + gramPolyM a d p N := by
  simp only [gramPolyM, Pi.add_apply, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem gramPolyM_smul (a : ℝ) (d : ℕ) (p : MomentPivots d) (c : ℝ) (M : GramMatrices d) :
    gramPolyM a d p (c • M) = c • gramPolyM a d p M := by
  simp only [gramPolyM, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
    MvPolynomial.smul_eq_C_mul, mul_assoc]

theorem gramPolyM_sum (a : ℝ) (d : ℕ) (p : MomentPivots d) {ι : Type*} (s : Finset ι) (M : ι → GramMatrices d) :
    gramPolyM a d p (∑ j ∈ s, M j) = ∑ j ∈ s, gramPolyM a d p (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [gramPolyM]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, gramPolyM_add, ih]

/-- `L V Lᵀ` in every block -/
def conj {d : ℕ} (L V : GramMatrices d) : GramMatrices d := fun b => L b * V b * (L b).transpose

theorem conj_add {d : ℕ} (L V U : GramMatrices d) : conj L (V + U) = conj L V + conj L U := by
  funext b; simp [conj, Matrix.mul_add, Matrix.add_mul]

theorem conj_smul {d : ℕ} (L V : GramMatrices d) (c : ℝ) : conj L (c • V) = c • conj L V := by
  funext b; simp [conj]

theorem conj_sum {d : ℕ} (L : GramMatrices d) {ι : Type*} (s : Finset ι) (V : ι → GramMatrices d) :
    conj L (∑ j ∈ s, V j) = ∑ j ∈ s, conj L (V j) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext b; simp [conj]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, conj_add, ih]

theorem conj_symm {d : ℕ} (L V : GramMatrices d) (hV : ∀ b, (V b).IsSymm) (b : GramBlock d) :
    (conj L V b).IsSymm := by
  show (L b * V b * (L b).transpose).transpose = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, (hV b).eq]
  exact (Matrix.mul_assoc _ _ _).symm

theorem card_retained12 : Fintype.card (RetainedIndex 12) = 100 := by
  rw [Fintype.card_coe]
  decide +kernel

/-- the certificate of the degree `2 d` from its witness with the half degree `d` -/
theorem certificate_intro (s a : ℝ) (d : ℕ) (m : Fin 5 → ℕ) (hs : 0 ≤ s) (ha : physical a) (hroot : Blueprint.Thomson.F s a = 0)
    (hact : ActiveDegree (2 * d)) (hm : Profile.Valid (2 * d) m) (p : MomentPivots d) (β : ℝ) (W : GramFamily d)
    (hp : ValidMomentPivots p) (hβ : 0 < β) (hW : ∀ b, (W.val b).PosDef)
    (heq : gramPoly a d p W = normalizedTarget s a β m) : Certificate s a (2 * d) m := by
  have h : 2 * d / 2 = d := Nat.mul_div_cancel_left d (by norm_num)
  refine ⟨hs, ha, hroot, hact, hm, ?_⟩
  rw [h]
  exact ⟨p, β, W, hp, hβ, hW, heq⟩

/-- **The certificate from the system of the corrections**, for the half degree `d`, with `n` directions and
functionals (`n` the dimension of the space of the compatible polynomials) and the factor `β` of the target. -/
theorem certificate_of_system (s : ℝ) (hs : 0 ≤ s) (d : ℕ) (hd6 : 6 ≤ d) (hd9 : d ≤ 9) (hact : ActiveDegree (2 * d))
    (m : Fin 5 → ℕ) (hm : Profile.Valid (2 * d) m) (p : MomentPivots d) (hp : ValidMomentPivots p)
    (β : ℝ) (hβ : 0 < β) (L : GramMatrices d) (hL : ∀ b, IsUnit (L b))
    (n : ℕ) (hn : Fintype.card (RetainedIndex (2 * d)) = n)
    (D : Fin n → GramMatrices d) (hDs : ∀ j b, (D j b).IsSymm) (hDr : ∀ j b i, ∑ k, |D j b i k| ≤ 2)
    (lam : Fin n → (Poly3 →ₗ[ℝ] ℝ))
    (Ch : Matrix (Fin n) (Fin n) ℝ) (dd : Fin n → ℝ) (hd0 : ∀ j, 0 < dd j) (hd1 : ∀ j, dd j ≤ 1) (q E : ℝ)
    (hG : ∀ i, ∑ j, dd j * |∑ l, Ch i l * lam l (gramPolyM (aS s) d p (conj L (D j))) -
      (if i = j then (dd i)⁻¹ else 0)| ≤ q)
    (hE : ∀ i, |∑ l, Ch i l * lam l (normalizedTarget s (aS s) β m - gramPolyM (aS s) d p (conj L 1))| ≤ E)
    (hfin : q + 2 * n * E < 1) : Certificate s (aS s) (2 * d) m := by
  classical
  have ha := aS_physical s hs
  have hroot := (aS_mem_and_root s hs).2
  have hq : q < 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simpa using hfin
    · have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE ⟨0, h0⟩)
      have : (0 : ℝ) ≤ 2 * n * E := by positivity
      linarith
  -- the space and its dimension
  let e := compatible_coordinate_quotient (aS s) ha (2 * d) (by omega)
  have : FiniteDimensional ℝ (Compatible (aS s) (2 * d)) := Module.Finite.equiv e.symm
  have hV : Module.finrank ℝ (Compatible (aS s) (2 * d)) = n := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, hn]
  have hone : ∀ b : GramBlock d, ((1 : GramMatrices d) b).IsSymm := fun b => Matrix.isSymm_one
  have hmemM : ∀ (V : GramMatrices d), (∀ b, (V b).IsSymm) →
      gramPolyM (aS s) d p (conj L V) ∈ Compatible (aS s) (2 * d) := fun V hV' =>
    gramPoly_compatible (aS s) ha d hd6 hd9 p hp ⟨conj L V, conj_symm L V hV'⟩
  let g : Fin n → Compatible (aS s) (2 * d) := fun j => ⟨_, hmemM (D j) (hDs j)⟩
  let f : Compatible (aS s) (2 * d) := ⟨normalizedTarget s (aS s) β m - gramPolyM (aS s) d p (conj L 1),
    Submodule.sub_mem _ (normalizedTarget_compatible s (aS s) β (2 * d) m hs ha hroot hm) (hmemM 1 hone)⟩
  let Λ : Compatible (aS s) (2 * d) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun l => (lam l).comp (Compatible (aS s) (2 * d)).subtype)
  obtain ⟨c, hc, hcb⟩ := correction_exists hV g Λ Ch dd hd0 q hq hG f E hE
  have hE0 : ∀ j : Fin n, 0 ≤ E := fun j => (abs_nonneg _).trans (hE j)
  have hcb' : ∀ j, |c j| ≤ E / (1 - q) := fun j => by
    have h1 : 0 ≤ E / (1 - q) := div_nonneg (hE0 j) (by linarith)
    calc |c j| ≤ dd j * (E / (1 - q)) := hcb j
      _ ≤ 1 * (E / (1 - q)) := mul_le_mul_of_nonneg_right (hd1 j) h1
      _ = E / (1 - q) := one_mul _
  -- the corrected family
  let Δ : GramMatrices d := ∑ j, c j • D j
  have hΔs : ∀ b i k, Δ b i k = Δ b k i := by
    intro b i k
    simp only [Δ, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl (fun j _ => by rw [← (hDs j b).apply i k])
  have hΔr : ∀ b i, ∑ k, |Δ b i k| < 1 := by
    intro b i
    have h1 : ∀ k, |Δ b i k| ≤ ∑ j, |c j| * |D j b i k| := by
      intro k
      simp only [Δ, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j _ => abs_mul _ _)))
    have h2 : ∑ k, |Δ b i k| ≤ ∑ j, |c j| * 2 := by
      calc ∑ k, |Δ b i k| ≤ ∑ k, ∑ j, |c j| * |D j b i k| := Finset.sum_le_sum (fun k _ => h1 k)
        _ = ∑ j, |c j| * ∑ k, |D j b i k| := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
        _ ≤ ∑ j, |c j| * 2 := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hDr j b i) (abs_nonneg _))
    have h3 : ∑ j : Fin n, |c j| * 2 ≤ ∑ _j : Fin n, (E / (1 - q)) * 2 :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcb' j) (by norm_num))
    have h4 : ∑ _j : Fin n, (E / (1 - q)) * 2 = 2 * n * E / (1 - q) := by
      simp [Finset.sum_const, Finset.card_univ]; ring
    have h5 : 2 * n * E / (1 - q) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  have hWs : ∀ b, (conj L (1 + Δ) b).IsSymm := by
    apply conj_symm
    intro b
    refine Matrix.IsSymm.ext (fun i k => ?_)
    simp only [Pi.add_apply, Matrix.add_apply]
    rw [(hone b).apply i k, hΔs b k i]
  refine certificate_intro s (aS s) d m hs ha hroot hact hm p β ⟨conj L (1 + Δ), hWs⟩ hp hβ ?_ ?_
  · intro b
    exact posDef_factor (L b) (Δ b) (hL b) (hΔs b) (hΔr b)
  · show gramPolyM (aS s) d p (conj L (1 + Δ)) = _
    have hf : (f : Poly3) = ∑ j, c j • (g j : Poly3) := by
      have := congrArg (Subtype.val) hc
      simpa using this
    rw [conj_add, gramPolyM_add]
    simp only [Δ]
    rw [conj_sum, gramPolyM_sum]
    have hg : ∀ j, gramPolyM (aS s) d p (conj L (c j • D j)) = c j • (g j : Poly3) := by
      intro j; rw [conj_smul, gramPolyM_smul]
    simp only [hg]
    rw [← hf]
    show _ + (normalizedTarget s (aS s) β m - gramPolyM (aS s) d p (conj L 1)) = _
    ring

end Direct8.V2
end
end

-- ===================== Direct8.V2.Eval =====================
section


/-!
# Version 2: values of the Gram polynomial at a point

The value of `gramPolyM a d p (L V Lᵀ)` at a point is a sum over the blocks. For a scalar block it is the
average over the permutations of the coordinates of `weight · φᵀ V φ` with `φ = Lᵀ f`, `f` the values of the
kernel features (`eval_scalar_block`). For a moment block it is a sum over pairs of coordinates of
`Q_k · φ(x)ᵀ V φ(y)` with `φ(x) = (N L)ᵀ (x^r)_r` (`eval_moment_block`, `moment_value`).
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open Blueprint.Thomson.Finite Blueprint.Thomson

/-- `uᵀ V v` -/
def quad {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : ℝ := ∑ k, ∑ l, u k * V k l * v l

/-- `Lᵀ f` -/
def tvec {ι : Type} [Fintype ι] {n : ℕ} (L : Matrix ι (Fin n) ℝ) (f : ι → ℝ) : Fin n → ℝ := fun k => ∑ i, L i k * f i

theorem quad_eq {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : quad V u v = u ⬝ᵥ V.mulVec v := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem tvec_eq {ι : Type} [Fintype ι] {n : ℕ} (L : Matrix ι (Fin n) ℝ) (f : ι → ℝ) : tvec L f = L.transpose.mulVec f := by
  funext k; simp [tvec, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

theorem quad_symm {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (hV : V.IsSymm) (u v : Fin n → ℝ) :
    quad V u v = quad V v u := by
  unfold quad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [← hV.apply k l]; ring

theorem sum_conj_mul {ι : Type} [Fintype ι] {n : ℕ} (L : Matrix ι (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (f g : ι → ℝ) :
    ∑ i, ∑ j, (L * V * L.transpose) i j * (f i * g j) = quad V (tvec L f) (tvec L g) := by
  have h : ∑ i, ∑ j, (L * V * L.transpose) i j * (f i * g j) = f ⬝ᵥ (L * V * L.transpose).mulVec g := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [h, quad_eq, tvec_eq, tvec_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose, Matrix.mulVec_transpose]

/-! ## The blocks -/

theorem eval_gramPolyM (a : ℝ) (d : ℕ) (p : MomentPivots d) (M : GramMatrices d) (y : Fin 3 → ℝ) :
    MvPolynomial.eval y (gramPolyM a d p M) =
      (∑ k : Fin d, ∑ i, ∑ j, M (.inl k) i j * MvPolynomial.eval y (momentBilinearKernel a d p k i j)) +
      (∑ b : ScalarBlockName, ∑ i, ∑ j, M (.inr b) i j * MvPolynomial.eval y (scalarBilinearKernel b a d i j)) := by
  simp only [gramPolyM, map_add, map_sum, map_mul, MvPolynomial.eval_C, Fintype.sum_sum_type]
  rfl

/-- a weighted sum of two quadratic forms over an index set -/
theorem sum_conj_weighted {μ : Type} [Fintype μ] {n : ℕ} {ι : Type} [Fintype ι] (L : Matrix μ (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (w : ι → ℝ) (f0 f1 : ι → μ → ℝ) (c κ : ℝ) :
    ∑ i, ∑ j, (L * V * L.transpose) i j * (κ * ∑ σ, w σ * (f0 σ i * f0 σ j + c * (f1 σ i * f1 σ j))) =
      κ * ∑ σ, w σ * (quad V (tvec L (f0 σ)) (tvec L (f0 σ)) + c * quad V (tvec L (f1 σ)) (tvec L (f1 σ))) := by
  have h1 : ∀ σ, quad V (tvec L (f0 σ)) (tvec L (f0 σ)) + c * quad V (tvec L (f1 σ)) (tvec L (f1 σ)) =
      ∑ i, ∑ j, (L * V * L.transpose) i j * (f0 σ i * f0 σ j + c * (f1 σ i * f1 σ j)) := by
    intro σ
    rw [← sum_conj_mul, ← sum_conj_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [h1]
  calc ∑ i, ∑ j, (L * V * L.transpose) i j * (κ * ∑ σ, w σ * (f0 σ i * f0 σ j + c * (f1 σ i * f1 σ j)))
      = ∑ i, ∑ j, ∑ σ, κ * (w σ * ((L * V * L.transpose) i j * (f0 σ i * f0 σ j + c * (f1 σ i * f1 σ j)))) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun σ _ => by ring)
    _ = ∑ i, ∑ σ, ∑ j, κ * (w σ * ((L * V * L.transpose) i j * (f0 σ i * f0 σ j + c * (f1 σ i * f1 σ j)))) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ σ, ∑ i, ∑ j, κ * (w σ * ((L * V * L.transpose) i j * (f0 σ i * f0 σ j + c * (f1 σ i * f1 σ j)))) :=
        Finset.sum_comm
    _ = κ * ∑ σ, w σ * ∑ i, ∑ j, (L * V * L.transpose) i j * (f0 σ i * f0 σ j + c * (f1 σ i * f1 σ j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]

/-- A scalar block with the matrix `L V Lᵀ`. -/
theorem eval_scalar_block (b : ScalarBlockName) (a : ℝ) (d : ℕ)
    (L V : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) (y : Fin 3 → ℝ) :
    ∑ i, ∑ j, (L * V * L.transpose) i j * MvPolynomial.eval y (scalarBilinearKernel b a d i j) =
      (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), MvPolynomial.eval (y ∘ σ) (scalarWeightPoly b) *
        (quad V (tvec L (fun i => MvPolynomial.eval (y ∘ σ) (scalarFeature b a d 0 i)))
            (tvec L (fun i => MvPolynomial.eval (y ∘ σ) (scalarFeature b a d 0 i))) +
          (if scalarBlockStandard b then (1 / 3 : ℝ) else 0) *
            quad V (tvec L (fun i => MvPolynomial.eval (y ∘ σ) (scalarFeature b a d 1 i)))
              (tvec L (fun i => MvPolynomial.eval (y ∘ σ) (scalarFeature b a d 1 i)))) := by
  have hk : ∀ i j, MvPolynomial.eval y (scalarBilinearKernel b a d i j) =
      (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), MvPolynomial.eval (y ∘ σ) (scalarWeightPoly b) *
        (MvPolynomial.eval (y ∘ σ) (scalarFeature b a d 0 i) * MvPolynomial.eval (y ∘ σ) (scalarFeature b a d 0 j) +
          (if scalarBlockStandard b then (1 / 3 : ℝ) else 0) *
            (MvPolynomial.eval (y ∘ σ) (scalarFeature b a d 1 i) *
              MvPolynomial.eval (y ∘ σ) (scalarFeature b a d 1 j))) := by
    intro i j
    rw [scalarBilinearKernel, eval_reynolds_sum]
    simp only [map_mul, map_add, MvPolynomial.eval_C]
  simp only [hk]
  exact sum_conj_weighted L V _ _ _ _ _

/-- sums of products of entries as a trace -/
theorem sum_mul_eq_trace {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    ∑ r, ∑ c, A r c * B r c = (A * B.transpose).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem sum_sandwich {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i, ∑ j, M i j * ∑ r, ∑ c, N r i * N c j * R r c = ∑ r, ∑ c, (N * M * N.transpose) r c * R r c := by
  have h1 : ∀ i j, ∑ r, ∑ c, N r i * N c j * R r c = (N.transpose * R * N) i j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun r _ => by ring))
  simp only [h1]
  rw [sum_mul_eq_trace, sum_mul_eq_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- A moment block with the matrix `L V Lᵀ`: the sandwich with the kernel matrix. -/
theorem eval_moment_block (a : ℝ) (d : ℕ) (p : MomentPivots d) (k : Fin d)
    (L V : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ) (y : Fin 3 → ℝ) :
    ∑ i, ∑ j, (L * V * L.transpose) i j * MvPolynomial.eval y (momentBilinearKernel a d p k i j) =
      ∑ r, ∑ c, ((momentKernelMatrix a d p k * L) * V * (momentKernelMatrix a d p k * L).transpose) r c *
        MvPolynomial.eval y (kernelRPoly k.val r.val c.val) := by
  have hk : ∀ i j, MvPolynomial.eval y (momentBilinearKernel a d p k i j) =
      ∑ r, ∑ c, momentKernelMatrix a d p k r i * momentKernelMatrix a d p k c j *
        (Matrix.of fun r c : Fin (d - k.val + 1) => MvPolynomial.eval y (kernelRPoly k.val r.val c.val)) r c := by
    intro i j
    simp only [momentBilinearKernel, map_sum, map_mul, MvPolynomial.eval_C, Matrix.of_apply]
  simp only [hk]
  rw [sum_sandwich]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.of_apply]

/-! ## The moment kernels as sums over pairs -/

/-- the term of a pair of coordinates: `Q_k(x, y, z) · φ(x)ᵀ V φ(y)`, `φ(x) = νᵀ (x^r)_r` -/
def momPairF {m n : ℕ} (k : ℕ) (ν : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (x y z : ℝ) : ℝ :=
  GenericMoments.kernelQ k x y z * quad V (tvec ν (fun r => x ^ r.val)) (tvec ν (fun r => y ^ r.val))

theorem sum_Sfun {m n : ℕ} (k : ℕ) (ν : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (u v t : ℝ) :
    ∑ r, ∑ c, (ν * V * ν.transpose) r c * GenericMoments.Sfun k r.val c.val u v t =
      GenericMoments.symEval (momPairF k ν V) u v t := by
  have h : ∀ x y z : ℝ, momPairF k ν V x y z =
      ∑ r : Fin m, ∑ c : Fin m, (ν * V * ν.transpose) r c * (x ^ r.val * y ^ c.val * GenericMoments.kernelQ k x y z) := by
    intro x y z
    rw [momPairF, ← sum_conj_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  simp only [GenericMoments.symEval, h]
  simp only [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
  simp only [GenericMoments.Sfun, GenericMoments.symEval]
  ring

/-- `φ(x)ᵀ V φ(y)` for the moment features `φ(x) = νᵀ (x^r)_r` -/
def momB {m n : ℕ} (ν : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (x y : ℝ) : ℝ :=
  quad V (tvec ν (fun r => x ^ r.val)) (tvec ν (fun r => y ^ r.val))

theorem momPairF_eq {m n : ℕ} (k : ℕ) (ν : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (x y z : ℝ) :
    momPairF k ν V x y z = GenericMoments.kernelQ k x y z * momB ν V x y := rfl

theorem kernelQ_swap (k : ℕ) (x y z : ℝ) : GenericMoments.kernelQ k x y z = GenericMoments.kernelQ k y x z := by
  induction k using Nat.twoStepInduction with
  | zero => simp [GenericMoments.kernelQ]
  | one => simp [GenericMoments.kernelQ]; ring
  | more k h0 h1 => simp only [GenericMoments.kernelQ, h0, h1]; ring

theorem kernelQ_one_mid (k : ℕ) (w : ℝ) : GenericMoments.kernelQ k w 1 w = if k = 0 then 1 else 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [GenericMoments.kernelQ]
  | one => simp [GenericMoments.kernelQ]
  | more k h0 h1 => simp [GenericMoments.kernelQ]

theorem kernelQ_diag (k : ℕ) (w : ℝ) : GenericMoments.kernelQ k w w 1 = (1 - w ^ 2) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [GenericMoments.kernelQ]
  | one => simp [GenericMoments.kernelQ]; ring
  | more k h0 h1 => simp only [GenericMoments.kernelQ, h0, h1]; ring

/-- the terms of one coordinate `w` (from the points `(w, w, 1)`) -/
def momSingle {m n : ℕ} (k : ℕ) (ν : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (w : ℝ) : ℝ :=
  (1 / 3) * (1 - w ^ 2) ^ k * momB ν V w w + (2 / 3) * (if k = 0 then 1 else 0) * momB ν V w 1

/-- **A moment block as a sum over pairs of coordinates.** -/
theorem moment_block_value {m n : ℕ} (k : ℕ) (ν : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (hV : V.IsSymm) (u v t : ℝ) :
    ∑ r, ∑ c, (ν * V * ν.transpose) r c * GenericMoments.Rfun k r.val c.val u v t =
      2 * (GenericMoments.kernelQ k u v t * momB ν V u v + GenericMoments.kernelQ k u t v * momB ν V u t +
        GenericMoments.kernelQ k v t u * momB ν V v t) +
      (momSingle k ν V u + momSingle k ν V v + momSingle k ν V t) +
      (if k = 0 then 1 else 0) / 7 * ∑ r, ∑ c, (ν * V * ν.transpose) r c := by
  have hB : ∀ x y, momB ν V x y = momB ν V y x := fun x y => quad_symm V hV _ _
  have hS := sum_Sfun k ν V u v t
  have hu := sum_Sfun k ν V u u 1
  have hv := sum_Sfun k ν V v v 1
  have ht := sum_Sfun k ν V t t 1
  have e1 : GenericMoments.symEval (momPairF k ν V) u v t =
      (GenericMoments.kernelQ k u v t * momB ν V u v + GenericMoments.kernelQ k u t v * momB ν V u t +
        GenericMoments.kernelQ k v t u * momB ν V v t) / 3 := by
    simp only [GenericMoments.symEval, momPairF_eq]
    rw [kernelQ_swap k v u t, kernelQ_swap k t u v, kernelQ_swap k t v u, hB v u, hB t u, hB t v]
    ring
  have e2 : ∀ w, GenericMoments.symEval (momPairF k ν V) w w 1 = momSingle k ν V w := by
    intro w
    simp only [GenericMoments.symEval, momPairF_eq, momSingle]
    rw [kernelQ_swap k 1 w w, hB 1 w, kernelQ_one_mid, kernelQ_diag]
    ring
  have hsum : ∑ r, ∑ c, (ν * V * ν.transpose) r c * GenericMoments.Rfun k r.val c.val u v t =
      6 * (∑ r, ∑ c, (ν * V * ν.transpose) r c * GenericMoments.Sfun k r.val c.val u v t) +
      (∑ r, ∑ c, (ν * V * ν.transpose) r c * GenericMoments.Sfun k r.val c.val u u 1) +
      (∑ r, ∑ c, (ν * V * ν.transpose) r c * GenericMoments.Sfun k r.val c.val v v 1) +
      (∑ r, ∑ c, (ν * V * ν.transpose) r c * GenericMoments.Sfun k r.val c.val t t 1) +
      (if k = 0 then 1 else 0) / 7 * ∑ r, ∑ c, (ν * V * ν.transpose) r c := by
    simp only [GenericMoments.Rfun, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
    ring
  rw [hsum, hS, hu, hv, ht, e1, e2, e2, e2]
  ring

/-- the value of a moment block at a point, in terms of the pairs -/
theorem eval_moment_block_pairs (a : ℝ) (d : ℕ) (p : MomentPivots d) (k : Fin d)
    (L V : Matrix (Fin (d - k.val)) (Fin (d - k.val)) ℝ) (hV : V.IsSymm) (y : Fin 3 → ℝ) :
    ∑ i, ∑ j, (L * V * L.transpose) i j * MvPolynomial.eval y (momentBilinearKernel a d p k i j) =
      2 * (GenericMoments.kernelQ k.val (y 0) (y 1) (y 2) * momB (momentKernelMatrix a d p k * L) V (y 0) (y 1) +
        GenericMoments.kernelQ k.val (y 0) (y 2) (y 1) * momB (momentKernelMatrix a d p k * L) V (y 0) (y 2) +
        GenericMoments.kernelQ k.val (y 1) (y 2) (y 0) * momB (momentKernelMatrix a d p k * L) V (y 1) (y 2)) +
      (momSingle k.val (momentKernelMatrix a d p k * L) V (y 0) + momSingle k.val (momentKernelMatrix a d p k * L) V (y 1) +
        momSingle k.val (momentKernelMatrix a d p k * L) V (y 2)) +
      (if k.val = 0 then 1 else 0) / 7 *
        ∑ r, ∑ c, ((momentKernelMatrix a d p k * L) * V * (momentKernelMatrix a d p k * L).transpose) r c := by
  have hy : y = ![y 0, y 1, y 2] := by
    funext i; fin_cases i <;> rfl
  rw [eval_moment_block]
  conv_lhs => rw [hy]
  simp only [kernelRPoly_eval]
  exact moment_block_value k.val _ V hV (y 0) (y 1) (y 2)

/-! ## The target -/

theorem eval_normalizedTarget (s a β : ℝ) (m : Fin 5 → ℕ) (y : Fin 3 → ℝ) :
    MvPolynomial.eval y (normalizedTarget s a β m) =
      β * (((hermitePolynomial s a m).eval (y 0) + (hermitePolynomial s a m).eval (y 1) +
        (hermitePolynomial s a m).eval (y 2)) / 3 - Ehat s (X a) / 28) := by
  rw [normalizedTarget, map_mul, MvPolynomial.eval_C, centeredPolynomial_eval]

end Direct8.V2
end
end

-- ===================== Direct8.V2.Real =====================
section


/-!
# Version 2: the two error estimates of the certificate (real numbers)

* `contact_error`: the rows of the pivot features of `N L` are determined by the vanishing of the transformed
  features at the contact triples. If `V` is the contact matrix of the pivot features, `U` a witness with
  `‖U V - I‖ ≤ q ≤ 1/2` (row sums) and the transformed features of the certificate have the values `φ` at the
  contact rows, then the error `δ` of the pivot rows (`V δ = -φ`) is at most `Φ (cu_v + 2 q cu_max)`.
* `quad_error`: the error of `φᵀ D φ'` if `φ`, `φ'` are replaced by approximations, for a symmetric direction
  `D` with row sums at most `2`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2

theorem contact_error {n : ℕ} (V U : Matrix (Fin n) (Fin n) ℝ) (q : ℝ)
    (hq : ∀ j, ∑ v, |(U * V - 1) j v| ≤ q) (hq2 : q ≤ 1 / 2)
    (δ φ : Fin n → ℝ) (hδ : ∀ r, ∑ v, V r v * δ v = -φ r)
    (Φ : ℝ) (hΦ : ∀ r, |φ r| ≤ Φ) (cu : Fin n → ℝ) (hcu : ∀ j, ∑ r, |U j r| ≤ cu j)
    (cm : ℝ) (hcm : ∀ j, cu j ≤ cm) :
    ∀ v, |δ v| ≤ Φ * (cu v + 2 * q * cm) := by
  intro v0
  have hΦ0 : 0 ≤ Φ := le_trans (abs_nonneg _) (hΦ v0)
  have hq0 : 0 ≤ q := le_trans (Finset.sum_nonneg (fun v _ => abs_nonneg _)) (hq v0)
  have hcu0 : ∀ j, 0 ≤ cu j := fun j => le_trans (Finset.sum_nonneg (fun r _ => abs_nonneg _)) (hcu j)
  have hcm0 : 0 ≤ cm := le_trans (hcu0 v0) (hcm v0)
  -- the identity `δ = -(U V - 1) δ - U φ`
  have hid : ∀ j, δ j = -(∑ v, (U * V - 1) j v * δ v) - ∑ r, U j r * φ r := by
    intro j
    have h1 : ∑ v, (U * V) j v * δ v = -∑ r, U j r * φ r := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have := hδ r
      calc ∑ v, U j r * V r v * δ v = U j r * ∑ v, V r v * δ v := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
        _ = -(U j r * φ r) := by rw [this]; ring
    have h2 : ∑ v, (U * V - 1) j v * δ v = ∑ v, (U * V) j v * δ v - δ j := by
      simp only [Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h2, h1]; ring
  -- bound of one entry by the maximum
  have hstep : ∀ (M : ℝ), (∀ v, |δ v| ≤ M) → ∀ j, |δ j| ≤ q * M + cu j * Φ := by
    intro M hM j
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM j)
    rw [hid j]
    have ha : |∑ v, (U * V - 1) j v * δ v| ≤ q * M := by
      calc |∑ v, (U * V - 1) j v * δ v| ≤ ∑ v, |(U * V - 1) j v * δ v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v, |(U * V - 1) j v| * M := by
            refine Finset.sum_le_sum (fun v _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hM v) (abs_nonneg _)
        _ = (∑ v, |(U * V - 1) j v|) * M := by rw [Finset.sum_mul]
        _ ≤ q * M := mul_le_mul_of_nonneg_right (hq j) hM0
    have hb : |∑ r, U j r * φ r| ≤ cu j * Φ := by
      calc |∑ r, U j r * φ r| ≤ ∑ r, |U j r * φ r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r, |U j r| * Φ := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hΦ r) (abs_nonneg _)
        _ = (∑ r, |U j r|) * Φ := by rw [Finset.sum_mul]
        _ ≤ cu j * Φ := mul_le_mul_of_nonneg_right (hcu j) hΦ0
    calc |-(∑ v, (U * V - 1) j v * δ v) - ∑ r, U j r * φ r|
        ≤ |-(∑ v, (U * V - 1) j v * δ v)| + |∑ r, U j r * φ r| := abs_sub _ _
      _ ≤ q * M + cu j * Φ := by rw [abs_neg]; exact add_le_add ha hb
  -- the maximum
  obtain ⟨jm, -, hjm⟩ := Finset.exists_max_image Finset.univ (fun v => |δ v|) ⟨v0, Finset.mem_univ _⟩
  have hmax : ∀ v, |δ v| ≤ |δ jm| := fun v => hjm v (Finset.mem_univ _)
  have h1 := hstep (|δ jm|) hmax jm
  have h2 : |δ jm| ≤ 2 * cm * Φ := by
    have : cu jm * Φ ≤ cm * Φ := mul_le_mul_of_nonneg_right (hcm jm) hΦ0
    have h3 : q * |δ jm| ≤ (1 / 2) * |δ jm| := mul_le_mul_of_nonneg_right hq2 (abs_nonneg _)
    nlinarith
  have h3 := hstep (2 * cm * Φ) (fun v => le_trans (hmax v) h2) v0
  calc |δ v0| ≤ q * (2 * cm * Φ) + cu v0 * Φ := h3
    _ = Φ * (cu v0 + 2 * q * cm) := by ring

/-- the column sums of a symmetric matrix are its row sums -/
theorem col_sum_le {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hs : D.IsSymm) (hr : ∀ i, ∑ k, |D i k| ≤ 2) (l : Fin n) :
    ∑ k, |D k l| ≤ 2 := by
  have : ∑ k, |D k l| = ∑ k, |D l k| := Finset.sum_congr rfl (fun k _ => by rw [← hs.apply k l])
  rw [this]; exact hr l

theorem quad_error {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hs : D.IsSymm) (hr : ∀ i, ∑ k, |D i k| ≤ 2)
    (φ φ' ψ ψ' : Fin n → ℝ) (ε ε' s s' : ℝ) (hε0 : 0 ≤ ε) (hε0' : 0 ≤ ε')
    (hε : ∀ k, |φ k - ψ k| ≤ ε) (hε' : ∀ k, |φ' k - ψ' k| ≤ ε')
    (hs1 : ∑ k, |ψ k| ≤ s) (hs2 : ∑ k, |ψ' k| ≤ s') :
    |quad D φ φ' - quad D ψ ψ'| ≤ 2 * (ε * s' + ε' * s + n * ε * ε') := by
  have hdec : quad D φ φ' - quad D ψ ψ' =
      (∑ k, ∑ l, (φ k - ψ k) * D k l * ψ' l) + (∑ k, ∑ l, ψ k * D k l * (φ' l - ψ' l)) +
      (∑ k, ∑ l, (φ k - ψ k) * D k l * (φ' l - ψ' l)) := by
    simp only [quad, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  have h1 : |∑ k, ∑ l, (φ k - ψ k) * D k l * ψ' l| ≤ 2 * (ε * s') := by
    rw [Finset.sum_comm]
    calc |∑ l, ∑ k, (φ k - ψ k) * D k l * ψ' l| ≤ ∑ l, ∑ k, |(φ k - ψ k) * D k l * ψ' l| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun l _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ l, ∑ k, ε * |D k l| * |ψ' l| := by
          refine Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun k _ => ?_))
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hε k) (abs_nonneg _)) (abs_nonneg _)
      _ = ∑ l, ε * (∑ k, |D k l|) * |ψ' l| := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ l, ε * 2 * |ψ' l| := by
          refine Finset.sum_le_sum (fun l _ => ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (col_sum_le D hs hr l) hε0) (abs_nonneg _)
      _ = ε * 2 * ∑ l, |ψ' l| := by rw [Finset.mul_sum]
      _ ≤ ε * 2 * s' := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = 2 * (ε * s') := by ring
  have h2 : |∑ k, ∑ l, ψ k * D k l * (φ' l - ψ' l)| ≤ 2 * (ε' * s) := by
    calc |∑ k, ∑ l, ψ k * D k l * (φ' l - ψ' l)| ≤ ∑ k, ∑ l, |ψ k * D k l * (φ' l - ψ' l)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ k, ∑ l, |ψ k| * |D k l| * ε' := by
          refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => ?_))
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hε' l) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = ∑ k, |ψ k| * (∑ l, |D k l|) * ε' := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ k, |ψ k| * 2 * ε' := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr k) (abs_nonneg _)) hε0'
      _ = (∑ k, |ψ k|) * (2 * ε') := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ s * (2 * ε') := mul_le_mul_of_nonneg_right hs1 (by positivity)
      _ = 2 * (ε' * s) := by ring
  have h3 : |∑ k, ∑ l, (φ k - ψ k) * D k l * (φ' l - ψ' l)| ≤ 2 * (n * ε * ε') := by
    calc |∑ k, ∑ l, (φ k - ψ k) * D k l * (φ' l - ψ' l)| ≤ ∑ k, ∑ l, |(φ k - ψ k) * D k l * (φ' l - ψ' l)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ k, ∑ l, ε * |D k l| * ε' := by
          refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => ?_))
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hε k) (abs_nonneg _)) (hε' l) (abs_nonneg _)
            (mul_nonneg hε0 (abs_nonneg _))
      _ = ∑ k, ε * (∑ l, |D k l|) * ε' := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ _k : Fin n, ε * 2 * ε' := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr k) hε0) hε0'
      _ = 2 * (n * ε * ε') := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hdec]
  calc |(∑ k, ∑ l, (φ k - ψ k) * D k l * ψ' l) + (∑ k, ∑ l, ψ k * D k l * (φ' l - ψ' l)) +
        (∑ k, ∑ l, (φ k - ψ k) * D k l * (φ' l - ψ' l))|
      ≤ |∑ k, ∑ l, (φ k - ψ k) * D k l * ψ' l| + |∑ k, ∑ l, ψ k * D k l * (φ' l - ψ' l)| +
        |∑ k, ∑ l, (φ k - ψ k) * D k l * (φ' l - ψ' l)| := abs_add_three _ _ _
    _ ≤ 2 * (ε * s') + 2 * (ε' * s) + 2 * (n * ε * ε') := add_le_add (add_le_add h1 h2) h3
    _ = 2 * (ε * s' + ε' * s + n * ε * ε') := by ring

end Direct8.V2
end
end

-- ===================== Direct8.V2.Feat =====================
section


/-!
# Version 2: the features of the scalar blocks by tags

A tag `Ft` (kind, exponents) names a raw feature (`rawFt`) and a kernel feature (`kernelFt`): the raw feature
minus a combination of the pivot features of its family that makes it vanish at all contact triples
(`kernelFt_expansion`, `kernelFt_vanish`). The features of the scalar blocks are the kernel
features of the tags of their free rows (`freeL`, `scalarFeature_eq`), for every degree.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open Blueprint.Thomson.Finite Blueprint.Thomson Direct8

set_option maxRecDepth 100000

def tagOf (f : Ft) : Tag := (f.i, f.j, f.k)
def stdTagOf (f : Ft) : StandardTag := (decide (f.kind = 3), f.i, f.j, f.k)

/-- the raw feature of a tag -/
def rawFt (comp : Bool) (f : Ft) : Poly3 :=
  match f.kind with
  | 0 => invariantMonomial (f.i, f.j, f.k)
  | 1 => deltaPoly * invariantMonomial (f.i, f.j, f.k)
  | 2 => standardRawFeature comp (false, f.i, f.j, f.k)
  | 3 => standardRawFeature comp (true, f.i, f.j, f.k)
  | 4 => parityMonomial (f.i, f.j, f.k)
  | _ => parityOdd * parityMonomial (f.i, f.j, f.k)

/-- the kernel feature of a tag -/
def kernelFt (a : ℝ) (comp : Bool) (f : Ft) : Poly3 :=
  match f.kind with
  | 0 => invariantKernelFeature a (f.i, f.j, f.k)
  | 1 => signKernelFeature a (f.i, f.j, f.k)
  | 2 => standardKernelFeature comp a (false, f.i, f.j, f.k)
  | 3 => standardKernelFeature comp a (true, f.i, f.j, f.k)
  | 4 => parityKernelFeature false a (f.i, f.j, f.k)
  | _ => parityKernelFeature true a (f.i, f.j, f.k)

/-- the pivot features of the family of a kind -/
def pivOf (kind : ℕ) : List Ft :=
  match kind with
  | 0 => Layout.famTags_0
  | 1 => Layout.famTags_1
  | 2 => Layout.famTags_2
  | 3 => Layout.famTags_2
  | 4 => Layout.famTags_3
  | _ => Layout.famTags_4

theorem kernelFt_vanish (a : ℝ) (ha : physical a) (comp : Bool) (f : Ft) (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (kernelFt a comp f) = 0 := by
  obtain ⟨kind, i, j, k⟩ := f
  match kind with
  | 0 => exact invariantKernelFeature_vanish a ha _ r σ
  | 1 => exact signKernelFeature_vanish a ha _ r σ
  | 2 => exact standardKernelFeature_vanish comp a ha _ r σ
  | 3 => exact standardKernelFeature_vanish comp a ha _ r σ
  | 4 => exact parityKernelFeature_vanish a ha false _ r σ
  | (n + 5) => exact parityKernelFeature_vanish a ha true _ r σ

theorem parity_set (odd : Bool) :
    (parityPivotTags odd).toFinset = ((pivOf (if odd then 5 else 4)).map tagOf).toFinset := by
  cases odd <;> decide

theorem parity_nodup (odd : Bool) : ((pivOf (if odd then 5 else 4)).map tagOf).Nodup := by
  cases odd <;> decide

/-- **The kernel feature of a tag is its raw feature minus a combination of the pivot features**, with the same
coefficients for both components. -/
theorem kernelFt_expansion (a : ℝ) (ha : physical a) (f : Ft) :
    ∃ c : Ft → ℝ, ∀ comp, kernelFt a comp f = rawFt comp f -
      ((pivOf f.kind).map (fun p => MvPolynomial.C (c p) * rawFt comp p)).sum := by
  obtain ⟨kind, i, j, k⟩ := f
  match kind with
  | 0 =>
    refine ⟨fun p => if h : p.i < 5 then invariantKernelCoefficients a (i, j, k) ⟨p.i, h⟩ else 0, fun comp => ?_⟩
    show invariantKernelFeature a (i, j, k) = invariantMonomial (i, j, k) - _
    rw [invariantKernelFeature_expansion a ha, Fin.sum_univ_five]
    simp [pivOf, Layout.famTags_0, rawFt, invariantMonomial]
    ring
  | 1 =>
    refine ⟨fun p => if h : p.i < 2 then signKernelCoefficients a (i, j, k) ⟨p.i, h⟩ else 0, fun comp => ?_⟩
    show signKernelFeature a (i, j, k) = deltaPoly * invariantMonomial (i, j, k) - _
    rw [signKernelFeature_expansion a ha, Fin.sum_univ_two]
    simp [pivOf, Layout.famTags_1, rawFt, invariantMonomial]
  | 2 =>
    refine ⟨fun p => if p.kind = 2 then (if h : p.i < 4 then standardKernelFCoefficients a (false, i, j, k) ⟨p.i, h⟩ else 0)
      else (if h : p.i < 3 then standardKernelGCoefficients a (false, i, j, k) ⟨p.i, h⟩ else 0), fun comp => ?_⟩
    show standardKernelFeature comp a (false, i, j, k) = standardRawFeature comp (false, i, j, k) - _
    rw [standardKernelFeature_expansion comp a ha, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [pivOf, Layout.famTags_2, rawFt, standardRawFeature, standardPivotP, standardPivotQ, invariantMonomial]
    ring
  | 3 =>
    refine ⟨fun p => if p.kind = 2 then (if h : p.i < 4 then standardKernelFCoefficients a (true, i, j, k) ⟨p.i, h⟩ else 0)
      else (if h : p.i < 3 then standardKernelGCoefficients a (true, i, j, k) ⟨p.i, h⟩ else 0), fun comp => ?_⟩
    show standardKernelFeature comp a (true, i, j, k) = standardRawFeature comp (true, i, j, k) - _
    rw [standardKernelFeature_expansion comp a ha, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [pivOf, Layout.famTags_2, rawFt, standardRawFeature, standardPivotP, standardPivotQ, invariantMonomial]
    ring
  | 4 =>
    refine ⟨fun p => parityKernelCoefficients a false (i, j, k) (tagOf p), fun comp => ?_⟩
    show parityKernelFeature false a (i, j, k) = parityMonomial (i, j, k) - _
    rw [parityKernelFeature_expansion a ha, parity_set false, List.sum_toFinset _ (parity_nodup false), List.map_map]
    simp only [Bool.false_eq_true, if_false, one_mul]
    rfl
  | (n + 5) =>
    refine ⟨fun p => parityKernelCoefficients a true (i, j, k) (tagOf p), fun comp => ?_⟩
    show parityKernelFeature true a (i, j, k) = parityOdd * parityMonomial (i, j, k) - _
    rw [parityKernelFeature_expansion a ha, parity_set true, List.sum_toFinset _ (parity_nodup true), List.map_map]
    simp only [if_true]
    rfl

/-! ## The lists of the blocks -/

/-- the entries of a list at the rows that are not pivots -/
def frL {α : Type} (tags : List α) (pivots : List ℕ) (dflt : α) : List α :=
  (freeRows tags.length pivots).map (fun i => tags[i]?.getD dflt)

def ftT (kind : ℕ) (t : Tag) : Ft := ⟨kind, t.1, t.2.1, t.2.2⟩
def ftS (t : StandardTag) : Ft := ⟨cond t.1 3 2, t.2.1, t.2.2.1, t.2.2.2⟩

/-- the free features of the scalar blocks of the half degree `d`, in the order of the blocks -/
def freeL (d : ℕ) : ScalarBlockName → List Ft
  | .m0Plus => (frL (invariantTagList d) (invariantPivots d) (0, 0, 0)).map (ftT 0)
  | .m0Sign => (frL (invariantTagList (d - 3)) (signPivots d) (0, 0, 0)).map (ftT 1)
  | .m0Standard => (frL (standardTagList d) (standardPivots d) (false, 0, 0, 0)).map ftS
  | .m1Even => (frL (parityTagList (d - 1)) (parityPivots false (d - 1)) (0, 0, 0)).map (ftT 4)
  | .m1Odd => (frL (parityTagList (d - 1 - 1)) (parityPivots true (d - 1)) (0, 0, 0)).map (ftT 5)
  | .mdetPlus => (frL (invariantTagList (d - 2)) (invariantPivots (d - 2)) (0, 0, 0)).map (ftT 0)
  | .mdetSign => (frL (invariantTagList (d - 2 - 3)) (signPivots (d - 2)) (0, 0, 0)).map (ftT 1)
  | .mdetStandard => (frL (standardTagList (d - 2)) (standardPivots (d - 2)) (false, 0, 0, 0)).map ftS

theorem kernelFt_ftT0 (a : ℝ) (c : Bool) (t : Tag) : kernelFt a c (ftT 0 t) = invariantKernelFeature a t := rfl
theorem kernelFt_ftT1 (a : ℝ) (c : Bool) (t : Tag) : kernelFt a c (ftT 1 t) = signKernelFeature a t := rfl
theorem kernelFt_ftT4 (a : ℝ) (c : Bool) (t : Tag) : kernelFt a c (ftT 4 t) = parityKernelFeature false a t := rfl
theorem kernelFt_ftT5 (a : ℝ) (c : Bool) (t : Tag) : kernelFt a c (ftT 5 t) = parityKernelFeature true a t := rfl

theorem kernelFt_ftS (a : ℝ) (c : Bool) (t : StandardTag) : kernelFt a c (ftS t) = standardKernelFeature c a t := by
  obtain ⟨b, i, j, k⟩ := t
  cases b <;> rfl

theorem map_frL {α β : Type} (tags : List α) (pivots : List ℕ) (dflt : α) (G : α → β) :
    (frL tags pivots dflt).map G = (freeRows tags.length pivots).map (fun i => G (tags[i]?.getD dflt)) := by
  unfold frL
  rw [List.map_map]; rfl

theorem list_plus (a : ℝ) (n : ℕ) (c : Bool) :
    scalarS3PlusFeatures a n = ((frL (invariantTagList n) (invariantPivots n) (0, 0, 0)).map (ftT 0)).map (kernelFt a c) := by
  rw [List.map_map, map_frL]; rfl

theorem list_sign (a : ℝ) (n : ℕ) (c : Bool) :
    scalarS3SignFeatures a n = ((frL (invariantTagList (n - 3)) (signPivots n) (0, 0, 0)).map (ftT 1)).map (kernelFt a c) := by
  rw [List.map_map, map_frL]; rfl

theorem list_std (a : ℝ) (n : ℕ) (m : Bool) :
    scalarS3StandardFeatures m a n = ((frL (standardTagList n) (standardPivots n) (false, 0, 0, 0)).map ftS).map (kernelFt a m) := by
  rw [List.map_map, map_frL]
  unfold scalarS3StandardFeatures
  refine List.map_congr_left (fun i _ => ?_)
  exact (kernelFt_ftS a m _).symm

theorem list_even (a : ℝ) (n : ℕ) (c : Bool) :
    scalarS2Features false a n = ((frL (parityTagList n) (parityPivots false n) (0, 0, 0)).map (ftT 4)).map (kernelFt a c) := by
  rw [List.map_map, map_frL]
  unfold scalarS2Features
  simp only [Bool.false_eq_true, if_false, Nat.sub_zero]
  rfl

theorem list_odd (a : ℝ) (n : ℕ) (c : Bool) :
    scalarS2Features true a n = ((frL (parityTagList (n - 1)) (parityPivots true n) (0, 0, 0)).map (ftT 5)).map (kernelFt a c) := by
  rw [List.map_map, map_frL]
  unfold scalarS2Features
  simp only [if_true]
  rfl

/-- **The features of the scalar blocks.** -/
theorem blockFeatures_eq (a : ℝ) (d : ℕ) (b : ScalarBlockName) :
    scalarBlockFeatures b a d = if scalarBlockStandard b then
      [(freeL d b).map (kernelFt a false), (freeL d b).map (kernelFt a true)] else [(freeL d b).map (kernelFt a false)] := by
  cases b
  · simp only [scalarBlockFeatures, scalarBlockStandard, freeL, Bool.false_eq_true, if_false]; rw [list_plus a d false]
  · simp only [scalarBlockFeatures, scalarBlockStandard, freeL, Bool.false_eq_true, if_false]; rw [list_sign a d false]
  · simp only [scalarBlockFeatures, scalarBlockStandard, freeL, if_true]; rw [list_std a d false, list_std a d true]
  · simp only [scalarBlockFeatures, scalarBlockStandard, freeL, Bool.false_eq_true, if_false]; rw [list_even a (d - 1) false]
  · simp only [scalarBlockFeatures, scalarBlockStandard, freeL, Bool.false_eq_true, if_false]; rw [list_odd a (d - 1) false]
  · simp only [scalarBlockFeatures, scalarBlockStandard, freeL, Bool.false_eq_true, if_false]; rw [list_plus a (d - 2) false]
  · simp only [scalarBlockFeatures, scalarBlockStandard, freeL, Bool.false_eq_true, if_false]; rw [list_sign a (d - 2) false]
  · simp only [scalarBlockFeatures, scalarBlockStandard, freeL, if_true]; rw [list_std a (d - 2) false, list_std a (d - 2) true]

theorem dim_eq (d : ℕ) (b : ScalarBlockName) : scalarBlockDimension b d = (freeL d b).length := by
  cases b <;> simp [scalarBlockDimension, freeL, frL]

/-- the component of a feature of a block: the kernel feature of its tag -/
theorem scalarFeature_eq (a : ℝ) (d : ℕ) (b : ScalarBlockName) (c : Fin 2) (hc : c = 0 ∨ scalarBlockStandard b = true)
    (i : Fin (scalarBlockDimension b d)) :
    scalarFeature b a d c i = kernelFt a (decide (c = 1)) ((freeL d b).getD i.val ft0) := by
  have hi : i.val < (freeL d b).length := by rw [← dim_eq d b]; exact i.isLt
  unfold scalarFeature
  rw [blockFeatures_eq]
  rcases hc with rfl | hst
  · by_cases hst : scalarBlockStandard b = true
    · simp [hst, hi, List.getD_eq_getElem?_getD]
    · simp [hst, hi, List.getD_eq_getElem?_getD]
  · have hc2 : c = 0 ∨ c = 1 := by omega
    rcases hc2 with rfl | rfl
    · simp [hst, hi, List.getD_eq_getElem?_getD]
    · simp [hst, hi, List.getD_eq_getElem?_getD]

end Direct8.V2
end
end

-- ===================== Direct8.V2.LayoutLit =====================
section


/-! The free features of the scalar blocks of the Lean proof are the lists of `LayoutTab.lean`. Generated by
`tools/pilot/layoutgen.py`. -/

namespace Direct8.V2
open Blueprint.Thomson.Finite Blueprint.Thomson Direct8

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem freeL_6_m0Plus : freeL 6 .m0Plus = freeTab 6 0 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_6_m0Sign : freeL 6 .m0Sign = freeTab 6 1 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_6_m0Standard : freeL 6 .m0Standard = freeTab 6 2 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_6_m1Even : freeL 6 .m1Even = freeTab 6 3 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_6_m1Odd : freeL 6 .m1Odd = freeTab 6 4 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_6_mdetPlus : freeL 6 .mdetPlus = freeTab 6 5 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_6_mdetSign : freeL 6 .mdetSign = freeTab 6 6 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_6_mdetStandard : freeL 6 .mdetStandard = freeTab 6 7 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_7_m0Plus : freeL 7 .m0Plus = freeTab 7 0 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_7_m0Sign : freeL 7 .m0Sign = freeTab 7 1 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_7_m0Standard : freeL 7 .m0Standard = freeTab 7 2 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_7_m1Even : freeL 7 .m1Even = freeTab 7 3 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_7_m1Odd : freeL 7 .m1Odd = freeTab 7 4 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_7_mdetPlus : freeL 7 .mdetPlus = freeTab 7 5 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_7_mdetSign : freeL 7 .mdetSign = freeTab 7 6 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_7_mdetStandard : freeL 7 .mdetStandard = freeTab 7 7 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_8_m0Plus : freeL 8 .m0Plus = freeTab 8 0 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_8_m0Sign : freeL 8 .m0Sign = freeTab 8 1 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_8_m0Standard : freeL 8 .m0Standard = freeTab 8 2 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_8_m1Even : freeL 8 .m1Even = freeTab 8 3 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_8_m1Odd : freeL 8 .m1Odd = freeTab 8 4 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_8_mdetPlus : freeL 8 .mdetPlus = freeTab 8 5 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_8_mdetSign : freeL 8 .mdetSign = freeTab 8 6 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_8_mdetStandard : freeL 8 .mdetStandard = freeTab 8 7 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_9_m0Plus : freeL 9 .m0Plus = freeTab 9 0 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_9_m0Sign : freeL 9 .m0Sign = freeTab 9 1 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_9_m0Standard : freeL 9 .m0Standard = freeTab 9 2 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_9_m1Even : freeL 9 .m1Even = freeTab 9 3 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_9_m1Odd : freeL 9 .m1Odd = freeTab 9 4 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_9_mdetPlus : freeL 9 .mdetPlus = freeTab 9 5 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_9_mdetSign : freeL 9 .mdetSign = freeTab 9 6 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

theorem freeL_9_mdetStandard : freeL 9 .mdetStandard = freeTab 9 7 := by
  simp only [freeL, frL, invariantPivots, signPivots, standardPivots, standardTagList, parityPivots, Nat.reduceSub,
    Bool.false_eq_true, if_false, if_true, Nat.sub_zero, Tags.invariantTagList_1, Tags.invariantTagList_2, Tags.invariantTagList_3, Tags.invariantTagList_4, Tags.invariantTagList_5, Tags.invariantTagList_6, Tags.invariantTagList_7, Tags.invariantTagList_8, Tags.invariantTagList_9,
    Tags.parityTagList_3, Tags.parityTagList_4, Tags.parityTagList_5, Tags.parityTagList_6, Tags.parityTagList_7, Tags.parityTagList_8, Tags.parityTagList_9]
  decide +kernel

end Direct8.V2

end

-- ===================== Direct8.V2.ChebA =====================
section


/-!
# Chebyshev coefficients by a Horner scheme

For a polynomial `∑ₖ cₖ xᵏ` (`k < g`) the Horner scheme `A ↦ 2 x A + 2^m c_(g-1-m)` in the basis
`T_j(cos θ) = cos (j θ)` gives coefficients `a_j` with `2^(g-1) ∑ₖ cₖ xᵏ = ∑ⱼ aⱼ T_j(x)`, so
`|∑ₖ cₖ xᵏ| ≤ ∑ⱼ |aⱼ| / 2^(g-1)` on `[-1, 1]` (`cheb_bound`).

* `chS`: one step on the coefficients, `chT`: the coefficients after `m` steps;
* `chT_supp`, `chT_sum`: support and size; `chT_add`, `chT_const`: linearity.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2

/-- one step `A ↦ 2 x A + c` on the coefficients in the basis `T_j` -/
def chS (p : ℕ → ℤ) (c : ℤ) (j : ℕ) : ℤ :=
  if j = 0 then c + p 1 else if j = 1 then 2 * p 0 + p 2 else p (j - 1) + p (j + 1)

/-- the coefficients after `m` steps of the Horner scheme for the coefficients `c k`, `k < g` -/
def chT (g : ℕ) (c : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun _ => 0
  | m + 1 => chS (chT g c m) (c (g - 1 - m) * 2 ^ m)

/-- after `m` steps the coefficients `j ≥ m` vanish -/
theorem chT_supp (g : ℕ) (c : ℕ → ℤ) : ∀ (m j : ℕ), m ≤ j → chT g c m j = 0
  | 0, _, _ => rfl
  | m + 1, j, h => by
    show chS (chT g c m) _ j = 0
    unfold chS
    split_ifs with h0 h1
    · omega
    · rw [chT_supp g c m 0 (by omega), chT_supp g c m 2 (by omega)]
      simp
    · rw [chT_supp g c m (j - 1) (by omega), chT_supp g c m (j + 1) (by omega)]
      simp

/-- the step in terms of the values: `∑ⱼ p'ⱼ cos (j θ) = 2 cos θ ∑ⱼ pⱼ cos (j θ) + c` -/
theorem chS_value (p : ℕ → ℤ) (c : ℤ) (n : ℕ) (hp : ∀ j, n ≤ j → p j = 0) (θ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (chS p c j : ℝ) * Real.cos (j * θ) =
      2 * Real.cos θ * ∑ j ∈ Finset.range n, (p j : ℝ) * Real.cos (j * θ) + c := by
  have hpn : p n = 0 := hp n (le_refl _)
  have hpn1 : p (n + 1) = 0 := hp (n + 1) (by omega)
  -- the three parts of a step
  have hdec : ∀ j : ℕ, (chS p c j : ℝ) = (if j = 0 then (c : ℝ) else 0) +
      (if j = 0 then 0 else if j = 1 then 2 * (p 0 : ℝ) else (p (j - 1) : ℝ)) + (p (j + 1) : ℝ) := by
    intro j
    unfold chS
    by_cases h0 : j = 0
    · subst h0
      simp
    · by_cases h1 : j = 1
      · subst h1
        simp
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h0, if_neg h1]
        push_cast
        ring
  have A1 : ∑ j ∈ Finset.range (n + 1), (if j = 0 then (c : ℝ) else 0) * Real.cos (j * θ) = c := by
    rw [Finset.sum_range_succ']
    simp
  have A2 : ∑ j ∈ Finset.range (n + 1),
      (if j = 0 then 0 else if j = 1 then 2 * (p 0 : ℝ) else (p (j - 1) : ℝ)) * Real.cos (j * θ) =
      (p 0 : ℝ) * Real.cos θ + ∑ j ∈ Finset.range n, (p j : ℝ) * Real.cos ((j + 1 : ℕ) * θ) := by
    rw [Finset.sum_range_succ']
    simp only [if_pos, zero_mul, add_zero]
    have e : ∀ j ∈ Finset.range n,
        (if j + 1 = 0 then 0 else if j + 1 = 1 then 2 * (p 0 : ℝ) else (p (j + 1 - 1) : ℝ)) * Real.cos ((j + 1 : ℕ) * θ) =
        (p j : ℝ) * Real.cos ((j + 1 : ℕ) * θ) + (if j = 0 then (p 0 : ℝ) * Real.cos θ else 0) := by
      intro j _
      by_cases hj : j = 0
      · subst hj
        simp
        ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg hj, Nat.add_sub_cancel, add_zero]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, add_comm]
    congr 1
    by_cases hn : 0 < n
    · rw [Finset.sum_ite_eq' (Finset.range n) 0, if_pos (Finset.mem_range.mpr hn)]
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [hpn]
      simp
  have A3 : ∑ j ∈ Finset.range (n + 1), (p (j + 1) : ℝ) * Real.cos (j * θ) =
      ∑ j ∈ Finset.range n, (p (j + 1) : ℝ) * Real.cos (j * θ) := by
    rw [Finset.sum_range_succ, hpn1]
    simp
  -- the product formula
  have hprod : ∀ j : ℕ, 2 * Real.cos θ * ((p j : ℝ) * Real.cos (j * θ)) =
      (p j : ℝ) * Real.cos ((j + 1 : ℕ) * θ) + (p j : ℝ) * Real.cos (j * θ - θ) := by
    intro j
    have h1 : ((j + 1 : ℕ) : ℝ) * θ = (j : ℝ) * θ + θ := by push_cast; ring
    rw [h1, Real.cos_add, Real.cos_sub]
    ring
  have B : ∑ j ∈ Finset.range n, (p j : ℝ) * Real.cos (j * θ - θ) =
      (p 0 : ℝ) * Real.cos θ + ∑ j ∈ Finset.range n, (p (j + 1) : ℝ) * Real.cos (j * θ) := by
    have h1 : ∑ j ∈ Finset.range n, (p j : ℝ) * Real.cos (j * θ - θ) =
        ∑ j ∈ Finset.range (n + 1), (p j : ℝ) * Real.cos (j * θ - θ) := by
      rw [Finset.sum_range_succ, hpn]
      simp
    rw [h1, Finset.sum_range_succ', add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 2
      push_cast
      ring
  rw [Finset.sum_congr rfl (fun j _ => by rw [hdec j]), Finset.mul_sum, Finset.sum_congr rfl (fun j _ => hprod j)]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [A1, A2, A3, B]
  ring

/-- the Horner value of the upper `m` coefficients -/
def hornerTop (g : ℕ) (c : ℕ → ℤ) (x : ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, (c (g - m + i) : ℝ) * x ^ i

theorem hornerTop_succ (g : ℕ) (c : ℕ → ℤ) (x : ℝ) (m : ℕ) (hm : m + 1 ≤ g) :
    hornerTop g c x (m + 1) = c (g - 1 - m) + x * hornerTop g c x m := by
  unfold hornerTop
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, Nat.add_zero]
  rw [show g - (m + 1) = g - 1 - m by omega, add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show g - 1 - m + (i + 1) = g - m + i by omega, pow_succ]
  ring

/-- the values of the coefficients after `m` steps -/
theorem chT_value (g : ℕ) (c : ℕ → ℤ) (θ : ℝ) : ∀ m, m ≤ g →
    2 * ∑ j ∈ Finset.range m, (chT g c m j : ℝ) * Real.cos (j * θ) = 2 ^ m * hornerTop g c (Real.cos θ) m
  | 0, _ => by simp [hornerTop]
  | m + 1, hm => by
    have ih := chT_value g c θ m (by omega)
    have hv := chS_value (chT g c m) (c (g - 1 - m) * 2 ^ m) m (chT_supp g c m) θ
    show 2 * ∑ j ∈ Finset.range (m + 1), (chS (chT g c m) (c (g - 1 - m) * 2 ^ m) j : ℝ) * Real.cos (j * θ) = _
    rw [hv, hornerTop_succ g c _ m hm]
    push_cast
    have : (2 : ℝ) * (2 * Real.cos θ * ∑ j ∈ Finset.range m, (chT g c m j : ℝ) * Real.cos (j * θ) + (c (g - 1 - m) : ℝ) * 2 ^ m) =
        2 * Real.cos θ * (2 * ∑ j ∈ Finset.range m, (chT g c m j : ℝ) * Real.cos (j * θ)) + 2 * ((c (g - 1 - m) : ℝ) * 2 ^ m) := by
      ring
    rw [this, ih, pow_succ]
    ring

/-- **The Chebyshev bound**: `|∑ₖ cₖ xᵏ| ≤ ∑ⱼ |aⱼ| / 2^(g-1)` on `[-1, 1]`. -/
theorem cheb_bound (g : ℕ) (hg : 1 ≤ g) (c : ℕ → ℤ) (x : ℝ) (hx : |x| ≤ 1) :
    |∑ k ∈ Finset.range g, (c k : ℝ) * x ^ k| ≤
      (∑ j ∈ Finset.range g, ((chT g c g j).natAbs : ℝ)) / 2 ^ (g - 1) := by
  obtain ⟨hx0, hx1⟩ := abs_le.mp hx
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx0 hx1
  have hv := chT_value g c (Real.arccos x) g (le_refl _)
  rw [hcos] at hv
  have hh : hornerTop g c x g = ∑ k ∈ Finset.range g, (c k : ℝ) * x ^ k := by
    unfold hornerTop
    exact Finset.sum_congr rfl (fun i _ => by rw [Nat.sub_self, Nat.zero_add])
  rw [hh] at hv
  have hpow : (2 : ℝ) ^ g = 2 * 2 ^ (g - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : (0 : ℝ) < 2 ^ (g - 1) := by positivity
  have hval : ∑ k ∈ Finset.range g, (c k : ℝ) * x ^ k =
      (∑ j ∈ Finset.range g, (chT g c g j : ℝ) * Real.cos (j * Real.arccos x)) / 2 ^ (g - 1) := by
    rw [eq_div_iff hp.ne']
    rw [hpow] at hv
    linarith
  rw [hval, abs_div, abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j _ => ?_))
  rw [abs_mul]
  have h1 : |(chT g c g j : ℝ)| = ((chT g c g j).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  rw [h1]
  calc ((chT g c g j).natAbs : ℝ) * |Real.cos (j * Real.arccos x)| ≤ ((chT g c g j).natAbs : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Nat.cast_nonneg _)
    _ = _ := mul_one _

/-! ## Linearity and size -/

theorem chS_add (p q : ℕ → ℤ) (c e : ℤ) (j : ℕ) :
    chS (fun i => p i + q i) (c + e) j = chS p c j + chS q e j := by
  unfold chS
  split_ifs <;> ring

theorem chT_add (g : ℕ) (c e : ℕ → ℤ) : ∀ (m j : ℕ), chT g (fun k => c k + e k) m j = chT g c m j + chT g e m j
  | 0, _ => by simp [chT]
  | m + 1, j => by
    show chS (chT g (fun k => c k + e k) m) ((c (g - 1 - m) + e (g - 1 - m)) * 2 ^ m) j = _
    have : chT g (fun k => c k + e k) m = fun i => chT g c m i + chT g e m i := funext (fun i => chT_add g c e m i)
    rw [this, add_mul, chS_add]
    rfl

theorem chS_sum_le (p : ℕ → ℤ) (c : ℤ) (n : ℕ) (hp : ∀ j, n ≤ j → p j = 0) :
    ∑ j ∈ Finset.range (n + 1), (chS p c j).natAbs ≤ 2 * (∑ j ∈ Finset.range n, (p j).natAbs) + c.natAbs := by
  have hb : ∀ j, (chS p c j).natAbs ≤ (if j = 0 then c.natAbs else 0) +
      (if j = 1 then 2 * (p 0).natAbs else if 1 ≤ j then (p (j - 1)).natAbs else 0) + (p (j + 1)).natAbs := by
    intro j
    unfold chS
    by_cases h0 : j = 0
    · subst h0
      simp
      exact Int.natAbs_add_le _ _
    · by_cases h1 : j = 1
      · subst h1
        simp
        have := Int.natAbs_add_le (2 * p 0) (p 2)
        rw [Int.natAbs_mul] at this
        simpa using this
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1, if_pos (by omega), Nat.zero_add]
        exact Int.natAbs_add_le _ _
  refine le_trans (Finset.sum_le_sum (fun j _ => hb j)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s1 : ∑ j ∈ Finset.range (n + 1), (if j = 0 then c.natAbs else 0) = c.natAbs := by
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0, if_pos (Finset.mem_range.mpr (by omega))]
  have s2 : ∑ j ∈ Finset.range (n + 1), (if j = 1 then 2 * (p 0).natAbs else if 1 ≤ j then (p (j - 1)).natAbs else 0) ≤
      (p 0).natAbs + ∑ j ∈ Finset.range n, (p j).natAbs := by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, show ¬ (0 = 1) by omega, if_false, show ¬ (1 ≤ 0) by omega, Nat.add_zero]
    have e : ∀ j ∈ Finset.range n, (if j + 1 = 1 then 2 * (p 0).natAbs else if 1 ≤ j + 1 then (p j).natAbs else 0) =
        (p j).natAbs + (if j = 0 then (p 0).natAbs else 0) := by
      intro j _
      by_cases hj : j = 0
      · subst hj; simp; ring
      · rw [if_neg (by omega), if_pos (by omega), if_neg hj, Nat.add_zero]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    have : ∑ j ∈ Finset.range n, (if j = 0 then (p 0).natAbs else 0) ≤ (p 0).natAbs := by
      by_cases hn : 0 < n
      · rw [Finset.sum_ite_eq' (Finset.range n) 0, if_pos (Finset.mem_range.mpr hn)]
      · have : n = 0 := by omega
        subst this; simp
    omega
  have s3 : ∑ j ∈ Finset.range (n + 1), (p (j + 1)).natAbs + (p 0).natAbs ≤ ∑ j ∈ Finset.range n, (p j).natAbs := by
    have h1 : ∑ j ∈ Finset.range (n + 1), (p (j + 1)).natAbs + (p 0).natAbs = ∑ j ∈ Finset.range (n + 2), (p j).natAbs := by
      rw [Finset.sum_range_succ' (fun j => (p j).natAbs) (n + 1)]
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, hp n (le_refl _), hp (n + 1) (by omega)]
    simp
  omega

/-- the sum of the absolute values of the coefficients after `m` steps -/
theorem chT_sum (g : ℕ) (c : ℕ → ℤ) : ∀ m, m ≤ g →
    ∑ j ∈ Finset.range m, (chT g c m j).natAbs ≤ 2 ^ (m - 1) * ∑ i ∈ Finset.range m, (c (g - 1 - i)).natAbs
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := chT_sum g c m (by omega)
    have h := chS_sum_le (chT g c m) (c (g - 1 - m) * 2 ^ m) m (chT_supp g c m)
    show ∑ j ∈ Finset.range (m + 1), (chS (chT g c m) (c (g - 1 - m) * 2 ^ m) j).natAbs ≤ _
    refine le_trans h ?_
    rw [Finset.sum_range_succ, Int.natAbs_mul, Int.natAbs_pow]
    have e2 : ((2 : ℤ)).natAbs = 2 := rfl
    rw [e2, Nat.add_sub_cancel, Nat.mul_add]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp
    · have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      have := Nat.mul_le_mul_left 2 ih
      rw [hp]
      nlinarith [this]

end Direct8.V2
end
end
