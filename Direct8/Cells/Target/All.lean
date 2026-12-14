import Direct8.V2.All2
import Direct8.Root.Check
import Direct8.V2.All
import ThomsonCompact.Packed.Params
import ThomsonCompact.Target.Bench.baseA01
import Direct8.Cells.base_A_01_p0of1.LeafB0
import Direct8.Cells.base_A_01_p0of1.LeafC0
import Direct8.Cells.base_A_01_p0of1.LeafF
import AllS.Units.N_FI.N_gram_map.All
import Direct8.V2.All1
import AllS.Units.N_GI.N_matching_delete.All
import AllS.Units.N_GI.N_disphenoid.All
import Blueprint.All
import ThomsonCompact.Target.Bench.baseA05
import ThomsonCompact.Target.Bench.baseA08
import ThomsonCompact.Target.Bench.baseB00
import ThomsonCompact.Target.Bench.baseB02
import ThomsonCompact.Target.Bench.baseB04
import ThomsonCompact.Target.Bench.baseB09
import ThomsonCompact.Target.Bench.baseB11
import ThomsonCompact.Target.Bench.baseB15
import ThomsonCompact.Target.Bench.baseB18
import ThomsonCompact.Target.Bench.baseB21
import ThomsonCompact.Target.Bench.baseB24
import ThomsonCompact.Target.Bench.baseB26
import ThomsonCompact.Target.Bench.baseB30
import ThomsonCompact.Target.Bench.baseB35
import ThomsonCompact.Target.Bench.baseB38
import ThomsonCompact.Target.Bench.baseB41
import ThomsonCompact.Target.Bench.baseC00
import ThomsonCompact.Target.Bench.baseC07
import ThomsonCompact.Target.Bench.finited14c18
import ThomsonCompact.Target.Bench.finited14c23
import ThomsonCompact.Target.Bench.finited14c29
import ThomsonCompact.Target.Bench.finited14c35
import ThomsonCompact.Target.Bench.finited14c41
import ThomsonCompact.Target.Bench.finited14c44
import ThomsonCompact.Target.Bench.finited14c50
import ThomsonCompact.Target.Bench.finited16c56
import ThomsonCompact.Target.Bench.finited16c68
import ThomsonCompact.Target.Bench.extensiond16c84h2
import ThomsonCompact.Target.Bench.extensiond18c92h2

/-! Amalgamation (`tools/pilot/merge.py`) of 39 modules, in this order:
  Direct8.V2.Cards
  Direct8.Root.Sound
  Direct8.Cells.Target.baseA01
  Direct8.Cells.base_A_01_p0of1.Part
  AllS.Units.N_FI.N_cell_soundness.N_congruence_energy
  AllS.Units.N_FI.N_odd_image.N_extract
  AllS.Units.N_F.N_congruence
  AllS.Units.N_FI.N_cell_soundness.N_uniqueness
  AllS.Units.N_F.N_cell_soundness
  AllS.Units.N_FI.N_cell_soundness.N_affine_cell
  Direct8.Cells.Target.baseA05
  Direct8.Cells.Target.baseA08
  Direct8.Cells.Target.baseB00
  Direct8.Cells.Target.baseB02
  Direct8.Cells.Target.baseB04
  Direct8.Cells.Target.baseB09
  Direct8.Cells.Target.baseB11
  Direct8.Cells.Target.baseB15
  Direct8.Cells.Target.baseB18
  Direct8.Cells.Target.baseB21
  Direct8.Cells.Target.baseB24
  Direct8.Cells.Target.baseB26
  Direct8.Cells.Target.baseB30
  Direct8.Cells.Target.baseB35
  Direct8.Cells.Target.baseB38
  Direct8.Cells.Target.baseB41
  Direct8.Cells.Target.baseC00
  Direct8.Cells.Target.baseC07
  Direct8.Cells.Target.finited14c18
  Direct8.Cells.Target.finited14c23
  Direct8.Cells.Target.finited14c29
  Direct8.Cells.Target.finited14c35
  Direct8.Cells.Target.finited14c41
  Direct8.Cells.Target.finited14c44
  Direct8.Cells.Target.finited14c50
  Direct8.Cells.Target.finited16c56
  Direct8.Cells.Target.finited16c68
  Direct8.Cells.Target.extensiond16c84h2
  Direct8.Cells.Target.extensiond18c92h2
-/

-- ===================== Direct8.V2.Cards =====================
section


/-!
# Version 2: the numbers of the retained indices of the degrees 14, 16, 18

(`card_retained12` is in `Math.lean`.) These are the numbers of directions and of points of the certificates.
-/

namespace Direct8.V2
open Blueprint.Thomson.Finite

theorem card_retained14 : Fintype.card (RetainedIndex 14) = 145 := by
  rw [Fintype.card_coe]
  decide +kernel

theorem card_retained16 : Fintype.card (RetainedIndex 16) = 202 := by
  rw [Fintype.card_coe]
  decide +kernel

theorem card_retained18 : Fintype.card (RetainedIndex 18) = 272 := by
  rw [Fintype.card_coe]
  decide +kernel

end Direct8.V2

end

-- ===================== Direct8.Root.Sound =====================
section


/-!
# Soundness of the direct check of the height model

`root_encl`: if `rootCheck` holds, the data `ofPQ c1 aP aQ e` encloses the height `aS (s x)` on the cell.
The Taylor models give `H(s, p - e) < 0 < H(s, p + e)` on `[-1, 1]`, `F = 16 d_C^(-q) H` has the same signs, `F(s, ·)`
is continuous, so it has a root between `p - e` and `p + e`, and the root in `(0, 1)` is unique
(`Blueprint.stationary_root_unique`).
-/

set_option autoImplicit false

namespace Direct8.Root
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson Blueprint.Thomson.Finite

variable {N S B W : ℕ}

/-! ## The real functions -/

/-- `H(s, a) = F(s, a) / (16 d_C^(-q))` -/
noncomputable def Hre (s a : ℝ) : ℝ :=
  Real.exp (-((s + 2) / 2) * (Real.log (dA a) - Real.log (dC a))) +
  Real.exp (-((s + 2) / 2) * (Real.log (dA a) + Real.log 2 - Real.log (dC a))) -
  (1 - √2 / 2) * Real.exp (-((s + 2) / 2) * (Real.log (dD a) - Real.log (dC a))) - (1 + √2 / 2)

theorem inv_sqrt_two : (√(2 : ℝ))⁻¹ = √2 / 2 := by
  have h2 : (√(2 : ℝ)) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [inv_eq_iff_eq_inv, inv_div]
  rw [eq_div_iff hpos.ne']
  linarith

theorem sqrt_two_lt_two : √(2 : ℝ) < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem F_eq_H (s a : ℝ) (hA : 0 < dA a) (hC : 0 < dC a) (hD : 0 < dD a) :
    F s a = 16 * Real.exp (-((s + 2) / 2) * Real.log (dC a)) * Hre s a := by
  have hB : dB a = 2 * dA a := by unfold dB dA; ring
  have e1 : dA a ^ (-(1 + s / 2)) = Real.exp (-((s + 2) / 2) * Real.log (dA a)) := by
    rw [Real.rpow_def_of_pos hA]; congr 1; ring
  have e2 : dB a ^ (-(1 + s / 2)) = Real.exp (-((s + 2) / 2) * (Real.log (dA a) + Real.log 2)) := by
    rw [hB, Real.rpow_def_of_pos (by positivity), Real.log_mul (by norm_num) hA.ne']; congr 1; ring
  have e3 : dC a ^ (-(1 + s / 2)) = Real.exp (-((s + 2) / 2) * Real.log (dC a)) := by
    rw [Real.rpow_def_of_pos hC]; congr 1; ring
  have e4 : dD a ^ (-(1 + s / 2)) = Real.exp (-((s + 2) / 2) * Real.log (dD a)) := by
    rw [Real.rpow_def_of_pos hD]; congr 1; ring
  have x1 : Real.exp (-((s + 2) / 2) * Real.log (dC a)) *
      Real.exp (-((s + 2) / 2) * (Real.log (dA a) - Real.log (dC a))) =
      Real.exp (-((s + 2) / 2) * Real.log (dA a)) := by
    rw [← Real.exp_add]; congr 1; ring
  have x2 : Real.exp (-((s + 2) / 2) * Real.log (dC a)) *
      Real.exp (-((s + 2) / 2) * (Real.log (dA a) + Real.log 2 - Real.log (dC a))) =
      Real.exp (-((s + 2) / 2) * (Real.log (dA a) + Real.log 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have x3 : Real.exp (-((s + 2) / 2) * Real.log (dC a)) *
      Real.exp (-((s + 2) / 2) * (Real.log (dD a) - Real.log (dC a))) =
      Real.exp (-((s + 2) / 2) * Real.log (dD a)) := by
    rw [← Real.exp_add]; congr 1; ring
  show 16 * dA a ^ (-(1 + s / 2)) + 16 * dB a ^ (-(1 + s / 2)) - 8 * (2 + √2) * dC a ^ (-(1 + s / 2)) -
      8 * (2 - √2) * dD a ^ (-(1 + s / 2)) = _
  rw [e1, e2, e3, e4]
  unfold Hre
  linear_combination (-16 : ℝ) * x1 - 16 * x2 + 16 * (1 - √2 / 2) * x3

/-- the root between two points with the signs `-`, `+` -/
theorem root_between (s : ℝ) (hs : 0 ≤ s) (lo hi : ℝ) (h0 : 0 < lo) (hle : lo ≤ hi) (h1 : hi < 1)
    (hlo : F s lo ≤ 0) (hhi : 0 ≤ F s hi) : lo ≤ aS s ∧ aS s ≤ hi := by
  have h2 := sqrt_two_lt_two
  have h2' : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have cA : ContinuousOn (fun a : ℝ => dA a) (Set.Icc lo hi) := by unfold dA; fun_prop
  have cB : ContinuousOn (fun a : ℝ => dB a) (Set.Icc lo hi) := by unfold dB; fun_prop
  have cC : ContinuousOn (fun a : ℝ => dC a) (Set.Icc lo hi) := by unfold dC; fun_prop
  have cD : ContinuousOn (fun a : ℝ => dD a) (Set.Icc lo hi) := by unfold dD; fun_prop
  have pA : ContinuousOn (fun a : ℝ => dA a ^ (-(1 + s / 2))) (Set.Icc lo hi) :=
    cA.rpow_const (fun a ha => Or.inl (ne_of_gt (by unfold dA; linarith [ha.2])))
  have pB : ContinuousOn (fun a : ℝ => dB a ^ (-(1 + s / 2))) (Set.Icc lo hi) :=
    cB.rpow_const (fun a ha => Or.inl (ne_of_gt (by unfold dB; linarith [ha.2])))
  have pC : ContinuousOn (fun a : ℝ => dC a ^ (-(1 + s / 2))) (Set.Icc lo hi) :=
    cC.rpow_const (fun a ha => Or.inl (ne_of_gt (by
      have := mul_pos (by linarith : (0 : ℝ) < 2 + √2) (lt_of_lt_of_le h0 ha.1)
      unfold dC; linarith)))
  have pD : ContinuousOn (fun a : ℝ => dD a ^ (-(1 + s / 2))) (Set.Icc lo hi) :=
    cD.rpow_const (fun a ha => Or.inl (ne_of_gt (by
      have := mul_pos (by linarith : (0 : ℝ) < 2 - √2) (lt_of_lt_of_le h0 ha.1)
      unfold dD; linarith)))
  have hcont : ContinuousOn (fun a => F s a) (Set.Icc lo hi) := by
    have hF : (fun a => F s a) = fun a => 16 * dA a ^ (-(1 + s / 2)) + 16 * dB a ^ (-(1 + s / 2)) -
        8 * (2 + √2) * dC a ^ (-(1 + s / 2)) - 8 * (2 - √2) * dD a ^ (-(1 + s / 2)) := by
      funext a; rfl
    rw [hF]
    exact (((continuousOn_const.mul pA).add (continuousOn_const.mul pB)).sub (continuousOn_const.mul pC)).sub
      (continuousOn_const.mul pD)
  obtain ⟨b, hb, hFb⟩ := intermediate_value_Icc hle hcont ⟨hlo, hhi⟩
  have hbI : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le h0 hb.1, lt_of_le_of_lt hb.2 h1⟩
  have hroot := aS_mem_and_root s hs
  have hbs : b = aS s := (Blueprint.stationary_root_unique s hs).unique ⟨hbI, hFb⟩ hroot
  rw [← hbs]; exact hb

/-! ## Padding of the data of a Taylor model -/

theorem digitsN_pad (W n k x : ℕ) (hx : x < 2 ^ (W * n)) :
    digitsN W (n + k) x = digitsN W n x ++ List.replicate k 0 := by
  unfold digitsN
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  simp only [List.mem_map, List.mem_range, Function.comp] at hb
  obtain ⟨j, _, rfl⟩ := hb
  have hle : 2 ^ (W * n) ≤ 2 ^ (W * (n + j)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left W (Nat.le_add_right n j))
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
  simp

theorem evalZ_pq_pad (W n k P Q : ℕ) (hP : P < 2 ^ (W * n)) (hQ : Q < 2 ^ (W * n)) (t : ℝ) :
    evalZ (pqCoeffs W (n + k) P Q) t = evalZ (pqCoeffs W n P Q) t := by
  unfold pqCoeffs
  rw [digitsN_pad W n k P hP, digitsN_pad W n k Q hQ,
    List.zipWith_append (by rw [length_digitsN, length_digitsN])]
  have hz : List.zipWith (fun (p q : ℕ) => (p : ℤ) - (q : ℤ)) (List.replicate k 0) (List.replicate k 0) =
      List.replicate k 0 := by simp
  rw [hz]
  unfold evalZ
  rw [List.map_append, List.map_replicate, Int.cast_zero, horner_append_zeros]

/-! ## The sign tests -/

theorem posOK_sound (hg : Good N S B W) {T : TM} {f : ℝ → ℝ} (hT : Encl (mkCtx N S B W) T f) {κ : ℕ}
    (h : posOK (mkCtx N S B W) κ T = true) : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < f t := by
  have h' : ((addC (mkCtx N S B W) true κ 0 T).ok &&
      Nat.blt (rangeX (mkCtx N S B W) (addC (mkCtx N S B W) true κ 0 T)) κ) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h'
  obtain ⟨hok, hlt⟩ := h'
  have hE := addC_sound hT true κ 0 (-(κ : ℝ) / 2 ^ S) (by simp [neg_div]) hok hg
  intro t ht
  have hb := rangeX_sound hg hE t ht
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  have hlt' : (rangeX (mkCtx N S B W) (addC (mkCtx N S B W) true κ 0 T) : ℝ) < κ := by exact_mod_cast hlt
  have h3 : |f t + -(κ : ℝ) / 2 ^ S| < (κ : ℝ) / 2 ^ S :=
    lt_of_le_of_lt hb (div_lt_div_of_pos_right hlt' hD)
  have h4 := (abs_lt.mp h3).1
  rw [neg_div] at h4
  linarith

theorem negOK_sound (hg : Good N S B W) {T : TM} {f : ℝ → ℝ} (hT : Encl (mkCtx N S B W) T f) {κ : ℕ}
    (h : negOK (mkCtx N S B W) κ T = true) : ∀ t ∈ Set.Icc (-1 : ℝ) 1, f t < 0 := by
  intro t ht
  have := posOK_sound hg (neg_sound hT) h t ht
  linarith

/-! ## The Taylor model of `H` -/

theorem scal_two : |(2 : ℝ) - (if false = true then -((Nat.mul 2 (mkCtx N S B W).twoS : ℕ) : ℝ)
    else ((Nat.mul 2 (mkCtx N S B W).twoS : ℕ) : ℝ)) / 2 ^ S| ≤ ((0 : ℕ) : ℝ) / 2 ^ S := by
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  have h : ((Nat.mul 2 (mkCtx N S B W).twoS : ℕ) : ℝ) = 2 * 2 ^ S := by
    rw [mk_twoS]; show ((2 * 2 ^ S : ℕ) : ℝ) = _; push_cast; ring
  rw [h]
  simp only [Bool.false_eq_true, if_false, Nat.cast_zero, zero_div]
  rw [mul_div_assoc, div_self hD.ne']
  simp

theorem scal_one : |(1 : ℝ) - (if false = true then -(((mkCtx N S B W).twoS : ℕ) : ℝ)
    else (((mkCtx N S B W).twoS : ℕ) : ℝ)) / 2 ^ S| ≤ ((0 : ℕ) : ℝ) / 2 ^ S := by
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  rw [mk_twoS]
  simp only [Bool.false_eq_true, if_false, Nat.cast_zero, zero_div]
  push_cast
  rw [div_self hD.ne']
  simp

theorem scal_half (hS : 1 ≤ S) : |(1 / 2 : ℝ) - (if false = true then -((Nat.pow 2 (Nat.sub (mkCtx N S B W).S 1) : ℕ) : ℝ)
    else ((Nat.pow 2 (Nat.sub (mkCtx N S B W).S 1) : ℕ) : ℝ)) / 2 ^ S| ≤ ((0 : ℕ) : ℝ) / 2 ^ S := by
  rw [mk_S]
  simp only [Bool.false_eq_true, if_false, Nat.cast_zero, zero_div]
  have h := half_eq hS
  rw [show (Nat.pow 2 (Nat.sub S 1)) = 2 ^ (S - 1) from rfl, h]
  simp

/-- the Taylor model of `H(s, a)`: the distances are positive and the model encloses `H` -/
theorem rootH_sound (hg : Good N S B W) {P : Par} {nX jX : ℕ} {sT A : TM} {s a : ℝ → ℝ}
    (hs : Encl (mkCtx N S B W) sT s) (hA : Encl (mkCtx N S B W) A a)
    (hok : hOk (mkCtx N S B W) P nX jX sT A = true) :
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < dA (a t) ∧ 0 < dC (a t) ∧ 0 < dD (a t)) ∧
      Encl (mkCtx N S B W) (rootH (mkCtx N S B W) P nX jX sT A) (fun t => Hre (s t) (a t)) := by
  have hok' : ((ir2TM (mkCtx N S B W) P.r2).ok && (ln2TM (mkCtx N S B W) P).ok && Nat.ble 1 (mkCtx N S B W).S &&
      (dAT (mkCtx N S B W) A).ok && (dCT (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) A).ok &&
      (dDT (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) A).ok &&
      (lAT (mkCtx N S B W) P A).ok && (lCT (mkCtx N S B W) P A).ok && (lDT (mkCtx N S B W) P A).ok &&
      (qT (mkCtx N S B W) sT).ok &&
      (eAT (mkCtx N S B W) P nX jX sT A).ok && (eBT (mkCtx N S B W) P nX jX sT A).ok &&
      (eDT (mkCtx N S B W) P nX jX sT A).ok && (rootH (mkCtx N S B W) P nX jX sT A).ok) = true := hok
  simp only [Bool.and_eq_true, Nat.ble_eq, mk_S] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hir, hln⟩, hS1⟩, hdA⟩, hdC⟩, hdD⟩, hlA⟩, hlC⟩, hlD⟩, hq⟩, heA⟩, heB⟩, heD⟩, hH⟩ := hok'
  have Eir := ir2TM_sound hg P.r2 hir
  have Eln := ln2TM_sound hg P hln
  -- `1 - a`, `(1 - a)/√2`, `1 + a`
  have hone : (oneSub (mkCtx N S B W) A).ok = true := smul_ok hdA
  have Eone : Encl (mkCtx N S B W) (oneSub (mkCtx N S B W) A) (fun t => -a t + 1) :=
    addC_sound (neg_sound hA) false _ 0 1 scal_one hone hg
  have hsumC : (add (mkCtx N S B W) (uT (mkCtx N S B W) A)
      (neg (mkCtx N S B W) (wT (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) A))).ok = true := smul_ok hdC
  have hsumD : (add (mkCtx N S B W) (uT (mkCtx N S B W) A)
      (wT (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) A)).ok = true := smul_ok hdD
  have hu : (uT (mkCtx N S B W) A).ok = true := (add_ok hsumD).1
  have hw : (wT (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) A).ok = true := (add_ok hsumD).2
  have Eu : Encl (mkCtx N S B W) (uT (mkCtx N S B W) A) (fun t => a t + 1) :=
    addC_sound hA false _ 0 1 scal_one hu hg
  have Ew : Encl (mkCtx N S B W) (wT (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) A)
      (fun t => (√2)⁻¹ * (-a t + 1)) := mul_sound hg Eir Eone hw
  -- the distances
  have EdA : Encl (mkCtx N S B W) (dAT (mkCtx N S B W) A) (fun t => 2 * (-a t + 1)) :=
    smul_sound hg Eone false _ 0 2 scal_two hdA
  have EdC : Encl (mkCtx N S B W) (dCT (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) A)
      (fun t => 2 * ((a t + 1) + -((√2)⁻¹ * (-a t + 1)))) :=
    smul_sound hg (add_sound Eu (neg_sound Ew) hsumC) false _ 0 2 scal_two hdC
  have EdD : Encl (mkCtx N S B W) (dDT (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) A)
      (fun t => 2 * ((a t + 1) + (√2)⁻¹ * (-a t + 1))) :=
    smul_sound hg (add_sound Eu Ew hsumD) false _ 0 2 scal_two hdD
  -- the logarithms
  obtain ⟨pA, ElA⟩ := logTM_sound hg EdA P.nL P.nE P.jE P.cA P.gA P.lA hlA
  obtain ⟨pC, ElC⟩ := logTM_sound hg EdC P.nL P.nE P.jE P.cC P.gC P.lC hlC
  obtain ⟨pD, ElD⟩ := logTM_sound hg EdD P.nL P.nE P.jE P.cD P.gD P.lD hlD
  -- `q = (s + 2) / 2`
  have hs2 : (addC (mkCtx N S B W) false (Nat.mul 2 (mkCtx N S B W).twoS) 0 sT).ok = true := smul_ok hq
  have Es2 : Encl (mkCtx N S B W) (addC (mkCtx N S B W) false (Nat.mul 2 (mkCtx N S B W).twoS) 0 sT)
      (fun t => s t + 2) := addC_sound hs false _ 0 2 scal_two hs2 hg
  have Eq : Encl (mkCtx N S B W) (qT (mkCtx N S B W) sT) (fun t => 1 / 2 * (s t + 2)) :=
    smul_sound hg Es2 false _ 0 (1 / 2) (scal_half hS1) hq
  -- the three exponentials
  have hmA : (mul (mkCtx N S B W) (qT (mkCtx N S B W) sT)
      (add (mkCtx N S B W) (lAT (mkCtx N S B W) P A) (neg (mkCtx N S B W) (lCT (mkCtx N S B W) P A)))).ok = true :=
    expR_ok_arg (c := mkCtx N S B W) (n := nX) (j := jX)
      (F := neg (mkCtx N S B W) (mul (mkCtx N S B W) (qT (mkCtx N S B W) sT)
      (add (mkCtx N S B W) (lAT (mkCtx N S B W) P A) (neg (mkCtx N S B W) (lCT (mkCtx N S B W) P A))))) heA
  have hmB : (mul (mkCtx N S B W) (qT (mkCtx N S B W) sT)
      (add (mkCtx N S B W) (add (mkCtx N S B W) (lAT (mkCtx N S B W) P A) (ln2TM (mkCtx N S B W) P))
        (neg (mkCtx N S B W) (lCT (mkCtx N S B W) P A)))).ok = true :=
    expR_ok_arg (c := mkCtx N S B W) (n := nX) (j := jX)
      (F := neg (mkCtx N S B W) (mul (mkCtx N S B W) (qT (mkCtx N S B W) sT)
      (add (mkCtx N S B W) (add (mkCtx N S B W) (lAT (mkCtx N S B W) P A) (ln2TM (mkCtx N S B W) P))
        (neg (mkCtx N S B W) (lCT (mkCtx N S B W) P A))))) heB
  have hmD : (mul (mkCtx N S B W) (qT (mkCtx N S B W) sT)
      (add (mkCtx N S B W) (lDT (mkCtx N S B W) P A) (neg (mkCtx N S B W) (lCT (mkCtx N S B W) P A)))).ok = true :=
    expR_ok_arg (c := mkCtx N S B W) (n := nX) (j := jX)
      (F := neg (mkCtx N S B W) (mul (mkCtx N S B W) (qT (mkCtx N S B W) sT)
      (add (mkCtx N S B W) (lDT (mkCtx N S B W) P A) (neg (mkCtx N S B W) (lCT (mkCtx N S B W) P A))))) heD
  have EeA : Encl (mkCtx N S B W) (eAT (mkCtx N S B W) P nX jX sT A)
      (fun t => Real.exp (-(1 / 2 * (s t + 2) * (Real.log (2 * (-a t + 1)) +
        -Real.log (2 * ((a t + 1) + -((√2)⁻¹ * (-a t + 1)))))))) :=
    expR_sound hg (neg_sound (mul_sound hg Eq (add_sound ElA (neg_sound ElC) (mul_ok hmA).2) hmA)) nX jX heA
  have EeB : Encl (mkCtx N S B W) (eBT (mkCtx N S B W) P nX jX sT A)
      (fun t => Real.exp (-(1 / 2 * (s t + 2) * ((Real.log (2 * (-a t + 1)) + Real.log 2) +
        -Real.log (2 * ((a t + 1) + -((√2)⁻¹ * (-a t + 1)))))))) :=
    expR_sound hg (neg_sound (mul_sound hg Eq
      (add_sound (add_sound ElA Eln (add_ok (mul_ok hmB).2).1) (neg_sound ElC) (mul_ok hmB).2) hmB)) nX jX heB
  have EeD : Encl (mkCtx N S B W) (eDT (mkCtx N S B W) P nX jX sT A)
      (fun t => Real.exp (-(1 / 2 * (s t + 2) * (Real.log (2 * ((a t + 1) + (√2)⁻¹ * (-a t + 1))) +
        -Real.log (2 * ((a t + 1) + -((√2)⁻¹ * (-a t + 1)))))))) :=
    expR_sound hg (neg_sound (mul_sound hg Eq (add_sound ElD (neg_sound ElC) (mul_ok hmD).2) hmD)) nX jX heD
  -- the combination
  have hH1 := add_ok hH
  have hH2 : (add (mkCtx N S B W) (add (mkCtx N S B W) (eDT (mkCtx N S B W) P nX jX sT A)
      (neg (mkCtx N S B W) (mul (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) (eDT (mkCtx N S B W) P nX jX sT A))))
      (addC (mkCtx N S B W) false (mkCtx N S B W).twoS 0 (ir2TM (mkCtx N S B W) P.r2))).ok = true := hH1.2
  have hH3 := add_ok hH2
  have hH4 := add_ok hH3.1
  have hmul : (mul (mkCtx N S B W) (ir2TM (mkCtx N S B W) P.r2) (eDT (mkCtx N S B W) P nX jX sT A)).ok = true :=
    hH4.2
  have Econst : Encl (mkCtx N S B W) (addC (mkCtx N S B W) false (mkCtx N S B W).twoS 0
      (ir2TM (mkCtx N S B W) P.r2)) (fun _ => (√2)⁻¹ + 1) := addC_sound Eir false _ 0 1 scal_one hH3.2 hg
  have EH := add_sound (add_sound EeA EeB hH1.1)
    (neg_sound (add_sound (add_sound EeD (neg_sound (mul_sound hg Eir EeD hmul)) hH3.1) Econst hH2)) hH
  -- the distances in the form of the definitions
  have hdAeq : ∀ x : ℝ, 2 * (-x + 1) = dA x := fun x => by unfold dA; ring
  have hdCeq : ∀ x : ℝ, 2 * ((x + 1) + -((√2)⁻¹ * (-x + 1))) = dC x := fun x => by
    rw [inv_sqrt_two]; unfold dC; ring
  have hdDeq : ∀ x : ℝ, 2 * ((x + 1) + (√2)⁻¹ * (-x + 1)) = dD x := fun x => by
    rw [inv_sqrt_two]; unfold dD; ring
  refine ⟨fun t ht => ⟨by rw [← hdAeq]; exact pA t ht, by rw [← hdCeq]; exact pC t ht,
    by rw [← hdDeq]; exact pD t ht⟩, EH.congr (fun t _ => ?_)⟩
  have hdCeq' : ∀ x : ℝ, 2 * ((x + 1) + -(√2 / 2 * (-x + 1))) = dC x := fun x => by unfold dC; ring
  have hdDeq' : ∀ x : ℝ, 2 * ((x + 1) + √2 / 2 * (-x + 1)) = dD x := fun x => by unfold dD; ring
  simp only [inv_sqrt_two, hdAeq, hdCeq', hdDeq']
  unfold Hre
  have g1 : -(1 / 2 * (s t + 2) * (Real.log (dA (a t)) + -Real.log (dC (a t)))) =
      -((s t + 2) / 2) * (Real.log (dA (a t)) - Real.log (dC (a t))) := by ring
  have g2 : -(1 / 2 * (s t + 2) * (Real.log (dA (a t)) + Real.log 2 + -Real.log (dC (a t)))) =
      -((s t + 2) / 2) * (Real.log (dA (a t)) + Real.log 2 - Real.log (dC (a t))) := by ring
  have g3 : -(1 / 2 * (s t + 2) * (Real.log (dD (a t)) + -Real.log (dC (a t)))) =
      -((s t + 2) / 2) * (Real.log (dD (a t)) - Real.log (dC (a t))) := by ring
  rw [g1, g2, g3]
  ring

/-! ## The enclosure of the height -/

/-- **Soundness of the check of the height model.** `c1 = mkCtx N1 …` is the context of the cell, the check runs
in the context of the order `N1 + k`; `s` is the exponent on the cell. -/
theorem root_encl {N1 k : ℕ} (hg1 : Good N1 S B W) (hg : Good (N1 + k) S B W) {P : Par}
    {nX jX κa κlo κhi aP aQ e : ℕ} {sT : TM} {s : ℝ → ℝ}
    (hs : Encl (mkCtx (N1 + k) S B W) sT s) (hs0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ s t)
    (hchk : rootCheck (mkCtx N1 S B W) (mkCtx (N1 + k) S B W) P nX jX κa κlo κhi aP aQ e sT = true) :
    Encl (mkCtx N1 S B W) (ofPQ (mkCtx N1 S B W) aP aQ e) (fun t => aS (s t)) := by
  have hchk' : ((ofPQ (mkCtx N1 S B W) aP aQ e).ok && (ofPQ (mkCtx (N1 + k) S B W) aP aQ 0).ok &&
      (loT (mkCtx (N1 + k) S B W) aP aQ e).ok && (hiT (mkCtx (N1 + k) S B W) aP aQ e).ok &&
      posOK (mkCtx (N1 + k) S B W) κa (loT (mkCtx (N1 + k) S B W) aP aQ e) &&
      hOk (mkCtx (N1 + k) S B W) P nX jX sT (loT (mkCtx (N1 + k) S B W) aP aQ e) &&
      negOK (mkCtx (N1 + k) S B W) κlo (rootH (mkCtx (N1 + k) S B W) P nX jX sT (loT (mkCtx (N1 + k) S B W) aP aQ e)) &&
      hOk (mkCtx (N1 + k) S B W) P nX jX sT (hiT (mkCtx (N1 + k) S B W) aP aQ e) &&
      posOK (mkCtx (N1 + k) S B W) κhi (rootH (mkCtx (N1 + k) S B W) P nX jX sT (hiT (mkCtx (N1 + k) S B W) aP aQ e))) =
      true := hchk
  simp only [Bool.and_eq_true] at hchk'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, hA0⟩, hlook⟩, hhiok⟩, hpa⟩, hOlo⟩, hnlo⟩, hOhi⟩, hphi⟩ := hchk'
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  -- the polynomial in the two contexts
  have h1' : (ofPQ (mkCtx N1 S B W) aP aQ 0).ok = true := h1
  have E1 := ofPQ_sound hg1 aP aQ 0 h1'
  have EA0 := ofPQ_sound hg aP aQ 0 hA0
  have hokE : (ofPQ (mkCtx N1 S B W) aP aQ 0).ok =
      (Nat.beq (aP &&& (mkCtx N1 S B W).hiPat) 0 && Nat.beq (aQ &&& (mkCtx N1 S B W).hiPat) 0 &&
        Nat.ble aP (mkCtx N1 S B W).maskWm && Nat.ble aQ (mkCtx N1 S B W).maskWm &&
        Nat.blt ((aP + aQ) % (mkCtx N1 S B W).modW) (mkCtx N1 S B W).twoB) := rfl
  rw [hokE] at h1'
  simp only [Bool.and_eq_true, Nat.ble_eq, mk_maskWm] at h1'
  obtain ⟨⟨⟨_, hPm⟩, hQm⟩, _⟩ := h1'
  have hPlt : aP < 2 ^ (W * (N1 + 1)) := by have := Nat.two_pow_pos (W * (N1 + 1)); omega
  have hQlt : aQ < 2 ^ (W * (N1 + 1)) := by have := Nat.two_pow_pos (W * (N1 + 1)); omega
  have hpad : ∀ t : ℝ, evalZ (pqCoeffs W (N1 + k + 1) aP aQ) t = evalZ (pqCoeffs W (N1 + 1) aP aQ) t := by
    intro t
    rw [show N1 + k + 1 = (N1 + 1) + k by omega]
    exact evalZ_pq_pad W (N1 + 1) k aP aQ hPlt hQlt t
  -- the two candidates
  have Elo : Encl (mkCtx (N1 + k) S B W) (loT (mkCtx (N1 + k) S B W) aP aQ e)
      (fun t => evalZ (pqCoeffs W (N1 + k + 1) aP aQ) t / 2 ^ S + -(e : ℝ) / 2 ^ S) :=
    addC_sound EA0 true e 0 (-(e : ℝ) / 2 ^ S) (by simp [neg_div]) hlook hg
  have Ehi : Encl (mkCtx (N1 + k) S B W) (hiT (mkCtx (N1 + k) S B W) aP aQ e)
      (fun t => evalZ (pqCoeffs W (N1 + k + 1) aP aQ) t / 2 ^ S + (e : ℝ) / 2 ^ S) :=
    addC_sound EA0 false e 0 ((e : ℝ) / 2 ^ S) (by simp) hhiok hg
  obtain ⟨plo, EHlo⟩ := rootH_sound hg hs Elo hOlo
  obtain ⟨phi, EHhi⟩ := rootH_sound hg hs Ehi hOhi
  have slo := negOK_sound hg EHlo hnlo
  have shi := posOK_sound hg EHhi hphi
  have apos := posOK_sound hg Elo hpa
  -- the bound
  have hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |aS (s t) - evalZ (pqCoeffs W (N1 + 1) aP aQ) t / 2 ^ S| ≤ (e : ℝ) / 2 ^ S := by
    intro t ht
    rw [← hpad t]
    set p := evalZ (pqCoeffs W (N1 + k + 1) aP aQ) t / 2 ^ S with hp
    have he0 : (0 : ℝ) ≤ (e : ℝ) / 2 ^ S := by positivity
    obtain ⟨qA, qC, qD⟩ := plo t ht
    obtain ⟨rA, rC, rD⟩ := phi t ht
    have hhi1 : p + (e : ℝ) / 2 ^ S < 1 := by
      have : 0 < dA (p + (e : ℝ) / 2 ^ S) := rA
      unfold dA at this; linarith
    have hFlo : F (s t) (p + -(e : ℝ) / 2 ^ S) ≤ 0 := by
      rw [F_eq_H _ _ qA qC qD]
      exact (mul_neg_of_pos_of_neg (by positivity) (slo t ht)).le
    have hFhi : 0 ≤ F (s t) (p + (e : ℝ) / 2 ^ S) := by
      rw [F_eq_H _ _ rA rC rD]
      exact (mul_pos (by positivity) (shi t ht)).le
    have hr := root_between (s t) (hs0 t ht) (p + -(e : ℝ) / 2 ^ S) (p + (e : ℝ) / 2 ^ S) (apos t ht)
      (by rw [neg_div]; linarith) hhi1 hFlo hFhi
    rw [abs_le]
    rw [neg_div] at hr
    constructor <;> linarith [hr.1, hr.2]
  -- the enclosure in the context of the cell
  have Ew := widen_sound e E1 (fun t ht => by simpa using hbound t ht)
  exact Ew.of_fields rfl rfl rfl (Nat.zero_add e).symm

/-! ## The exponent -/

/-- the data of an affine function `κ₀ + κ₁ t` (the exponent of a cell) encloses it -/
theorem affine_encl (hg : Good N S B W) (P Q e : ℕ) (c0 c1 : ℤ) (κ0 κ1 : ℝ) (d0 d1 : ℕ)
    (hok : (ofPQ (mkCtx N S B W) P Q e).ok = true)
    (hcs : pqCoeffs W (N + 1) P Q = c0 :: c1 :: List.replicate (N - 1) 0)
    (h0 : |κ0 * 2 ^ S - c0| ≤ d0) (h1 : |κ1 * 2 ^ S - c1| ≤ d1) (he : d0 + d1 ≤ e) :
    Encl (mkCtx N S B W) (ofPQ (mkCtx N S B W) P Q e) (fun t => κ0 + κ1 * t) := by
  have hok' : (ofPQ (mkCtx N S B W) P Q 0).ok = true := hok
  have E0 := ofPQ_sound hg P Q 0 hok'
  have hD : (0 : ℝ) < 2 ^ S := by positivity
  have Ew := widen_sound (g := fun t => κ0 + κ1 * t) e E0 (fun t ht => by
    show |κ0 + κ1 * t - evalZ (pqCoeffs W (N + 1) P Q) t / 2 ^ S| ≤ (e : ℝ) / 2 ^ S
    rw [hcs]
    have hev : evalZ (c0 :: c1 :: List.replicate (N - 1) 0) t = c0 + t * c1 := by
      unfold evalZ
      simp only [List.map_cons, List.map_replicate, Int.cast_zero, horner_cons, horner_replicate_zero]
      ring
    rw [hev]
    have hta : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    have key : κ0 + κ1 * t - (c0 + t * c1) / 2 ^ S = ((κ0 * 2 ^ S - c0) + t * (κ1 * 2 ^ S - c1)) / 2 ^ S := by
      field_simp
      ring
    rw [key, abs_div, abs_of_pos hD]
    apply div_le_div_of_nonneg_right _ hD.le
    calc |(κ0 * 2 ^ S - c0) + t * (κ1 * 2 ^ S - c1)|
        ≤ |κ0 * 2 ^ S - c0| + |t * (κ1 * 2 ^ S - c1)| := abs_add_le _ _
      _ ≤ d0 + 1 * d1 := by
          rw [abs_mul]; exact add_le_add h0 (mul_le_mul hta h1 (abs_nonneg _) (by norm_num))
      _ ≤ e := by rw [one_mul]; exact_mod_cast he)
  exact Ew.of_fields rfl rfl rfl (Nat.zero_add e).symm

#print axioms root_encl
#print axioms affine_encl

end Direct8.Root

end

-- ===================== Direct8.Cells.Target.baseA01 =====================
section


/-! The height model and the target coefficients of the cell `base_A_01` (index 0, degree 12), without the
root models of the existing proof: the height model `Bench.baseA01.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 12 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseA01
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 1 / 5 + 1 / 5 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 12 256 264 530
theorem good : Good 12 256 264 530 := good_prod 12 (by decide +kernel)
theorem good' : Good (12 + 6) 256 264 530 := good_prod (12 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseA01.sT (fun x => exponent x) :=
  affine_encl good Bench.baseA01.sP Bench.baseA01.sQ 2 (23158417847463239084714197001737581570653996933128112807891516801582625927987) (23158417847463239084714197001737581570653996933128112807891516801582625927987) (1 / 5) (1 / 5) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (12 + 6) 256 264 530)
    (ofPQ (mkCtx (12 + 6) 256 264 530) Bench.baseA01.sP Bench.baseA01.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseA01.sP Bench.baseA01.sQ 2 (23158417847463239084714197001737581570653996933128112807891516801582625927987) (23158417847463239084714197001737581570653996933128112807891516801582625927987) (1 / 5) (1 / 5) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 12 256 264 530) (mkCtx (12 + 6) 256 264 530) Bench.baseA01.P 60 7
    36804762598528412427688999281476013776635798578516799476485757711155706952159
    4064524249856269488473974292104685889594321278500215757
    4064506282441360840856007674708034799803332905122433519
    Bench.baseA01.aP Bench.baseA01.aQ 596396556966586742444078649916350326483242328495677426
    (ofPQ (mkCtx (12 + 6) 256 264 530) Bench.baseA01.sP Bench.baseA01.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseA01.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseA01.P [5, 2, 2, 2, 2] Bench.baseA01.sT Bench.baseA01.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseA01.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseA01.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseA01

end

-- ===================== Direct8.Cells.base_A_01_p0of1.Part =====================
section


/-! The certificate on the cell `base_A_01` from the parts of the check (generated by `tools/pilot/spec.py`). -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Direct8.Cells.base_A_01_p0of1
open Direct8 Direct8.V2 ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.Thomson
open Direct8.Cells.Target.baseA01 (exponent domain)

theorem s_affine (x : ℝ) : exponent x = 1 / 5 + 1 / 5 * x := by
  simp only [exponent]

theorem ptsLen : cert.pts.length = 100 := by decide +kernel
theorem esLen : cert.es.length = 100 := by decide +kernel
theorem cLen : cert.C.length = 100 := by decide +kernel

theorem rowsOK : RowsOK 15 74 95 192 (convA Inputs.baseA01.C (mkCtx 15 74 95 192) 0 (false, 0) Inputs.baseA01.A)
    (((targetCoeffsU Inputs.baseA01.C Inputs.baseA01.P Inputs.baseA01.M Inputs.baseA01.sT Inputs.baseA01.A).drop 1).map (convA Inputs.baseA01.C (mkCtx 15 74 95 192) 0 (false, 0))) cert cert.pts.length rows := by
  have h0 := rowsOK_first (N := 15) (S := 74) (B := 95) (W := 192) leafB0 (by have := ptsLen; omega)
  rw [ptsLen]
  exact h0

theorem testOK : TestOK 15 74 95 192 cert rows cert.es.length := by
  have h0 := (testOK_zero (N := 15) (S := 74) (B := 95) (W := 192) cert rows).step leafC0 (by have := cLen; omega)
  rw [esLen]
  exact h0

theorem chk : PartChk 15 74 95 192 (convA Inputs.baseA01.C (mkCtx 15 74 95 192) 0 (false, 0) Inputs.baseA01.A)
    (((targetCoeffsU Inputs.baseA01.C Inputs.baseA01.P Inputs.baseA01.M Inputs.baseA01.sT Inputs.baseA01.A).drop 1).map (convA Inputs.baseA01.C (mkCtx 15 74 95 192) 0 (false, 0))) cert rows :=
  partChk_of rowsOK testOK leafF

theorem hpiv : ValidMomentPivots (cPiv cert.mpiv 6) := by
  unfold ValidMomentPivots
  decide +kernel

/-- **The certificate on the cell `base_A_01`.** -/
theorem part : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    Certificate (exponent ((((scVal (false, 0) : ℤ) : ℝ) + y) / 2 ^ 0))
      (aS (exponent ((((scVal (false, 0) : ℤ) : ℝ) + y) / 2 ^ 0))) (2 * 6) ![5, 2, 2, 2, 2] :=
  part_certificate (N := 12) (S := 256) (B := 264) (W := 530) (N2 := 15) (S2 := 74) (B2 := 95) (W2 := 192)
    Direct8.Cells.Target.baseA01.good ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) 0 (false, 0) _ Inputs.baseA01.A cert rows chk exponent (fun _ => 1) ![5, 2, 2, 2, 2] 6
    domain (fun _ _ => one_pos) Direct8.Cells.Target.baseA01.hA
    (fun j hj => by
      rw [getD_drop_one]
      exact (Direct8.Cells.Target.baseA01.target_encl ⟨j, hj⟩).congr (fun x _ => (one_mul _).symm))
    Direct8.Cells.Target.baseA01.hm (Or.inl rfl) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) hpiv (card_retained12.trans esLen.symm) (by decide +kernel)
    (by decide +kernel)

end Direct8.Cells.base_A_01_p0of1

end

-- ===================== AllS.Units.N_FI.N_cell_soundness.N_congruence_energy =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def pairPotential (s : ℝ) (Y : Configuration) (i j : Fin 8) : ℝ :=
  if s=0 then -Real.log ‖Y i-Y j‖ else ‖Y i-Y j‖^(-s)

theorem pairPotential_symmetric (s : ℝ) (Y : Configuration) (i j : Fin 8) :
    pairPotential s Y i j=pairPotential s Y j i := by
  simp only [pairPotential,norm_sub_rev]

theorem offSum_permutation (f : Fin 8 → Fin 8 → ℝ) (σ : Equiv.Perm (Fin 8)) :
    GenericMoments.offSum (fun i j => f (σ i) (σ j))=GenericMoments.offSum f := by
  unfold GenericMoments.offSum
  have he (i j : Fin 8) : (if i≠j then f (σ i) (σ j) else 0)=
      if σ i≠σ j then f (σ i) (σ j) else 0 := by simp only [σ.injective.ne_iff]
  simp_rw [he]
  trans ∑ i : Fin 8,∑ j : Fin 8,if σ i≠j then f (σ i) j else 0
  · apply Finset.sum_congr rfl
    intro i hi
    exact Equiv.sum_comp σ (fun j => if σ i≠j then f (σ i) j else 0)
  · exact Equiv.sum_comp σ (fun i => ∑ j : Fin 8,if i≠j then f i j else 0)

theorem cell_soundness_congruence_energy (s : ℝ) (Y Z : Configuration)
    (h : Congruent Y Z) : E s Y=E s Z := by
  obtain ⟨U,σ,h⟩ := h
  have hp (i j : Fin 8) : pairPotential s Y i j=pairPotential s Z (σ i) (σ j) := by
    have hn : ‖Y i-Y j‖=‖Z (σ i)-Z (σ j)‖ := by
      rw [h i,h j,← U.map_sub,U.norm_map]
    simp only [pairPotential,hn]
  have ho : GenericMoments.offSum (pairPotential s Y)=GenericMoments.offSum (pairPotential s Z) := by
    simp_rw [show pairPotential s Y=(fun i j => pairPotential s Z (σ i) (σ j)) from funext fun i => funext (hp i)]
    exact offSum_permutation _ σ
  rw [offSum_eq_twoPairSum _ (pairPotential_symmetric s Y),
    offSum_eq_twoPairSum _ (pairPotential_symmetric s Z)] at ho
  change PairSum (pairPotential s Y)=PairSum (pairPotential s Z)
  linarith

#check cell_soundness_congruence_energy
#print axioms cell_soundness_congruence_energy
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_odd_image.N_extract =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem candidate_odd_momentP (a : ℝ) : momentP 0 1 a=0 ∧ momentP 0 3 a=0 := by
  have hq : (1/Real.sqrt 2)^2=(1/2 : ℝ) := by norm_num [div_pow,Real.sq_sqrt]
  constructor
  · simp [momentP,contacts]
    ring
  · change 1+2*a^3+(2*a-1)^3+2*(-a+(1-a)/Real.sqrt 2)^3+2*(-a-(1-a)/Real.sqrt 2)^3=0
    linear_combination (-12*a*(1-a)^2)*hq

theorem canonicalMoment_zero_diagonal (m : ℕ) (Y : Configuration) (r : Fin m) :
    canonicalMoment m 0 Y r r=∑ i : Fin 8,(∑ j : Fin 8,(inner ℝ (Y i) (Y j))^r.val)^2 := by
  rw [canonicalMoment_eq_generic,GenericMoments.momentMatrix_entry]
  simp only [GenericMoments.tripleSum,GenericMoments.onTriples,GenericMoments.kernelQ,mul_one,pow_two,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

theorem zero_compressed_moment_diagonal (a : ℝ) (d : ℕ) (hd : 0<d)
    (p : MomentPivots d) (Y : Configuration) (hY : ∀ i,‖Y i‖=1)
    (r : Fin (d+1)) (hr : momentP 0 r.val a=0)
    (hp : momentP 0 (p ⟨0,hd⟩).val a≠0)
    (hz : gramBlockMoment Y a d p (.inl ⟨0,hd⟩)=0) : canonicalMoment (d+1) 0 Y r r=0 := by
  let k : Fin d := ⟨0,hd⟩
  have hrp : r≠p k := by
    intro he
    apply hp
    simpa only [he] using hr
  let f : MomentFreeIndex (p k) := ⟨r,hrp⟩
  let j : Fin d := (finSuccAboveEquiv (p k)).symm f
  have hB (i : Fin (d+1)) : momentKernelMatrix a d p k i j=(if i=r then 1 else 0) := by
    simp only [momentKernelMatrix,j,Equiv.apply_symm_apply,momentNullspaceColumn,f]
    simp only [k,hr,zero_div,zero_mul,sub_zero]
  have he := gramBlockMoment_moment Y hY a d p k
  rw [hz] at he
  have hj := congrFun (congrFun he j) j
  change (0 : ℝ)=6*((momentKernelMatrix a d p k).transpose*canonicalMoment (d+1) 0 Y*
    momentKernelMatrix a d p k) j j at hj
  simp only [Matrix.mul_apply,Matrix.transpose_apply,hB,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at hj
  linarith

theorem certificate_vertex_odd_moments {s a : ℝ} {D : ℕ} {m : Fin 5 → ℕ}
    (h : Certificate s a D m) (Y : Configuration) (hY : IsConfiguration Y)
    (he : E s Y=E s (X a)) :
    ∀ i,(∑ j,inner ℝ (Y i) (Y j))=0 ∧ (∑ j,(inner ℝ (Y i) (Y j))^3)=0 := by
  obtain ⟨p,β,W,hp,hβ,hW,hpoly⟩ := h.witness
  have hd := (activeDegree_half h.degree_active).1
  have hk : 0<D/2 := by omega
  have hp0 : momentP 0 (p ⟨0,hk⟩).val a≠0 := by
    obtain ⟨j,hj⟩ := hp ⟨0,hk⟩
    have hn := (moment_kernels_pivot_nonzero a h.physical_a j).2
    simpa only [show (momentPivotKey j).1=0 from congrArg Prod.fst hj,
      show (momentPivotKey j).2=(p ⟨0,hk⟩).val from congrArg Prod.snd hj] using hn
  have hblock := equality_block_moment_zero h Y hY he p β W hW hpoly (.inl ⟨0,hk⟩)
  have h1 := zero_compressed_moment_diagonal a (D/2) hk p Y hY.1
    ⟨1,by omega⟩ (candidate_odd_momentP a).1 hp0 hblock
  have h3 := zero_compressed_moment_diagonal a (D/2) hk p Y hY.1
    ⟨3,by omega⟩ (candidate_odd_momentP a).2 hp0 hblock
  rw [canonicalMoment_zero_diagonal] at h1 h3
  intro i
  have hi1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => sq_nonneg _)).mp h1 i (Finset.mem_univ _)
  have hi3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => sq_nonneg _)).mp h3 i (Finset.mem_univ _)
  exact ⟨by simpa using (sq_eq_zero_iff.mp hi1),by simpa using (sq_eq_zero_iff.mp hi3)⟩

def OddImageExtractContract : Prop := ∀ s a D m,Certificate s a D m →
  ∀ Y : Configuration,IsConfiguration Y → E s Y=E s (X a) →
    (∑ i,Y i)=0 ∧ oddMoment 3 Y=0 ∧
      ∀ i,(∑ j,inner ℝ (Y i) (Y j))=0 ∧ (∑ j,(inner ℝ (Y i) (Y j))^3)=0









end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_F.N_congruence =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

theorem two_squares_congruent {a : ℝ} {Y : Fin 8 → Point} (hY : IsConfiguration Y)
    (ha : physical a) (S T : SquareRealization a Y) (hcomp : T.labels=S.labelsᶜ)
    (hcent : T.center= -S.center)
    (hcross : ∀ i ∈ S.labels, ∀ j ∈ T.labels,
      inner ℝ (Y i) (Y j)=contacts a 2 ∨ inner ℝ (Y i) (Y j)=contacts a 3) :
    Congruent Y (X a) := by
  classical
  apply congruence_relabel a Y hY S.isometry
  intro j
  by_cases hj : j ∈ S.labels
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨Fin.castAdd 4 k,S.points k⟩
  · have hjT : j ∈ T.labels := by rw [hcomp]; exact Finset.mem_compl.mpr hj
    obtain ⟨h2,h0,h1⟩ := congruence_lower_diagonals ha S T hcent hcross j hjT
    let y := S.isometry.symm (Y j)
    have hc : ∃ k : Fin 8, y=X a k := by
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · refine ⟨4,?_⟩
        ext k
        fin_cases k
        · exact h0
        · exact h1
        · exact h2
      · refine ⟨7,?_⟩
        ext k
        fin_cases k
        · exact h0
        · exact h1
        · exact h2
      · refine ⟨5,?_⟩
        ext k
        fin_cases k
        · exact h0
        · exact h1
        · exact h2
      · refine ⟨6,?_⟩
        ext k
        fin_cases k
        · exact h0
        · exact h1
        · exact h2
    obtain ⟨k,hk⟩ := hc
    refine ⟨k,?_⟩
    calc
      Y j=S.isometry y := (S.isometry.apply_symm_apply _).symm
      _ = S.isometry (X a k) := congrArg S.isometry hk

theorem odd_moment_congruence (a : ℝ) (Y : Fin 8 → Point) (ha : physical a)
    (hY : IsConfiguration Y) (hc : AllowedContacts a Y)
    (hodd : ∀ i, (∑ j, inner ℝ (Y i) (Y j))=0 ∧ (∑ j, (inner ℝ (Y i) (Y j))^3)=0) :
    Congruent Y (X a) := by
  have h : ContactCountData a Y := ⟨ha,hY,(vertex_contact_counts a ha).2 Y hY hc hodd⟩
  obtain ⟨h1,h3⟩ := (zero_tensors_equivalence Y).mp hodd
  obtain ⟨S,T,hcomp,hcent,_,_,hcross⟩ := recover_two_squares h h1 h3
  exact two_squares_congruent hY ha S T hcomp hcent hcross

#check odd_moment_congruence
#print axioms odd_moment_congruence
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_cell_soundness.N_uniqueness =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

theorem certificate_equality_allowed_contacts {s a : ℝ} {D : ℕ} {m : Fin 5 → ℕ}
    (h : Certificate s a D m) (Y : Configuration) (hY : IsConfiguration Y)
    (he : E s Y=E s (X a)) : AllowedContacts a Y := by
  intro i j hij
  have hn : Y i≠Y j := fun heq => hij (hY.2 heq)
  have hd := (geometry_distance_domain (Y i) (Y j) (hY.1 i) (hY.1 j) hn).1
  have hz := equality_pair_gaps_zero h Y hY he i j hij
  have hg : (hermitePolynomial s a m).eval (inner ℝ (Y i) (Y j))=phi s (inner ℝ (Y i) (Y j)) := by
    change phi s (inner ℝ (Y i) (Y j))-(hermitePolynomial s a m).eval (inner ℝ (Y i) (Y j))=0 at hz
    linarith
  obtain ⟨r,hr,hrv⟩ := ((hermite_minorant s a D m h.s_nonneg h.physical_a h.profile_valid).1 _ hd.1 hd.2).2.mp hg
  fin_cases r
  · exact Or.inl hrv
  · exact Or.inr ⟨3,hrv.symm⟩
  · exact Or.inr ⟨1,hrv.symm⟩
  · exact Or.inr ⟨2,hrv.symm⟩
  · exact Or.inr ⟨0,hrv.symm⟩

theorem cell_soundness_uniqueness (s a : ℝ) (D : ℕ) (m : Fin 5 → ℕ)
    (h : Certificate s a D m) : IsUniqueMinimizer s (X a) := by
  refine ⟨candidate_is_configuration a (physical_mem_Ioo a h.physical_a),?_⟩
  intro Y hY
  refine ⟨energy_lower_energy_bound s a D m h Y hY,?_⟩
  constructor
  · intro he
    exact odd_moment_congruence a Y h.physical_a hY
      (certificate_equality_allowed_contacts h Y hY he) (certificate_vertex_odd_moments h Y hY he)
  · exact cell_soundness_congruence_energy s Y (X a)

#check cell_soundness_uniqueness
#print axioms cell_soundness_uniqueness
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_F.N_cell_soundness =====================
section


namespace Blueprint.Thomson.Finite

/-- Soundness of the concrete all-s finite certificate, with the exact target
energy, configuration and orthogonal-congruence definitions. -/
theorem certificate_soundness (s a : ℝ) (D : ℕ) (profile : Fin 5 → ℕ)
    (h : Certificate s a D profile) : IsUniqueMinimizer s (X a) :=
  cell_soundness_uniqueness s a D profile h

#check certificate_soundness
#print axioms certificate_soundness
end Blueprint.Thomson.Finite

end

-- ===================== AllS.Units.N_FI.N_cell_soundness.N_affine_cell =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem eq_aS_of_stationary_root (s a : ℝ) (hs : 0 ≤ s)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hF : F s a = 0) : a = aS s := by
  obtain ⟨b, hb, huniq⟩ := Blueprint.stationary_root_unique s hs
  exact (huniq a ⟨ha, hF⟩).trans (huniq (aS s) (aS_mem_and_root s hs)).symm

/-- Transport the complete closed normalized interval to the specified cover
cell, including both endpoints and its unique stationary height. -/
theorem cellSpec_of_affine_minimizers (i : Fin 30) (c h : ℝ)
    (hh : 0 < h) (hlo : c - h = Blueprint.lower i)
    (hhi : c + h = Blueprint.upper i)
    (hmin : ∀ x ∈ CAP.cellDomain, IsUniqueMinimizer (c + h * x) (X (aS (c + h * x)))) :
    Blueprint.CellSpec i := by
  intro s hs hslo hshi a ha hF
  let x := (s - c) / h
  have hx : x ∈ CAP.cellDomain := by
    constructor
    · apply (le_div_iff₀ hh).2
      rw [← hlo] at hslo
      linarith
    · apply (div_le_iff₀ hh).2
      rw [← hhi] at hshi
      linarith
  have hex : c + h * x = s := by
    dsimp [x]
    field_simp [ne_of_gt hh]
    <;> ring
  have h := hmin x hx
  rw [hex] at h
  simpa only [eq_aS_of_stationary_root s a hs ha hF] using h

/-- Actual mathematical certificates on the normalized interval discharge the
exact cover-cell conclusion; computational receipts are not premises. -/
theorem cellSpec_of_affine_certificates (i : Fin 30) (c h : ℝ)
    (hh : 0 < h) (hlo : c - h = Blueprint.lower i)
    (hhi : c + h = Blueprint.upper i) (D : ℕ) (m : Fin 5 → ℕ)
    (hc : ∀ x ∈ CAP.cellDomain, Certificate (c + h * x) (aS (c + h * x)) D m) :
    Blueprint.CellSpec i :=
  cellSpec_of_affine_minimizers i c h hh hlo hhi
    (fun x hx => certificate_soundness _ _ D m (hc x hx))

#print axioms eq_aS_of_stationary_root
#print axioms cellSpec_of_affine_minimizers
#print axioms cellSpec_of_affine_certificates
end Blueprint.Thomson.Finite
end
end

-- ===================== Direct8.Cells.Target.baseA05 =====================
section


/-! The height model and the target coefficients of the cell `base_A_05` (index 1, degree 12), without the
root models of the existing proof: the height model `Bench.baseA05.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 17 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseA05
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 1 + 3 / 5 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 17 256 264 530
theorem good : Good 17 256 264 530 := good_prod 17 (by decide +kernel)
theorem good' : Good (17 + 6) 256 264 530 := good_prod (17 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseA05.sT (fun x => exponent x) :=
  affine_encl good Bench.baseA05.sP Bench.baseA05.sQ 1 (115792089237316195423570985008687907853269984665640564039457584007913129639936) (69475253542389717254142591005212744711961990799384338423674550404747877783961) (1) (3 / 5) 0 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (17 + 6) 256 264 530)
    (ofPQ (mkCtx (17 + 6) 256 264 530) Bench.baseA05.sP Bench.baseA05.sQ 1) (fun x => exponent x) :=
  affine_encl good' Bench.baseA05.sP Bench.baseA05.sQ 1 (115792089237316195423570985008687907853269984665640564039457584007913129639936) (69475253542389717254142591005212744711961990799384338423674550404747877783961) (1) (3 / 5) 0 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 17 256 264 530) (mkCtx (17 + 6) 256 264 530) Bench.baseA05.P 60 7
    36369064115118698577232211087117628759713053355127391503637565700403650431506
    13468084254151743157790517413248668345656026411437630246
    13468084224568927854024635163864096827483531159125880427
    Bench.baseA05.aP Bench.baseA05.aQ 1459402997022294037559234135661620393587177432358688064
    (ofPQ (mkCtx (17 + 6) 256 264 530) Bench.baseA05.sP Bench.baseA05.sQ 1) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseA05.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseA05.P [5, 2, 2, 2, 2] Bench.baseA05.sT Bench.baseA05.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseA05.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseA05.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseA05

end

-- ===================== Direct8.Cells.Target.baseA08 =====================
section


/-! The height model and the target coefficients of the cell `base_A_08` (index 2, degree 12), without the
root models of the existing proof: the height model `Bench.baseA08.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 14 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseA08
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 8 / 5 + 3 / 10 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 14 256 264 530
theorem good : Good 14 256 264 530 := good_prod 14 (by decide +kernel)
theorem good' : Good (14 + 6) 256 264 530 := good_prod (14 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseA08.sT (fun x => exponent x) :=
  affine_encl good Bench.baseA08.sP Bench.baseA08.sQ 2 (185267342779705912677713576013900652565231975465024902463132134412661007423897) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (8 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (14 + 6) 256 264 530)
    (ofPQ (mkCtx (14 + 6) 256 264 530) Bench.baseA08.sP Bench.baseA08.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseA08.sP Bench.baseA08.sQ 2 (185267342779705912677713576013900652565231975465024902463132134412661007423897) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (8 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 14 256 264 530) (mkCtx (14 + 6) 256 264 530) Bench.baseA08.P 60 7
    36047548869038260792092910952553465895393133295330475933631592152085649904913
    1285065083784504107250076540437407549963852904173572054
    1285065083558507516465593827924239704735954846248964298
    Bench.baseA08.aP Bench.baseA08.aQ 116460788432530634118762074905909624687527760590541581
    (ofPQ (mkCtx (14 + 6) 256 264 530) Bench.baseA08.sP Bench.baseA08.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseA08.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseA08.P [5, 2, 2, 2, 2] Bench.baseA08.sT Bench.baseA08.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseA08.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseA08.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseA08

end

-- ===================== Direct8.Cells.Target.baseB00 =====================
section


/-! The height model and the target coefficients of the cell `base_B_00` (index 3, degree 12), without the
root models of the existing proof: the height model `Bench.baseB00.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 14 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB00
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 11 / 5 + 3 / 10 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 14 256 264 530
theorem good : Good 14 256 264 530 := good_prod 14 (by decide +kernel)
theorem good' : Good (14 + 6) 256 264 530 := good_prod (14 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB00.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB00.sP Bench.baseB00.sQ 2 (254742596322095629931856167019113397277193966264409240886806684817408885207859) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (11 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (14 + 6) 256 264 530)
    (ofPQ (mkCtx (14 + 6) 256 264 530) Bench.baseB00.sP Bench.baseB00.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseB00.sP Bench.baseB00.sQ 2 (254742596322095629931856167019113397277193966264409240886806684817408885207859) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (11 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 14 256 264 530) (mkCtx (14 + 6) 256 264 530) Bench.baseB00.P 60 7
    35735281468795993824299783246797973409992642309630463862441092784870015245315
    271825095541653837895341518260940990852848906316580035
    271825095540019285962759108212673673347411787380943711
    Bench.baseB00.aP Bench.baseB00.aQ 21168340371905630440173130325949242708888802940811351
    (ofPQ (mkCtx (14 + 6) 256 264 530) Bench.baseB00.sP Bench.baseB00.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB00.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB00.P [5, 2, 2, 2, 2] Bench.baseB00.sT Bench.baseB00.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB00.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB00.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB00

end

-- ===================== Direct8.Cells.Target.baseB02 =====================
section


/-! The height model and the target coefficients of the cell `base_B_02` (index 4, degree 12), without the
root models of the existing proof: the height model `Bench.baseB02.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 13 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB02
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 13 / 5 + 1 / 5 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 13 256 264 530
theorem good : Good 13 256 264 530 := good_prod 13 (by decide +kernel)
theorem good' : Good (13 + 6) 256 264 530 := good_prod (13 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB02.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB02.sP Bench.baseB02.sQ 2 (301059432017022108101284561022588560418501960130665466502589718420574137063833) (23158417847463239084714197001737581570653996933128112807891516801582625927987) (13 / 5) (1 / 5) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (13 + 6) 256 264 530)
    (ofPQ (mkCtx (13 + 6) 256 264 530) Bench.baseB02.sP Bench.baseB02.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseB02.sP Bench.baseB02.sQ 2 (301059432017022108101284561022588560418501960130665466502589718420574137063833) (23158417847463239084714197001737581570653996933128112807891516801582625927987) (13 / 5) (1 / 5) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 13 256 264 530) (mkCtx (13 + 6) 256 264 530) Bench.baseB02.P 60 7
    35533810203022229652340238666364601097967579579586167187891331067140450455612
    114301518655486823379067508038142176004658593996375383
    114480269254949264904099362427400751229964453248948950
    Bench.baseB02.aP Bench.baseB02.aQ 8143145938254133906328504351230358457402825794933979
    (ofPQ (mkCtx (13 + 6) 256 264 530) Bench.baseB02.sP Bench.baseB02.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB02.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB02.P [5, 2, 2, 2, 2] Bench.baseB02.sT Bench.baseB02.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB02.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB02.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB02

end

-- ===================== Direct8.Cells.Target.baseB04 =====================
section


/-! The height model and the target coefficients of the cell `base_B_04` (index 5, degree 12), without the
root models of the existing proof: the height model `Bench.baseB04.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 21 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB04
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 33 / 10 + 1 / 2 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 21 256 264 530
theorem good : Good 21 256 264 530 := good_prod 21 (by decide +kernel)
theorem good' : Good (21 + 6) 256 264 530 := good_prod (21 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB04.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB04.sP Bench.baseB04.sQ 1 (382113894483143444897784250528670095915790949396613861330210027226113327811788) (57896044618658097711785492504343953926634992332820282019728792003956564819968) (33 / 10) (1 / 2) 1 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (21 + 6) 256 264 530)
    (ofPQ (mkCtx (21 + 6) 256 264 530) Bench.baseB04.sP Bench.baseB04.sQ 1) (fun x => exponent x) :=
  affine_encl good' Bench.baseB04.sP Bench.baseB04.sQ 1 (382113894483143444897784250528670095915790949396613861330210027226113327811788) (57896044618658097711785492504343953926634992332820282019728792003956564819968) (33 / 10) (1 / 2) 1 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 21 256 264 530) (mkCtx (21 + 6) 256 264 530) Bench.baseB04.P 60 7
    35196408252127570894216197008353148434124113203260275307667141362658945768201
    29628017213013246074893107651857035388079811838427
    31899588039049806981471357354088038943037084127376
    Bench.baseB04.aP Bench.baseB04.aQ 1903238943198114792204406534986342186382590914545
    (ofPQ (mkCtx (21 + 6) 256 264 530) Bench.baseB04.sP Bench.baseB04.sQ 1) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB04.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB04.P [5, 2, 2, 2, 2] Bench.baseB04.sT Bench.baseB04.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB04.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB04.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB04

end

-- ===================== Direct8.Cells.Target.baseB09 =====================
section


/-! The height model and the target coefficients of the cell `base_B_09` (index 6, degree 12), without the
root models of the existing proof: the height model `Bench.baseB09.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 16 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB09
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 4 + 1 / 5 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 16 256 264 530
theorem good : Good 16 256 264 530 := good_prod 16 (by decide +kernel)
theorem good' : Good (16 + 6) 256 264 530 := good_prod (16 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB09.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB09.sP Bench.baseB09.sQ 1 (463168356949264781694283940034751631413079938662562256157830336031652518559744) (23158417847463239084714197001737581570653996933128112807891516801582625927987) (4) (1 / 5) 0 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (16 + 6) 256 264 530)
    (ofPQ (mkCtx (16 + 6) 256 264 530) Bench.baseB09.sP Bench.baseB09.sQ 1) (fun x => exponent x) :=
  affine_encl good' Bench.baseB09.sP Bench.baseB09.sQ 1 (463168356949264781694283940034751631413079938662562256157830336031652518559744) (23158417847463239084714197001737581570653996933128112807891516801582625927987) (4) (1 / 5) 0 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 16 256 264 530) (mkCtx (16 + 6) 256 264 530) Bench.baseB09.P 60 7
    34880222098196896748571597413506815873672089041926204195215114489429733626306
    109569178978927913001044953177026627979260337401
    137285180484203099520275104581641444485154723996
    Bench.baseB09.aP Bench.baseB09.aQ 6749026759325942052106494407501656282417704479
    (ofPQ (mkCtx (16 + 6) 256 264 530) Bench.baseB09.sP Bench.baseB09.sQ 1) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB09.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB09.P [5, 2, 2, 2, 2] Bench.baseB09.sT Bench.baseB09.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB09.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB09.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB09

end

-- ===================== Direct8.Cells.Target.baseB11 =====================
section


/-! The height model and the target coefficients of the cell `base_B_11` (index 7, degree 12), without the
root models of the existing proof: the height model `Bench.baseB11.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 22 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB11
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 22 / 5 + 1 / 2 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 22 256 264 530
theorem good : Good 22 256 264 530 := good_prod 22 (by decide +kernel)
theorem good' : Good (22 + 6) 256 264 530 := good_prod (22 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB11.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB11.sP Bench.baseB11.sQ 1 (509485192644191259863712334038226794554387932528818481773613369634817770415718) (57896044618658097711785492504343953926634992332820282019728792003956564819968) (22 / 5) (1 / 2) 1 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (22 + 6) 256 264 530)
    (ofPQ (mkCtx (22 + 6) 256 264 530) Bench.baseB11.sP Bench.baseB11.sQ 1) (fun x => exponent x) :=
  affine_encl good' Bench.baseB11.sP Bench.baseB11.sQ 1 (509485192644191259863712334038226794554387932528818481773613369634817770415718) (57896044618658097711785492504343953926634992332820282019728792003956564819968) (22 / 5) (1 / 2) 1 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 22 256 264 530) (mkCtx (22 + 6) 256 264 530) Bench.baseB11.P 60 7
    34709533635940804837731352100690616735636866737191892199977920138469340554873
    35021189529885499802647240789329386868142826053
    37221062452151397116819297680252956549626089962
    Bench.baseB11.aP Bench.baseB11.aQ 1851824641946296280429762455143551348107598560
    (ofPQ (mkCtx (22 + 6) 256 264 530) Bench.baseB11.sP Bench.baseB11.sQ 1) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB11.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB11.P [5, 2, 2, 2, 2] Bench.baseB11.sT Bench.baseB11.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB11.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB11.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB11

end

-- ===================== Direct8.Cells.Target.baseB15 =====================
section


/-! The height model and the target coefficients of the cell `base_B_15` (index 8, degree 12), without the
root models of the existing proof: the height model `Bench.baseB15.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 17 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB15
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 26 / 5 + 3 / 10 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 17 256 264 530
theorem good : Good 17 256 264 530 := good_prod 17 (by decide +kernel)
theorem good' : Good (17 + 6) 256 264 530 := good_prod (17 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB15.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB15.sP Bench.baseB15.sQ 2 (602118864034044216202569122045177120837003920261330933005179436841148274127667) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (26 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (17 + 6) 256 264 530)
    (ofPQ (mkCtx (17 + 6) 256 264 530) Bench.baseB15.sP Bench.baseB15.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseB15.sP Bench.baseB15.sQ 2 (602118864034044216202569122045177120837003920261330933005179436841148274127667) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (26 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 17 256 264 530) (mkCtx (17 + 6) 256 264 530) Bench.baseB15.P 60 7
    34390180167865422809569771936240652925697277684244871712672565500787580942461
    3150130723756231216330440804316179595276690444587
    3922203565569692276045503644492143407635567217781
    Bench.baseB15.aP Bench.baseB15.aQ 161110134106883063499306989162756021272898624098
    (ofPQ (mkCtx (17 + 6) 256 264 530) Bench.baseB15.sP Bench.baseB15.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB15.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB15.P [5, 2, 2, 2, 2] Bench.baseB15.sT Bench.baseB15.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB15.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB15.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB15

end

-- ===================== Direct8.Cells.Target.baseB18 =====================
section


/-! The height model and the target coefficients of the cell `base_B_18` (index 9, degree 12), without the
root models of the existing proof: the height model `Bench.baseB18.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 16 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB18
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 29 / 5 + 3 / 10 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 16 256 264 530
theorem good : Good 16 256 264 530 := good_prod 16 (by decide +kernel)
theorem good' : Good (16 + 6) 256 264 530 := good_prod (16 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB18.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB18.sP Bench.baseB18.sQ 2 (671594117576433933456711713050389865548965911060715271428853987245896151911628) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (29 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (16 + 6) 256 264 530)
    (ofPQ (mkCtx (16 + 6) 256 264 530) Bench.baseB18.sP Bench.baseB18.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseB18.sP Bench.baseB18.sQ 2 (671594117576433933456711713050389865548965911060715271428853987245896151911628) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (29 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 16 256 264 530) (mkCtx (16 + 6) 256 264 530) Bench.baseB18.P 60 7
    34169630453465044153367040110961663874478569052016044666522119754561840701086
    40102047614753203985696154289728217249483343945319
    40129902717584494501319342384780258931713771439099
    Bench.baseB18.aP Bench.baseB18.aQ 1686421651997431987082917218988212424088256006414
    (ofPQ (mkCtx (16 + 6) 256 264 530) Bench.baseB18.sP Bench.baseB18.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB18.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB18.P [5, 2, 2, 2, 2] Bench.baseB18.sT Bench.baseB18.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB18.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB18.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB18

end

-- ===================== Direct8.Cells.Target.baseB21 =====================
section


/-! The height model and the target coefficients of the cell `base_B_21` (index 10, degree 12), without the
root models of the existing proof: the height model `Bench.baseB21.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 16 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB21
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 32 / 5 + 3 / 10 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 16 256 264 530
theorem good : Good 16 256 264 530 := good_prod 16 (by decide +kernel)
theorem good' : Good (16 + 6) 256 264 530 := good_prod (16 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB21.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB21.sP Bench.baseB21.sQ 2 (741069371118823650710854304055602610260927901860099609852528537650644029695590) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (32 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (16 + 6) 256 264 530)
    (ofPQ (mkCtx (16 + 6) 256 264 530) Bench.baseB21.sP Bench.baseB21.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseB21.sP Bench.baseB21.sQ 2 (741069371118823650710854304055602610260927901860099609852528537650644029695590) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (32 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 16 256 264 530) (mkCtx (16 + 6) 256 264 530) Bench.baseB21.P 60 7
    33964726420332472985264701248239309523591171596295616628109260310185329284288
    291586648390305368812116029335627352707128786820802
    453334255422216079471882597168083528005097235376449
    Bench.baseB21.aP Bench.baseB21.aQ 14531285709076481904558774177376882018860445369605
    (ofPQ (mkCtx (16 + 6) 256 264 530) Bench.baseB21.sP Bench.baseB21.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB21.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB21.P [5, 2, 2, 2, 2] Bench.baseB21.sT Bench.baseB21.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB21.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB21.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB21

end

-- ===================== Direct8.Cells.Target.baseB24 =====================
section


/-! The height model and the target coefficients of the cell `base_B_24` (index 11, degree 12), without the
root models of the existing proof: the height model `Bench.baseB24.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 15 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB24
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 7 + 3 / 10 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 15 256 264 530
theorem good : Good 15 256 264 530 := good_prod 15 (by decide +kernel)
theorem good' : Good (15 + 6) 256 264 530 := good_prod (15 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB24.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB24.sP Bench.baseB24.sQ 1 (810544624661213367964996895060815354972889892659483948276203088055391907479552) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (7) (3 / 10) 0 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (15 + 6) 256 264 530)
    (ofPQ (mkCtx (15 + 6) 256 264 530) Bench.baseB24.sP Bench.baseB24.sQ 1) (fun x => exponent x) :=
  affine_encl good' Bench.baseB24.sP Bench.baseB24.sQ 1 (810544624661213367964996895060815354972889892659483948276203088055391907479552) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (7) (3 / 10) 0 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 15 256 264 530) (mkCtx (15 + 6) 256 264 530) Bench.baseB24.P 60 7
    33774709269441012678208334535167328891117053008521291548834180433335675265385
    727300523148862170604044421952793083394333798768138
    736932703089302484516293890212811452706501762193335
    Bench.baseB24.aP Bench.baseB24.aQ 26641599327855028948296889202847592770602186787734
    (ofPQ (mkCtx (15 + 6) 256 264 530) Bench.baseB24.sP Bench.baseB24.sQ 1) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB24.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB24.P [5, 2, 2, 2, 2] Bench.baseB24.sT Bench.baseB24.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB24.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB24.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB24

end

-- ===================== Direct8.Cells.Target.baseB26 =====================
section


/-! The height model and the target coefficients of the cell `base_B_26` (index 12, degree 12), without the
root models of the existing proof: the height model `Bench.baseB26.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 16 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB26
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 38 / 5 + 2 / 5 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 16 256 264 530
theorem good : Good 16 256 264 530 := good_prod 16 (by decide +kernel)
theorem good' : Good (16 + 6) 256 264 530 := good_prod (16 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB26.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB26.sP Bench.baseB26.sQ 2 (880019878203603085219139486066028099684851883458868286699877638460139785263513) (46316835694926478169428394003475163141307993866256225615783033603165251855974) (38 / 5) (2 / 5) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (16 + 6) 256 264 530)
    (ofPQ (mkCtx (16 + 6) 256 264 530) Bench.baseB26.sP Bench.baseB26.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseB26.sP Bench.baseB26.sQ 2 (880019878203603085219139486066028099684851883458868286699877638460139785263513) (46316835694926478169428394003475163141307993866256225615783033603165251855974) (38 / 5) (2 / 5) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 16 256 264 530) (mkCtx (16 + 6) 256 264 530) Bench.baseB26.P 60 7
    33598706617506411127386026103012475761154345654020770468497677790194528863742
    991737917140157038749810805985981097343978089095099
    992307191341782642174103921069068832718529422949692
    Bench.baseB26.aP Bench.baseB26.aQ 33819529318328175700940191617300431496314144917054
    (ofPQ (mkCtx (16 + 6) 256 264 530) Bench.baseB26.sP Bench.baseB26.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB26.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB26.P [5, 2, 2, 2, 2] Bench.baseB26.sT Bench.baseB26.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB26.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB26.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB26

end

-- ===================== Direct8.Cells.Target.baseB30 =====================
section


/-! The height model and the target coefficients of the cell `base_B_30` (index 13, degree 12), without the
root models of the existing proof: the height model `Bench.baseB30.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 17 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB30
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 169 / 20 + 9 / 20 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 17 256 264 530
theorem good : Good 17 256 264 530 := good_prod 17 (by decide +kernel)
theorem good' : Good (17 + 6) 256 264 530 := good_prod (17 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB30.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB30.sP Bench.baseB30.sQ 2 (978443154055321851329174823323412821360131370424662766133416584866865945457459) (52106440156792287940606943253909558533971493099538253817755912803560908337971) (169 / 20) (9 / 20) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (17 + 6) 256 264 530)
    (ofPQ (mkCtx (17 + 6) 256 264 530) Bench.baseB30.sP Bench.baseB30.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseB30.sP Bench.baseB30.sQ 2 (978443154055321851329174823323412821360131370424662766133416584866865945457459) (52106440156792287940606943253909558533971493099538253817755912803560908337971) (169 / 20) (9 / 20) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 17 256 264 530) (mkCtx (17 + 6) 256 264 530) Bench.baseB30.P 60 7
    33371543114164855268179075047435768775570001204384673734905081587200022626712
    145928175575059107464772578887342232931220489187689
    135758475211770277658971288501973131923355619970004
    Bench.baseB30.aP Bench.baseB30.aQ 4406407615949306976784190573321707820494622151916
    (ofPQ (mkCtx (17 + 6) 256 264 530) Bench.baseB30.sP Bench.baseB30.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB30.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB30.P [5, 2, 2, 2, 2] Bench.baseB30.sT Bench.baseB30.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB30.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB30.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB30

end

-- ===================== Direct8.Cells.Target.baseB35 =====================
section


/-! The height model and the target coefficients of the cell `base_B_35` (index 14, degree 12), without the
root models of the existing proof: the height model `Bench.baseB35.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 15 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB35
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 46 / 5 + 7 / 20 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 15 256 264 530
theorem good : Good 15 256 264 530 := good_prod 15 (by decide +kernel)
theorem good' : Good (15 + 6) 256 264 530 := good_prod (15 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB35.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB35.sP Bench.baseB35.sQ 2 (1065287220983308997896853062079928752250083858923893189163009772872800792687411) (40527231233060668398249844753040767748644494632974197413810154402769595373977) (46 / 5) (7 / 20) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (15 + 6) 256 264 530)
    (ofPQ (mkCtx (15 + 6) 256 264 530) Bench.baseB35.sP Bench.baseB35.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseB35.sP Bench.baseB35.sQ 2 (1065287220983308997896853062079928752250083858923893189163009772872800792687411) (40527231233060668398249844753040767748644494632974197413810154402769595373977) (46 / 5) (7 / 20) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 15 256 264 530) (mkCtx (15 + 6) 256 264 530) Bench.baseB35.P 60 7
    33190773600332869148601916389761421679997339994141071046031121065091699557996
    760120670849028065846086922656594970653177142137370
    759715217255044958721093657466310015350617591921159
    Bench.baseB35.aP Bench.baseB35.aQ 22162087837331507410859416117164371893724009652708
    (ofPQ (mkCtx (15 + 6) 256 264 530) Bench.baseB35.sP Bench.baseB35.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB35.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB35.P [5, 2, 2, 2, 2] Bench.baseB35.sT Bench.baseB35.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB35.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB35.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB35

end

-- ===================== Direct8.Cells.Target.baseB38 =====================
section


/-! The height model and the target coefficients of the cell `base_B_38` (index 15, degree 12), without the
root models of the existing proof: the height model `Bench.baseB38.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 14 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB38
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 49 / 5 + 3 / 10 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 14 256 264 530
theorem good : Good 14 256 264 530 := good_prod 14 (by decide +kernel)
theorem good' : Good (14 + 6) 256 264 530 := good_prod (14 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB38.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB38.sP Bench.baseB38.sQ 2 (1134762474525698715150995653085141496962045849723277527586684323277548670471372) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (49 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (14 + 6) 256 264 530)
    (ofPQ (mkCtx (14 + 6) 256 264 530) Bench.baseB38.sP Bench.baseB38.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseB38.sP Bench.baseB38.sQ 2 (1134762474525698715150995653085141496962045849723277527586684323277548670471372) (34737626771194858627071295502606372355980995399692169211837275202373938891980) (49 / 5) (3 / 10) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 14 256 264 530) (mkCtx (14 + 6) 256 264 530) Bench.baseB38.P 60 7
    33058172078397170631049951742467949760645134231396872083767018080102742886033
    2313678290796317685562632836443576593170907564537440
    2313647610366031956825210538699936375458292477971511
    Bench.baseB38.aP Bench.baseB38.aQ 63997500145433485030845410315379221208631377740844
    (ofPQ (mkCtx (14 + 6) 256 264 530) Bench.baseB38.sP Bench.baseB38.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB38.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB38.P [5, 2, 2, 2, 2] Bench.baseB38.sT Bench.baseB38.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB38.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB38.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB38

end

-- ===================== Direct8.Cells.Target.baseB41 =====================
section


/-! The height model and the target coefficients of the cell `base_B_41` (index 16, degree 12), without the
root models of the existing proof: the height model `Bench.baseB41.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 16 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseB41
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 211 / 20 + 9 / 20 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 16 256 264 530
theorem good : Good 16 256 264 530 := good_prod 16 (by decide +kernel)
theorem good' : Good (16 + 6) 256 264 530 := good_prod (16 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseB41.sT (fun x => exponent x) :=
  affine_encl good Bench.baseB41.sP Bench.baseB41.sQ 2 (1221606541453685861718673891841657427851998338222507950616277511283483517701324) (52106440156792287940606943253909558533971493099538253817755912803560908337971) (211 / 20) (9 / 20) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (16 + 6) 256 264 530)
    (ofPQ (mkCtx (16 + 6) 256 264 530) Bench.baseB41.sP Bench.baseB41.sQ 2) (fun x => exponent x) :=
  affine_encl good' Bench.baseB41.sP Bench.baseB41.sQ 2 (1221606541453685861718673891841657427851998338222507950616277511283483517701324) (52106440156792287940606943253909558533971493099538253817755912803560908337971) (211 / 20) (9 / 20) 1 1
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 16 256 264 530) (mkCtx (16 + 6) 256 264 530) Bench.baseB41.P 60 7
    32906013727171033086344612148526045220150698504410833954813252960012880730920
    372156702918476601617467531956184326801200959322026
    375195407778436636331159089795878068240857472669712
    Bench.baseB41.aP Bench.baseB41.aQ 9709839673755249150987314410080729492861799351605
    (ofPQ (mkCtx (16 + 6) 256 264 530) Bench.baseB41.sP Bench.baseB41.sQ 2) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseB41.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseB41.P [5, 2, 2, 2, 2] Bench.baseB41.sT Bench.baseB41.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseB41.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseB41.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseB41

end

-- ===================== Direct8.Cells.Target.baseC00 =====================
section


/-! The height model and the target coefficients of the cell `base_C_00` (index 17, degree 12), without the
root models of the existing proof: the height model `Bench.baseC00.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 27 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseC00
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 207 / 16 + 33 / 16 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 27 256 264 530
theorem good : Good 27 256 264 530 := good_prod 27 (by decide +kernel)
theorem good' : Good (27 + 6) 256 264 530 := good_prod (27 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseC00.sT (fun x => exponent x) :=
  affine_encl good Bench.baseC00.sP Bench.baseC00.sQ 0 (1498060154507778278292449618549899807851680426611724797260482493102376114716672) (238821184051964653061115156580418809947369343372883663331381267016320829882368) (207 / 16) (33 / 16) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (27 + 6) 256 264 530)
    (ofPQ (mkCtx (27 + 6) 256 264 530) Bench.baseC00.sP Bench.baseC00.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.baseC00.sP Bench.baseC00.sQ 0 (1498060154507778278292449618549899807851680426611724797260482493102376114716672) (238821184051964653061115156580418809947369343372883663331381267016320829882368) (207 / 16) (33 / 16) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 27 256 264 530) (mkCtx (27 + 6) 256 264 530) Bench.baseC00.P 60 7
    32505645323945381312511379919755143464326294559019174167619500165400994534759
    765031561485005560345270365967078403043200615489550
    765031855201404027907212723404180306543824906320597
    Bench.baseC00.aP Bench.baseC00.aQ 16659438275548023904929840102991745232603938631591
    (ofPQ (mkCtx (27 + 6) 256 264 530) Bench.baseC00.sP Bench.baseC00.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseC00.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![5, 2, 2, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseC00.P [5, 2, 2, 2, 2] Bench.baseC00.sT Bench.baseC00.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![5, 2, 2, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseC00.P (by decide) ![5, 2, 2, 2, 2] hm
    Bench.baseC00.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseC00

end

-- ===================== Direct8.Cells.Target.baseC07 =====================
section


/-! The height model and the target coefficients of the cell `base_C_07` (index 18, degree 12), without the
root models of the existing proof: the height model `Bench.baseC07.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 15 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.baseC07
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 31 / 2 + 1 / 2 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 15 256 264 530
theorem good : Good 15 256 264 530 := good_prod 15 (by decide +kernel)
theorem good' : Good (15 + 6) 256 264 530 := good_prod (15 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.baseC07.sT (fun x => exponent x) :=
  affine_encl good Bench.baseC07.sP Bench.baseC07.sQ 0 (1794777383178401029065350267634662571725684762317428742611592552122653509419008) (57896044618658097711785492504343953926634992332820282019728792003956564819968) (31 / 2) (1 / 2) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (15 + 6) 256 264 530)
    (ofPQ (mkCtx (15 + 6) 256 264 530) Bench.baseC07.sP Bench.baseC07.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.baseC07.sP Bench.baseC07.sQ 0 (1794777383178401029065350267634662571725684762317428742611592552122653509419008) (57896044618658097711785492504343953926634992332820282019728792003956564819968) (31 / 2) (1 / 2) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 15 256 264 530) (mkCtx (15 + 6) 256 264 530) Bench.baseC07.P 60 7
    32183591429874303815176173685617721473424889462950261604543888121033023521485
    2503472366941290008814783352669992634311988424538517
    2510568228569877570022612361925722128028418640549629
    Bench.baseC07.aP Bench.baseC07.aQ 46496131973384803104481992679375984812342070826389
    (ofPQ (mkCtx (15 + 6) 256 264 530) Bench.baseC07.sP Bench.baseC07.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.baseC07.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 12 ![1, 4, 4, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 12) :
    Encl c ((targetCoeffsU c Bench.baseC07.P [1, 4, 4, 2, 2] Bench.baseC07.sT Bench.baseC07.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![1, 4, 4, 2, 2]).coeff (j.val + 1)) :=
  targetTMs_sound good (by norm_num) hs domain hA Bench.baseC07.P (by decide) ![1, 4, 4, 2, 2] hm
    Bench.baseC07.ok j

#print axioms target_encl

end Direct8.Cells.Target.baseC07

end

-- ===================== Direct8.Cells.Target.finited14c18 =====================
section


/-! The height model and the target coefficients of the cell `finite_d14_c18` (index 19, degree 14), without the
root models of the existing proof: the height model `Bench.finited14c18.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 28 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.finited14c18
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 75 / 4 + 11 / 4 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 28 256 264 530
theorem good : Good 28 256 264 530 := good_prod 28 (by decide +kernel)
theorem good' : Good (28 + 6) 256 264 530 := good_prod (28 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.finited14c18.sT (fun x => exponent x) :=
  affine_encl good Bench.finited14c18.sP Bench.finited14c18.sQ 0 (2171101673199678664191955968912898272248812212480760575739829700148371180748800) (318428245402619537414820208773891746596492457830511551108508356021761106509824) (75 / 4) (11 / 4) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (28 + 6) 256 264 530)
    (ofPQ (mkCtx (28 + 6) 256 264 530) Bench.finited14c18.sP Bench.finited14c18.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.finited14c18.sP Bench.finited14c18.sQ 0 (2171101673199678664191955968912898272248812212480760575739829700148371180748800) (318428245402619537414820208773891746596492457830511551108508356021761106509824) (75 / 4) (11 / 4) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 28 256 264 530) (mkCtx (28 + 6) 256 264 530) Bench.finited14c18.P 60 7
    31882698242174742554600003852995052883735636804443594615743619741532164320816
    254548092560122408497896696143490814088183879324270
    254548514646117101604746434239767882702058834707195
    Bench.finited14c18.aP Bench.finited14c18.aQ 3972887389095992012303817604025701701161424073961
    (ofPQ (mkCtx (28 + 6) 256 264 530) Bench.finited14c18.sP Bench.finited14c18.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.finited14c18.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 14 ![1, 6, 4, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 14) :
    Encl c ((targetCoeffsU c Bench.finited14c18.P [1, 6, 4, 2, 2] Bench.finited14c18.sT Bench.finited14c18.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![1, 6, 4, 2, 2]).coeff (j.val + 1)) :=
  targetTMs14_sound good (by norm_num) hs domain hA Bench.finited14c18.P (by decide) ![1, 6, 4, 2, 2] hm
    Bench.finited14c18.ok j

#print axioms target_encl

end Direct8.Cells.Target.finited14c18

end

-- ===================== Direct8.Cells.Target.finited14c23 =====================
section


/-! The height model and the target coefficients of the cell `finite_d14_c23` (index 20, degree 14), without the
root models of the existing proof: the height model `Bench.finited14c23.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 28 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.finited14c23
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 49 / 2 + 3 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 28 256 264 530
theorem good : Good 28 256 264 530 := good_prod 28 (by decide +kernel)
theorem good' : Good (28 + 6) 256 264 530 := good_prod (28 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.finited14c23.sT (fun x => exponent x) :=
  affine_encl good Bench.finited14c23.sP Bench.finited14c23.sQ 0 (2836906186314246787877489132712853742405114624308193818966710808193871676178432) (347376267711948586270712955026063723559809953996921692118372752023739388919808) (49 / 2) (3) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (28 + 6) 256 264 530)
    (ofPQ (mkCtx (28 + 6) 256 264 530) Bench.finited14c23.sP Bench.finited14c23.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.finited14c23.sP Bench.finited14c23.sQ 0 (2836906186314246787877489132712853742405114624308193818966710808193871676178432) (347376267711948586270712955026063723559809953996921692118372752023739388919808) (49 / 2) (3) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 28 256 264 530) (mkCtx (28 + 6) 256 264 530) Bench.finited14c23.P 60 7
    31527164022562478281740079489855388844953577145898542768623903323099039445040
    4680939993500001327947519079119724371144884900199
    4680923219261555809504163556975851067661244711406
    Bench.finited14c23.aP Bench.finited14c23.aQ 57054128697228209183094768042819471283227749899
    (ofPQ (mkCtx (28 + 6) 256 264 530) Bench.finited14c23.sP Bench.finited14c23.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.finited14c23.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 14 ![1, 6, 4, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 14) :
    Encl c ((targetCoeffsU c Bench.finited14c23.P [1, 6, 4, 2, 2] Bench.finited14c23.sT Bench.finited14c23.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![1, 6, 4, 2, 2]).coeff (j.val + 1)) :=
  targetTMs14_sound good (by norm_num) hs domain hA Bench.finited14c23.P (by decide) ![1, 6, 4, 2, 2] hm
    Bench.finited14c23.ok j

#print axioms target_encl

end Direct8.Cells.Target.finited14c23

end

-- ===================== Direct8.Cells.Target.finited14c29 =====================
section


/-! The height model and the target coefficients of the cell `finite_d14_c29` (index 21, degree 14), without the
root models of the existing proof: the height model `Bench.finited14c29.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 32 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.finited14c29
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 61 / 2 + 3 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 32 256 264 530
theorem good : Good 32 256 264 530 := good_prod 32 (by decide +kernel)
theorem good' : Good (32 + 6) 256 264 530 := good_prod (32 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.finited14c29.sT (fun x => exponent x) :=
  affine_encl good Bench.finited14c29.sP Bench.finited14c29.sQ 0 (3531658721738143960418915042764981189524734532302037203203456312241350454018048) (347376267711948586270712955026063723559809953996921692118372752023739388919808) (61 / 2) (3) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (32 + 6) 256 264 530)
    (ofPQ (mkCtx (32 + 6) 256 264 530) Bench.finited14c29.sP Bench.finited14c29.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.finited14c29.sP Bench.finited14c29.sQ 0 (3531658721738143960418915042764981189524734532302037203203456312241350454018048) (347376267711948586270712955026063723559809953996921692118372752023739388919808) (61 / 2) (3) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 32 256 264 530) (mkCtx (32 + 6) 256 264 530) Bench.finited14c29.P 60 7
    31289719019371758348394897900445857178372876516202705225551508811112197575579
    20860001170100947339814493617217465133820659373
    20923162545010722098293689835432340380180809759
    Bench.finited14c29.aP Bench.finited14c29.aQ 207252547848147171247022594657027687687144260
    (ofPQ (mkCtx (32 + 6) 256 264 530) Bench.finited14c29.sP Bench.finited14c29.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.finited14c29.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 14 ![1, 6, 4, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 14) :
    Encl c ((targetCoeffsU c Bench.finited14c29.P [1, 6, 4, 2, 2] Bench.finited14c29.sT Bench.finited14c29.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![1, 6, 4, 2, 2]).coeff (j.val + 1)) :=
  targetTMs14_sound good (by norm_num) hs domain hA Bench.finited14c29.P (by decide) ![1, 6, 4, 2, 2] hm
    Bench.finited14c29.ok j

#print axioms target_encl

end Direct8.Cells.Target.finited14c29

end

-- ===================== Direct8.Cells.Target.finited14c35 =====================
section


/-! The height model and the target coefficients of the cell `finite_d14_c35` (index 22, degree 14), without the
root models of the existing proof: the height model `Bench.finited14c35.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 27 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.finited14c35
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 73 / 2 + 3 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 27 256 264 530
theorem good : Good 27 256 264 530 := good_prod 27 (by decide +kernel)
theorem good' : Good (27 + 6) 256 264 530 := good_prod (27 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.finited14c35.sT (fun x => exponent x) :=
  affine_encl good Bench.finited14c35.sP Bench.finited14c35.sQ 0 (4226411257162041132960340952817108636644354440295880587440201816288829231857664) (347376267711948586270712955026063723559809953996921692118372752023739388919808) (73 / 2) (3) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (27 + 6) 256 264 530)
    (ofPQ (mkCtx (27 + 6) 256 264 530) Bench.finited14c35.sP Bench.finited14c35.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.finited14c35.sP Bench.finited14c35.sQ 0 (4226411257162041132960340952817108636644354440295880587440201816288829231857664) (347376267711948586270712955026063723559809953996921692118372752023739388919808) (73 / 2) (3) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 27 256 264 530) (mkCtx (27 + 6) 256 264 530) Bench.finited14c35.P 60 7
    31126407671129329081686228392444513789741265576941921067713264978821809867722
    3325428324709708957139113112917396963183707491
    3325428524959632470184867730456911890800466328
    Bench.finited14c35.aP Bench.finited14c35.aQ 27813053927252317341785886990332737512952664
    (ofPQ (mkCtx (27 + 6) 256 264 530) Bench.finited14c35.sP Bench.finited14c35.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.finited14c35.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 14 ![1, 6, 4, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 14) :
    Encl c ((targetCoeffsU c Bench.finited14c35.P [1, 6, 4, 2, 2] Bench.finited14c35.sT Bench.finited14c35.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![1, 6, 4, 2, 2]).coeff (j.val + 1)) :=
  targetTMs14_sound good (by norm_num) hs domain hA Bench.finited14c35.P (by decide) ![1, 6, 4, 2, 2] hm
    Bench.finited14c35.ok j

#print axioms target_encl

end Direct8.Cells.Target.finited14c35

end

-- ===================== Direct8.Cells.Target.finited14c41 =====================
section


/-! The height model and the target coefficients of the cell `finite_d14_c41` (index 23, degree 14), without the
root models of the existing proof: the height model `Bench.finited14c41.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 17 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.finited14c41
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 41 + 3 / 2 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 17 256 264 530
theorem good : Good 17 256 264 530 := good_prod 17 (by decide +kernel)
theorem good' : Good (17 + 6) 256 264 530 := good_prod (17 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.finited14c41.sT (fun x => exponent x) :=
  affine_encl good Bench.finited14c41.sP Bench.finited14c41.sQ 0 (4747475658729964012366410385356204221984069371291263125617760944324438315237376) (173688133855974293135356477513031861779904976998460846059186376011869694459904) (41) (3 / 2) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (17 + 6) 256 264 530)
    (ofPQ (mkCtx (17 + 6) 256 264 530) Bench.finited14c41.sP Bench.finited14c41.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.finited14c41.sP Bench.finited14c41.sQ 0 (4747475658729964012366410385356204221984069371291263125617760944324438315237376) (173688133855974293135356477513031861779904976998460846059186376011869694459904) (41) (3 / 2) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 17 256 264 530) (mkCtx (17 + 6) 256 264 530) Bench.finited14c41.P 60 7
    31033914623097991406548534894314712589701594886923562314933588547255527111075
    615304386281915929164940184448303215561997485553600
    615304360341580439503028558785059061337733504555018
    Bench.finited14c41.aP Bench.finited14c41.aQ 4604358007950363948932657946917211578307496797624
    (ofPQ (mkCtx (17 + 6) 256 264 530) Bench.finited14c41.sP Bench.finited14c41.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.finited14c41.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 14 ![1, 6, 4, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 14) :
    Encl c ((targetCoeffsU c Bench.finited14c41.P [1, 6, 4, 2, 2] Bench.finited14c41.sT Bench.finited14c41.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![1, 6, 4, 2, 2]).coeff (j.val + 1)) :=
  targetTMs14_sound good (by norm_num) hs domain hA Bench.finited14c41.P (by decide) ![1, 6, 4, 2, 2] hm
    Bench.finited14c41.ok j

#print axioms target_encl

end Direct8.Cells.Target.finited14c41

end

-- ===================== Direct8.Cells.Target.finited14c44 =====================
section


/-! The height model and the target coefficients of the cell `finite_d14_c44` (index 24, degree 14), without the
root models of the existing proof: the height model `Bench.finited14c44.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 29 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.finited14c44
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 91 / 2 + 15 / 4 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 29 256 264 530
theorem good : Good 29 256 264 530 := good_prod 29 (by decide +kernel)
theorem good' : Good (29 + 6) 256 264 530 := good_prod (29 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.finited14c44.sT (fun x => exponent x) :=
  affine_encl good Bench.finited14c44.sP Bench.finited14c44.sQ 0 (5268540060297886891772479817895299807323784302286645663795320072360047398617088) (434220334639935732838391193782579654449762442496152115147965940029674236149760) (91 / 2) (15 / 4) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (29 + 6) 256 264 530)
    (ofPQ (mkCtx (29 + 6) 256 264 530) Bench.finited14c44.sP Bench.finited14c44.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.finited14c44.sP Bench.finited14c44.sQ 0 (5268540060297886891772479817895299807323784302286645663795320072360047398617088) (434220334639935732838391193782579654449762442496152115147965940029674236149760) (91 / 2) (15 / 4) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 29 256 264 530) (mkCtx (29 + 6) 256 264 530) Bench.finited14c44.P 60 7
    30958994456075434994186032339708811655971597466726282704093022104914007671695
    75490904361058027699356352410421372710265710
    75476715179290518156003194387939343796834873
    Bench.finited14c44.aP Bench.finited14c44.aQ 511036302067556381517338165702471584569745
    (ofPQ (mkCtx (29 + 6) 256 264 530) Bench.finited14c44.sP Bench.finited14c44.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.finited14c44.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 14 ![1, 6, 4, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 14) :
    Encl c ((targetCoeffsU c Bench.finited14c44.P [1, 6, 4, 2, 2] Bench.finited14c44.sT Bench.finited14c44.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![1, 6, 4, 2, 2]).coeff (j.val + 1)) :=
  targetTMs14_sound good (by norm_num) hs domain hA Bench.finited14c44.P (by decide) ![1, 6, 4, 2, 2] hm
    Bench.finited14c44.ok j

#print axioms target_encl

end Direct8.Cells.Target.finited14c44

end

-- ===================== Direct8.Cells.Target.finited14c50 =====================
section


/-! The height model and the target coefficients of the cell `finite_d14_c50` (index 25, degree 14), without the
root models of the existing proof: the height model `Bench.finited14c50.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 17 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.finited14c50
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 50 + 3 / 2 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 17 256 264 530
theorem good : Good 17 256 264 530 := good_prod 17 (by decide +kernel)
theorem good' : Good (17 + 6) 256 264 530 := good_prod (17 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.finited14c50.sT (fun x => exponent x) :=
  affine_encl good Bench.finited14c50.sP Bench.finited14c50.sQ 0 (5789604461865809771178549250434395392663499233282028201972879200395656481996800) (173688133855974293135356477513031861779904976998460846059186376011869694459904) (50) (3 / 2) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (17 + 6) 256 264 530)
    (ofPQ (mkCtx (17 + 6) 256 264 530) Bench.finited14c50.sP Bench.finited14c50.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.finited14c50.sP Bench.finited14c50.sQ 0 (5789604461865809771178549250434395392663499233282028201972879200395656481996800) (173688133855974293135356477513031861779904976998460846059186376011869694459904) (50) (3 / 2) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 17 256 264 530) (mkCtx (17 + 6) 256 264 530) Bench.finited14c50.P 60 7
    30897074398968418420677436848514098477212332378047344035232991879214951781263
    22029943860523727168174601207932487471619767301847
    22029943860515964730591578577636342197374496503207
    Bench.finited14c50.aP Bench.finited14c50.aQ 136172389885768597519603365318871085993163172852
    (ofPQ (mkCtx (17 + 6) 256 264 530) Bench.finited14c50.sP Bench.finited14c50.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.finited14c50.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 14 ![1, 6, 4, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 14) :
    Encl c ((targetCoeffsU c Bench.finited14c50.P [1, 6, 4, 2, 2] Bench.finited14c50.sT Bench.finited14c50.A).getD (j.val + 1) zeroTM)
      (fun x => (hermitePolynomial (exponent x) (aS (exponent x)) ![1, 6, 4, 2, 2]).coeff (j.val + 1)) :=
  targetTMs14_sound good (by norm_num) hs domain hA Bench.finited14c50.P (by decide) ![1, 6, 4, 2, 2] hm
    Bench.finited14c50.ok j

#print axioms target_encl

end Direct8.Cells.Target.finited14c50

end

-- ===================== Direct8.Cells.Target.finited16c56 =====================
section


/-! The height model and the target coefficients of the cell `finite_d16_c56` (index 26, degree 16), without the
root models of the existing proof: the height model `Bench.finited16c56.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 25 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.finited16c56
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 56 + 6 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 25 256 264 530
theorem good : Good 25 256 264 530 := good_prod 25 (by decide +kernel)
theorem good' : Good (25 + 6) 256 264 530 := good_prod (25 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.finited16c56.sT (fun x => exponent x) :=
  affine_encl good Bench.finited16c56.sP Bench.finited16c56.sQ 0 (6484356997289706943719975160486522839783119141275871586209624704443135259836416) (694752535423897172541425910052127447119619907993843384236745504047478777839616) (56) (6) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (25 + 6) 256 264 530)
    (ofPQ (mkCtx (25 + 6) 256 264 530) Bench.finited16c56.sP Bench.finited16c56.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.finited16c56.sP Bench.finited16c56.sQ 0 (6484356997289706943719975160486522839783119141275871586209624704443135259836416) (694752535423897172541425910052127447119619907993843384236745504047478777839616) (56) (6) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 25 256 264 530) (mkCtx (25 + 6) 256 264 530) Bench.finited16c56.P 60 7
    30829495144548510723135713270283231420767805080990653904593342889040368798583
    5614752631001446311433560559683034712873784547826048
    5614752631001446311086163903294934675850571791369433
    Bench.finited16c56.aP Bench.finited16c56.aQ 31099161757968246320379413949205591247495288905677
    (ofPQ (mkCtx (25 + 6) 256 264 530) Bench.finited16c56.sP Bench.finited16c56.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.finited16c56.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 16 ![1, 2, 10, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 16) :
    Encl c ((targetCoeffs c Bench.finited16c56.P [1, 2, 10, 2, 2] Bench.finited16c56.sT Bench.finited16c56.A).getD (j.val + 1) zeroTM)
      (hfunR 56 exponent ![1, 2, 10, 2, 2] j) := by
  have h := targetTMsR_sound good (by norm_num) hs domain hA Bench.finited16c56.P (by decide)
    ![1, 2, 10, 2, 2] hm Bench.finited16c56.ok j
  have hc : ((Bench.finited16c56.P.cR : ℕ) : ℝ) = 56 := by rw [show Bench.finited16c56.P.cR = 56 from rfl]; norm_num
  exact h.congr (fun x _ => by rw [hc])

#print axioms target_encl

end Direct8.Cells.Target.finited16c56

end

-- ===================== Direct8.Cells.Target.finited16c68 =====================
section


/-! The height model and the target coefficients of the cell `finite_d16_c68` (index 27, degree 16), without the
root models of the existing proof: the height model `Bench.finited16c68.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 30 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.finited16c68
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 72 + 10 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 30 256 264 530
theorem good : Good 30 256 264 530 := good_prod 30 (by decide +kernel)
theorem good' : Good (30 + 6) 256 264 530 := good_prod (30 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.finited16c68.sT (fun x => exponent x) :=
  affine_encl good Bench.finited16c68.sP Bench.finited16c68.sQ 0 (8337030425086766070497110920625529365435438895926120610840946048569745334075392) (1157920892373161954235709850086879078532699846656405640394575840079131296399360) (72) (10) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (30 + 6) 256 264 530)
    (ofPQ (mkCtx (30 + 6) 256 264 530) Bench.finited16c68.sP Bench.finited16c68.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.finited16c68.sP Bench.finited16c68.sQ 0 (8337030425086766070497110920625529365435438895926120610840946048569745334075392) (1157920892373161954235709850086879078532699846656405640394575840079131296399360) (72) (10) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 30 256 264 530) (mkCtx (30 + 6) 256 264 530) Bench.finited16c68.P 60 7
    30702957990629982862738444534871162889223838853580865239897491007548021799690
    871255918100221854872737599045490125134800854034129
    871255918100221854872737602858384925157703898747300
    Bench.finited16c68.aP Bench.finited16c68.aQ 3778514115177628983310683012458927128163694206651
    (ofPQ (mkCtx (30 + 6) 256 264 530) Bench.finited16c68.sP Bench.finited16c68.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.finited16c68.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 16 ![1, 2, 10, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 16) :
    Encl c ((targetCoeffs c Bench.finited16c68.P [1, 2, 10, 2, 2] Bench.finited16c68.sT Bench.finited16c68.A).getD (j.val + 1) zeroTM)
      (hfunR 72 exponent ![1, 2, 10, 2, 2] j) := by
  have h := targetTMsR_sound good (by norm_num) hs domain hA Bench.finited16c68.P (by decide)
    ![1, 2, 10, 2, 2] hm Bench.finited16c68.ok j
  have hc : ((Bench.finited16c68.P.cR : ℕ) : ℝ) = 72 := by rw [show Bench.finited16c68.P.cR = 72 from rfl]; norm_num
  exact h.congr (fun x _ => by rw [hc])

#print axioms target_encl

end Direct8.Cells.Target.finited16c68

end

-- ===================== Direct8.Cells.Target.extensiond16c84h2 =====================
section


/-! The height model and the target coefficients of the cell `extension_d16_c84_h2` (index 28, degree 16), without the
root models of the existing proof: the height model `Bench.extensiond16c84h2.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 18 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.extensiond16c84h2
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 84 + 3 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 18 256 264 530
theorem good : Good 18 256 264 530 := good_prod 18 (by decide +kernel)
theorem good' : Good (18 + 6) 256 264 530 := good_prod (18 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.extensiond16c84h2.sT (fun x => exponent x) :=
  affine_encl good Bench.extensiond16c84h2.sP Bench.extensiond16c84h2.sQ 0 (9726535495934560415579962740729784259674678711913807379314437056664702889754624) (347376267711948586270712955026063723559809953996921692118372752023739388919808) (84) (3) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (18 + 6) 256 264 530)
    (ofPQ (mkCtx (18 + 6) 256 264 530) Bench.extensiond16c84h2.sP Bench.extensiond16c84h2.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.extensiond16c84h2.sP Bench.extensiond16c84h2.sQ 0 (9726535495934560415579962740729784259674678711913807379314437056664702889754624) (347376267711948586270712955026063723559809953996921692118372752023739388919808) (84) (3) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 18 256 264 530) (mkCtx (18 + 6) 256 264 530) Bench.extensiond16c84h2.P 60 7
    30639002548887522203530299842612805886879199353376247126548230571095817579272
    46514731545370752332190092757677809485434584841394
    46514731545370752332708900395097474263490510116573
    Bench.extensiond16c84h2.aP Bench.extensiond16c84h2.aQ 173490541214195687395431359495548155063789655154
    (ofPQ (mkCtx (18 + 6) 256 264 530) Bench.extensiond16c84h2.sP Bench.extensiond16c84h2.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.extensiond16c84h2.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 16 ![1, 2, 10, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 16) :
    Encl c ((targetCoeffs c Bench.extensiond16c84h2.P [1, 2, 10, 2, 2] Bench.extensiond16c84h2.sT Bench.extensiond16c84h2.A).getD (j.val + 1) zeroTM)
      (hfunR 84 exponent ![1, 2, 10, 2, 2] j) := by
  have h := targetTMsR_sound good (by norm_num) hs domain hA Bench.extensiond16c84h2.P (by decide)
    ![1, 2, 10, 2, 2] hm Bench.extensiond16c84h2.ok j
  have hc : ((Bench.extensiond16c84h2.P.cR : ℕ) : ℝ) = 84 := by rw [show Bench.extensiond16c84h2.P.cR = 84 from rfl]; norm_num
  exact h.congr (fun x _ => by rw [hc])

#print axioms target_encl

end Direct8.Cells.Target.extensiond16c84h2

end

-- ===================== Direct8.Cells.Target.extensiond18c92h2 =====================
section


/-! The height model and the target coefficients of the cell `extension_d18_c92_h2` (index 29, degree 18), without the
root models of the existing proof: the height model `Bench.extensiond18c92h2.A` is checked directly (`rootChk`, kernel
evaluation of `Direct8.Root.rootCheck` in the order 22 + 6; soundness `Direct8.Root.root_encl`).
Generated by `tools/pilot/rootgen.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Direct8.Cells.Target.extensiond18c92h2
open ThomsonCompact.Packed ThomsonCompact.Target Blueprint.Thomson.Finite Blueprint.CAP Direct8.Root

/-- the exponent on the cell -/
noncomputable def exponent (x : ℝ) : ℝ := 92 + 5 * x

theorem domain (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ exponent x := by
  have h1 := hx.1
  have h2 := hx.2
  unfold exponent
  linarith

abbrev c : Ctx := mkCtx 22 256 264 530
theorem good : Good 22 256 264 530 := good_prod 22 (by decide +kernel)
theorem good' : Good (22 + 6) 256 264 530 := good_prod (22 + 6) (by decide +kernel)

/-- the exponent, in the context of the cell -/
theorem hs : Encl c Bench.extensiond18c92h2.sT (fun x => exponent x) :=
  affine_encl good Bench.extensiond18c92h2.sP Bench.extensiond18c92h2.sQ 0 (10652872209833089978968530620799287522500838589238931891630097728728007926874112) (578960446186580977117854925043439539266349923328202820197287920039565648199680) (92) (5) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the exponent, in the context of the check of the height -/
theorem hs' : Encl (mkCtx (22 + 6) 256 264 530)
    (ofPQ (mkCtx (22 + 6) 256 264 530) Bench.extensiond18c92h2.sP Bench.extensiond18c92h2.sQ 0) (fun x => exponent x) :=
  affine_encl good' Bench.extensiond18c92h2.sP Bench.extensiond18c92h2.sQ 0 (10652872209833089978968530620799287522500838589238931891630097728728007926874112) (578960446186580977117854925043439539266349923328202820197287920039565648199680) (92) (5) 0 0
    (by decide +kernel) (by decide +kernel)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)

/-- the check of the height model, by kernel evaluation -/
theorem rootChk : rootCheck (mkCtx 22 256 264 530) (mkCtx (22 + 6) 256 264 530) Bench.extensiond18c92h2.P 60 7
    30605450453314084245608486443087353237556997352762892900835491052826057017753
    1217432009346482040438201079254230694881048743819
    1217432009346482040438229147888608468469934817090
    Bench.extensiond18c92h2.aP Bench.extensiond18c92h2.aQ 4153202216638113910171285843858557811031812487
    (ofPQ (mkCtx (22 + 6) 256 264 530) Bench.extensiond18c92h2.sP Bench.extensiond18c92h2.sQ 0) = true := by
  decide +kernel

/-- **the height model of the cell** -/
theorem hA : Encl c Bench.extensiond18c92h2.A (fun x => aS (exponent x)) :=
  root_encl good good' hs' domain rootChk

theorem hm : Profile.Valid 18 ![1, 2, 12, 2, 2] := ⟨by simp [Fin.sum_univ_succ], by decide⟩

/-- **the enclosures of the target coefficients of the cell** -/
theorem target_encl (j : Fin 18) :
    Encl c ((targetCoeffs c Bench.extensiond18c92h2.P [1, 2, 12, 2, 2] Bench.extensiond18c92h2.sT Bench.extensiond18c92h2.A).getD (j.val + 1) zeroTM)
      (hfunR 92 exponent ![1, 2, 12, 2, 2] j) := by
  have h := targetTMsR_sound good (by norm_num) hs domain hA Bench.extensiond18c92h2.P (by decide)
    ![1, 2, 12, 2, 2] hm Bench.extensiond18c92h2.ok j
  have hc : ((Bench.extensiond18c92h2.P.cR : ℕ) : ℝ) = 92 := by rw [show Bench.extensiond18c92h2.P.cR = 92 from rfl]; norm_num
  exact h.congr (fun x _ => by rw [hc])

#print axioms target_encl

end Direct8.Cells.Target.extensiond18c92h2

end
