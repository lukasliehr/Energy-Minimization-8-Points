import ThomsonCompact.Packed.Comp
import Direct8.V2.Basic


/-!
# Version 2: the arithmetic of the loops

Values of the signed numbers (`PN`, `SN`, scalars), the linear combinations as sums, the small integers as
residues modulo `2^64`, and the loops over the rows of a family: with scalars `z` (integers below `2^63` in
absolute value) the loop computes `acc + ∑ Z (z + 2^63)`.
-/

set_option autoImplicit false

namespace Direct8.V2
open ThomsonCompact.Packed

/-! ## Values -/

def PN.val (a : PN) : ℤ := (a.p : ℤ) - (a.n : ℤ)

def SN.val (a : SN) : ℤ := if a.ng then -(a.m : ℤ) else (a.m : ℤ)

def scVal (s : Sc) : ℤ := if s.1 then -(s.2 : ℤ) else (s.2 : ℤ)

theorem blt_true_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]

theorem blt_false_iff (a b : ℕ) : Nat.blt a b = false ↔ b ≤ a := by
  rw [← Bool.not_eq_true, blt_true_iff]; omega

theorem ble_true_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]

theorem ble_false_iff (a b : ℕ) : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, ble_true_iff]; omega

theorem PN.norm_val (a : PN) : a.norm.val = a.val := by
  show SN.val (cond (Nat.ble a.n a.p) ⟨false, a.p - a.n⟩ ⟨true, a.n - a.p⟩) = (a.p : ℤ) - a.n
  rcases Nat.lt_or_ge a.p a.n with h | h
  · have hb : Nat.ble a.n a.p = false := by
      rw [Bool.eq_false_iff]; intro hc; exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
    rw [hb]
    simp only [cond_false, SN.val, if_true]
    omega
  · rw [Nat.ble_eq_true_of_le h]
    simp only [cond_true, SN.val, Bool.false_eq_true, if_false]
    omega

theorem unbias_val (bias X : ℕ) : (unbias bias X).val = (X : ℤ) - bias := by
  show SN.val (cond (Nat.ble bias X) ⟨false, X - bias⟩ ⟨true, bias - X⟩) = _
  rcases Nat.lt_or_ge X bias with h | h
  · have hb : Nat.ble bias X = false := by
      rw [Bool.eq_false_iff]; intro hc; exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
    rw [hb]
    simp only [cond_false, SN.val, if_true]
    omega
  · rw [Nat.ble_eq_true_of_le h]
    simp only [cond_true, SN.val, Bool.false_eq_true, if_false]
    omega

theorem scMul_val (a b : Sc) : scVal (scMul a b) = scVal a * scVal b := by
  obtain ⟨an, am⟩ := a
  obtain ⟨bn, bm⟩ := b
  show scVal (bxor an bn, am * bm) = _
  cases an <;> cases bn <;> simp [scVal, bxor]

theorem addS_val (ng : Bool) (m : ℕ) (a : PN) : (addS ng m a).val = a.val + (if ng then -(m : ℤ) else m) := by
  cases ng
  · show ((a.p + m : ℕ) : ℤ) - a.n = _
    simp only [PN.val, Bool.false_eq_true, if_false]; push_cast; ring
  · show (a.p : ℤ) - ((a.n + m : ℕ) : ℤ) = _
    simp only [PN.val, if_true]; push_cast; ring

/-! ## Linear combinations of signed rows -/

theorem linGo_val : ∀ (qs : List Sc) (rows : List SN) (p n : ℕ),
    (linGo qs rows p n).val = ((p : ℤ) - n) + (List.zipWith (fun s r => scVal s * r.val) qs rows).sum
  | [], rows, p, n => by cases rows <;> simp [linGo, PN.val]
  | _ :: _, [], p, n => by simp [linGo, PN.val]
  | s :: qs, r :: rs, p, n => by
    obtain ⟨sn, sq⟩ := s
    obtain ⟨rn, rm⟩ := r
    show (cond (bxor sn rn) (linGo qs rs p (n + rm * sq)) (linGo qs rs (p + rm * sq) n)).val = _
    cases sn <;> cases rn <;>
      simp only [bxor, cond_true, cond_false, linGo_val qs rs, List.zipWith_cons_cons, List.sum_cons, scVal,
        SN.val, if_true, if_false, Bool.false_eq_true] <;> push_cast <;> ring

theorem linGoR_eq : ∀ (qs : List Sc) (rows : List SN) (p n : ℕ), linGoR qs rows p n = linGo qs rows p n
  | [], rows, p, n => by cases rows <;> rfl
  | _ :: _, [], _, _ => rfl
  | s :: qs, r :: rs, p, n => by
    show cond (bxor s.1 r.ng) (linGoR qs rs p (Nat.add n (Nat.mul r.m s.2)))
        (linGoR qs rs (Nat.add p (Nat.mul r.m s.2)) n) =
      cond (bxor s.1 r.ng) (linGo qs rs p (Nat.add n (Nat.mul r.m s.2))) (linGo qs rs (Nat.add p (Nat.mul r.m s.2)) n)
    rw [linGoR_eq qs rs, linGoR_eq qs rs]

theorem lin_val (qs : List Sc) (rows : List SN) :
    (lin qs rows).val = (List.zipWith (fun s r => scVal s * r.val) qs rows).sum := by
  show (linGoR qs rows 0 0).val = _
  rw [linGoR_eq, linGo_val]; simp

/-- `∑ lᵢ rowᵢ` for naturals -/
theorem dotGo_eq : ∀ (ls rs : List ℕ) (acc : ℕ), dotGo ls rs acc = acc + (List.zipWith (fun l r => r * l) ls rs).sum
  | [], rs, acc => by cases rs <;> simp [dotGo]
  | _ :: _, [], acc => by simp [dotGo]
  | l :: ls, r :: rs, acc => by
    show dotGo ls rs (acc + r * l) = _
    rw [dotGo_eq ls rs]; simp only [List.zipWith_cons_cons, List.sum_cons]; ring

theorem dotGoR_eq : ∀ (ls rs : List ℕ) (acc : ℕ), dotGoR ls rs acc = dotGo ls rs acc
  | [], rs, acc => by cases rs <;> rfl
  | _ :: _, [], _ => rfl
  | l :: ls, r :: rs, acc => by
    show dotGoR ls rs (Nat.add acc (Nat.mul r l)) = dotGo ls rs (Nat.add acc (Nat.mul r l))
    exact dotGoR_eq ls rs _

/-! ## Residues modulo `2^64` -/

/-- `x` is the residue of the integer `z` -/
def Res (x : ℕ) (z : ℤ) : Prop := x < 18446744073709551616 ∧ (x : ℤ) ≡ z [ZMOD 18446744073709551616]

theorem land_mask64 (a : ℕ) : Nat.land a mask64 = a % 18446744073709551616 := by
  show a &&& (2 ^ 64 - 1) = a % 2 ^ 64
  exact Nat.and_two_pow_sub_one_eq_mod a 64

theorem Res.ofNat {n : ℕ} (h : n < 18446744073709551616) : Res n n := ⟨h, Int.ModEq.refl _⟩

theorem Res.add {x y : ℕ} {z w : ℤ} (hx : Res x z) (hy : Res y w) : Res (madd x y) (z + w) := by
  have e : madd x y = (x + y) % 18446744073709551616 := land_mask64 _
  refine ⟨e ▸ Nat.mod_lt _ (by norm_num), ?_⟩
  rw [e]
  have h1 : (((x + y) % 18446744073709551616 : ℕ) : ℤ) ≡ ((x + y : ℕ) : ℤ) [ZMOD 18446744073709551616] := by
    push_cast; exact Int.mod_modEq _ _
  exact h1.trans (by push_cast; exact hx.2.add hy.2)

theorem Res.mul {x y : ℕ} {z w : ℤ} (hx : Res x z) (hy : Res y w) : Res (mmul x y) (z * w) := by
  have e : mmul x y = (x * y) % 18446744073709551616 := land_mask64 _
  refine ⟨e ▸ Nat.mod_lt _ (by norm_num), ?_⟩
  rw [e]
  have h1 : (((x * y) % 18446744073709551616 : ℕ) : ℤ) ≡ ((x * y : ℕ) : ℤ) [ZMOD 18446744073709551616] := by
    push_cast; exact Int.mod_modEq _ _
  exact h1.trans (by push_cast; exact hx.2.mul hy.2)

theorem Res.sub {x y : ℕ} {z w : ℤ} (hx : Res x z) (hy : Res y w) : Res (msub x y) (z - w) := by
  have e : msub x y = (x + (18446744073709551616 - y)) % 18446744073709551616 := land_mask64 _
  refine ⟨e ▸ Nat.mod_lt _ (by norm_num), ?_⟩
  rw [e]
  have hy1 := hy.1
  have h1 : (((x + (18446744073709551616 - y)) % 18446744073709551616 : ℕ) : ℤ) ≡
      ((x + (18446744073709551616 - y) : ℕ) : ℤ) [ZMOD 18446744073709551616] := by
    push_cast; exact Int.mod_modEq _ _
  refine h1.trans ?_
  have h2 : ((x + (18446744073709551616 - y) : ℕ) : ℤ) = (x : ℤ) - y + 18446744073709551616 := by omega
  rw [h2]
  have h3 : (x : ℤ) - y + 18446744073709551616 ≡ (x : ℤ) - y [ZMOD 18446744073709551616] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
  exact h3.trans (hx.2.sub hy.2)

/-- the value of a residue from a bound of the integer -/
theorem Res.cast_eq {x : ℕ} {z : ℤ} (h : Res x z) (h0 : -9223372036854775808 ≤ z) (h1 : z < 9223372036854775808) :
    (x : ℤ) = if 0 ≤ z then z else z + 18446744073709551616 := by
  obtain ⟨hx, hm⟩ := h
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).1 hm
  split_ifs with hz <;> omega

/-- the scalar plus `2^63`, a natural number -/
theorem Res.flip {x : ℕ} {z : ℤ} (h : Res x z) (h0 : -9223372036854775808 ≤ z) (h1 : z < 9223372036854775808) :
    ((Nat.land (Nat.add half64 x) mask64 : ℕ) : ℤ) = z + 9223372036854775808 := by
  have e : Nat.land (Nat.add half64 x) mask64 = (9223372036854775808 + x) % 18446744073709551616 := land_mask64 _
  rw [e]
  have hc := h.cast_eq h0 h1
  have hx := h.1
  split_ifs at hc with hz <;> omega

theorem Res.mSc {x : ℕ} {z : ℤ} (h : Res x z) (h0 : -9223372036854775808 ≤ z) (h1 : z < 9223372036854775808) :
    scVal (mSc x) = z := by
  have hc := h.cast_eq h0 h1
  have hx := h.1
  show scVal (cond (Nat.blt x 9223372036854775808) (false, x) (true, 18446744073709551616 - x)) = z
  rcases Nat.lt_or_ge x 9223372036854775808 with hl | hl
  · rw [(blt_true_iff _ _).2 hl]
    simp only [cond_true, scVal, Bool.false_eq_true, if_false]
    split_ifs at hc with hz <;> omega
  · rw [(blt_false_iff _ _).2 hl]
    simp only [cond_false, scVal, if_true]
    split_ifs at hc with hz <;> omega

/-! ## The loops over the rows of a family -/

/-- the integer scalars of a run: `z, z γ, z γ², …` -/
def runIZ (γ : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, z => z :: runIZ γ n (z * γ)

theorem length_runIZ (γ : ℤ) : ∀ (n : ℕ) (z : ℤ), (runIZ γ n z).length = n
  | 0, _ => rfl
  | n + 1, z => by simp [runIZ, length_runIZ γ n]

/-- the scalars are below `2^63` in absolute value -/
def Small (zs : List ℤ) : Prop := ∀ s ∈ zs, -9223372036854775808 ≤ s ∧ s < 9223372036854775808

/-- `∑ Zₘ (zₘ + 2^63)` -/
def wsumZ (rows : List ℕ) (zs : List ℤ) : ℤ :=
  (List.zipWith (fun (Z : ℕ) (s : ℤ) => (Z : ℤ) * (s + 9223372036854775808)) rows zs).sum

theorem accI_val {g : ℕ} {γ : ℤ} (hg : Res g γ) :
    ∀ (rows : List ℕ) (x : ℕ) (z : ℤ) (acc : ℕ), Res x z → Small (runIZ γ rows.length z) →
      ((accI g rows x acc : ℕ) : ℤ) = acc + wsumZ rows (runIZ γ rows.length z)
  | [], x, z, acc, _, _ => by simp [accI, wsumZ, runIZ]
  | Z :: rs, x, z, acc, hx, hs => by
    show ((accI g rs (mmul x g) (acc + Z * Nat.land (Nat.add half64 x) mask64) : ℕ) : ℤ) = _
    have hz := hs z (by simp [runIZ])
    have hs' : Small (runIZ γ rs.length (z * γ)) := fun s h => hs s (by simp [runIZ, h])
    rw [accI_val hg rs _ _ _ (hx.mul hg) hs']
    push_cast
    rw [hx.flip hz.1 hz.2]
    simp only [wsumZ, List.length_cons, runIZ, List.zipWith_cons_cons, List.sum_cons]
    ring

theorem accIR_eq (g : ℕ) : ∀ (rows : List ℕ) (x acc : ℕ), accIR g rows x acc = accI g rows x acc
  | [], _, _ => rfl
  | Z :: rs, x, acc => by
    show accIR g rs (Nat.land (Nat.mul x g) mask64) (Nat.add acc (Nat.mul Z (Nat.land (Nat.add half64 x) mask64))) =
      accI g rs (Nat.land (Nat.mul x g) mask64) (Nat.add acc (Nat.mul Z (Nat.land (Nat.add half64 x) mask64)))
    exact accIR_eq g rs _ _

theorem small_append {a b : List ℤ} : Small (a ++ b) ↔ Small a ∧ Small b := by
  constructor
  · intro h
    exact ⟨fun s hs => h s (List.mem_append_left _ hs), fun s hs => h s (List.mem_append_right _ hs)⟩
  · rintro ⟨ha, hb⟩ s hs
    rcases List.mem_append.1 hs with h | h
    · exact ha s h
    · exact hb s h

theorem wsumZ_append (r1 r2 : List ℕ) (z1 z2 : List ℤ) (h : r1.length = z1.length) :
    wsumZ (r1 ++ r2) (z1 ++ z2) = wsumZ r1 z1 + wsumZ r2 z2 := by
  unfold wsumZ
  rw [List.zipWith_append h, List.sum_append]

/-- the scalars of the runs over the exponents of `η`: flat, in the order of the loops -/
def runJZ (γ η : ℤ) : List ℕ → ℤ → List ℤ
  | [], _ => []
  | c :: cs, z => runIZ γ c z ++ runJZ γ η cs (z * η)

def runKZ (γ η κ : ℤ) : List (List ℕ) → ℤ → List ℤ
  | [], _ => []
  | cs :: css, z => runJZ γ η cs z ++ runKZ γ η κ css (z * κ)

/-- the integer scalars of the groups of a family, in the order of the rows -/
def groupsZ (γ η κ : ℤ) (st : List ℤ) : List Grp → List ℤ
  | [] => []
  | gr :: grs => runKZ γ η κ gr.2 (st.getD gr.1 0) ++ groupsZ γ η κ st grs

theorem length_runJZ (γ η : ℤ) : ∀ (cs : List ℕ) (z : ℤ), (runJZ γ η cs z).length = cs.sum
  | [], _ => rfl
  | c :: cs, z => by simp [runJZ, length_runIZ, length_runJZ γ η cs]

/-- number of rows of a shape -/
def cnt2 (css : List (List ℕ)) : ℕ := (css.map List.sum).sum

def cntG (gs : List Grp) : ℕ := (gs.map (fun gr => cnt2 gr.2)).sum

theorem length_runKZ (γ η κ : ℤ) : ∀ (css : List (List ℕ)) (z : ℤ), (runKZ γ η κ css z).length = cnt2 css
  | [], _ => rfl
  | cs :: css, z => by simp [runKZ, cnt2, length_runJZ, length_runKZ γ η κ css]

theorem accJ_val {g h : ℕ} {γ η : ℤ} (hg : Res g γ) (hh : Res h η) :
    ∀ (cs : List ℕ) (rows : List ℕ) (x : ℕ) (z : ℤ) (acc : ℕ), Res x z → Small (runJZ γ η cs z) →
      cs.sum ≤ rows.length →
      ((accJ g h (nestJ cs rows).1 x acc : ℕ) : ℤ) = acc + wsumZ (rows.take cs.sum) (runJZ γ η cs z) ∧
        (nestJ cs rows).2 = rows.drop cs.sum
  | [], rows, x, z, acc, _, _, _ => by simp [nestJ, accJ, wsumZ, runJZ]
  | c :: cs, rows, x, z, acc, hx, hs, hl => by
    have hc : c ≤ rows.length := by simp only [List.sum_cons] at hl; omega
    have hl' : cs.sum ≤ (rows.drop c).length := by simp only [List.sum_cons] at hl; rw [List.length_drop]; omega
    have hsm : Small (runIZ γ c z) ∧ Small (runJZ γ η cs (z * η)) := small_append.1 hs
    have hlt : (rows.take c).length = c := by rw [List.length_take, min_eq_left hc]
    obtain ⟨ih1, ih2⟩ := accJ_val hg hh cs (rows.drop c) (mmul x h) (z * η) (accI g (rows.take c) x acc)
      (hx.mul hh) hsm.2 hl'
    constructor
    · show ((accJ g h (nestJ cs (rows.drop c)).1 (mmul x h) (accIR g (rows.take c) x acc) : ℕ) : ℤ) = _
      rw [accIR_eq, ih1, accI_val hg (rows.take c) x z acc hx (by rw [hlt]; exact hsm.1), hlt]
      have e : rows.take (c + cs.sum) = rows.take c ++ (rows.drop c).take cs.sum := List.take_add
      simp only [List.sum_cons, runJZ, e]
      rw [wsumZ_append _ _ _ _ (by rw [hlt, length_runIZ])]
      ring
    · show (nestJ cs (rows.drop c)).2 = _
      rw [ih2, List.drop_drop, List.sum_cons]

theorem accJR_eq (g h : ℕ) : ∀ (rows : List (List ℕ)) (x acc : ℕ), accJR g h rows x acc = accJ g h rows x acc
  | [], _, _ => rfl
  | _ :: rs, _, _ => accJR_eq g h rs _ _

theorem accK_val {g h k : ℕ} {γ η κ : ℤ} (hg : Res g γ) (hh : Res h η) (hk : Res k κ) :
    ∀ (css : List (List ℕ)) (rows : List ℕ) (x : ℕ) (z : ℤ) (acc : ℕ), Res x z → Small (runKZ γ η κ css z) →
      cnt2 css ≤ rows.length →
      ((accK g h k (nestK css rows).1 x acc : ℕ) : ℤ) = acc + wsumZ (rows.take (cnt2 css)) (runKZ γ η κ css z) ∧
        (nestK css rows).2 = rows.drop (cnt2 css)
  | [], rows, x, z, acc, _, _, _ => by simp [nestK, accK, wsumZ, runKZ, cnt2]
  | cs :: css, rows, x, z, acc, hx, hs, hl => by
    have e0 : cnt2 (cs :: css) = cs.sum + cnt2 css := by simp [cnt2]
    rw [e0] at hl ⊢
    have hc : cs.sum ≤ rows.length := by omega
    have hl' : cnt2 css ≤ (rows.drop cs.sum).length := by rw [List.length_drop]; omega
    have hsm : Small (runJZ γ η cs z) ∧ Small (runKZ γ η κ css (z * κ)) := small_append.1 hs
    have hlt : (rows.take cs.sum).length = cs.sum := by rw [List.length_take, min_eq_left hc]
    obtain ⟨j1, j2⟩ := accJ_val hg hh cs rows x z acc hx hsm.1 hc
    obtain ⟨ih1, ih2⟩ := accK_val hg hh hk css (rows.drop cs.sum) (mmul x k) (z * κ)
      (accJ g h (nestJ cs rows).1 x acc) (hx.mul hk) hsm.2 hl'
    constructor
    · show ((accK g h k (nestK css (nestJ cs rows).2).1 (mmul x k) (accJR g h (nestJ cs rows).1 x acc) : ℕ) : ℤ) = _
      rw [accJR_eq, j2, ih1, j1]
      have e : rows.take (cs.sum + cnt2 css) = rows.take cs.sum ++ (rows.drop cs.sum).take (cnt2 css) := List.take_add
      simp only [runKZ, e]
      rw [wsumZ_append _ _ _ _ (by rw [hlt, length_runJZ])]
      ring
    · show (nestK css (nestJ cs rows).2).2 = _
      rw [j2, ih2, List.drop_drop]

theorem accKR_eq (g h k : ℕ) : ∀ (rows : List (List (List ℕ))) (x acc : ℕ), accKR g h k rows x acc = accK g h k rows x acc
  | [], _, _ => rfl
  | r :: rs, x, acc => by
    show accKR g h k rs (Nat.land (Nat.mul x k) mask64) (accJR g h r x acc) =
      accK g h k rs (Nat.land (Nat.mul x k) mask64) (accJR g h r x acc)
    exact accKR_eq g h k rs _ _

theorem accG_val {g h k : ℕ} {γ η κ : ℤ} (hg : Res g γ) (hh : Res h η) (hk : Res k κ) (st : List ℕ) (stz : List ℤ)
    (hst : ∀ i, Res (st.getD i 0) (stz.getD i 0)) :
    ∀ (gs : List Grp) (rows : List ℕ) (acc : ℕ), Small (groupsZ γ η κ stz gs) → cntG gs ≤ rows.length →
      ((accG g h k st (nestG gs rows) acc : ℕ) : ℤ) = acc + wsumZ (rows.take (cntG gs)) (groupsZ γ η κ stz gs)
  | [], rows, acc, _, _ => by simp [nestG, accG, wsumZ, groupsZ, cntG]
  | gr :: grs, rows, acc, hs, hl => by
    have e0 : cntG (gr :: grs) = cnt2 gr.2 + cntG grs := by simp [cntG]
    rw [e0] at hl ⊢
    have hc : cnt2 gr.2 ≤ rows.length := by omega
    have hl' : cntG grs ≤ (rows.drop (cnt2 gr.2)).length := by rw [List.length_drop]; omega
    have hsm := small_append.1 hs
    have hlt : (rows.take (cnt2 gr.2)).length = cnt2 gr.2 := by rw [List.length_take, min_eq_left hc]
    obtain ⟨k1, k2⟩ := accK_val hg hh hk gr.2 rows (st.getD gr.1 0) (stz.getD gr.1 0) acc (hst gr.1) hsm.1 hc
    show ((accG g h k st (nestG grs (nestK gr.2 rows).2) (accKR g h k (nestK gr.2 rows).1 (st.getD gr.1 0) acc) : ℕ) : ℤ) = _
    rw [accKR_eq, k2, accG_val hg hh hk st stz hst grs _ _ hsm.2 hl', k1]
    have e : rows.take (cnt2 gr.2 + cntG grs) = rows.take (cnt2 gr.2) ++ (rows.drop (cnt2 gr.2)).take (cntG grs) :=
      List.take_add
    simp only [groupsZ, e]
    rw [wsumZ_append _ _ _ _ (by rw [hlt, length_runKZ])]
    ring

theorem accGR_eq (g h k : ℕ) (st : List ℕ) : ∀ (rows : List GRows) (acc : ℕ), accGR g h k st rows acc = accG g h k st rows acc
  | [], _ => rfl
  | r :: rs, acc => by
    show accGR g h k st rs (accKR g h k r.2 (st.getD r.1 0) acc) = accG g h k st rs (accKR g h k r.2 (st.getD r.1 0) acc)
    exact accGR_eq g h k st rs _

/-- The signed sum: the loop minus `2^63 ∑ Z`. -/
theorem wsumZ_split : ∀ (rows : List ℕ) (zs : List ℤ), rows.length = zs.length →
    wsumZ rows zs = (List.zipWith (fun (Z : ℕ) (s : ℤ) => (Z : ℤ) * s) rows zs).sum +
      9223372036854775808 * ((rows.map (fun (Z : ℕ) => (Z : ℤ))).sum)
  | [], [], _ => by simp [wsumZ]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | Z :: rs, s :: zs, h => by
    have ih := wsumZ_split rs zs (by simpa using h)
    simp only [wsumZ, List.zipWith_cons_cons, List.sum_cons, List.map_cons] at ih ⊢
    rw [ih]; ring

/-! ## Rows from lists of blocks -/

/-- the signed value of a literal `2 m + sign` -/
def litVal (b : ℕ) : ℤ := if b % 2 = 1 then -((b / 2 : ℕ) : ℤ) else ((b / 2 : ℕ) : ℤ)

/-- `∑ₖ blockₖ 2^(position k)` -/
def packSum (stp : ℕ) (down : Bool) : List ℕ → ℕ → ℤ
  | [], _ => 0
  | b :: bs, off => litVal b * 2 ^ off + packSum stp down bs (cond down (off - stp) (off + stp))

theorem packGo_val (stp : ℕ) (down : Bool) : ∀ (bs : List ℕ) (off p n : ℕ),
    (packGo stp down bs off p n).val = ((p : ℤ) - n) + packSum stp down bs off
  | [], off, p, n => by simp [packGo, packSum, PN.val]
  | b :: bs, off, p, n => by
    show (cond (Nat.beq (Nat.land b 1) 1)
        (packGo stp down bs (cond down (Nat.sub off stp) (Nat.add off stp)) p (Nat.add n (Nat.shiftLeft (Nat.shiftRight b 1) off)))
        (packGo stp down bs (cond down (Nat.sub off stp) (Nat.add off stp)) (Nat.add p (Nat.shiftLeft (Nat.shiftRight b 1) off)) n)).val = _
    have em : ((Nat.shiftLeft (Nat.shiftRight b 1) off : ℕ) : ℤ) = ((b / 2 : ℕ) : ℤ) * 2 ^ off := by
      show (((b >>> 1) <<< off : ℕ) : ℤ) = _
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; push_cast; ring
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · have hb : Nat.beq (Nat.land b 1) 1 = false := by
        show Nat.beq (b &&& 1) 1 = false
        rw [Nat.and_one_is_mod, h0]; rfl
      rw [hb]
      simp only [cond_false]
      rw [packGo_val stp down bs]
      show (((p + Nat.shiftLeft (Nat.shiftRight b 1) off : ℕ) : ℤ)) - n + _ = _
      simp only [packSum, litVal, h0]
      push_cast [em]
      simp
      ring
    · have hb : Nat.beq (Nat.land b 1) 1 = true := by
        show Nat.beq (b &&& 1) 1 = true
        rw [Nat.and_one_is_mod, h1]; rfl
      rw [hb]
      simp only [cond_true]
      rw [packGo_val stp down bs]
      show ((p : ℤ)) - ((n + Nat.shiftLeft (Nat.shiftRight b 1) off : ℕ) : ℤ) + _ = _
      simp only [packSum, litVal, h1]
      push_cast [em]
      simp
      ring

end Direct8.V2
