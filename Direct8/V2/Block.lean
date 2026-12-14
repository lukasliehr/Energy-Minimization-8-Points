import Direct8.V2.All


/-!
# Version 2: the scalar blocks at a point as sums over few evaluations

`eval_rawFt`: the value of a raw feature is a product `start · g^i h^j k^l` of three generators.
`pair_identity`: the average over the six permutations of the coordinates of `weight · (product of two raw
features)` is a sum over one, two or three evaluations (`evalsR`), with the weights that the checker uses.
`block_features`, `block_value`: the transformed features of a block are combinations of the raw features of
its free rows (coefficients `L`) and of its pivot rows (coefficients `X`, determined by the contact triples), and
`1536 ·` (the value of the block with the matrix `L V Lᵀ`) is the sum over the evaluations of
`weight · φᵀ V φ`.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2
open Blueprint.Thomson.Finite Blueprint.Thomson Direct8 MvPolynomial

set_option maxRecDepth 100000

/-! ## Values of the raw features -/

def sgR (y : Fin 3 → ℝ) : ℝ := y 0 + y 1 + y 2
def e2R (y : Fin 3 → ℝ) : ℝ := y 0 * y 1 + y 0 * y 2 + y 1 * y 2
def e3R (y : Fin 3 → ℝ) : ℝ := y 0 * y 1 * y 2
def dlR (y : Fin 3 → ℝ) : ℝ := (y 0 - y 1) * (y 0 - y 2) * (y 1 - y 2)
def pR (y : Fin 3 → ℝ) (i : Fin 3) : ℝ := y i - sgR y / 3
def qR (y : Fin 3 → ℝ) (i : Fin 3) : ℝ := pR y i ^ 2 - (pR y 0 ^ 2 + pR y 1 ^ 2 + pR y 2 ^ 2) / 3

/-- the start value of a kind -/
def startR (comp : Bool) (kind : ℕ) (y : Fin 3 → ℝ) : ℝ :=
  match kind with
  | 0 => 1
  | 1 => dlR y
  | 2 => if comp then pR y 1 - pR y 2 else pR y 0
  | 3 => if comp then qR y 1 - qR y 2 else qR y 0
  | 4 => 1
  | _ => y 1 - y 2

def gR (kind : ℕ) (y : Fin 3 → ℝ) : ℝ := if kind ≤ 3 then sgR y else y 0
def hR (kind : ℕ) (y : Fin 3 → ℝ) : ℝ := if kind ≤ 3 then e2R y else y 1 + y 2
def kR (kind : ℕ) (y : Fin 3 → ℝ) : ℝ := if kind ≤ 3 then e3R y else y 1 * y 2

theorem eval_rawFt (comp : Bool) (f : Ft) (y : Fin 3 → ℝ) :
    eval y (rawFt comp f) =
      startR comp f.kind y * gR f.kind y ^ f.i * hR f.kind y ^ f.j * kR f.kind y ^ f.k := by
  obtain ⟨kind, i, j, k⟩ := f
  match kind with
  | 0 => simp [rawFt, invariantMonomial, sigma, e2, e3, startR, gR, hR, kR, sgR, e2R, e3R]
  | 1 =>
    simp [rawFt, invariantMonomial, sigma, e2, e3, deltaPoly, startR, gR, hR, kR, sgR, e2R, e3R, dlR]
    ring
  | 2 =>
    cases comp <;>
      simp [rawFt, standardRawFeature, standardPPoly, invariantMonomial, sigma, e2, e3, startR, gR, hR, kR, sgR,
        e2R, e3R, pR] <;> ring
  | 3 =>
    cases comp <;>
      simp [rawFt, standardRawFeature, standardQPoly, standardPPoly, Fin.sum_univ_three, invariantMonomial, sigma,
        e2, e3, startR, gR, hR, kR, sgR, e2R, e3R, pR, qR] <;> ring
  | 4 => simp [rawFt, parityMonomial, parityZ, parityW, startR, gR, hR, kR]
  | (n + 5) =>
    simp [rawFt, parityMonomial, parityZ, parityW, parityOdd, startR, gR, hR, kR]
    ring

/-! ## The evaluations of a block -/

/-- the kinds of the raw features of a block -/
def kindB (b : ScalarBlockName) (k : ℕ) : Bool :=
  match b with
  | .m0Plus | .mdetPlus => k == 0
  | .m0Sign | .mdetSign => k == 1
  | .m0Standard | .mdetStandard => k == 2 || k == 3
  | .m1Even => k == 4
  | .m1Odd => k == 5

/-- The evaluations of a block at the point `(u, v, t)`: weight (with the factor `1536`), point, component. -/
def evalsR (b : ScalarBlockName) (u v t : ℝ) : List (ℝ × (Fin 3 → ℝ) × Bool) :=
  match b with
  | .m0Plus | .m0Sign => [(1536, ![u, v, t], false)]
  | .m0Standard => [(1536, ![u, v, t], false), (512, ![u, v, t], true)]
  | .m1Even | .m1Odd =>
    [(512 * (1 - u ^ 2), ![u, v, t], false), (512 * (1 - v ^ 2), ![v, u, t], false),
     (512 * (1 - t ^ 2), ![t, u, v], false)]
  | .mdetPlus | .mdetSign => [(1536 * (1 + 2 * u * v * t - (u ^ 2 + v ^ 2 + t ^ 2)), ![u, v, t], false)]
  | .mdetStandard =>
    [(1536 * (1 + 2 * u * v * t - (u ^ 2 + v ^ 2 + t ^ 2)), ![u, v, t], false),
     (512 * (1 + 2 * u * v * t - (u ^ 2 + v ^ 2 + t ^ 2)), ![u, v, t], true)]

/-- **The average over the permutations of a product of two raw features of a block.** -/
theorem pair_identity (b : ScalarBlockName) (f f' : Ft) (hf : kindB b f.kind = true) (hf' : kindB b f'.kind = true)
    (u v t : ℝ) :
    1536 * ((1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), eval (![u, v, t] ∘ σ) (scalarWeightPoly b) *
      (eval (![u, v, t] ∘ σ) (rawFt false f) * eval (![u, v, t] ∘ σ) (rawFt false f') +
        (if scalarBlockStandard b then (1 / 3 : ℝ) else 0) *
          (eval (![u, v, t] ∘ σ) (rawFt true f) * eval (![u, v, t] ∘ σ) (rawFt true f')))) =
    ((evalsR b u v t).map (fun e => e.1 * (eval e.2.1 (rawFt e.2.2 f) * eval e.2.1 (rawFt e.2.2 f')))).sum := by
  rw [coordinatePerm_sum (fun x => eval x (scalarWeightPoly b) *
      (eval x (rawFt false f) * eval x (rawFt false f') +
        (if scalarBlockStandard b then (1 / 3 : ℝ) else 0) * (eval x (rawFt true f) * eval x (rawFt true f'))))
    ![u, v, t]]
  obtain ⟨kind, i, j, k⟩ := f
  obtain ⟨kind', i', j', k'⟩ := f'
  cases b
  all_goals simp only [kindB, beq_iff_eq, Bool.or_eq_true] at hf hf'
  · subst hf; subst hf'
    simp [eval_rawFt, evalsR, scalarWeightPoly, scalarBlockStandard, startR, gR, hR, kR, sgR, e2R, e3R]
    ring
  · subst hf; subst hf'
    simp [eval_rawFt, evalsR, scalarWeightPoly, scalarBlockStandard, startR, gR, hR, kR, sgR, e2R, e3R, dlR]
    ring
  · rcases hf with rfl | rfl <;> rcases hf' with rfl | rfl <;>
      simp [eval_rawFt, evalsR, scalarWeightPoly, scalarBlockStandard, startR, gR, hR, kR, sgR, e2R, e3R, pR, qR] <;>
      ring
  · subst hf; subst hf'
    simp [eval_rawFt, evalsR, scalarWeightPoly, scalarBlockStandard, edgeWeightPoly, startR, gR, hR, kR]
    ring
  · subst hf; subst hf'
    simp [eval_rawFt, evalsR, scalarWeightPoly, scalarBlockStandard, edgeWeightPoly, startR, gR, hR, kR]
    ring
  · subst hf; subst hf'
    simp [eval_rawFt, evalsR, scalarWeightPoly, scalarBlockStandard, determinantWeightPoly, startR, gR, hR, kR, sgR,
      e2R, e3R]
    ring
  · subst hf; subst hf'
    simp [eval_rawFt, evalsR, scalarWeightPoly, scalarBlockStandard, determinantWeightPoly, startR, gR, hR, kR, sgR,
      e2R, e3R, dlR]
    ring
  · rcases hf with rfl | rfl <;> rcases hf' with rfl | rfl <;>
      simp [eval_rawFt, evalsR, scalarWeightPoly, scalarBlockStandard, determinantWeightPoly, startR, gR, hR, kR, sgR,
        e2R, e3R, pR, qR] <;>
      ring

/-! ## Bilinear extension -/

theorem quad_tvec {ι : Type} [Fintype ι] {n : ℕ} (R : Matrix ι (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (f g : ι → ℝ) :
    quad V (tvec R f) (tvec R g) = ∑ x, ∑ x', (R * V * R.transpose) x x' * (f x * g x') :=
  (sum_conj_mul R V f g).symm

theorem list_sum_quad {ι : Type} [Fintype ι] {n : ℕ} (R : Matrix ι (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (E : List (ℝ × (ι → ℝ))) :
    (E.map (fun e => e.1 * quad V (tvec R e.2) (tvec R e.2))).sum =
      ∑ x, ∑ x', (R * V * R.transpose) x x' * (E.map (fun e => e.1 * (e.2 x * e.2 x'))).sum := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.map_cons, List.sum_cons, ih, quad_tvec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [List.map_cons, List.sum_cons]
    ring

theorem map_map' {α β γ : Type} (f : α → β) (g : β → γ) (l : List α) :
    (l.map f).map g = l.map (fun x => g (f x)) := by
  rw [List.map_map]; rfl

theorem bilinear_extend {ι : Type} [Fintype ι] {κ : Type} [Fintype κ] {n : ℕ} (R : Matrix ι (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (w : κ → ℝ) (ρ0 ρ1 : κ → ι → ℝ) (cc K0 : ℝ) (E : List (ℝ × (ι → ℝ)))
    (h : ∀ x x', K0 * ∑ σ, w σ * (ρ0 σ x * ρ0 σ x' + cc * (ρ1 σ x * ρ1 σ x')) =
      (E.map (fun e => e.1 * (e.2 x * e.2 x'))).sum) :
    K0 * ∑ σ, w σ * (quad V (tvec R (ρ0 σ)) (tvec R (ρ0 σ)) + cc * quad V (tvec R (ρ1 σ)) (tvec R (ρ1 σ))) =
      (E.map (fun e => e.1 * quad V (tvec R e.2) (tvec R e.2))).sum := by
  rw [list_sum_quad]
  simp only [← h]
  exact (sum_conj_weighted R V w ρ0 ρ1 cc K0).symm

/-! ## The blocks -/

/-- the pivot features of a block -/
def pivB : ScalarBlockName → List Ft
  | .m0Plus | .mdetPlus => Layout.famTags_0
  | .m0Sign | .mdetSign => Layout.famTags_1
  | .m0Standard | .mdetStandard => Layout.famTags_2
  | .m1Even => Layout.famTags_3
  | .m1Odd => Layout.famTags_4

theorem pivOf_of_kindB (b : ScalarBlockName) (k : ℕ) (h : kindB b k = true) : pivOf k = pivB b := by
  cases b <;> simp only [kindB, beq_iff_eq, Bool.or_eq_true] at h
  · subst h; rfl
  · subst h; rfl
  · rcases h with rfl | rfl <;> rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · rcases h with rfl | rfl <;> rfl

theorem free_kinds (d : ℕ) (b : ScalarBlockName) : ∀ f ∈ freeL d b, kindB b f.kind = true := by
  intro f hf
  cases b <;> simp only [freeL, List.mem_map] at hf <;> obtain ⟨t, _, rfl⟩ := hf
  all_goals first
    | rfl
    | (obtain ⟨c, i, j, k⟩ := t; cases c <;> rfl)

theorem piv_kinds (b : ScalarBlockName) : ∀ f ∈ pivB b, kindB b f.kind = true := by
  cases b <;> decide

/-- the raw features of a block: the free ones, then the pivots -/
abbrev RawIdx (d : ℕ) (b : ScalarBlockName) := Fin (scalarBlockDimension b d) ⊕ Fin (pivB b).length

def tagR (d : ℕ) (b : ScalarBlockName) : RawIdx d b → Ft
  | .inl i => (freeL d b).getD i.val ft0
  | .inr v => (pivB b).getD v.val ft0

/-- the values of the raw features of a block at a point -/
def rawRow (d : ℕ) (b : ScalarBlockName) (c : Bool) (p : Fin 3 → ℝ) (x : RawIdx d b) : ℝ := eval p (rawFt c (tagR d b x))

theorem kindB_tagR (d : ℕ) (b : ScalarBlockName) (x : RawIdx d b) : kindB b (tagR d b x).kind = true := by
  cases x with
  | inl i =>
    have hi : i.val < (freeL d b).length := by rw [← dim_eq d b]; exact i.isLt
    simp only [tagR]
    rw [List.getD_eq_getElem _ _ hi]
    exact free_kinds d b _ (List.getElem_mem hi)
  | inr v =>
    simp only [tagR]
    rw [List.getD_eq_getElem _ _ v.isLt]
    exact piv_kinds b _ (List.getElem_mem v.isLt)

theorem list_sum_eq_fin {α : Type} (L : List α) (d : α) (G : α → ℝ) :
    (L.map G).sum = ∑ v : Fin L.length, G (L.getD v.val d) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp [Fin.sum_univ_succ]

/-- **The transformed features of a block in the raw features**: the rows of the free features are `L`, the
rows `X` of the pivot features are determined by `L` and the height. -/
theorem block_features (a : ℝ) (ha : physical a) (d : ℕ) (b : ScalarBlockName)
    (L : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) :
    ∃ X : Matrix (Fin (pivB b).length) (Fin (scalarBlockDimension b d)) ℝ,
      ∀ (c : Fin 2), (c = 0 ∨ scalarBlockStandard b = true) → ∀ (p : Fin 3 → ℝ),
        tvec L (fun i => eval p (scalarFeature b a d c i)) =
          tvec (Matrix.fromRows L X) (rawRow d b (decide (c = 1)) p) := by
  have hex : ∀ i : Fin (scalarBlockDimension b d), ∃ cf : Ft → ℝ, ∀ comp,
      kernelFt a comp ((freeL d b).getD i.val ft0) = rawFt comp ((freeL d b).getD i.val ft0) -
        ((pivB b).map (fun q => C (cf q) * rawFt comp q)).sum := by
    intro i
    have hi : i.val < (freeL d b).length := by rw [← dim_eq d b]; exact i.isLt
    have hm : (freeL d b).getD i.val ft0 ∈ freeL d b := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have := kernelFt_expansion a ha ((freeL d b).getD i.val ft0)
    rwa [pivOf_of_kindB b _ (free_kinds d b _ hm)] at this
  choose cf hcf using hex
  let Xm : Matrix (Fin (pivB b).length) (Fin (scalarBlockDimension b d)) ℝ :=
    fun v k => -∑ i, L i k * cf i ((pivB b).getD v.val ft0)
  refine ⟨Xm, fun c hc p => ?_⟩
  funext k
  have h1 : ∀ i, eval p (scalarFeature b a d c i) =
      eval p (rawFt (decide (c = 1)) ((freeL d b).getD i.val ft0)) -
        ∑ v : Fin (pivB b).length, cf i ((pivB b).getD v.val ft0) *
          eval p (rawFt (decide (c = 1)) ((pivB b).getD v.val ft0)) := by
    intro i
    rw [scalarFeature_eq a d b c hc i, hcf i, map_sub, map_list_sum, List.map_map,
      list_sum_eq_fin (pivB b) ft0]
    simp only [Function.comp_apply, map_mul, eval_C]
  have h2 : ∑ v : Fin (pivB b).length, (-∑ i, L i k * cf i ((pivB b).getD v.val ft0)) *
        eval p (rawFt (decide (c = 1)) ((pivB b).getD v.val ft0)) =
      -∑ i, L i k * ∑ v : Fin (pivB b).length, cf i ((pivB b).getD v.val ft0) *
        eval p (rawFt (decide (c = 1)) ((pivB b).getD v.val ft0)) := by
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v _ => ?_))
    ring
  show ∑ i, L i k * eval p (scalarFeature b a d c i) =
    ∑ x, (Matrix.fromRows L Xm) x k * rawRow d b (decide (c = 1)) p x
  rw [Fintype.sum_sum_type]
  have e1 : ∑ i, (Matrix.fromRows L Xm) (Sum.inl i) k * rawRow d b (decide (c = 1)) p (Sum.inl i) =
      ∑ i, L i k * eval p (rawFt (decide (c = 1)) ((freeL d b).getD i.val ft0)) :=
    Finset.sum_congr rfl (fun i _ => rfl)
  have e2 : ∑ v, (Matrix.fromRows L Xm) (Sum.inr v) k * rawRow d b (decide (c = 1)) p (Sum.inr v) =
      ∑ v : Fin (pivB b).length, (-∑ i, L i k * cf i ((pivB b).getD v.val ft0)) *
        eval p (rawFt (decide (c = 1)) ((pivB b).getD v.val ft0)) :=
    Finset.sum_congr rfl (fun v _ => rfl)
  rw [e1, e2, h2]
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  ring

/-- the transformed features of a block vanish at the contact triples -/
theorem block_vanish (a : ℝ) (ha : physical a) (d : ℕ) (hd : 6 ≤ d) (b : ScalarBlockName)
    (L : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ) (c : Fin 2)
    (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    tvec L (fun i => eval (permutedContact a r σ) (scalarFeature b a d c i)) = 0 := by
  funext k
  simp only [tvec, Pi.zero_apply]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [scalarFeature_vanish a ha d hd b c i r σ, mul_zero]

/-- **The value of a scalar block**: `1536 ·` (value at the point `(u, v, t)` of the block with the matrix
`L V Lᵀ`) is the sum over the evaluations of `weight · φᵀ V φ`. -/
theorem block_value (a : ℝ) (d : ℕ) (b : ScalarBlockName)
    (L V : Matrix (Fin (scalarBlockDimension b d)) (Fin (scalarBlockDimension b d)) ℝ)
    (X : Matrix (Fin (pivB b).length) (Fin (scalarBlockDimension b d)) ℝ)
    (hX : ∀ (c : Fin 2), (c = 0 ∨ scalarBlockStandard b = true) → ∀ (p : Fin 3 → ℝ),
      tvec L (fun i => eval p (scalarFeature b a d c i)) =
        tvec (Matrix.fromRows L X) (rawRow d b (decide (c = 1)) p))
    (u v t : ℝ) :
    1536 * ∑ i, ∑ j, (L * V * L.transpose) i j * eval ![u, v, t] (scalarBilinearKernel b a d i j) =
      ((evalsR b u v t).map (fun e => e.1 * quad V (tvec (Matrix.fromRows L X) (rawRow d b e.2.2 e.2.1))
        (tvec (Matrix.fromRows L X) (rawRow d b e.2.2 e.2.1)))).sum := by
  rw [eval_scalar_block]
  have h0 := hX 0 (Or.inl rfl)
  simp only [h0]
  have hstep : ∀ σ : Equiv.Perm (Fin 3),
      (if scalarBlockStandard b then (1 / 3 : ℝ) else 0) *
        quad V (tvec L (fun i => eval (![u, v, t] ∘ σ) (scalarFeature b a d 1 i)))
          (tvec L (fun i => eval (![u, v, t] ∘ σ) (scalarFeature b a d 1 i))) =
      (if scalarBlockStandard b then (1 / 3 : ℝ) else 0) *
        quad V (tvec (Matrix.fromRows L X) (rawRow d b true (![u, v, t] ∘ σ)))
          (tvec (Matrix.fromRows L X) (rawRow d b true (![u, v, t] ∘ σ))) := by
    intro σ
    by_cases hst : scalarBlockStandard b = true
    · rw [hX 1 (Or.inr hst)]; rfl
    · simp [hst]
  simp only [hstep]
  have hb := bilinear_extend (Matrix.fromRows L X) V
    (fun σ : Equiv.Perm (Fin 3) => eval (![u, v, t] ∘ σ) (scalarWeightPoly b))
    (fun σ => rawRow d b false (![u, v, t] ∘ σ)) (fun σ => rawRow d b true (![u, v, t] ∘ σ))
    (if scalarBlockStandard b then (1 / 3 : ℝ) else 0) (1536 * (1 / 6))
    ((evalsR b u v t).map (fun e => (e.1, rawRow d b e.2.2 e.2.1)))
    (by
      intro x x'
      have := pair_identity b (tagR d b x) (tagR d b x') (kindB_tagR d b x) (kindB_tagR d b x') u v t
      rw [map_map']
      simp only [rawRow]
      rw [← this]
      ring)
  rw [map_map'] at hb
  rw [← hb]
  simp only [Fin.isValue, zero_ne_one, decide_false]
  ring

end Direct8.V2
