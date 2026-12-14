import AllS.Units.N_GI.N_contact_taylor.All
import ThomsonCompact.TailC.Pack
import Mathlib.Algebra.Ring.MinimalAxioms

/-! Amalgamation (`tools/pilot/merge.py`) of 8 modules, in this order:
  AllS.Units.N_GI.N_signed_mean.N_radical_arithmetic
  AllS.Units.N_GI.N_signed_mean.N_radical_fast
  AllS.Units.N_GI.N_signed_mean.N_radical_nat
  AllS.Units.N_GI.N_signed_mean.N_radical_pack
  AllS.Units.N_GI.N_signed_mean.N_real_fourier
  AllS.Units.N_GI.N_signed_mean.N_radical_data
  AllS.Units.N_GI.N_signed_mean.N_basis_data
  AllS.Units.N_GI.N_signed_mean.N_radical_operations
-/

-- ===================== AllS.Units.N_GI.N_signed_mean.N_radical_arithmetic =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

/-- Exact coefficients in the physical tower Q(sqrt(2), packingZHeight). -/
abbrev MeanRadical := Fin 4 → ℚ

/-- The coordinates of an element of the tower. -/
abbrev Q4 := ℚ × ℚ × ℚ × ℚ

/-- A vector of the tower from its four coordinates. -/
def qv (q : Q4) : MeanRadical := ![q.1, q.2.1, q.2.2.1, q.2.2.2]

/-- entry `n` of a list (by the recursors: fast in the kernel) -/
def nthR {α : Type} (d : α) : List α → ℕ → α :=
  @List.rec α (fun _ => ℕ → α) (fun _ => d) (fun a _ ih n => @Nat.rec (fun _ => α) a (fun m _ => ih m) n)

/-! Tables of the tower as nested lists of the coordinates. In the published repository the tables are nested
vector literals; a lookup in such a literal costs the kernel about 0.03 ms for every step of `Matrix.vecCons`, and
the statements about the tables that the kernel decides spent nearly all their time there. The values of the
tables are the same. -/

def lk1 (T : List Q4) (i : ℕ) : Q4 := nthR (0, 0, 0, 0) T i
def lk2 (T : List (List Q4)) (i j : ℕ) : Q4 := nthR (0, 0, 0, 0) (nthR [] T i) j
def lk3 (T : List (List (List Q4))) (i j k : ℕ) : Q4 := nthR (0, 0, 0, 0) (nthR [] (nthR [] T i) j) k
def lk4 (T : List (List (List (List Q4)))) (i j k h : ℕ) : Q4 :=
  nthR (0, 0, 0, 0) (nthR [] (nthR [] (nthR [] T i) j) k) h

def qTab1 (T : List Q4) {n : ℕ} (i : Fin n) : MeanRadical := qv (lk1 T i.val)

def qTab2 (T : List (List Q4)) {m n : ℕ} (i : Fin m) (j : Fin n) : MeanRadical := qv (lk2 T i.val j.val)

def qTab3 (T : List (List (List Q4))) {l m n : ℕ} (i : Fin l) (j : Fin m) (k : Fin n) : MeanRadical :=
  qv (lk3 T i.val j.val k.val)

def qTab4 (T : List (List (List (List Q4)))) {l m n o : ℕ} (i : Fin l) (j : Fin m) (k : Fin n)
    (h : Fin o) : MeanRadical := qv (lk4 T i.val j.val k.val h.val)

def meanRadicalEval (x : MeanRadical) : ℝ :=
  x 0+(x 1:ℝ)*Real.sqrt 2+(x 2:ℝ)*packingZHeight+(x 3:ℝ)*Real.sqrt 2*packingZHeight

def meanRadicalMul (x y : MeanRadical) : MeanRadical :=
  ![x 0*y 0+2*x 1*y 1-(x 2*y 2+2*x 3*y 3)/7+4*(x 2*y 3+x 3*y 2)/7,
    x 0*y 1+x 1*y 0+2*(x 2*y 2+2*x 3*y 3)/7-(x 2*y 3+x 3*y 2)/7,
    x 0*y 2+2*x 1*y 3+x 2*y 0+2*x 3*y 1,
    x 0*y 3+x 1*y 2+x 2*y 1+x 3*y 0]

def meanRadicalEvalHom : MeanRadical →+ ℝ where
  toFun := meanRadicalEval
  map_zero' := by simp [meanRadicalEval]
  map_add' x y := by simp [meanRadicalEval]; ring

theorem meanRadicalEval_sum {ι : Type*} (s : Finset ι) (f : ι → MeanRadical) :
    meanRadicalEval (∑i∈s,f i)=∑i∈s,meanRadicalEval (f i) := map_sum meanRadicalEvalHom f s

theorem meanRadicalEval_mul (x y : MeanRadical) :
    meanRadicalEval (meanRadicalMul x y)=meanRadicalEval x*meanRadicalEval y := by
  have hs : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt (2:ℝ))^3=2*Real.sqrt 2 := by rw [pow_succ,hs]
  have hH := packing_parameters.2.2.1
  norm_num [meanRadicalEval,meanRadicalMul]
  push_cast
  ring_nf
  simp only [hH,packingHeight,hs,hs3]
  ring_nf
  simp only [hs,hs3]
  ring

def meanRadicalMatrixMul {m n k : ℕ} (A : Fin m → Fin n → MeanRadical)
    (B : Fin n → Fin k → MeanRadical) : Fin m → Fin k → MeanRadical :=
  fun i j=>∑t,meanRadicalMul (A i t) (B t j)






#print axioms meanRadicalEval_mul
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_radical_fast =====================
section


/-!
# The tower on its coordinates, for the kernel

`MeanRadical` is `Fin 4 → ℚ`, and the tables of the tail proof are functions into it. A statement about them that
the kernel decides evaluates a coordinate `x i` of an entry by a new lookup at every use (a product reads its
arguments 32 times), which is where the time of these statements went. Here the same computations run on the
quadruples of coordinates `Q4`: the product `mulQ` takes its arguments apart once. `mul_qv`, `sum_qv`, `smul_qv`,
`qv_add` carry a statement about `MeanRadical` to the one about `Q4` that the kernel decides.
(Not in the published repository: added for the time of the build.)
-/

noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

/-- the product of the tower on the coordinates (`meanRadicalMul`) -/
def mulQ : Q4 → Q4 → Q4
  | (x0, x1, x2, x3), (y0, y1, y2, y3) =>
    (x0*y0+2*x1*y1-(x2*y2+2*x3*y3)/7+4*(x2*y3+x3*y2)/7,
     x0*y1+x1*y0+2*(x2*y2+2*x3*y3)/7-(x2*y3+x3*y2)/7,
     x0*y2+2*x1*y3+x2*y0+2*x3*y1,
     x0*y3+x1*y2+x2*y1+x3*y0)

theorem mul_qv (x y : Q4) : meanRadicalMul (qv x) (qv y) = qv (mulQ x y) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  rfl

theorem qv_add (x y : Q4) : qv (x + y) = qv x + qv y := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  ext i; fin_cases i <;> rfl

theorem qv_zero : qv 0 = 0 := by
  ext i; fin_cases i <;> rfl

theorem qv_smul (c : ℚ) (x : Q4) : qv (c • x) = c • qv x := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  ext i; fin_cases i <;> rfl










/-- `qv` as an additive map -/
def qvHom : Q4 →+ MeanRadical where
  toFun := qv
  map_zero' := qv_zero
  map_add' := qv_add

theorem sum_qv {ι : Type*} [Fintype ι] (f : ι → Q4) : ∑ j, qv (f j) = qv (∑ j, f j) :=
  (map_sum qvHom f Finset.univ).symm

theorem add_qv (x y : Q4) : qv x + qv y = qv (x + y) := (qv_add x y).symm

theorem smul_qv (c : ℚ) (x : Q4) : c • qv x = qv (c • x) := (qv_smul c x).symm



/-- a literal vector as `qv` of its coordinates -/
theorem vec_qv (a b c d : ℚ) : (![a, b, c, d] : MeanRadical) = qv (a, b, c, d) := rfl

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_radical_nat =====================
section


/-!
# The tower on numerators that are natural numbers, for the kernel

The kernel evaluates an operation of `Nat` on literals directly; an operation of `ℚ` costs it about a hundred
times more (every result is reduced and carries the proofs of the structure), and one of `Int` about twenty
times more. The Gram matrices of the uniform tensors are sums of 256 products of entries with denominators of
more than a hundred bits, and most of the entries are zero.

Here an element of the tower is four differences of natural numbers over a common denominator: the entries of a
table are brought to the denominator `D` of the table (`ratN4`, exact if the denominators divide `D`: `okQ`), a
product has the denominator `7 D²` (`n4mul`; the `7` is the denominator of `z² = (2 √2 - 1) / 7`), a product with
a zero factor is not computed (`n4mulZ`), sums add numerators (`n4sum`), and only the result is made a fraction
again (`n4q`). `gram_of_gramN` carries the statement on `Q4` to the one that the kernel decides.
(Not in the published repository: added for the time of the build.)
-/

noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

/-- a difference of two natural numbers -/
def nnv (x : ℕ × ℕ) : ℤ := Int.subNatNat x.1 x.2
def nnmul (x y : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.add (Nat.mul x.1 y.1) (Nat.mul x.2 y.2), Nat.add (Nat.mul x.1 y.2) (Nat.mul x.2 y.1))
def nnadd (x y : ℕ × ℕ) : ℕ × ℕ := (Nat.add x.1 y.1, Nat.add x.2 y.2)
def nnsub (x y : ℕ × ℕ) : ℕ × ℕ := (Nat.add x.1 y.2, Nat.add x.2 y.1)
def nnsc (k : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (Nat.mul k x.1, Nat.mul k x.2)

theorem nnv_eq (x : ℕ × ℕ) : nnv x = (x.1 : ℤ) - (x.2 : ℤ) := Int.subNatNat_eq_coe

theorem nnv_mul (x y : ℕ × ℕ) : nnv (nnmul x y) = nnv x * nnv y := by
  simp only [nnv_eq, nnmul]
  show ((x.1 * y.1 + x.2 * y.2 : ℕ) : ℤ) - ((x.1 * y.2 + x.2 * y.1 : ℕ) : ℤ) = _
  push_cast
  ring

theorem nnv_add (x y : ℕ × ℕ) : nnv (nnadd x y) = nnv x + nnv y := by
  simp only [nnv_eq, nnadd]
  show ((x.1 + y.1 : ℕ) : ℤ) - ((x.2 + y.2 : ℕ) : ℤ) = _
  push_cast
  ring

theorem nnv_sub (x y : ℕ × ℕ) : nnv (nnsub x y) = nnv x - nnv y := by
  simp only [nnv_eq, nnsub]
  show ((x.1 + y.2 : ℕ) : ℤ) - ((x.2 + y.1 : ℕ) : ℤ) = _
  push_cast
  ring

theorem nnv_sc (k : ℕ) (x : ℕ × ℕ) : nnv (nnsc k x) = (k : ℤ) * nnv x := by
  simp only [nnv_eq, nnsc]
  show ((k * x.1 : ℕ) : ℤ) - ((k * x.2 : ℕ) : ℤ) = _
  push_cast
  ring

theorem nnv_zero : nnv (0, 0) = 0 := by simp [nnv_eq]

/-- an integer as a difference of natural numbers -/
def nnOfInt : ℤ → ℕ × ℕ
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, Nat.succ n)

theorem nnv_ofInt (z : ℤ) : nnv (nnOfInt z) = z := by
  cases z with
  | ofNat n => simp [nnOfInt, nnv_eq]
  | negSucc n =>
    simp only [nnOfInt, nnv_eq, Int.negSucc_eq]
    push_cast
    ring

/-- the numerators of an element of the tower: `1`, `√2`, `z`, `√2 z` -/
abbrev N4 := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

def n4zero : N4 := ((0, 0), (0, 0), (0, 0), (0, 0))

/-- the element with the numerators `x` over the denominator `E` -/
def n4q (E : ℕ) (x : N4) : Q4 :=
  (mkRat (nnv x.1) E, mkRat (nnv x.2.1) E, mkRat (nnv x.2.2.1) E, mkRat (nnv x.2.2.2) E)

def n4add : N4 → N4 → N4
  | (x0, x1, x2, x3), (y0, y1, y2, y3) => (nnadd x0 y0, nnadd x1 y1, nnadd x2 y2, nnadd x3 y3)

/-- the numerators of the product over `7 D²` from numerators over `D` (`mulQ`) -/
def n4mul : N4 → N4 → N4
  | (x0, x1, x2, x3), (y0, y1, y2, y3) =>
    (nnadd (nnsub (nnsc 7 (nnadd (nnmul x0 y0) (nnsc 2 (nnmul x1 y1)))) (nnadd (nnmul x2 y2) (nnsc 2 (nnmul x3 y3))))
       (nnsc 4 (nnadd (nnmul x2 y3) (nnmul x3 y2))),
     nnsub (nnadd (nnsc 7 (nnadd (nnmul x0 y1) (nnmul x1 y0))) (nnsc 2 (nnadd (nnmul x2 y2) (nnsc 2 (nnmul x3 y3)))))
       (nnadd (nnmul x2 y3) (nnmul x3 y2)),
     nnsc 7 (nnadd (nnadd (nnmul x0 y2) (nnsc 2 (nnmul x1 y3))) (nnadd (nnmul x2 y0) (nnsc 2 (nnmul x3 y1)))),
     nnsc 7 (nnadd (nnadd (nnmul x0 y3) (nnmul x1 y2)) (nnadd (nnmul x2 y1) (nnmul x3 y0))))

/-- all eight numbers are zero -/
def n4isZ : N4 → Bool
  | ((a, b), (c, d), (e, f), (g, h)) =>
    Nat.beq (Nat.add (Nat.add (Nat.add a b) (Nat.add c d)) (Nat.add (Nat.add e f) (Nat.add g h))) 0

/-- the product; a product with a zero factor is not computed -/
def n4mulZ (x y : N4) : N4 := cond (n4isZ x) n4zero (cond (n4isZ y) n4zero (n4mul x y))

/-- `∑ₖ f k` for `k < n` -/
def n4sum (f : ℕ → N4) : ℕ → N4 := @Nat.rec (fun _ => N4) n4zero (fun k ih => n4add ih (f k))

theorem n4q_zero (E : ℕ) : n4q E n4zero = 0 := by
  simp only [n4q, n4zero, nnv_zero, Rat.zero_mkRat]
  rfl

theorem n4q_add (E : ℕ) (x y : N4) : n4q E (n4add x y) = n4q E x + n4q E y := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [n4q, n4add, nnv_add, Rat.mkRat_eq_div, Prod.mk_add_mk, Prod.mk.injEq]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem n4q_sum (E : ℕ) (f : ℕ → N4) (n : ℕ) : n4q E (n4sum f n) = ∑ k ∈ Finset.range n, n4q E (f k) := by
  induction n with
  | zero => exact n4q_zero E
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact n4q_add E _ _

theorem mulQ_n4q (D : ℕ) (hD : D ≠ 0) (x y : N4) : mulQ (n4q D x) (n4q D y) = n4q (7 * D * D) (n4mul x y) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  simp only [mulQ, n4q, n4mul, nnv_add, nnv_sub, nnv_sc, nnv_mul, Rat.mkRat_eq_div, Prod.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (field_simp; ring) | field_simp

theorem n4isZ_eq (x : N4) (h : n4isZ x = true) : x = n4zero := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, ⟨g, k⟩⟩ := x
  have h0 : a + b + (c + d) + (e + f + (g + k)) = 0 := Nat.eq_of_beq_eq_true h
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  have hc : c = 0 := by omega
  have hd : d = 0 := by omega
  have he : e = 0 := by omega
  have hf : f = 0 := by omega
  have hg : g = 0 := by omega
  have hk : k = 0 := by omega
  subst ha hb hc hd he hf hg hk
  rfl

theorem n4q_mul_zero_left (E : ℕ) (y : N4) : n4q E (n4mul n4zero y) = 0 := by
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [n4q, n4mul, n4zero, nnv_add, nnv_sub, nnv_sc, nnv_mul, nnv_zero, Rat.mkRat_eq_div, Prod.mk.injEq]
  push_cast
  simp

theorem n4q_mul_zero_right (E : ℕ) (x : N4) : n4q E (n4mul x n4zero) = 0 := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [n4q, n4mul, n4zero, nnv_add, nnv_sub, nnv_sc, nnv_mul, nnv_zero, Rat.mkRat_eq_div, Prod.mk.injEq]
  push_cast
  simp

theorem n4mulZ_q (E : ℕ) (x y : N4) : n4q E (n4mulZ x y) = n4q E (n4mul x y) := by
  unfold n4mulZ
  cases hx : n4isZ x with
  | true =>
    rw [n4isZ_eq x hx]
    simp only [cond_true, n4q_zero, n4q_mul_zero_left]
  | false =>
    cases hy : n4isZ y with
    | true =>
      rw [n4isZ_eq y hy]
      simp only [cond_true, cond_false, n4q_zero, n4q_mul_zero_right]
    | false => simp only [cond_false]

/-- the numerators of `r` over `D` (exact if the denominator of `r` divides `D`) -/
def ratN (D : ℕ) (r : ℚ) : ℕ × ℕ := nnsc (Nat.div D r.den) (nnOfInt r.num)
def ratN4 (D : ℕ) (x : Q4) : N4 := (ratN D x.1, ratN D x.2.1, ratN D x.2.2.1, ratN D x.2.2.2)

/-- the denominators of the four coordinates divide `D` -/
def okQ (D : ℕ) (x : Q4) : Bool :=
  Nat.beq (Nat.mod D x.1.den) 0 && Nat.beq (Nat.mod D x.2.1.den) 0 && Nat.beq (Nat.mod D x.2.2.1.den) 0 &&
    Nat.beq (Nat.mod D x.2.2.2.den) 0

theorem mkRat_ratN (D : ℕ) (hD : D ≠ 0) (r : ℚ) (h : Nat.beq (Nat.mod D r.den) 0 = true) :
    mkRat (nnv (ratN D r)) D = r := by
  have hm : D % r.den = 0 := Nat.eq_of_beq_eq_true h
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hD (by simpa using hq)
  have hdiv : Nat.div D r.den = q := by
    show D / r.den = q
    rw [hq]
    exact Nat.mul_div_cancel_left q r.den_pos
  rw [ratN, nnv_sc, nnv_ofInt, hdiv]
  conv_lhs => rw [hq]
  rw [mul_comm (q : ℤ), Rat.mkRat_mul_right hq0, Rat.mkRat_self]

theorem n4q_ratN4 (D : ℕ) (hD : D ≠ 0) (x : Q4) (h : okQ D x = true) : n4q D (ratN4 D x) = x := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [okQ, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  simp only [n4q, ratN4, mkRat_ratN D hD _ h0, mkRat_ratN D hD _ h1, mkRat_ratN D hD _ h2, mkRat_ratN D hD _ h3]

/-- the product of two entries with different denominators -/
theorem mulQ_n4q2 (D1 D2 : ℕ) (h1 : D1 ≠ 0) (h2 : D2 ≠ 0) (x y : N4) :
    mulQ (n4q D1 x) (n4q D2 y) = n4q (7 * D1 * D2) (n4mul x y) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  have h1' : (D1 : ℚ) ≠ 0 := by exact_mod_cast h1
  have h2' : (D2 : ℚ) ≠ 0 := by exact_mod_cast h2
  simp only [mulQ, n4q, n4mul, nnv_add, nnv_sub, nnv_sc, nnv_mul, Rat.mkRat_eq_div, Prod.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (field_simp; ring) | field_simp

/-- a product of two table entries from their numerators -/
theorem mulQ_ratN4 (DA D : ℕ) (hA : DA ≠ 0) (hD : D ≠ 0) (a u : Q4) (ha : okQ DA a = true)
    (hu : okQ D u = true) : mulQ a u = n4q (7 * DA * D) (n4mulZ (ratN4 DA a) (ratN4 D u)) := by
  rw [n4mulZ_q, ← mulQ_n4q2 DA D hA hD, n4q_ratN4 DA hA a ha, n4q_ratN4 D hD u hu]

theorem sixth_smul_n4q (E : ℕ) (hE : E ≠ 0) (x : N4) : (1/6 : ℚ) • n4q E x = n4q (6 * E) x := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  have hE' : (E : ℚ) ≠ 0 := by exact_mod_cast hE
  simp only [n4q, Rat.mkRat_eq_div, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (field_simp; ring) | field_simp

/-- the Gram entry `(i, h)` of the table `T` on the numerators over `D`: the result has the denominator `7 D²` -/
def gramN (T : List (List (List Q4))) (D : ℕ) (i h : ℕ) : N4 :=
  n4sum (fun j => n4sum (fun k => n4mulZ (ratN4 D (lk3 T i j k)) (ratN4 D (lk3 T h j k))) 16) 16

theorem gram_of_gramN (T : List (List (List Q4))) (D : ℕ) (hD : D ≠ 0)
    (hok : ∀ i j k : Fin 16, okQ D (lk3 T i.val j.val k.val) = true) (i h : Fin 16) :
    (∑ j : Fin 16, ∑ k : Fin 16, mulQ (lk3 T i.val j.val k.val) (lk3 T h.val j.val k.val)) =
      n4q (7 * D * D) (gramN T D i.val h.val) := by
  have e1 : (∑ j : Fin 16, ∑ k : Fin 16, mulQ (lk3 T i.val j.val k.val) (lk3 T h.val j.val k.val)) =
      ∑ j ∈ Finset.range 16, ∑ k ∈ Finset.range 16, mulQ (lk3 T i.val j k) (lk3 T h.val j k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range 16, mulQ (lk3 T i.val j k) (lk3 T h.val j k)) 16]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact Fin.sum_univ_eq_sum_range (fun k => mulQ (lk3 T i.val j.val k) (lk3 T h.val j.val k)) 16
  rw [e1, gramN, n4q_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [n4q_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [n4mulZ_q, ← mulQ_n4q D hD,
    n4q_ratN4 D hD _ (hok i ⟨j, Finset.mem_range.mp hj⟩ ⟨k, Finset.mem_range.mp hk⟩),
    n4q_ratN4 D hD _ (hok h ⟨j, Finset.mem_range.mp hj⟩ ⟨k, Finset.mem_range.mp hk⟩)]

#print axioms gram_of_gramN
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_radical_pack =====================
section


/-!
# The tower as a commutative ring, and its packed arithmetic for the kernel

`KQ`: the numbers `c0 + c1 √2 + c2 z + c3 √2 z` (`z = packingZHeight`) with rational coordinates, as a commutative
ring (the product is the one of `meanRadicalMul`), so that `ring` proves identities between expressions of the
tables. `toMR : KQ → MeanRadical` carries them to the type of the tables.

`G = 7 z` generates the field: `G² = 14 √2 - 7`, `G⁴ + 14 G² - 343 = 0`. A number with the denominator `D` is
`(c 0 + c 1 G + c 2 G² + c 3 G³) / D` with integers `c i` (`dec D`). `ThomsonCompact/TailC/Pack.lean` computes
sums of products of three such polynomials as natural numbers; here:

* `gk_mul3`: the product in `KQ` is the product of the polynomials, reduced by `G⁴ = 343 - 14 G²` (`red10`);
* `pk_dot3`: a sum of products of three entries is `resK` of the packed sum `dot3F`;
* `eqK`, `eqK_resK`: the comparison of two packed sums, on natural numbers; `resK_ent`: a single entry.

(Not in the published repository: added for the time of the build.)
-/

noncomputable section
namespace Blueprint.Thomson.Tail.Implementation
open ThomsonCompact.TailC.PK Finset

/-- the field of the tables: the coordinates in the basis `1, √2, z, √2 z` -/
@[ext] structure KQ where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  deriving DecidableEq

namespace KQ

instance : Zero KQ := ⟨⟨0, 0, 0, 0⟩⟩
instance : One KQ := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add KQ := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Neg KQ := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
instance : Mul KQ := ⟨fun x y =>
  ⟨x.c0*y.c0+2*x.c1*y.c1-(x.c2*y.c2+2*x.c3*y.c3)/7+4*(x.c2*y.c3+x.c3*y.c2)/7,
   x.c0*y.c1+x.c1*y.c0+2*(x.c2*y.c2+2*x.c3*y.c3)/7-(x.c2*y.c3+x.c3*y.c2)/7,
   x.c0*y.c2+2*x.c1*y.c3+x.c2*y.c0+2*x.c3*y.c1,
   x.c0*y.c3+x.c1*y.c2+x.c2*y.c1+x.c3*y.c0⟩⟩

@[simp] theorem zero_c0 : (0 : KQ).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : KQ).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : KQ).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : KQ).c3 = 0 := rfl
@[simp] theorem one_c0 : (1 : KQ).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : KQ).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : KQ).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : KQ).c3 = 0 := rfl
@[simp] theorem add_c0 (x y : KQ) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : KQ) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : KQ) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem add_c3 (x y : KQ) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] theorem neg_c0 (x : KQ) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : KQ) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c2 (x : KQ) : (-x).c2 = -x.c2 := rfl
@[simp] theorem neg_c3 (x : KQ) : (-x).c3 = -x.c3 := rfl
@[simp] theorem mul_c0 (x y : KQ) :
    (x * y).c0 = x.c0*y.c0+2*x.c1*y.c1-(x.c2*y.c2+2*x.c3*y.c3)/7+4*(x.c2*y.c3+x.c3*y.c2)/7 := rfl
@[simp] theorem mul_c1 (x y : KQ) :
    (x * y).c1 = x.c0*y.c1+x.c1*y.c0+2*(x.c2*y.c2+2*x.c3*y.c3)/7-(x.c2*y.c3+x.c3*y.c2)/7 := rfl
@[simp] theorem mul_c2 (x y : KQ) : (x * y).c2 = x.c0*y.c2+2*x.c1*y.c3+x.c2*y.c0+2*x.c3*y.c1 := rfl
@[simp] theorem mul_c3 (x y : KQ) : (x * y).c3 = x.c0*y.c3+x.c1*y.c2+x.c2*y.c1+x.c3*y.c0 := rfl

instance : CommRing KQ := CommRing.ofMinimalAxioms
  (by intro a b c; ext <;> simp <;> ring)
  (by intro a; ext <;> simp)
  (by intro a; ext <;> simp)
  (by intro a b c; ext <;> simp <;> ring)
  (by intro a b; ext <;> simp <;> ring)
  (by intro a; ext <;> simp)
  (by intro a b c; ext <;> simp <;> ring)

@[simp] theorem sub_c0 (x y : KQ) : (x - y).c0 = x.c0 - y.c0 := by rw [sub_eq_add_neg, add_c0, neg_c0]; ring
@[simp] theorem sub_c1 (x y : KQ) : (x - y).c1 = x.c1 - y.c1 := by rw [sub_eq_add_neg, add_c1, neg_c1]; ring
@[simp] theorem sub_c2 (x y : KQ) : (x - y).c2 = x.c2 - y.c2 := by rw [sub_eq_add_neg, add_c2, neg_c2]; ring
@[simp] theorem sub_c3 (x y : KQ) : (x - y).c3 = x.c3 - y.c3 := by rw [sub_eq_add_neg, add_c3, neg_c3]; ring

/-- a rational number -/
def ofRat (c : ℚ) : KQ := ⟨c, 0, 0, 0⟩

theorem ofRat_mul (s t : ℚ) : ofRat (s * t) = ofRat s * ofRat t := by
  ext <;> simp [ofRat]

theorem ofRat_one : ofRat 1 = 1 := rfl

/-- the number as an entry of a table -/
def toMR (x : KQ) : MeanRadical := ![x.c0, x.c1, x.c2, x.c3]

theorem toMR_mul (x y : KQ) : toMR (x * y) = meanRadicalMul (toMR x) (toMR y) := rfl

theorem toMR_add (x y : KQ) : toMR (x + y) = toMR x + toMR y := by
  ext i; fin_cases i <;> rfl

theorem toMR_zero : toMR 0 = 0 := by
  ext i; fin_cases i <;> rfl

theorem toMR_neg (x : KQ) : toMR (-x) = -toMR x := by
  ext i; fin_cases i <;> rfl

theorem toMR_sub (x y : KQ) : toMR (x - y) = toMR x - toMR y := by
  rw [sub_eq_add_neg, toMR_add, toMR_neg, sub_eq_add_neg]

theorem toMR_smul (c : ℚ) (x : KQ) : toMR (ofRat c * x) = c • toMR x := by
  ext i; fin_cases i <;> simp [toMR, ofRat]

/-- `toMR` as an additive map -/
def toMRHom : KQ →+ MeanRadical where
  toFun := toMR
  map_zero' := toMR_zero
  map_add' := toMR_add

theorem toMR_sum {ι : Type*} (s : Finset ι) (f : ι → KQ) : toMR (∑ i ∈ s, f i) = ∑ i ∈ s, toMR (f i) :=
  map_sum toMRHom f s

theorem toMR_vec (a b c d : ℚ) : (![a, b, c, d] : MeanRadical) = toMR ⟨a, b, c, d⟩ := rfl

end KQ

open KQ

/-! ## Polynomials in `G` -/

/-- the number with the coefficients `c 0, …, c 3` in the powers of `G = 7 z` -/
def gk (c : ℕ → ℤ) : KQ :=
  ⟨(c 0 : ℚ) - 7 * (c 2 : ℚ), 14 * (c 2 : ℚ), 7 * (c 1 : ℚ) - 49 * (c 3 : ℚ), 98 * (c 3 : ℚ)⟩

/-- the reduction of ten coefficients by `G⁴ = 343 - 14 G²` -/
def red10 (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => c 0 + 343 * c 4 - 4802 * c 6 + 184877 * c 8
  | 1 => c 1 + 343 * c 5 - 4802 * c 7 + 184877 * c 9
  | 2 => c 2 - 14 * c 4 + 539 * c 6 - 12348 * c 8
  | 3 => c 3 - 14 * c 5 + 539 * c 7 - 12348 * c 9
  | _ => 0

theorem gk_mul3 (a b c : ℕ → ℤ) : gk a * gk b * gk c = gk (red10 (conv3Z a b c)) := by
  ext <;> simp only [gk, red10, conv3Z, mul_c0, mul_c1, mul_c2, mul_c3] <;> push_cast <;> ring

theorem gk_red_add (c d : ℕ → ℤ) : gk (red10 (fun m => c m + d m)) = gk (red10 c) + gk (red10 d) := by
  ext <;> simp only [gk, red10, add_c0, add_c1, add_c2, add_c3] <;> push_cast <;> ring

theorem gk_red_zero : gk (red10 (fun _ => 0)) = 0 := by
  ext <;> simp [gk, red10]

theorem gk_red_sum (c : ℕ → ℕ → ℤ) : ∀ n : ℕ,
    gk (red10 (fun m => ∑ i ∈ range n, c i m)) = ∑ i ∈ range n, gk (red10 (c i))
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty]; exact gk_red_zero
  | n + 1 => by
    have h := gk_red_add (fun m => ∑ i ∈ range n, c i m) (c n)
    simp only [Finset.sum_range_succ]
    rw [h, gk_red_sum c n]

theorem gk_red_congr {c d : ℕ → ℤ} (h : ∀ m, m < 10 → c m = d m) : gk (red10 c) = gk (red10 d) := by
  simp only [gk, red10, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num), h 8 (by norm_num), h 9 (by norm_num)]

theorem gk_congr {c d : ℕ → ℤ} (h : ∀ m, m < 4 → c m = d m) : gk c = gk d := by
  simp only [gk, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]

/-- the number of an entry with the denominator `D` -/
def dec (D : ℚ) (x : PN) : KQ := ofRat (1 / D) * gk (cs x)

/-- the signed digits of a packed sum -/
def dz (r : ℕ × ℕ × Bool) (m : ℕ) : ℤ := (dig r.1 m : ℤ) - (dig r.2.1 m : ℤ)

/-- the value of a packed sum of products with the denominator `D` -/
def resK (D : ℚ) (r : ℕ × ℕ × Bool) : KQ := ofRat (1 / D) * gk (red10 (dz r))

/-- **A sum of products of three entries is the value of the packed sum.** -/
theorem pk_dot3 (D1 D2 D3 : ℚ) (f : ℕ → PN × PN × PN) (n : ℕ) (hn : n ≤ 4096) (hok : (dot3F f n).2.2 = true) :
    ∑ i ∈ range n, dec D1 (f i).1 * dec D2 (f i).2.1 * dec D3 (f i).2.2 = resK (D1 * D2 * D3) (dot3F f n) := by
  have h1 : ∀ i, dec D1 (f i).1 * dec D2 (f i).2.1 * dec D3 (f i).2.2 =
      ofRat (1 / (D1 * D2 * D3)) * gk (red10 (conv3Z (cs (f i).1) (cs (f i).2.1) (cs (f i).2.2))) := by
    intro i
    have e : (1 : ℚ) / (D1 * D2 * D3) = 1 / D1 * (1 / D2) * (1 / D3) := by
      rw [one_div, one_div, one_div, one_div, mul_inv, mul_inv]
    rw [← gk_mul3, e, ofRat_mul, ofRat_mul]
    unfold dec
    ring
  simp only [h1]
  rw [← Finset.mul_sum, ← gk_red_sum]
  unfold resK
  congr 1
  exact gk_red_congr (fun m hm => (dot3F_digits f n hn hok m hm).symm)

/-! ## The comparison of two packed sums -/

/-- the positive parts of the reduced coefficients of `P - N`; the negative parts are `redP N P` -/
def redP (P N : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (Nat.add (Nat.add (Nat.add (dig P 0) (Nat.mul 343 (dig P 4))) (Nat.mul 4802 (dig N 6))) (Nat.mul 184877 (dig P 8)),
   Nat.add (Nat.add (Nat.add (dig P 1) (Nat.mul 343 (dig P 5))) (Nat.mul 4802 (dig N 7))) (Nat.mul 184877 (dig P 9)),
   Nat.add (Nat.add (Nat.add (dig P 2) (Nat.mul 14 (dig N 4))) (Nat.mul 539 (dig P 6))) (Nat.mul 12348 (dig N 8)),
   Nat.add (Nat.add (Nat.add (dig P 3) (Nat.mul 14 (dig N 5))) (Nat.mul 539 (dig P 7))) (Nat.mul 12348 (dig N 9)))

/-- `a u + b v = a u' + b v'` in the four coordinates -/
def lin4 (a b : ℕ) (u v u' v' : ℕ × ℕ × ℕ × ℕ) : Bool :=
  match u, v, u', v' with
  | (u0, u1, u2, u3), (v0, v1, v2, v3), (s0, s1, s2, s3), (t0, t1, t2, t3) =>
    and (and (and (Nat.beq (Nat.add (Nat.mul a u0) (Nat.mul b v0)) (Nat.add (Nat.mul a s0) (Nat.mul b t0)))
      (Nat.beq (Nat.add (Nat.mul a u1) (Nat.mul b v1)) (Nat.add (Nat.mul a s1) (Nat.mul b t1))))
      (Nat.beq (Nat.add (Nat.mul a u2) (Nat.mul b v2)) (Nat.add (Nat.mul a s2) (Nat.mul b t2))))
      (Nat.beq (Nat.add (Nat.mul a u3) (Nat.mul b v3)) (Nat.add (Nat.mul a s3) (Nat.mul b t3)))

/-- `a ·` (the first packed sum) `= b ·` (the second packed sum) after the reduction, and all entries are in range -/
def eqK (a : ℕ) (L : ℕ × ℕ × Bool) (b : ℕ) (R : ℕ × ℕ × Bool) : Bool :=
  match L, R with
  | (P, N, ok), (P', N', ok') => and (and ok ok') (lin4 a b (redP P N) (redP N' P') (redP N P) (redP P' N'))

theorem eqK_sound {a b : ℕ} {L R : ℕ × ℕ × Bool} (h : eqK a L b R = true) :
    L.2.2 = true ∧ R.2.2 = true ∧ ∀ k, k < 4 → (a : ℤ) * red10 (dz L) k = (b : ℤ) * red10 (dz R) k := by
  obtain ⟨P, N, ok⟩ := L
  obtain ⟨P', N', ok'⟩ := R
  simp only [eqK, lin4, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩⟩ := h
  refine ⟨h1, h2, fun k hk => ?_⟩
  have n0 : a * (dig P 0 + 343 * dig P 4 + 4802 * dig N 6 + 184877 * dig P 8) +
      b * (dig N' 0 + 343 * dig N' 4 + 4802 * dig P' 6 + 184877 * dig N' 8) =
      a * (dig N 0 + 343 * dig N 4 + 4802 * dig P 6 + 184877 * dig N 8) +
      b * (dig P' 0 + 343 * dig P' 4 + 4802 * dig N' 6 + 184877 * dig P' 8) := Nat.eq_of_beq_eq_true e0
  have n1 : a * (dig P 1 + 343 * dig P 5 + 4802 * dig N 7 + 184877 * dig P 9) +
      b * (dig N' 1 + 343 * dig N' 5 + 4802 * dig P' 7 + 184877 * dig N' 9) =
      a * (dig N 1 + 343 * dig N 5 + 4802 * dig P 7 + 184877 * dig N 9) +
      b * (dig P' 1 + 343 * dig P' 5 + 4802 * dig N' 7 + 184877 * dig P' 9) := Nat.eq_of_beq_eq_true e1
  have n2 : a * (dig P 2 + 14 * dig N 4 + 539 * dig P 6 + 12348 * dig N 8) +
      b * (dig N' 2 + 14 * dig P' 4 + 539 * dig N' 6 + 12348 * dig P' 8) =
      a * (dig N 2 + 14 * dig P 4 + 539 * dig N 6 + 12348 * dig P 8) +
      b * (dig P' 2 + 14 * dig N' 4 + 539 * dig P' 6 + 12348 * dig N' 8) := Nat.eq_of_beq_eq_true e2
  have n3 : a * (dig P 3 + 14 * dig N 5 + 539 * dig P 7 + 12348 * dig N 9) +
      b * (dig N' 3 + 14 * dig P' 5 + 539 * dig N' 7 + 12348 * dig P' 9) =
      a * (dig N 3 + 14 * dig P 5 + 539 * dig N 7 + 12348 * dig P 9) +
      b * (dig P' 3 + 14 * dig N' 5 + 539 * dig P' 7 + 12348 * dig N' 9) := Nat.eq_of_beq_eq_true e3
  have z0 := congrArg (Nat.cast (R := ℤ)) n0
  have z1 := congrArg (Nat.cast (R := ℤ)) n1
  have z2 := congrArg (Nat.cast (R := ℤ)) n2
  have z3 := congrArg (Nat.cast (R := ℤ)) n3
  push_cast at z0 z1 z2 z3
  interval_cases k <;> simp only [red10, dz] <;> linarith

theorem gk_lin {a b : ℚ} {c d : ℕ → ℤ} (h : ∀ k, k < 4 → a * (c k : ℚ) = b * (d k : ℚ)) :
    ofRat a * gk c = ofRat b * gk d := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  ext <;> simp only [gk, ofRat, mul_c0, mul_c1, mul_c2, mul_c3]
  · linear_combination h0 - 7 * h2
  · linear_combination 14 * h2
  · linear_combination 7 * h1 - 49 * h3
  · linear_combination 98 * h3

/-- **Two packed sums that compare equal have the same value.** -/
theorem eqK_resK {a b : ℕ} {L R : ℕ × ℕ × Bool} (DL DR : ℚ) (h : eqK a L b R = true)
    (hab : (a : ℚ) * DL = (b : ℚ) * DR) (ha : (a : ℚ) ≠ 0) (hDL : DL ≠ 0) :
    resK DL L = resK DR R := by
  obtain ⟨-, -, hk⟩ := eqK_sound h
  have hl : ofRat (a : ℚ) * gk (red10 (dz L)) = ofRat (b : ℚ) * gk (red10 (dz R)) :=
    gk_lin (fun k hk' => by exact_mod_cast hk k hk')
  have hDR : DR ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hab
    exact (mul_ne_zero ha hDL) hab
  have e1 : (1 : ℚ) / DL = 1 / (DL * a) * a := by field_simp
  have e2 : (1 : ℚ) / DR = 1 / (DL * a) * b := by
    field_simp
    linarith
  unfold resK
  rw [e1, e2, ofRat_mul, ofRat_mul, mul_assoc, mul_assoc, hl]

/-- a single entry as a packed sum -/
def ent (x : PN) : ℕ × ℕ × Bool := (x.1, x.2, and (okN x.1) (okN x.2))

theorem resK_ent (D : ℚ) (x : PN) (h : (ent x).2.2 = true) : resK D (ent x) = dec D x := by
  simp only [ent, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  unfold resK dec
  congr 1
  apply gk_congr
  intro m hm
  have z : ∀ k, 4 ≤ k → dz (ent x) k = 0 := by
    intro k hk
    simp only [dz, ent, dig_high h1 k hk, dig_high h2 k hk]
    simp
  interval_cases m <;> simp only [red10, z 4 (by norm_num), z 5 (by norm_num), z 6 (by norm_num), z 7 (by norm_num),
    z 8 (by norm_num), z 9 (by norm_num)] <;> simp [dz, ent, cs]

/-- the entry with the opposite sign -/
def negE (x : PN) : PN := (x.2, x.1)

theorem dec_negE (D : ℚ) (x : PN) : dec D (negE x) = -dec D x := by
  unfold dec
  have : gk (cs (negE x)) = -gk (cs x) := by
    ext <;> simp only [gk, cs, negE, neg_c0, neg_c1, neg_c2, neg_c3] <;> push_cast <;> ring
  rw [this]
  ring

/-! ## Tables -/

/-- `2^512 - 1` -/
def M512 : ℕ := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095

/-- the entry `i` of a packed row: slots of 1024 bits, the positive part in the low half -/
def lkE (row i : ℕ) : PN :=
  (Nat.land (Nat.shiftRight row (Nat.mul 1024 i)) M512,
   Nat.land (Nat.shiftRight row (Nat.add (Nat.mul 1024 i) 512)) M512)

/-- sums over two indices as one sum -/
theorem sum_fin_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → M) : ∀ m : ℕ,
    ∑ j : Fin m, ∑ k : Fin n, F (n * j + k) = ∑ l ∈ range (m * n), F l
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, Nat.succ_mul, Finset.sum_range_add, ← sum_fin_mul n F m]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun x => F (m * n + x)) n]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [Nat.mul_comm]

/-- the number of an entry, written out for the kernel -/
def decQ (D : ℚ) (x : PN) : KQ :=
  ⟨((cs x 0 : ℚ) - 7 * (cs x 2 : ℚ)) / D, 14 * (cs x 2 : ℚ) / D, (7 * (cs x 1 : ℚ) - 49 * (cs x 3 : ℚ)) / D,
    98 * (cs x 3 : ℚ) / D⟩

theorem decQ_eq (D : ℚ) (x : PN) : decQ D x = dec D x := by
  ext <;> simp only [decQ, dec, gk, ofRat, mul_c0, mul_c1, mul_c2, mul_c3] <;> ring

/-- **An identity of the tables from the comparison of its packed sum with an entry**: all factors and the
entry have the denominator `D`. -/
theorem pk_close {D : ℕ} (hD : D ≠ 0) (f : ℕ → PN × PN × PN) (n : ℕ) (hn : n ≤ 4096) (x : PN)
    (h : eqK 1 (dot3F f n) (D * D) (ent x) = true) :
    ∑ k ∈ range n, dec D (f k).1 * dec D (f k).2.1 * dec D (f k).2.2 = dec D x := by
  obtain ⟨okL, okR, -⟩ := eqK_sound h
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  rw [pk_dot3 _ _ _ f n hn okL, ← resK_ent _ x okR]
  exact eqK_resK _ _ h (by push_cast; ring) (by norm_num) (mul_ne_zero (mul_ne_zero hD' hD') hD')

/-- sums over two indices as one sum, the second index first -/
theorem sum_fin_mul' {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → M) (m : ℕ) :
    ∑ j : Fin m, ∑ k : Fin n, F (k + n * j) = ∑ l ∈ range (m * n), F l := by
  rw [← sum_fin_mul n F m]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [Nat.add_comm]

/-! ## Real values -/

/-- the real number of an element of the field -/
def evR (x : KQ) : ℝ := meanRadicalEval (toMR x)

theorem evR_mk (a b c d : ℚ) :
    evR ⟨a, b, c, d⟩ = a + b * Real.sqrt 2 + c * packingZHeight + d * Real.sqrt 2 * packingZHeight := by
  simp [evR, toMR, meanRadicalEval]

theorem evR_mul (x y : KQ) : evR (x * y) = evR x * evR y := by
  rw [evR, toMR_mul, meanRadicalEval_mul]; rfl

theorem evR_add (x y : KQ) : evR (x + y) = evR x + evR y := by
  rw [evR, toMR_add]; exact map_add meanRadicalEvalHom _ _

theorem evR_zero : evR 0 = 0 := by
  rw [evR, toMR_zero]; exact map_zero meanRadicalEvalHom

theorem evR_neg (x : KQ) : evR (-x) = -evR x := by
  rw [evR, toMR_neg]; exact map_neg meanRadicalEvalHom _

theorem evR_sub (x y : KQ) : evR (x - y) = evR x - evR y := by
  rw [evR, toMR_sub]; exact map_sub meanRadicalEvalHom _ _

theorem evR_one : evR 1 = 1 := by
  have : (1 : KQ) = ⟨1, 0, 0, 0⟩ := rfl
  rw [this, evR_mk]; simp

theorem evR_ofRat (c : ℚ) : evR (ofRat c) = c := by
  rw [ofRat, evR_mk]; simp

theorem evR_sum {ι : Type*} (s : Finset ι) (f : ι → KQ) : evR (∑ i ∈ s, f i) = ∑ i ∈ s, evR (f i) := by
  rw [evR, toMR_sum, meanRadicalEval_sum]; rfl

/-- `z = packingZHeight` and `h = packingHeight = z²` in the field -/
def zK : KQ := ⟨0, 0, 1, 0⟩
def hK : KQ := ⟨-1/7, 2/7, 0, 0⟩

theorem evR_zK : evR zK = packingZHeight := by
  rw [zK, evR_mk]; simp

theorem evR_hK : evR hK = packingHeight := by
  rw [hK, evR_mk, packingHeight]; push_cast; ring

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_real_fourier =====================
section


set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

/-- Real cosine/sine coordinates for the eight cyclic Fourier modes. -/
def meanScalarRaw (j i : Fin 8) : ℝ :=
  (![1,angularCos i,angularSin i,boundaryCos2 i,boundarySin2 i,
    boundaryCos3 i,boundarySin3 i,layerSign i] : Fin 8 → ℝ) j

def meanScalarWeight (j : Fin 8) : ℝ := if j=0 ∨ j=7 then 8 else 4

def meanScalarVector (j : Fin 8) : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (meanScalarRaw j)

def meanTangentRaw (j : Fin 8 × Fin 2) : TangentCoordinates :=
  WithLp.toLp 2 (fun ik => if ik.2=j.2 then meanScalarRaw j.1 ik.1 else 0)

theorem meanScalarRaw_gram (j k : Fin 8) :
    (∑ i : Fin 8,meanScalarRaw j i*meanScalarRaw k i)=if j=k then meanScalarWeight j else 0 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hpos : 0<√(2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hinv : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  fin_cases j <;> fin_cases k <;>
    norm_num [meanScalarRaw,meanScalarWeight,Fin.sum_univ_succ,angularCos,angularSin,
      boundaryCos2,boundarySin2,boundaryCos3,boundarySin3,layerSign,div_eq_mul_inv,hinv] <;>
    ring_nf <;> simp [hs] <;> ring

theorem meanScalarWeight_pos (j : Fin 8) : 0 < meanScalarWeight j := by
  unfold meanScalarWeight
  split_ifs <;> norm_num

theorem meanScalarVector_gram (j k : Fin 8) :
    inner ℝ (meanScalarVector j) (meanScalarVector k)=if j=k then meanScalarWeight j else 0 := by
  simpa [meanScalarVector,PiLp.inner_apply,Real.inner_apply,mul_comm] using meanScalarRaw_gram j k

theorem meanTangentRaw_gram (j k : Fin 8 × Fin 2) :
    inner ℝ (meanTangentRaw j) (meanTangentRaw k)=if j=k then meanScalarWeight j.1 else 0 := by
  rcases j with ⟨j,b⟩
  rcases k with ⟨k,c⟩
  fin_cases b <;> fin_cases c <;>
    simp [meanTangentRaw,PiLp.inner_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Real.inner_apply,mul_comm,meanScalarRaw_gram]

def meanScalarNormalized (j : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  (√(meanScalarWeight j))⁻¹ • meanScalarVector j

def meanTangentNormalized (j : Fin 8 × Fin 2) : TangentCoordinates :=
  (√(meanScalarWeight j.1))⁻¹ • meanTangentRaw j

theorem meanScalarNormalized_orthonormal : Orthonormal ℝ meanScalarNormalized := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [meanScalarNormalized,real_inner_smul_left,real_inner_smul_right,meanScalarVector_gram]
  split_ifs with h
  · subst j
    have hn := Real.sqrt_pos.mpr (meanScalarWeight_pos i)
    have hs := Real.sq_sqrt (meanScalarWeight_pos i).le
    field_simp
    nlinarith
  · ring

theorem meanTangentNormalized_orthonormal : Orthonormal ℝ meanTangentNormalized := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [meanTangentNormalized,real_inner_smul_left,real_inner_smul_right,meanTangentRaw_gram]
  split_ifs with h
  · subst j
    have hn := Real.sqrt_pos.mpr (meanScalarWeight_pos i.1)
    have hs := Real.sq_sqrt (meanScalarWeight_pos i.1).le
    field_simp
    nlinarith
  · ring

def meanScalarBasis : OrthonormalBasis (Fin 8) ℝ (EuclideanSpace ℝ (Fin 8)) :=
  let b := basisOfOrthonormalOfCardEqFinrank meanScalarNormalized_orthonormal (by simp)
  b.toOrthonormalBasis (by simpa [b] using meanScalarNormalized_orthonormal)

def meanTangentBasis : OrthonormalBasis (Fin 8 × Fin 2) ℝ TangentCoordinates :=
  let b := basisOfOrthonormalOfCardEqFinrank meanTangentNormalized_orthonormal (by simp [TangentCoordinates])
  b.toOrthonormalBasis (by simpa [b] using meanTangentNormalized_orthonormal)

theorem meanScalarBasis_apply (j : Fin 8) : meanScalarBasis j=meanScalarNormalized j := by
  simp [meanScalarBasis]

theorem meanTangentBasis_apply (j : Fin 8 × Fin 2) : meanTangentBasis j=meanTangentNormalized j := by
  simp [meanTangentBasis]

#print axioms meanTangentBasis_apply
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_radical_data =====================
section


namespace Blueprint.Thomson.Tail.Implementation

def meanBlockAData : Fin 8 → Fin 2 → Fin 2 → MeanRadical :=
![![![![(829/200),0,0,0],![0,0,0,0]],![![0,0,0,0],![(829/200),0,0,0]]],![![![(1029/200),-1,0,0],![0,0,-3,-1]],![![0,0,-3,-1],![(6403/1400),(-13/7),0,0]]],![![![(1029/200),-1,0,0],![0,0,3,1]],![![0,0,3,1],![(6403/1400),(-13/7),0,0]]],![![![(829/200),-1,0,0],![0,0,0,-1]],![![0,0,0,-1],![(3403/1400),(-11/7),0,0]]],![![![(829/200),-1,0,0],![0,0,0,1]],![![0,0,0,1],![(3403/1400),(-11/7),0,0]]],![![![(629/200),-1,0,0],![0,0,1,1]],![![0,0,1,1],![(5203/1400),(-1/7),0,0]]],![![![(629/200),-1,0,0],![0,0,-1,-1]],![![0,0,-1,-1],![(5203/1400),(-1/7),0,0]]],![![![(829/200),-2,0,0],![0,0,0,0]],![![0,0,0,0],![(10603/1400),(-6/7),0,0]]]]

def meanRadicalOne : MeanRadical := ![1,0,0,0]
def meanRadicalId (i j : Fin 4) : MeanRadical := if i=j then meanRadicalOne else 0

def meanPairAData (u v : Fin 8) : Fin 4 → Fin 4 → MeanRadical :=
  let A := meanBlockAData u
  let B := meanBlockAData v
  ![![A 0 0+B 0 0,B 0 1,A 0 1,0],
    ![B 1 0,A 0 0+B 1 1,0,A 0 1],
    ![A 1 0,0,A 1 1+B 0 0,B 0 1],
    ![0,A 1 0,B 1 0,A 1 1+B 1 1]]
end Blueprint.Thomson.Tail.Implementation

end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_basis_data =====================
section

namespace Blueprint.Thomson.Tail.Implementation
/-- the coordinates of the entries of `meanBasisData` -/
def meanBasisDataTab : List (List Q4) :=
  [[(0, (1/4), 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0)],[(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0)],[(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0)],[(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0)],[(0, (1/4), 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0)],[(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0)],[(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0)],[(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0)],[(0, (1/4), 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0)],[(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0)],[(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0)],[(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0)],[(0, (1/4), 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0)],[(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),((1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0)],[(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0)],[(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (1/4), 0, 0),(0, 0, 0, 0),((-1/2), 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0),(0, 0, 0, 0),(0, (-1/4), 0, 0)]]
noncomputable def meanBasisData : Fin 16 → Fin 16 → MeanRadical :=
  qTab2 meanBasisDataTab
/-- the coordinates of the entries of `meanBKernelData` -/
def meanBKernelDataTab : List (List Q4) :=
  [[(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0)],[(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0)],[(0, 0, 0, 0),((-1/2), (-3/4), 0, 0),((-3/2), (-1/2), 0, 0),((-1/2), (-3/4), 0, 0),(0, 0, 0, 0),((1/2), (3/4), 0, 0),((3/2), (1/2), 0, 0),((1/2), (3/4), 0, 0)],[(0, 0, 0, 0),(0, 0, (1/2), (1/4)),(0, 0, (1/2), (1/2)),(0, 0, (1/2), (1/4)),(0, 0, 0, 0),(0, 0, (-1/2), (-1/4)),(0, 0, (-1/2), (-1/2)),(0, 0, (-1/2), (-1/4))],[((3/2), (1/2), 0, 0),((1/2), (3/4), 0, 0),(0, 0, 0, 0),((-1/2), (-3/4), 0, 0),((-3/2), (-1/2), 0, 0),((-1/2), (-3/4), 0, 0),(0, 0, 0, 0),((1/2), (3/4), 0, 0)],[(0, 0, (1/2), (1/2)),(0, 0, (1/2), (1/4)),(0, 0, 0, 0),(0, 0, (-1/2), (-1/4)),(0, 0, (-1/2), (-1/2)),(0, 0, (-1/2), (-1/4)),(0, 0, 0, 0),(0, 0, (1/2), (1/4))],[(0, 0, 0, 0),(0, (-1/2), 0, 0),(0, 0, 0, 0),(0, (1/2), 0, 0),(0, 0, 0, 0),(0, (-1/2), 0, 0),(0, 0, 0, 0),(0, (1/2), 0, 0)],[(0, 0, 0, 0),(0, 0, 1, (1/2)),(0, 0, 0, 0),(0, 0, -1, (-1/2)),(0, 0, 0, 0),(0, 0, 1, (1/2)),(0, 0, 0, 0),(0, 0, -1, (-1/2))],[(0, (1/2), 0, 0),(0, 0, 0, 0),(0, (-1/2), 0, 0),(0, 0, 0, 0),(0, (1/2), 0, 0),(0, 0, 0, 0),(0, (-1/2), 0, 0),(0, 0, 0, 0)],[(0, 0, 1, (1/2)),(0, 0, 0, 0),(0, 0, -1, (-1/2)),(0, 0, 0, 0),(0, 0, 1, (1/2)),(0, 0, 0, 0),(0, 0, -1, (-1/2)),(0, 0, 0, 0)],[(0, 0, 0, 0),((1/2), (1/4), 0, 0),((-1/2), (-1/2), 0, 0),((1/2), (1/4), 0, 0),(0, 0, 0, 0),((-1/2), (-1/4), 0, 0),((1/2), (1/2), 0, 0),((-1/2), (-1/4), 0, 0)],[(0, 0, 0, 0),(0, 0, (-1/2), (-1/4)),(0, 0, (1/2), (1/2)),(0, 0, (-1/2), (-1/4)),(0, 0, 0, 0),(0, 0, (1/2), (1/4)),(0, 0, (-1/2), (-1/2)),(0, 0, (1/2), (1/4))],[((-1/2), (-1/2), 0, 0),((1/2), (1/4), 0, 0),(0, 0, 0, 0),((-1/2), (-1/4), 0, 0),((1/2), (1/2), 0, 0),((-1/2), (-1/4), 0, 0),(0, 0, 0, 0),((1/2), (1/4), 0, 0)],[(0, 0, (-1/2), (-1/2)),(0, 0, (1/2), (1/4)),(0, 0, 0, 0),(0, 0, (-1/2), (-1/4)),(0, 0, (1/2), (1/2)),(0, 0, (-1/2), (-1/4)),(0, 0, 0, 0),(0, 0, (1/2), (1/4))],[(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0),(0, 0, 0, 0)],[(0, 0, -1, -1),(0, 0, 1, 1),(0, 0, -1, -1),(0, 0, 1, 1),(0, 0, -1, -1),(0, 0, 1, 1),(0, 0, -1, -1),(0, 0, 1, 1)]]
noncomputable def meanBKernelData : Fin 16 → Fin 8 → MeanRadical :=
  qTab2 meanBKernelDataTab
noncomputable def meanUniformSlackData : Fin 8 → Fin 2 → Fin 2 → MeanRadical :=
![![![![(54726618131388819620634179722503919849046276783218479811592712698214985718501454365985404116919/3069948717092672245583654363677447646860450829194498542110706593662425145405892822873874100500),(-654112695429219861254572266743514006006641719775481140862117450180397601358720454059795656/2046632478061781497055769575784965097906967219462999028073804395774950096937261881915916067),0,0],![0,0,0,0]],![![0,0,0,0],![(6521244249846158512046039920171403067518922422713533077842088743572428637203520619/396451123032285017296175234419789855553720746296939444227185504940938803912250500),(-297397447560754130501829782808407637119072686034196680200111094134302068677856/264300748688190011530783489613193237035813830864626296151457003293959202608167),0,0]]],![![![(1525265556054412829299502291502433046617418207143786412080509725985413526702522201891696336101905532519550079595221632829923385077331519430491090951284617731953621503977/83825570314349562784275814949972065036813650124562732292572153896557739221319076241089069691504316917142604726377249135208453420624003193447801325858514962176650791500),(-5325091202123067257414116879393907048963745837745141198930261237519370745001341116982830232484882491614650119152586348923092968673170811341493314061515398793659708846/838255703143495627842758149499720650368136501245627322925721538965577392213190762410890696915043169171426047263772491352084534206240031934478013258585149621766507915),0,0],![0,0,(-10771174794943456470906964047800842169805778872573577962100519441402382786880839731114659901861350680074130537469823090737810316283568206549365975572373741548418/1072979660749366236337773042505092091132104563438973790322988090698743911562745378712702862388229968948667629148716582145694522184882810726111421774567834537315),(-783252575644791538773516167792000518082901065161376567757916269494500839844034722527680105582810490699659446564839685760161032716290536492549214738626772296682/357659886916455412112591014168364030377368187812991263440996030232914637187581792904234287462743322982889209716238860715231507394960936908703807258189278179105)]],![![0,0,(-10771174794943456470906964047800842169805778872573577962100519441402382786880839731114659901861350680074130537469823090737810316283568206549365975572373741548418/1072979660749366236337773042505092091132104563438973790322988090698743911562745378712702862388229968948667629148716582145694522184882810726111421774567834537315),(-783252575644791538773516167792000518082901065161376567757916269494500839844034722527680105582810490699659446564839685760161032716290536492549214738626772296682/357659886916455412112591014168364030377368187812991263440996030232914637187581792904234287462743322982889209716238860715231507394960936908703807258189278179105)],![(10897248135250603209854244600102121198116839584483155487888704613677693539357996684295210502006364889704424005685740395213224920635756818687902324337567400440743583253439/586778992200446939489930704649804455257695550871939126048005077275904174549233533687623487840530218419998233084640743946459173944368022354134609281009604735236555540500),(-17511541153972281475012118609223541971507963211551483148304265660847948615112751157368786283504048668433896894877680743721694727523259209498289976336146350445260771226/1955929974001489798299769015499348184192318502906463753493350257586347248497445112292078292801767394733327443615469146488197246481226741180448697603365349117455185135),0,0]]],![![![(1525265556054412829299502291502433046617418207143786412080509725985413526702522201891696336101905532519550079595221632829923385077331519430491090951284617731953621503977/83825570314349562784275814949972065036813650124562732292572153896557739221319076241089069691504316917142604726377249135208453420624003193447801325858514962176650791500),(-5325091202123067257414116879393907048963745837745141198930261237519370745001341116982830232484882491614650119152586348923092968673170811341493314061515398793659708846/838255703143495627842758149499720650368136501245627322925721538965577392213190762410890696915043169171426047263772491352084534206240031934478013258585149621766507915),0,0],![0,0,(10771174794943456470906964047800842169805778872573577962100519441402382786880839731114659901861350680074130537469823090737810316283568206549365975572373741548418/1072979660749366236337773042505092091132104563438973790322988090698743911562745378712702862388229968948667629148716582145694522184882810726111421774567834537315),(783252575644791538773516167792000518082901065161376567757916269494500839844034722527680105582810490699659446564839685760161032716290536492549214738626772296682/357659886916455412112591014168364030377368187812991263440996030232914637187581792904234287462743322982889209716238860715231507394960936908703807258189278179105)]],![![0,0,(10771174794943456470906964047800842169805778872573577962100519441402382786880839731114659901861350680074130537469823090737810316283568206549365975572373741548418/1072979660749366236337773042505092091132104563438973790322988090698743911562745378712702862388229968948667629148716582145694522184882810726111421774567834537315),(783252575644791538773516167792000518082901065161376567757916269494500839844034722527680105582810490699659446564839685760161032716290536492549214738626772296682/357659886916455412112591014168364030377368187812991263440996030232914637187581792904234287462743322982889209716238860715231507394960936908703807258189278179105)],![(10897248135250603209854244600102121198116839584483155487888704613677693539357996684295210502006364889704424005685740395213224920635756818687902324337567400440743583253439/586778992200446939489930704649804455257695550871939126048005077275904174549233533687623487840530218419998233084640743946459173944368022354134609281009604735236555540500),(-17511541153972281475012118609223541971507963211551483148304265660847948615112751157368786283504048668433896894877680743721694727523259209498289976336146350445260771226/1955929974001489798299769015499348184192318502906463753493350257586347248497445112292078292801767394733327443615469146488197246481226741180448697603365349117455185135),0,0]]],![![![(4189453711618287235924342405235093205762594557214664702952059839948965761351179708095614150997739347591603369488344744136888002046043458889667955359912864665955862229239/262692338949936257622919290609176230089905932196237743102460404749860029451667103586531074109320804033462541921521131131663939839433654277353612395669020353190578740500),(-14029925553031533059193469420701033746868771511844300797991002430358659410251681480792436247176861794641175646681083273699340746366383845901123391155883224323251942802/2626923389499362576229192906091762300899059321962377431024604047498600294516671035865310741093208040334625419215211311316639398394336542773536123956690203531905787405),0,0],![0,0,(8554285765164766849526576255152757295021272820058517023622081525206619277251197760761546888144551237663727122943811749423179231637993232507393794760841374744/11907321303321578085779466968840243626724367964737968539616031617822676205750239148843797978280983855973804304131334609709570052681966832150333993588807007003),(-69396031278919627196519715046382713639185077727368860150225854910868012463909625780236659237481375444369657079612184053266528537493048780413300664057537091162/19845535505535963476299111614733739377873946607896614232693386029704460342917065248072996630468306426623007173552224349515950087803278053583889989314678345005)]],![![0,0,(8554285765164766849526576255152757295021272820058517023622081525206619277251197760761546888144551237663727122943811749423179231637993232507393794760841374744/11907321303321578085779466968840243626724367964737968539616031617822676205750239148843797978280983855973804304131334609709570052681966832150333993588807007003),(-69396031278919627196519715046382713639185077727368860150225854910868012463909625780236659237481375444369657079612184053266528537493048780413300664057537091162/19845535505535963476299111614733739377873946607896614232693386029704460342917065248072996630468306426623007173552224349515950087803278053583889989314678345005)],![(391972595581673485271882155708605701638124665061067881926884036620326874272274432725597514030920052463790061884552178627038108598274725512727351603371208659484655222577/37527476992848036803274184372739461441415133170891106157494343535694289921666729083790153444188686290494648845931590161666277119919093468193373199381288621884368391500),(-871844898580587866168567697236822741701387196074068473809325754306066970728483499114393575943391910542628154357663128839675900880359939443992523036396642591787575786/125091589976160122677580614575798204804717110569637020524981145118980966405555763612633844813962287634982162819771967205554257066396978227311243997937628739614561305),0,0]]],![![![(4189453711618287235924342405235093205762594557214664702952059839948965761351179708095614150997739347591603369488344744136888002046043458889667955359912864665955862229239/262692338949936257622919290609176230089905932196237743102460404749860029451667103586531074109320804033462541921521131131663939839433654277353612395669020353190578740500),(-14029925553031533059193469420701033746868771511844300797991002430358659410251681480792436247176861794641175646681083273699340746366383845901123391155883224323251942802/2626923389499362576229192906091762300899059321962377431024604047498600294516671035865310741093208040334625419215211311316639398394336542773536123956690203531905787405),0,0],![0,0,(-8554285765164766849526576255152757295021272820058517023622081525206619277251197760761546888144551237663727122943811749423179231637993232507393794760841374744/11907321303321578085779466968840243626724367964737968539616031617822676205750239148843797978280983855973804304131334609709570052681966832150333993588807007003),(69396031278919627196519715046382713639185077727368860150225854910868012463909625780236659237481375444369657079612184053266528537493048780413300664057537091162/19845535505535963476299111614733739377873946607896614232693386029704460342917065248072996630468306426623007173552224349515950087803278053583889989314678345005)]],![![0,0,(-8554285765164766849526576255152757295021272820058517023622081525206619277251197760761546888144551237663727122943811749423179231637993232507393794760841374744/11907321303321578085779466968840243626724367964737968539616031617822676205750239148843797978280983855973804304131334609709570052681966832150333993588807007003),(69396031278919627196519715046382713639185077727368860150225854910868012463909625780236659237481375444369657079612184053266528537493048780413300664057537091162/19845535505535963476299111614733739377873946607896614232693386029704460342917065248072996630468306426623007173552224349515950087803278053583889989314678345005)],![(391972595581673485271882155708605701638124665061067881926884036620326874272274432725597514030920052463790061884552178627038108598274725512727351603371208659484655222577/37527476992848036803274184372739461441415133170891106157494343535694289921666729083790153444188686290494648845931590161666277119919093468193373199381288621884368391500),(-871844898580587866168567697236822741701387196074068473809325754306066970728483499114393575943391910542628154357663128839675900880359939443992523036396642591787575786/125091589976160122677580614575798204804717110569637020524981145118980966405555763612633844813962287634982162819771967205554257066396978227311243997937628739614561305),0,0]]],![![![(6264555617877849827675481687160409980548737367852006090856358038996107458245268761659744648616025208886749825099344730808437940970660189025131685941078987775870176753/490863851699779020513472703814662142249019408648924292139053374476400430740273249565047503567472153784587910698728721854991176631094739505180058225932121427065643500),(-224884873423790590030577731621822202013415006245294342211474550937514721760981599533353371734842739270980316348080725886765450538576905699042083466826634665392645566/44177746652980111846212543343319592802411746778403186292514803702876038766624592460854275321072493840612911962885584966949205896798526555466205240333890928435907915),0,0],![0,0,(220049929502076966941340277858700339832955579169731591362461339067285284903361557486021531935922129245223682622210610230405530150218749319198779888022716770349282406/44177746652980111846212543343319592802411746778403186292514803702876038766624592460854275321072493840612911962885584966949205896798526555466205240333890928435907915),(207680191228415087091032909520050661098751899142009982741855666024306424274519944055243632029301269348163318829874299873297908966486928429059301677387793513695837846/44177746652980111846212543343319592802411746778403186292514803702876038766624592460854275321072493840612911962885584966949205896798526555466205240333890928435907915)]],![![0,0,(220049929502076966941340277858700339832955579169731591362461339067285284903361557486021531935922129245223682622210610230405530150218749319198779888022716770349282406/44177746652980111846212543343319592802411746778403186292514803702876038766624592460854275321072493840612911962885584966949205896798526555466205240333890928435907915),(207680191228415087091032909520050661098751899142009982741855666024306424274519944055243632029301269348163318829874299873297908966486928429059301677387793513695837846/44177746652980111846212543343319592802411746778403186292514803702876038766624592460854275321072493840612911962885584966949205896798526555466205240333890928435907915)],![(466624607213649049936010626045190665800069151842078289100246213466395578926743209013525574234374004627994068087751164401169243083238251748372720624857519244771745401839/30924422657086078292348780340323714961688222744882230404760362592013227136637214722597992724750745688429038374019909476864444127758968588826343668233723649905135540500),(-431206382464653844510655539375405685147072410575520454798721863310359311962628215554054156981321457672068849323912336259063982480417834376165838010971898277071297926/309244226570860782923487803403237149616882227448822304047603625920132271366372147225979927247507456884290383740199094768644441277589685888263436682337236499051355405),0,0]]],![![![(6264555617877849827675481687160409980548737367852006090856358038996107458245268761659744648616025208886749825099344730808437940970660189025131685941078987775870176753/490863851699779020513472703814662142249019408648924292139053374476400430740273249565047503567472153784587910698728721854991176631094739505180058225932121427065643500),(-224884873423790590030577731621822202013415006245294342211474550937514721760981599533353371734842739270980316348080725886765450538576905699042083466826634665392645566/44177746652980111846212543343319592802411746778403186292514803702876038766624592460854275321072493840612911962885584966949205896798526555466205240333890928435907915),0,0],![0,0,(-220049929502076966941340277858700339832955579169731591362461339067285284903361557486021531935922129245223682622210610230405530150218749319198779888022716770349282406/44177746652980111846212543343319592802411746778403186292514803702876038766624592460854275321072493840612911962885584966949205896798526555466205240333890928435907915),(-207680191228415087091032909520050661098751899142009982741855666024306424274519944055243632029301269348163318829874299873297908966486928429059301677387793513695837846/44177746652980111846212543343319592802411746778403186292514803702876038766624592460854275321072493840612911962885584966949205896798526555466205240333890928435907915)]],![![0,0,(-220049929502076966941340277858700339832955579169731591362461339067285284903361557486021531935922129245223682622210610230405530150218749319198779888022716770349282406/44177746652980111846212543343319592802411746778403186292514803702876038766624592460854275321072493840612911962885584966949205896798526555466205240333890928435907915),(-207680191228415087091032909520050661098751899142009982741855666024306424274519944055243632029301269348163318829874299873297908966486928429059301677387793513695837846/44177746652980111846212543343319592802411746778403186292514803702876038766624592460854275321072493840612911962885584966949205896798526555466205240333890928435907915)],![(466624607213649049936010626045190665800069151842078289100246213466395578926743209013525574234374004627994068087751164401169243083238251748372720624857519244771745401839/30924422657086078292348780340323714961688222744882230404760362592013227136637214722597992724750745688429038374019909476864444127758968588826343668233723649905135540500),(-431206382464653844510655539375405685147072410575520454798721863310359311962628215554054156981321457672068849323912336259063982480417834376165838010971898277071297926/309244226570860782923487803403237149616882227448822304047603625920132271366372147225979927247507456884290383740199094768644441277589685888263436682337236499051355405),0,0]]],![![![(24540496061328600493075368209683508859626271849762802848755167740489673695476258586637/1388202645042691430739585805771948529099597214120175426424449892597306187520627561500),(-359878029087865853294783443028480893001435978470344991419463773847352684984327853676/41646079351280742922187574173158455872987916423605262792733496777919185625618826845),0,0],![0,0,0,0]],![![0,0,0,0],![(1142534806469611255829232899641274460917288097208583847939162428750149756980766354670800787076784757719/39305055099536417533248576842313349462519592761844483784231792559811961939019387116438436405804900500),(-2616148273256980168991552747234853496629048400945865277567905486398442783156734638924885006679228036/393050550995364175332485768423133494625195927618444837842317925598119619390193871164384364058049005),0,0]]]]
noncomputable def meanUniformSlackMinorData : Fin 8 → MeanRadical :=
![![(357761035310015667384041709286194665934629532826156369390712421653324350797140736503857083778582897618885494267702859397867177596003440409146887553057738655968914335114415252861/1217084616542912554262279457889526315951691231311201889937312847422266435489423373982882534963276104127169644166039914817673338022701523880219849964971698710274786618175250000),(-1711765433310524526410874516173142585870788167480154209657624747069206673063413236014969666623214422568768023918784770177905886800325021220464978185230655044512427374406394/67615812030161808570126636549418128663982846183955660552072935967903690860523520776826807497959783562620535787002217489870741001261195771123324998053983261681932589898625),0,0],![(11642832825747466280931505365986705168567771773622145013944518389089759590112046742002532638696581482585246816642636273004811321150307446669418727743204237370019120462733144813887258506187/26322791905175699598989126090769504413379627057978898218423925552540137291406892910408499530284682930449898516882783104963427585764642453579942479850883069166285111255424861535366750000),(-268610461515342403515256523860059456424152193932034749091191786557181801581306462078926880079055583700193342368787078517452700431605896848412287988704596803001175757789363846236359532/877426396839189986632970869692316813779320901932629940614130851751337909713563097013616651009489431014996617229426103498780919525488081785998082661696102305542837041847495384512225),0,0],![(11642832825747466280931505365986705168567771773622145013944518389089759590112046742002532638696581482585246816642636273004811321150307446669418727743204237370019120462733144813887258506187/26322791905175699598989126090769504413379627057978898218423925552540137291406892910408499530284682930449898516882783104963427585764642453579942479850883069166285111255424861535366750000),(-268610461515342403515256523860059456424152193932034749091191786557181801581306462078926880079055583700193342368787078517452700431605896848412287988704596803001175757789363846236359532/877426396839189986632970869692316813779320901932629940614130851751337909713563097013616651009489431014996617229426103498780919525488081785998082661696102305542837041847495384512225),0,0],![(9039753695432242828205212166054149165264655620036981523503867331934821756712137161071259598493949550305723319429979309634345873032872109904607284145310876727084374947193463451659898719927/36529693854021433039113081512984534200009228801792065826595293481557620203551784770127162957786011512764884344478615240773997695584065584106747418088903373002197973704013031816101750000),(-15962565135179339433620957805608141822541175970244153071085766711601445419172968389066860754469530890886003968419097805785425952141629201561639403165053150188778957436761521636531007761/91324234635053582597782703782461335500023072004480164566488233703894050508879461925317907394465028781912210861196538101934994238960163960266868545222258432505494934260032579540254375),0,0],![(9039753695432242828205212166054149165264655620036981523503867331934821756712137161071259598493949550305723319429979309634345873032872109904607284145310876727084374947193463451659898719927/36529693854021433039113081512984534200009228801792065826595293481557620203551784770127162957786011512764884344478615240773997695584065584106747418088903373002197973704013031816101750000),(-15962565135179339433620957805608141822541175970244153071085766711601445419172968389066860754469530890886003968419097805785425952141629201561639403165053150188778957436761521636531007761/91324234635053582597782703782461335500023072004480164566488233703894050508879461925317907394465028781912210861196538101934994238960163960266868545222258432505494934260032579540254375),0,0],![(154861972257373902567221529924338531858337828237560727859614462791763002897749775392138076901564411395439332314663318186971883874674413173946626170296630054371532278211993615928884263969/815635423175158310551420450612012943874082246089548196516407375007594183571651897607856004842473432547863572475395588664728963529733676396387240640746230217825447175013240196332250000),(-17777374629188846221236208478138101228803573689556321692658530283704458714509264543306437826939985938462215436449922758561697560225625958028393983543146621095715803181365693052310637522/165166173192969557886662641248932621134501654833133509794572493439037822173259509265590840980600870090942373426267606704607615114771069470268416229751111619109653052940181139757280625),0,0],![(154861972257373902567221529924338531858337828237560727859614462791763002897749775392138076901564411395439332314663318186971883874674413173946626170296630054371532278211993615928884263969/815635423175158310551420450612012943874082246089548196516407375007594183571651897607856004842473432547863572475395588664728963529733676396387240640746230217825447175013240196332250000),(-17777374629188846221236208478138101228803573689556321692658530283704458714509264543306437826939985938462215436449922758561697560225625958028393983543146621095715803181365693052310637522/165166173192969557886662641248932621134501654833133509794572493439037822173259509265590840980600870090942373426267606704607615114771069470268416229751111619109653052940181139757280625),0,0],![(2100918335549426534767429164711296370695665375020659978966370922079400033920549499518601805722729563630924736182959527968522577328408312857777274941803096191484736741242432110213131729041/3340615190983174416182296693668861421956232131885404450833328449514669211674929077586357738754037028316615156147070498560467505980998299794331438449415135249688703738556528085620250000),(-616099901534401598066132904232232616278946469026922215400551825513508612993714824999008651515775222307883437397929325046649578412683864012052745635263597259290117483490744873805815908/1670307595491587208091148346834430710978116065942702225416664224757334605837464538793178869377018514158307578073535249280233752990499149897165719224707567624844351869278264042810125),0,0]]
end Blueprint.Thomson.Tail.Implementation

end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_radical_operations =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem meanRadicalMul_comm (x y : MeanRadical) : meanRadicalMul x y=meanRadicalMul y x := by
  ext i
  fin_cases i <;> norm_num [meanRadicalMul] <;> ring

theorem meanRadicalEval_add (x y : MeanRadical) :
    meanRadicalEval (x+y)=meanRadicalEval x+meanRadicalEval y :=
  meanRadicalEvalHom.map_add x y

theorem meanRadicalEval_smul (r : ℚ) (x : MeanRadical) :
    meanRadicalEval (r • x)=(r:ℝ)*meanRadicalEval x := by
  simp [meanRadicalEval]
  ring

theorem meanRadicalEval_neg (x : MeanRadical) : meanRadicalEval (-x)= -meanRadicalEval x :=
  map_neg meanRadicalEvalHom x

end Blueprint.Thomson.Tail.Implementation
end
end
