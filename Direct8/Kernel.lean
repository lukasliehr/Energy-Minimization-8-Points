import ThomsonCompact.Target.Core


/-!
# Direct kernel check of a three-point certificate on one cell (pilot, degree 12)

Kernel code only (`Init` and the packed Taylor models of `ThomsonCompact.Packed`). The certificate on a cell
`s = s(x)`, `x ∈ [-1, 1]`, is in factor form: lower triangular matrices of polynomials `L_b(x)`, one for each Gram
block, and the Gram matrices are `W_b = L_b (I + Δ_b) L_b^T` with a correction `Δ` that is supported on the pivot
entries and is not computed: it exists and is small, by a system of linear equations with a polynomial left
witness.

The functionals are `f ↦ f(p) - f(0)` for rational points `p`. All values of the Gram polynomial come from the
values of the kernel features at the points, as in the definition of the Gram map: no coefficient tables.

Stages (each one a function below):
* `stageA`: the contact values, the coefficients of the kernel features (linear systems with a left witness) and
  the ratios of the moment kernels;
* `nuS`, `nuM`: the columns of `N_b L_b` (raw features to transformed kernel features);
* `pointS`, `pointM`: at a point, the trace part and the pivot parts of the Gram polynomial of a block;
* `stageB`: the residual `ρ` and the matrix `M` of the system of the corrections;
* `stageC`: the test `‖C(x) M(x) - I‖ ≤ q < 1`, the bound of the corrections and positive definiteness.
-/

set_option autoImplicit false

namespace Direct8
open ThomsonCompact.Packed ThomsonCompact.Target

/-! ## Scalars and fused linear combinations -/

/-- A scalar `±q · 2^-S`. -/
abbrev Sc := Bool × Nat

structure Acc where
  vp : Nat
  vn : Nat
  aa : Nat
  ss : Nat
  ee : Nat
  ok : Bool

def accStep (c : Ctx) (a : Acc) (ng : Bool) (q : Nat) (A : TM) : Acc :=
  let pv := Nat.mul A.v q
  ⟨cond ng a.vp (Nat.add a.vp pv), cond ng (Nat.add a.vn pv) a.vn, Nat.add a.aa (Nat.mul A.a q),
   Nat.add a.ss (Nat.mul q A.s), Nat.add a.ee (Nat.add (Nat.mul q A.e) (Nat.add A.s A.e)),
   a.ok && A.ok && Nat.blt q c.twoB⟩

def linGo (c : Ctx) : List Sc → List TM → Acc → Acc
  | s :: qs, A :: As, a => linGo c qs As (accStep c a s.1 s.2 A)
  | _, _, a => a

/-- One rounding for the whole sum (the steps of `smul`). -/
def linFin (c : Ctx) (a : Acc) : TM :=
  let V := Nat.add a.vp (Nat.sub c.twoK (Nat.land a.vn c.maskK))
  let p := Nat.land (Nat.add V c.biasP) c.maskK
  let am := Nat.shiftRight (Nat.land (Nat.add a.aa c.ceilAdd) c.rmask) c.S
  let s := ssum c am
  ⟨Nat.land (Nat.add (Nat.shiftRight (Nat.land p c.rmask) c.S) c.unb) c.maskK, am, s,
   Nat.add (cdiv c.S a.ee) c.m,
   a.ok && Nat.blt a.ss (Nat.pow 2 (Nat.mul 2 c.B)) && Nat.blt s c.twoB⟩

/-- `linGo` with recursors: the form that the kernel evaluates fastest (the same function, `linGoR_eq`). -/
@[implemented_by linGo]
def linGoR (c : Ctx) : List Sc → List TM → Acc → Acc :=
  @List.rec Sc (fun _ => List TM → Acc → Acc) (fun _ a => a)
    (fun s _ ih As a => @List.casesOn TM (fun _ => Acc) As a (fun A As' => ih As' (accStep c a s.1 s.2 A)))

/-- `∑ ±qᵢ 2^-S Aᵢ`; every scalar may be off by one unit `2^-S`. -/
def lin (c : Ctx) (qs : List Sc) (As : List TM) : TM := linFin c (linGoR c qs As ⟨0, 0, 0, 0, 0, true⟩)

/-! ## Rows: a list of `J` models of the context `c` as one model of a context with `J (N + 1)` slots

Linear combinations of rows are linear combinations in every block (`lin` in the large context), and the range
bound of a row is the sum of the range bounds of its blocks. -/

/-- The context of rows with `J` blocks. -/
def rowCtx (c : Ctx) (J : Nat) : Ctx := mkCtx (Nat.sub (Nat.mul J c.m) 1) c.S c.B c.W

/-- biased digits, packed magnitudes, sum of magnitudes, error, flag -/
structure RowAcc where
  x : Nat
  a : Nat
  s : Nat
  e : Nat
  ok : Bool

def packGo (c : Ctx) : List TM → RowAcc
  | [] => ⟨0, 0, 0, 0, true⟩
  | A :: As =>
    let r := packGo c As
    ⟨Nat.add (Nat.land (Nat.add A.v c.hb) c.maskK) (Nat.shiftLeft r.x c.wm), Nat.add A.a (Nat.shiftLeft r.a c.wm),
     Nat.add A.s r.s, Nat.add A.e r.e, A.ok && r.ok⟩

/-- The row of the models `As` (all of the context `c`), a model of the context `cJ = rowCtx c As.length`. -/
def packRow (c cJ : Ctx) (As : List TM) : TM :=
  let r := packGo c As
  ⟨Nat.land (Nat.add r.x (Nat.sub cJ.twoK cJ.hb)) cJ.maskK, r.a, r.s, r.e, r.ok && Nat.blt r.s cJ.twoB⟩

/-- The loop of `unpackRow`: the blocks from the bit offset `off` on. -/
def unpackGo (c : Ctx) (X A e : Nat) (ok : Bool) : Nat → Nat → List TM
  | 0, _ => []
  | n + 1, off =>
    let ab := Nat.land (Nat.shiftRight A off) c.maskWm
    let s := ssum c ab
    ⟨Nat.land (Nat.add (Nat.land (Nat.shiftRight X off) c.maskWm) (Nat.sub c.twoK c.hb)) c.maskK, ab, s, e,
     ok && Nat.blt s c.twoB⟩ :: unpackGo c X A e ok n (Nat.add off c.wm)

/-- The `J` blocks of a row as models of the context `c`; every block takes the error of the whole row. -/
def unpackRow (c cJ : Ctx) (R : TM) (J : Nat) : List TM :=
  unpackGo c (Nat.land (Nat.add R.v cJ.hb) cJ.maskK) R.a R.e R.ok J 0

/-- The row with the constant one in the block `i`. -/
def unitRow (c : Ctx) (i : Nat) : TM :=
  let v := Nat.shiftLeft c.twoS (Nat.mul c.wm i)
  ⟨v, v, c.twoS, 0, true⟩

/-- The scalar `z / d` for an integer `z`, rounded towards zero. -/
def scZ (c : Ctx) (z : Int) (d : Nat) : Sc := (decide (z < 0), Nat.div (Nat.mul z.natAbs c.twoS) d)

/-! ## Helpers on Taylor models -/

def tsub (c : Ctx) (A B : TM) : TM := add c A (neg c B)

def tone (c : Ctx) : TM := constTM c false c.twoS 0

/-- product with the magnitude bounds reset to the exact magnitudes -/
def rmul (c : Ctx) (A B : TM) : TM := refresh c (mul c A B)

/-- `∑ Aᵢ Bᵢ` -/
def tdot (c : Ctx) : List TM → List TM → TM
  | A :: As, B :: Bs => add c (mul c A B) (tdot c As Bs)
  | _, _ => zeroTM

def tsum (c : Ctx) : List TM → TM
  | [] => zeroTM
  | A :: As => add c A (tsum c As)

def powersFrom {α : Type} (mul : α → α → α) (x : α) : Nat → α → List α
  | 0, _ => []
  | n + 1, cur => cur :: powersFrom mul x n (mul cur x)

/-- `[1, x, …, x^n]` -/
def powers {α : Type} (mul : α → α → α) (one x : α) (n : Nat) : List α := powersFrom mul x (n + 1) one

/-- transpose of a rectangular list of lists (rows of equal length `n`) -/
def transp {α : Type} : Nat → List (List α) → List (List α)
  | 0, _ => []
  | n + 1, rows => (rows.map (fun r => r.take 1)).flatten :: transp n (rows.map (fun r => r.drop 1))

def tthird (c : Ctx) (A : TM) : TM := smul c false (ratMag c 1 3) 1 A

/-- sum of the range bounds -/
def rangeSum (c : Ctx) : List TM → Nat
  | [] => 0
  | A :: As => Nat.add (rangeX c A) (rangeSum c As)

def rangeMax (c : Ctx) : List TM → Nat
  | [] => 0
  | A :: As => Nat.max (rangeX c A) (rangeMax c As)

def allOk : List TM → Bool
  | [] => true
  | A :: As => A.ok && allOk As

def natMax : List Nat → Nat
  | [] => 0
  | a :: as => Nat.max a (natMax as)

/-! ## Change of the context: from scale `2^-S` to a shorter scale -/

/-- Coefficient `k` of `A` (context `c`), as a pair of its positive and its negative part. -/
def coefPN (c : Ctx) (X : Nat) (k : Nat) : Nat × Nat :=
  let d := Nat.land (Nat.shiftRight X (Nat.mul c.W k)) c.maskW
  (Nat.sub d c.hW, Nat.sub c.hW d)

/-- The loop of `conv`: coefficients `k < n` rounded down to `sh` bits less, packed with the slot width `W2`. -/
def convGo (c : Ctx) (W2 sh X : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let r := convGo c W2 sh X n
    let pn := coefPN c X n
    (Nat.add r.1 (Nat.shiftLeft (Nat.shiftRight pn.1 sh) (Nat.mul W2 n)),
     Nat.add r.2 (Nat.shiftLeft (cdiv sh pn.2) (Nat.mul W2 n)))

/-- The model `A` of the context `c` as a model of the context `c2` (same order, `c2.S ≤ c.S`). -/
def conv (c c2 : Ctx) (A : TM) : TM :=
  let sh := Nat.sub c.S c2.S
  let X := Nat.land (Nat.add A.v c.hb) c.maskK
  let r := convGo c c2.W sh X c.m
  let T := ofPQ c2 r.1 r.2 (Nat.add (cdiv sh A.e) c.m)
  ⟨T.v, T.a, T.s, T.e, T.ok && A.ok && Nat.beq c.m c2.m && Nat.ble c2.S c.S⟩

/-! ## Raw features -/

/-- Values at one point of the building blocks of the raw features. -/
structure Pt (α : Type) where
  one : α
  a1 : List α
  a2 : List α
  a3 : List α
  b1 : List α
  b2 : List α
  b3 : List α
  dl : α
  p0 : α
  pm : α
  q0 : α
  qm : α

/-- A raw feature: `kind` 0 invariant `σ^i e₂^j e₃^k`, 1 sign `δ σ^i e₂^j e₃^k`, 2 standard `P`, 3 standard `Q`,
4 parity `X₀^i Z^j W^k`, 5 odd parity `(X₁ - X₂) X₀^i Z^j W^k`. -/
structure Ft where
  kind : Nat
  i : Nat
  j : Nat
  k : Nat
deriving DecidableEq

def evalFt {α : Type} (mul : α → α → α) (pt : Pt α) (comp : Bool) (f : Ft) : α :=
  match f.kind with
  | 0 => mul (mul (pt.a1.getD f.i pt.one) (pt.a2.getD f.j pt.one)) (pt.a3.getD f.k pt.one)
  | 1 => mul pt.dl (mul (mul (pt.a1.getD f.i pt.one) (pt.a2.getD f.j pt.one)) (pt.a3.getD f.k pt.one))
  | 2 => mul (cond comp pt.pm pt.p0) (mul (mul (pt.a1.getD f.i pt.one) (pt.a2.getD f.j pt.one)) (pt.a3.getD f.k pt.one))
  | 3 => mul (cond comp pt.qm pt.q0) (mul (mul (pt.a1.getD f.i pt.one) (pt.a2.getD f.j pt.one)) (pt.a3.getD f.k pt.one))
  | 4 => mul (mul (pt.b1.getD f.i pt.one) (pt.b2.getD f.j pt.one)) (pt.b3.getD f.k pt.one)
  | _ => mul pt.pm (mul (mul (pt.b1.getD f.i pt.one) (pt.b2.getD f.j pt.one)) (pt.b3.getD f.k pt.one))

/-- The point `(Y₀, Y₁, Y₂) / 24` with integers; the values carry the denominators of `ftDen`. -/
def ptZ (Y0 Y1 Y2 : Int) : Pt Int :=
  let s1 := Y0 + Y1 + Y2
  let t0 := 3 * Y0 - s1
  let t1 := 3 * Y1 - s1
  let t2 := 3 * Y2 - s1
  { one := 1
    a1 := powers Int.mul 1 s1 6
    a2 := powers Int.mul 1 (Y0 * Y1 + Y0 * Y2 + Y1 * Y2) 3
    a3 := powers Int.mul 1 (Y0 * Y1 * Y2) 2
    b1 := powers Int.mul 1 Y0 6
    b2 := powers Int.mul 1 (Y1 + Y2) 6
    b3 := powers Int.mul 1 (Y1 * Y2) 3
    dl := (Y0 - Y1) * (Y0 - Y2) * (Y1 - Y2)
    p0 := t0
    pm := Y1 - Y2
    q0 := 3 * (t0 * t0) - (t0 * t0 + t1 * t1 + t2 * t2)
    qm := (Y1 - Y2) * (3 * Y1 + 3 * Y2 - 2 * s1) }

/-- The denominator of the value of a raw feature at a point `Y / 24`. -/
def ftDen (comp : Bool) (f : Ft) : Nat :=
  match f.kind with
  | 0 => Nat.pow 24 (f.i + 2 * f.j + 3 * f.k)
  | 1 => Nat.pow 24 (3 + f.i + 2 * f.j + 3 * f.k)
  | 2 => Nat.mul (cond comp 24 72) (Nat.pow 24 (f.i + 2 * f.j + 3 * f.k))
  | 3 => Nat.mul (cond comp 1728 15552) (Nat.pow 24 (f.i + 2 * f.j + 3 * f.k))
  | 4 => Nat.pow 24 (f.i + f.j + 2 * f.k)
  | _ => Nat.pow 24 (1 + f.i + f.j + 2 * f.k)

/-- The values of a list of raw features at an integer point, as scalars. -/
def ftScalars (c : Ctx) (pt : Pt Int) (comp : Bool) : List Ft → List Sc
  | [] => []
  | f :: fs => scZ c (evalFt Int.mul pt comp f) (ftDen comp f) :: ftScalars c pt comp fs

/-- The point with Taylor models `y₀, y₁, y₂`. -/
def ptT (c : Ctx) (y0 y1 y2 : TM) : Pt TM :=
  let s1 := refresh c (add c (add c y0 y1) y2)
  let th := tthird c s1
  let p0 := refresh c (tsub c y0 th)
  let p1 := refresh c (tsub c y1 th)
  let p2 := refresh c (tsub c y2 th)
  let pm := refresh c (tsub c y1 y2)
  let sq := add c (add c (rmul c p0 p0) (rmul c p1 p1)) (rmul c p2 p2)
  { one := tone c
    a1 := powers (rmul c) (tone c) s1 6
    a2 := powers (rmul c) (tone c) (add c (add c (rmul c y0 y1) (rmul c y0 y2)) (rmul c y1 y2)) 3
    a3 := powers (rmul c) (tone c) (rmul c (rmul c y0 y1) y2) 2
    b1 := powers (rmul c) (tone c) y0 6
    b2 := powers (rmul c) (tone c) (add c y1 y2) 6
    b3 := powers (rmul c) (tone c) (rmul c y1 y2) 3
    dl := rmul c (rmul c (tsub c y0 y1) (tsub c y0 y2)) pm
    p0 := p0
    pm := pm
    q0 := refresh c (tsub c (rmul c p0 p0) (tthird c sq))
    qm := rmul c pm (add c p1 p2) }

def ftTMs (c : Ctx) (pt : Pt TM) (comp : Bool) : List Ft → List TM
  | [] => []
  | f :: fs => evalFt (rmul c) pt comp f :: ftTMs c pt comp fs

/-! ## Stage A: contact values, coefficients of the kernel features, moment ratios -/

/-- The contacts `[a, 2a - 1, -a + (1 - a)/√2, -a - (1 - a)/√2]`. -/
def contactTMs (c : Ctx) (IR2 A : TM) : List TM :=
  let w := mul c IR2 (oneSub c A)
  [refresh c A, refresh c (addC c true c.twoS 0 (add c A A)), refresh c (add c (neg c A) w), refresh c (neg c (add c A w))]

/-- A contact family: the pivot features, the rows `(l₀, l₁, l₂, component)` and the left witness `U`. -/
structure Fam where
  piv : List Ft
  rows : List (Nat × Nat × Nat × Bool)
  U : List (List TM)

def contactPt (c : Ctx) (cts : List TM) (r : Nat × Nat × Nat × Bool) : Pt TM :=
  ptT c (cts.getD r.1 zeroTM) (cts.getD r.2.1 zeroTM) (cts.getD r.2.2.1 zeroTM)

def contactPts (c : Ctx) (cts : List TM) : List (Nat × Nat × Nat × Bool) → List (Pt TM)
  | [] => []
  | r :: rs => contactPt c cts r :: contactPts c cts rs

/-- The values of one feature at the rows of a family. -/
def famColumn (c : Ctx) (f : Ft) : List (Pt TM) → List (Nat × Nat × Nat × Bool) → List TM
  | pt :: pts, r :: rs => evalFt (rmul c) pt r.2.2.2 f :: famColumn c f pts rs
  | _, _ => []

def famColumns (c : Ctx) (pts : List (Pt TM)) (rows : List (Nat × Nat × Nat × Bool)) : List Ft → List (List TM)
  | [] => []
  | f :: fs => famColumn c f pts rows :: famColumns c pts rows fs

/-- `U · y` for a column `y`. -/
def matVec (c : Ctx) : List (List TM) → List TM → List TM
  | [], _ => []
  | u :: us, y => refresh c (tdot c u y) :: matVec c us y

/-- Row `i` of `U V - I`, for the columns of `V`. -/
def errRow (c : Ctx) (u : List TM) (i : Nat) : List (List TM) → Nat → List TM
  | [], _ => []
  | col :: cols, j =>
    (cond (Nat.beq i j) (addC c true c.twoS 0 (tdot c u col)) (tdot c u col)) :: errRow c u i cols (j + 1)

/-- The maximum of the row sums of the range bounds of `U V - I`, and the conjunction of the `ok` flags. -/
def errNorm (c : Ctx) (cols : List (List TM)) : List (List TM) → Nat → Nat × Bool
  | [], _ => (0, true)
  | u :: us, i =>
    let row := errRow c u i cols 0
    let r := errNorm c cols us (i + 1)
    (Nat.max (rangeSum c row) r.1, allOk row && r.2)

def widenAll (δ : Nat) : List TM → List TM
  | [] => []
  | A :: As => widen A δ :: widenAll δ As

/-- The coefficients of the free features of a block in its family: for every free feature the list over the
pivots. `qn` is the bound of `‖U V - I‖` in units `2^-S`. -/
def coefs (c : Ctx) (pts : List (Pt TM)) (fam : Fam) (qn : Nat) : List Ft → List (List TM)
  | [] => []
  | f :: fs =>
    let ct := matVec c fam.U (famColumn c f pts fam.rows)
    let δ := Nat.div (Nat.add (Nat.mul qn (rangeMax c ct)) (Nat.sub (Nat.sub c.twoS qn) 1)) (Nat.sub c.twoS qn)
    widenAll δ ct :: coefs c pts fam qn fs

/-- Result of a family: the bound `qn` with its flag, and the contact points. -/
def famPrep (c : Ctx) (cts : List TM) (fam : Fam) : List (Pt TM) × Nat × Bool :=
  let pts := contactPts c cts fam.rows
  let cols := famColumns c pts fam.rows fam.piv
  let e := errNorm c cols fam.U 0
  (pts, e.1, e.2 && Nat.blt (Nat.mul 2 e.1) c.twoS)

/-! ### The moment kernels -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- `∑_{j ≤ k even} (k choose j) (-1)^(j/2) c^(k-j) d^j a^((k-j-k%2)/2)` with tables of powers. -/
def momentRGo (c : Ctx) (k : Nat) (cp dp ap : List TM) : Nat → List Sc × List TM
  | 0 => ([], [])
  | j + 1 =>
    let r := momentRGo c k cp dp ap j
    cond (Nat.beq (j % 2) 0 && Nat.ble j k)
      ((Nat.beq ((j / 2) % 2) 1, Nat.mul (choose k j) c.twoS) :: r.1,
       rmul c (rmul c (cp.getD (k - j) zeroTM) (dp.getD j zeroTM)) (ap.getD ((k - j - k % 2) / 2) zeroTM) :: r.2)
      r

def momentR (c : Ctx) (k : Nat) (cp dp ap : List TM) : TM :=
  let r := momentRGo c k cp dp ap (k + 1)
  refresh c (lin c r.1 r.2)

/-- `momentP k i` for `i ≤ n`, from the tables of powers of the contacts. -/
def momentPs (c : Ctx) (k : Nat) (ap : List TM) (pA pB pC pD : List TM) (r1 r2 r3 : TM) : Nat → List TM
  | 0 => []
  | n + 1 =>
    momentPs c k ap pA pB pC pD r1 r2 r3 n ++
    [cond (Nat.beq k 0)
      (addC c false c.twoS 0 (lin c [(false, Nat.mul 2 c.twoS), (false, c.twoS), (false, Nat.mul 2 c.twoS), (false, Nat.mul 2 c.twoS)]
        [pA.getD n zeroTM, pB.getD n zeroTM, pC.getD n zeroTM, pD.getD n zeroTM]))
      (lin c [(false, Nat.mul (Nat.pow 2 k) c.twoS), (false, Nat.mul 2 c.twoS), (false, Nat.mul 2 c.twoS), (false, Nat.mul 2 c.twoS)]
        [rmul c (ap.getD (k / 2) zeroTM) (pB.getD n zeroTM), rmul c (pA.getD n zeroTM) r1,
         rmul c (pC.getD n zeroTM) r2, rmul c (pD.getD n zeroTM) r3])]

/-- The ratios `-P_f / P_p` for the free rows `f ≠ p` (ascending), with the witness `R ≈ 1 / P_p`. -/
def ratiosGo (c : Ctx) (p : Nat) (Rinv : TM) : List TM → Nat → List TM
  | [], _ => []
  | P :: Ps, i => cond (Nat.beq i p) (ratiosGo c p Rinv Ps (i + 1)) (refresh c (neg c (mul c P Rinv)) :: ratiosGo c p Rinv Ps (i + 1))

def momentRatios (c : Ctx) (d : Nat) (IR2 A : TM) (cts : List TM) (piv : List Nat) (Rw : List TM) : Nat → List (List TM)
  | 0 => []
  | kk + 1 =>
    let k := kk
    let ap := powers (rmul c) (tone c) A d
    let pA := powers (rmul c) (tone c) (cts.getD 0 zeroTM) d
    let pB := powers (rmul c) (tone c) (cts.getD 1 zeroTM) d
    let pC := powers (rmul c) (tone c) (cts.getD 2 zeroTM) d
    let pD := powers (rmul c) (tone c) (cts.getD 3 zeroTM) d
    let ir := powers (rmul c) (tone c) IR2 d
    let onep := powers (rmul c) (tone c) (tone c) d
    let cC := powers (rmul c) (tone c) (neg c (addC c false c.twoS 0 IR2)) d
    let cD := powers (rmul c) (tone c) (addC c true c.twoS 0 IR2) d
    let Ps := momentPs c k ap pA pB pC pD (momentR c k onep onep ap) (momentR c k cC ir ap) (momentR c k cD ir ap) (d - k + 1)
    let p := piv.getD k 0
    momentRatios c d IR2 A cts piv Rw kk ++ [ratiosGo c p (recip c (Ps.getD p zeroTM) (Rw.getD k zeroTM)) Ps 0]

/-! ## The columns of `N L` -/

/-- Scalar block: column `k` of `L` (entries `i ≥ k`) and the coefficients `c[i][v]` of the features `i ≥ k`:
the entries of the column of `N L` at the pivot features, `-∑ᵢ L[i][k] c[i][v]`. -/
def nuPiv (c : Ctx) (Lk : List TM) (cf : List (List TM)) : Nat → Nat → List TM
  | 0, _ => []
  | n + 1, v => refresh c (neg c (tdot c Lk (cf.map (fun row => row.getD v zeroTM)))) :: nuPiv c Lk cf n (v + 1)

/-- All columns `k`: the list `L[k..][k] ++ pivot entries`. `Lc` are the columns of `L`, column `k` from the
row `k` on. -/
def nuS (c : Ctx) (np : Nat) : List (List TM) → List (List TM) → List (List TM)
  | [], _ => []
  | Lk :: Ls, cf => (Lk ++ nuPiv c Lk cf np 0) :: nuS c np Ls (cf.drop 1)

/-- Moment block: the pivot entry is `∑ᵢ L[i][k] ratioᵢ`. -/
def nuM (c : Ctx) : List (List TM) → List TM → List (List TM)
  | [], _ => []
  | Lk :: Ls, rt => (Lk ++ [refresh c (tdot c Lk rt)]) :: nuM c Ls (rt.drop 1)

def padCols : List (List TM) → Nat → List (List TM)
  | [], _ => []
  | col :: cols, k => (List.replicate k zeroTM ++ col) :: padCols cols (k + 1)

/-! ## The Gram polynomial at a point -/

/-- The rows of `N L`: for every raw feature (the free ones, then the pivots) the row over the columns `k`. -/
def rowsOf (c cJ : Ctx) (nraw : Nat) (nu : List (List TM)) : List TM :=
  (transp nraw (padCols nu 0)).map (packRow c cJ)

/-- `φ_k = ∑_m scalar_m ν_k[m]` for all columns `k` at once: one linear combination of rows. -/
def phiRow (c cJ : Ctx) (n : Nat) (sc : List Sc) (rows : List TM) : List TM :=
  (unpackRow c cJ (lin cJ sc rows) n).map (refresh c)

def prodsAt (c : Ctx) (ph : List TM) : List (Nat × Nat) → List TM
  | [] => []
  | ij :: r => mul c (ph.getD ij.1 zeroTM) (ph.getD ij.2 zeroTM) :: prodsAt c ph r


/-- A scalar block of the certificate. -/
structure SBlock where
  wk : Nat
  third : Bool
  free : List Ft
  piv : List Ft
  pivots : List (Nat × Nat)
  n : Nat
  cJ : Ctx
  rows : List TM

/-- The weight of a block at the point `Y / 24`, over 6: numerator and denominator. -/
def weightZ (wk : Nat) (Y0 Y1 Y2 : Int) : Int × Nat :=
  match wk with
  | 0 => (1, 6)
  | 1 => (576 - Y0 * Y0, 3456)
  | _ => (13824 + 2 * (Y0 * Y1 * Y2) - 24 * (Y0 * Y0 + Y1 * Y1 + Y2 * Y2), 82944)

/-- One permuted point of a scalar block: the weight scalars (component 0 and 1), the sums of squares of the
`φ` and the products at the pivots, for both components. -/
def permS (c : Ctx) (B : SBlock) (Y0 Y1 Y2 : Int) : List Sc × List TM × List (List TM) :=
  let pt := ptZ Y0 Y1 Y2
  let w := weightZ B.wk Y0 Y1 Y2
  let ph0 := phiRow c B.cJ B.n (ftScalars c pt false B.free ++ ftScalars c pt false B.piv) B.rows
  cond B.third
    (let ph1 := phiRow c B.cJ B.n (ftScalars c pt true B.free ++ ftScalars c pt true B.piv) B.rows
     ([scZ c w.1 w.2, scZ c w.1 (Nat.mul 3 w.2)], [tdot c ph0 ph0, tdot c ph1 ph1],
      [prodsAt c ph0 B.pivots, prodsAt c ph1 B.pivots]))
    ([scZ c w.1 w.2], [tdot c ph0 ph0], [prodsAt c ph0 B.pivots])

def perms3 (Y0 Y1 Y2 : Int) : List (Int × Int × Int) :=
  [(Y0, Y1, Y2), (Y0, Y2, Y1), (Y1, Y0, Y2), (Y1, Y2, Y0), (Y2, Y0, Y1), (Y2, Y1, Y0)]

/-- Accumulate over the permutations: scalars, trace terms and pivot terms (one list for each term). -/
def permsS (c : Ctx) (B : SBlock) : List (Int × Int × Int) → List Sc × List TM × List (List TM)
  | [] => ([], [], [])
  | y :: ys =>
    let a := permS c B y.1 y.2.1 y.2.2
    let r := permsS c B ys
    (a.1 ++ r.1, a.2.1 ++ r.2.1, a.2.2 ++ r.2.2)

/-- The pivot multiplicity: 2 off the diagonal. -/
def dblSc (s : Sc) (ij : Nat × Nat) : Sc := (s.1, cond (Nat.beq ij.1 ij.2) s.2 (Nat.mul 2 s.2))

def pivLins (c : Ctx) (sc : List Sc) : List (Nat × Nat) → List (List TM) → List TM
  | ij :: r, col :: cols => lin c (sc.map (fun s => dblSc s ij)) col :: pivLins c sc r cols
  | _, _ => []

/-- A scalar block at the point `Y / 24`: the trace part and the pivot parts of the Gram polynomial. -/
def pointS (c : Ctx) (B : SBlock) (Y0 Y1 Y2 : Int) : TM × List TM :=
  let r := permsS c B (perms3 Y0 Y1 Y2)
  (lin c r.1 r.2.1, pivLins c r.1 B.pivots (transp B.pivots.length r.2.2))

/-- A moment block of the certificate: `k`, the pivot row, the pivot entries, the columns of `N L`
(free rows ascending from the diagonal on, then the pivot row). -/
structure MBlock where
  k : Nat
  m : Nat
  p : Nat
  pivots : List (Nat × Nat)
  n : Nat
  cJ : Ctx
  rows : List TM

/-- `[u^r]` for the free rows `r ≠ p`, `r < m`, and `u^p`, as scalars; `u = U / 24`. -/
def monoSc (c : Ctx) (U : Int) (p : Nat) : Nat → List Sc
  | 0 => []
  | n + 1 => monoSc c U p n ++ cond (Nat.beq n p) [] [scZ c (Int.pow U n) (Nat.pow 24 n)]

def phiM (c : Ctx) (B : MBlock) (U : Int) : List TM :=
  phiRow c B.cJ B.n (monoSc c U B.p B.m ++ [scZ c (Int.pow U B.p) (Nat.pow 24 B.p)]) B.rows

/-- `kernelQPoly k` at the point `Y / 24`: numerators with the denominator `576^k`. -/
def qvalsZ (Y0 Y1 Y2 : Int) : Nat → List Int
  | 0 => [1]
  | 1 => [1, 24 * Y2 - Y0 * Y1]
  | n + 2 =>
    let r := qvalsZ Y0 Y1 Y2 (n + 1)
    let qb := 24 * Y2 - Y0 * Y1
    let aa := (576 - Y0 * Y0) * (576 - Y1 * Y1)
    r ++ [2 * qb * r.getD (n + 1) 0 - aa * r.getD n 0]

def mprods (c : Ctx) (pu pv : List TM) : List (Nat × Nat) → List TM
  | [] => []
  | ij :: r =>
    cond (Nat.beq ij.1 ij.2) (mul c (pu.getD ij.1 zeroTM) (pv.getD ij.1 zeroTM))
      (add c (mul c (pu.getD ij.1 zeroTM) (pv.getD ij.2 zeroTM)) (mul c (pu.getD ij.2 zeroTM) (pv.getD ij.1 zeroTM)))
      :: mprods c pu pv r

/-- The terms of one base point `(y, weight)` of a moment block over the six permutations: `(u, v) = (y₀, y₁)`
of the permuted point, with the factor `weight · Q_k / 6`. `tab` gives `φ(u)` for the coordinates. -/
def mtermsGo (c : Ctx) (B : MBlock) (wt : Nat) (tab : Int → List TM) : List (Int × Int × Int) → List Sc × List TM × List (List TM)
  | [] => ([], [], [])
  | y :: ys =>
    let r := mtermsGo c B wt tab ys
    let q := (qvalsZ y.1 y.2.1 y.2.2 B.k).getD B.k 0
    let pu := tab y.1
    let pv := tab y.2.1
    (scZ c (q * wt) (Nat.mul 6 (Nat.pow 576 B.k)) :: r.1, tdot c pu pv :: r.2.1, mprods c pu pv B.pivots :: r.2.2)

/-- A moment block at the point `Y / 24`. The constant `1/7` of `kernelRPoly 0` is the same at all points and
drops out of the differences. -/
def pointM (c : Ctx) (B : MBlock) (Y0 Y1 Y2 : Int) : TM × List TM :=
  let f0 := phiM c B Y0
  let f1 := phiM c B Y1
  let f2 := phiM c B Y2
  let fone := phiM c B 24
  let tab := fun (u : Int) => cond (decide (u = Y0)) f0 (cond (decide (u = Y1)) f1 (cond (decide (u = Y2)) f2 fone))
  let t0 := mtermsGo c B 6 tab (perms3 Y0 Y1 Y2)
  let t1 := mtermsGo c B 1 tab (perms3 Y0 Y0 24)
  let t2 := mtermsGo c B 1 tab (perms3 Y1 Y1 24)
  let t3 := mtermsGo c B 1 tab (perms3 Y2 Y2 24)
  let sc := t0.1 ++ t1.1 ++ t2.1 ++ t3.1
  (lin c sc (t0.2.1 ++ t1.2.1 ++ t2.2.1 ++ t3.2.1),
   pivLinsM c sc B.pivots (transp B.pivots.length (t0.2.2 ++ t1.2.2 ++ t2.2.2 ++ t3.2.2)))
where
  pivLinsM (c : Ctx) (sc : List Sc) : List (Nat × Nat) → List (List TM) → List TM
    | _ :: r, col :: cols => lin c sc col :: pivLinsM c sc r cols
    | _, _ => []

/-! ## Stage B: the residual and the matrix of the system -/

/-- All blocks at one point: the sum of the trace parts and the concatenation of the pivot parts. -/
def pointAll (c : Ctx) (Ms : List MBlock) (Ss : List SBlock) (Y0 Y1 Y2 : Int) : TM × List TM :=
  let a := Ms.map (fun B => pointM c B Y0 Y1 Y2)
  let b := Ss.map (fun B => pointS c B Y0 Y1 Y2)
  (tsum c (a.map (·.1) ++ b.map (·.1)), (a.map (·.2) ++ b.map (·.2)).flatten)

/-- `(1/3) ∑_{j ≥ 1} h_j (Y₀^j + Y₁^j + Y₂^j) / 24^j` -/
def targetAt (c : Ctx) (hs : List TM) (Y0 Y1 Y2 : Int) : TM :=
  lin c (go 1 hs) hs
where
  go (j : Nat) : List TM → List Sc
    | [] => []
    | _ :: r => scZ c (Int.pow Y0 j + Int.pow Y1 j + Int.pow Y2 j) (Nat.mul 3 (Nat.pow 24 j)) :: go (j + 1) r

def subList (c : Ctx) : List TM → List TM → List TM
  | A :: As, B :: Bs => tsub c A B :: subList c As Bs
  | _, _ => []

/-- For every point: `ρ_p` and the row `M[p][·]` (differences to the origin). -/
def stageB (c : Ctx) (Ms : List MBlock) (Ss : List SBlock) (hs : List TM) (pts : List (Int × Int × Int)) :
    List (TM × List TM) :=
  let o := pointAll c Ms Ss 0 0 0
  pts.map (fun y =>
    let g := pointAll c Ms Ss y.1 y.2.1 y.2.2
    (refresh c (tsub c (targetAt c hs y.1 y.2.1 y.2.2) (tsub c g.1 o.1)), (subList c g.2 o.2).map (refresh c)))

/-! ## Stage C: the system of the corrections -/

/-- `[x^k A]` for `k = 0 … n - 1`. -/
def xpows (c : Ctx) (X A : TM) : Nat → List TM
  | 0 => []
  | n + 1 => A :: xpows c X (mul c A X) n

/-- unpack `n` scalars of `w` bits (lowest bit: sign) from one number -/
def unpackSc (w : Nat) (x : Nat) : Nat → List Sc
  | 0 => []
  | n + 1 =>
    (Nat.beq (Nat.land x 1) 1, Nat.shiftRight (Nat.land x (Nat.sub (Nat.shiftLeft 1 w) 1)) 1) ::
      unpackSc w (Nat.shiftRight x w) n

/-- All rows of the test. `rows` are the rows of the stacked and scaled matrix `[x^k M D]` (contexts `c`,
`cJ`), `rhoCol` the stacked right-hand side. Row `i`: the range bound of `∑ C[i][·] rows - unitRow i`, which is
the sum of the range bounds of its blocks, and the range bound of `∑ C[i][·] ρx[·]`. -/
def testRows (c cJ : Ctx) (rows : List TM) (rhoCol : List TM) : List (List Sc) → Nat → Nat × Nat × Bool
  | ci :: cs, i =>
    let t := lin cJ ((true, c.twoS) :: ci) (unitRow c i :: rows)
    let e := lin c ci rhoCol
    let r := testRows c cJ rows rhoCol cs (i + 1)
    (Nat.max (rangeX cJ t) r.1, Nat.max (rangeX c e) r.2.1, t.ok && e.ok && r.2.2)
  | _, _ => (0, 0, true)

/-- the entries of a row of `M` scaled by `2^-e_j` -/
def scaleRow (c : Ctx) : List TM → List Nat → List TM
  | A :: As, e :: es => smul c false (Nat.shiftRight c.twoS e) 0 A :: scaleRow c As es
  | _, _ => []

/-- `[row, x row, …]` (`n` rows), packed -/
def stackRows (c cJ : Ctx) (X : TM) (row : List TM) : Nat → List TM
  | 0 => []
  | n + 1 => packRow c cJ row :: stackRows c cJ X (row.map (mul c X)) n

/-- the rows of the stacked matrix in the order of the witness: the power of `x` first, then the point -/
def allRows (c cJ : Ctx) (X : TM) (es : List Nat) (nC : Nat) (M : List (List TM)) : List TM :=
  (transp nC (M.map (fun row => stackRows c cJ X (scaleRow c row es) nC))).flatten

/-- `col ++ x col ++ … ` with `n` blocks -/
def stack (c : Ctx) (X : TM) (col : List TM) : Nat → List TM
  | 0 => []
  | n + 1 => col ++ stack c X (col.map (mul c X)) n

/-- The positivity of the diagonal of `L`: for every column (from the diagonal on) the head is a polynomial with
a positive constant coefficient that dominates the rest. -/
def diagPos (c : Ctx) : List (List TM) → Bool
  | [] => true
  | col :: cols =>
    (match col with
     | [] => false
     | D :: _ =>
       let k := coef0 c D
       D.ok && !k.1 && Nat.blt (rangeX c (addC c true k.2 0 D)) k.2) && diagPos c cols

/-! ## The certificate and the check -/

structure SSpec where
  wk : Nat
  third : Bool
  free : List Ft
  piv : List Ft
  fam : Nat
  pivots : List (Nat × Nat)
  L : List (List TM)

structure MSpec where
  pivots : List (Nat × Nat)
  L : List (List TM)

structure Cert where
  r2 : Nat
  fams : List Fam
  rw : List TM
  mpiv : List Nat
  ms : List MSpec
  ss : List SSpec
  pts : List (Int × Int × Int)
  es : List Nat
  cw : Nat
  nC : Nat
  C : List (List Nat)

def mblocks (c : Ctx) (d : Nat) (mpiv : List Nat) : List MSpec → List (List TM) → Nat → List MBlock
  | S :: Ss, rt :: rts, k =>
    ⟨k, d - k + 1, mpiv.getD k 0, S.pivots, d - k, rowCtx c (d - k),
     rowsOf c (rowCtx c (d - k)) (d - k + 1) (nuM c S.L rt)⟩ :: mblocks c d mpiv Ss rts (k + 1)
  | _, _, _ => []

def sblocks (c : Ctx) (fams : List Fam) (fp : List (List (Pt TM) × Nat × Bool)) : List SSpec → List SBlock
  | [] => []
  | S :: Ss =>
    let f := fams.getD S.fam ⟨[], [], []⟩
    let pr := fp.getD S.fam ([], 0, false)
    ⟨S.wk, S.third, S.free, S.piv, S.pivots, S.free.length, rowCtx c S.free.length,
     rowsOf c (rowCtx c S.free.length) (S.free.length + S.piv.length)
       (nuS c S.piv.length S.L (coefs c pr.1 f pr.2.1 S.free))⟩ :: sblocks c fams fp Ss

def famsOk : List (List (Pt TM) × Nat × Bool) → Bool
  | [] => true
  | x :: xs => x.2.2 && famsOk xs

def unpackRows (w n : Nat) : List (List Nat) → List (List Sc)
  | [] => []
  | r :: rs => (r.map (fun x => unpackSc w x n)).flatten :: unpackRows w n rs

/-- The data of stage A and the blocks of the certificate. -/
def prepare (c2 : Ctx) (A2 : TM) (cert : Cert) : List MBlock × List SBlock × Bool :=
  let IR2 := ir2TM c2 cert.r2
  let cts := contactTMs c2 IR2 A2
  let fp := cert.fams.map (famPrep c2 cts)
  let rts := momentRatios c2 6 IR2 A2 cts cert.mpiv cert.rw 6
  (mblocks c2 6 cert.mpiv cert.ms rts 0, sblocks c2 cert.fams fp cert.ss,
   famsOk fp && allOk (cert.ms.map (fun S => diagOk c2 S.L)) && allOk (cert.ss.map (fun S => diagOk c2 S.L)))
where
  diagOk (c : Ctx) (L : List (List TM)) : TM := ⟨0, 0, 0, 0, diagPos c L⟩

/-- **The check** of one cell: `c` is the context of the height model `A` and of the target, `c2` the short
context of the linear algebra. -/
def check (c c2 : Ctx) (P : Par) (prof : List Nat) (sT A : TM) (cert : Cert) : Bool :=
  let A2 := conv c c2 A
  let pr := prepare c2 A2 cert
  let hs := ((targetCoeffsU c P prof sT A).drop 1).map (conv c c2)
  let B := stageB c2 pr.1 pr.2.1 hs cert.pts
  let X := ofPQ c2 (Nat.shiftLeft c2.twoS c2.W) 0 0
  let cJ := rowCtx c2 cert.es.length
  let rows := allRows c2 cJ X cert.es cert.nC (B.map (·.2))
  let rho := stack c2 X (B.map (·.1)) cert.nC
  let t := testRows c2 cJ rows rho (unpackRows cert.cw cert.pts.length cert.C) 0
  pr.2.2 && t.2.2 && Nat.blt (Nat.add t.1 (Nat.mul cert.es.length t.2.1)) c2.twoS

end Direct8
