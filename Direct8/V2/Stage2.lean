import Direct8.V2.Stage1
import Direct8.V2.LayoutChk


/-!
# Version 2, stages B and C: the rows of the system and the test of the left witness

Layout of the row of a point (blocks of `g` slots): block `0` the right-hand side `2 K ρ`, then the directions
of the moment blocks, then the directions of the scalar blocks (`K · value`, `K = 1536`), then for every point
two times `nC` slots with the errors of the point (so that the test rows contain the witness weighted with the
errors, for the error terms of the test).
-/

set_option autoImplicit false

namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8

/-! ## Scalar blocks at a point -/

/-- The integers of a point `(Y + 8)` that the scalar blocks use (residues modulo `2^64`): generators and start
values of the two components of the invariant families, the three evaluations of the parity families with
their weights, and the weights `K w` of the Hankel products (the band products have twice the weight). -/
structure PtC where
  inv0 : GenM × GenM
  inv1 : GenM × GenM
  par : List (Sc × GenM × GenM)
  w00 : Sc
  w01 : Sc
  w20 : Sc
  w21 : Sc

/-- generators with the generators of the magnitudes -/
def gen2 (ge : GenM) : GenM × GenM := (ge, absGen ge)

def parV (y0 y1 y2 : Nat) : Sc × GenM × GenM :=
  (mSc (mmul 8 (msub 64 (mmul y0 y0))), gen2 ⟨y0, madd y1 y2, mmul y1 y2, [1, 1, 1, 1, 1, msub y1 y2]⟩)

def mkPt (i0 i1 i2 : Nat) : PtC :=
  let Y0 := msub i0 8
  let Y1 := msub i1 8
  let Y2 := msub i2 8
  let s1 := madd (madd Y0 Y1) Y2
  let t0 := msub (mmul 3 Y0) s1
  let t1 := msub (mmul 3 Y1) s1
  let t2 := msub (mmul 3 Y2) s1
  let pm := msub Y1 Y2
  let dl := mmul (mmul (msub Y0 Y1) (msub Y0 Y2)) pm
  let wd := msub (madd 512 (mmul 2 (mmul (mmul Y0 Y1) Y2))) (mmul 8 (madd (madd (mmul Y0 Y0) (mmul Y1 Y1)) (mmul Y2 Y2)))
  let h := madd (madd (mmul Y0 Y1) (mmul Y0 Y2)) (mmul Y1 Y2)
  let k := mmul (mmul Y0 Y1) Y2
  { inv0 := gen2 ⟨s1, h, k, [1, dl, mmul 9 t0, msub (mmul 3 (mmul t0 t0)) (madd (madd (mmul t0 t0) (mmul t1 t1)) (mmul t2 t2))]⟩,
    inv1 := gen2 ⟨s1, h, k, [1, dl, mmul 27 pm, mmul 9 (mmul pm (msub (madd (mmul 3 Y1) (mmul 3 Y2)) (mmul 2 s1)))]⟩,
    par := [parV Y0 Y1 Y2, parV Y1 Y0 Y2, parV Y2 Y0 Y1],
    w00 := (false, 1536), w01 := (false, 512), w20 := mSc (mmul 3 wd), w21 := mSc wd }

/-- the evaluations of a block: weights and generators -/
def varsOf (pt : PtC) (wk : Nat) (third par : Bool) : List (Sc × GenM × GenM) :=
  cond par pt.par
    (cond third
      [(cond (Nat.beq wk 0) pt.w00 pt.w20, pt.inv0), (cond (Nat.beq wk 0) pt.w01 pt.w21, pt.inv1)]
      [(cond (Nat.beq wk 0) pt.w00 pt.w20, pt.inv0)])

/-- band products, Hankel products (weighted sums over the evaluations) and the error of the products:
`∑ 2 |w| · 2 ε (2 s + n ε)` with the bounds `ε`, `s` of the evaluation (units `2^-(2 (S1 + S + SU))`) -/
structure Prods where
  t : PN
  h : PN
  e : Nat

/-- One evaluation of a block: `|A| w`, `|A|`, `|R|` of the transformed features in the two layouts, the signs
of the weighted products and the error. -/
structure Ev where
  aw : Nat
  am : Nat
  rm : Nat
  sT : Bool
  sH : Bool
  er : Nat

def errOf (B : SB) (w eps s : Nat) : Nat :=
  Nat.mul (Nat.mul 2 w) (Nat.mul (Nat.mul 2 eps) (Nat.add (Nat.mul (Nat.mul 2 s) B.sclE) (Nat.mul B.n eps)))

/-- `N = (∑ |z| · norm of the row) + 2^W (∑ |z| · bound of the error of the row)` for the scalars `z` -/
def evMk (sh : Shp) (B : SB) (w : Sc) (A R : SN) (N : Nat) : Ev :=
  ⟨Nat.mul A.m w.2, A.m, R.m, bxor w.1 (bxor A.ng R.ng), w.1,
   errOf B w.2 (Nat.mul B.phi (Nat.shiftRight N sh.W)) (Nat.land N sh.modW)⟩

def evFin (sh : Shp) (B : SB) (w : Sc) (X N : Nat) : Ev :=
  evMk sh B w (unbias B.biasA (Nat.land X B.maskA)) (unbias B.biasA (Nat.shiftRight (Nat.land X B.maskR) B.shR)) N

def evAcc (sh : Shp) (B : SB) (w : Sc) (acc accN : Nat) : Ev :=
  evFin sh B w (Nat.land (Nat.add acc B.c0) B.maskK) (Nat.sub accN B.cM)

/-- One evaluation: the rows with the scalars, the norms with the magnitudes of the scalars. -/
def evalV (sh : Shp) (B : SB) (v : Sc × GenM × GenM) : Ev :=
  evAcc sh B v.1 (accGR v.2.1.g v.2.1.h v.2.1.k v.2.1.st B.grows 0)
    (accGR v.2.2.g v.2.2.h v.2.2.k v.2.2.st B.nrows 0)

def addT (ev : Ev) (t : PN) : PN := addS ev.sT (Nat.mul (Nat.mul ev.aw ev.rm) 2) t

def addH (hasH : Bool) (ev : Ev) (h : PN) : PN := cond hasH (addS ev.sH (Nat.mul ev.aw ev.am) h) h

def prodGo (sh : Shp) (B : SB) : List (Sc × GenM × GenM) → PN → PN → Nat → Prods
  | [], t, h, e => ⟨t, h, e⟩
  | v :: vs, t, h, e => prodGo sh B vs (addT (evalV sh B v) t) (addH B.hasH (evalV sh B v) h) (Nat.add e (evalV sh B v).er)

@[implemented_by prodGo]
def prodGoR (sh : Shp) (B : SB) : List (Sc × GenM × GenM) → PN → PN → Nat → Prods :=
  @List.rec (Sc × GenM × GenM) (fun _ => PN → PN → Nat → Prods) (fun t h e => ⟨t, h, e⟩)
    (fun v _ ih t h e => ih (addT (evalV sh B v) t) (addH B.hasH (evalV sh B v) h) (Nat.add e (evalV sh B v).er))

/-- the blocks of the directions (bit offsets of the sources), at the bit offsets `dst, dst + G, …` -/
def gathGo (sh : Shp) (XT XH : Nat) : List (Bool × Nat) → Nat → Nat → Nat
  | [], _, acc => acc
  | e :: es, dst, acc =>
    gathGo sh XT XH es (Nat.add dst sh.G) (Nat.add acc (Nat.shiftLeft (takeR sh (cond e.1 XH XT) e.2) dst))

@[implemented_by gathGo]
def gathGoR (sh : Shp) (XT XH : Nat) : List (Bool × Nat) → Nat → Nat → Nat :=
  @List.rec (Bool × Nat) (fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun e _ ih dst acc => ih (Nat.add dst sh.G) (Nat.add acc (Nat.shiftLeft (takeR sh (cond e.1 XH XT) e.2) dst)))

/-- the local row of the directions, the block of `T₀` and the error of a block from the products -/
def evalFin (sh : Shp) (B : SB) (pr : Prods) : Nat × Nat × Nat :=
  (gathGoR sh (biased B.biasT pr.t) (biased B.biasT pr.h) B.gath 0 0, takeR sh (biased B.biasT pr.t) B.tsrc,
   Nat.add (cdivN pr.e B.divE) sh.g)

/-- A scalar block at a point: the local row of its directions, the block of `T₀` (both rounded, biased) and
the error of a block (units of the final row). -/
def evalS (sh : Shp) (B : SB) (pt : PtC) : Nat × Nat × Nat :=
  evalFin sh B (prodGoR sh B (varsOf pt B.wk B.third B.par) ⟨0, 0⟩ ⟨0, 0⟩ 0)

/-! ## Moment blocks: the products of pairs of coordinates -/

/-- the values `Y` of a coordinate, by the index `Y + 8` (the cube `[-1, 1]` and two values outside) -/
def grid : List Int := [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- `φ(U)` of a moment block for the values of the grid, in both layouts -/
def momPhi (B : MB) : List (SN × SN) :=
  grid.map (fun U => ((lin (runI (scI U) (B.n + 1) (false, 1) []) B.asc).norm,
    (lin (runI (scI U) (B.n + 1) (false, 1) []) B.str).norm))

/-- the blocks of the directions (source blocks) of a biased product, at the bit offsets `dst, dst + G, …`;
`rho`: the sum of the blocks of the diagonal entries -/
def gathM (sh : Shp) (X : Nat) : List (Nat × Bool) → Nat → Nat → Nat → PN
  | [], _, acc, rho => ⟨acc, rho⟩
  | e :: es, dst, acc, rho =>
    let b := Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG
    gathM sh X es (Nat.add dst sh.G) (Nat.add acc (Nat.shiftLeft b dst)) (cond e.2 (Nat.add rho b) rho)

@[implemented_by gathM]
def gathMR (sh : Shp) (X : Nat) : List (Nat × Bool) → Nat → Nat → Nat → PN :=
  @List.rec (Nat × Bool) (fun _ => Nat → Nat → Nat → PN) (fun _ acc rho => ⟨acc, rho⟩)
    (fun e _ ih dst acc rho =>
      ih (Nat.add dst sh.G) (Nat.add acc (Nat.shiftLeft (Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG) dst))
        (cond e.2 (Nat.add rho (Nat.land (Nat.shiftRight X (Nat.mul sh.G e.1)) sh.maskG)) rho))

/-- the bias of the gathered blocks: `p` of the diagonal ones (in `rho`), `n` of all (at their offsets) -/
def gathMBias (sh : Shp) : List (Nat × Bool) → Nat → Nat → Nat → PN
  | [], _, p, n => ⟨p, n⟩
  | e :: es, dst, p, n => gathMBias sh es (Nat.add dst sh.G) (cond e.2 (Nat.add p sh.hbG) p) (Nat.add n (Nat.shiftLeft sh.hbG dst))

/-- a moment block for the rows of the pairs: the directions, the bit offset of the first one, the bias, the
transformed features at the values of the grid -/
structure MP where
  n : Nat
  gath : List (Nat × Bool)
  base : Nat
  bias : PN
  phi : List (SN × SN)

/-- The row of the pair `(U, V)` of a moment block: `φ(U)ᵀ D φ(V)` for its directions (final positions) and
minus the trace part in the block `0`, as a residue modulo `twoK`. Scale `2^-(2 S1)`, not rounded. -/
def pairRow (sh : Shp) (twoK : Nat) (M : MP) (fu fv : SN × SN) : Nat :=
  let p1 := Nat.mul fu.1.m fv.2.m
  let p2 := Nat.mul fv.1.m fu.2.m
  let s1 := bxor fu.1.ng fv.2.ng
  let s2 := bxor fv.1.ng fu.2.ng
  let X := biased (biasOf sh.W (Nat.mul (Nat.mul M.n M.n) sh.g))
    ⟨Nat.add (cond s1 0 p1) (cond s2 0 p2), Nat.add (cond s1 p1 0) (cond s2 p2 0)⟩
  let r := gathMR sh X M.gath M.base 0 0
  resOf twoK (PN.norm ⟨Nat.add r.p M.bias.p, Nat.add r.n M.bias.n⟩)

/-- the rows of a pair for the moment blocks and their sum -/
structure PairE where
  rows : List Nat
  sum : Nat

def pairRows (sh : Shp) (twoK : Nat) (iu iv : Nat) : List MP → List Nat
  | [] => []
  | M :: Ms => pairRow sh twoK M (M.phi.getD iu (⟨false, 0⟩, ⟨false, 0⟩)) (M.phi.getD iv (⟨false, 0⟩, ⟨false, 0⟩)) ::
      pairRows sh twoK iu iv Ms

/-- the entries of the pairs `(U, V)`, `V = U, U + 1, …` -/
def pairList (sh : Shp) (twoK : Nat) (Ms : List MP) (iu : Nat) : Nat → Nat → List PairE
  | 0, _ => []
  | n + 1, iv => ⟨pairRows sh twoK iu iv Ms, sumN (pairRows sh twoK iu iv Ms)⟩ :: pairList sh twoK Ms iu n (iv + 1)

/-- the table of the pairs: `tab[U + 8][V - U]` -/
def pairTab (sh : Shp) (twoK : Nat) (Ms : List MP) : Nat → Nat → List (List PairE)
  | 0, _ => []
  | n + 1, iu => pairList sh twoK Ms iu (19 - iu) iu :: pairTab sh twoK Ms n (iu + 1)

/-! The numerators `qₖ` of `kernelQPoly k` over `64^k` are as large as `2 · 4^(k-1) · 64^k`, so `3072 qₖ` does not
fit into 64 bits for `k ≥ 7`: the weights of the pairs are residues modulo `2^128`. -/

def mask128 : Nat := 340282366920938463463374607431768211455
def half128 : Nat := 170141183460469231731687303715884105728
def m128 : Nat := 340282366920938463463374607431768211456

def mmulL (a b : Nat) : Nat := Nat.land (Nat.mul a b) mask128
def msubL (a b : Nat) : Nat := Nat.land (Nat.add a (Nat.sub m128 b)) mask128

/-- `acc + ∑ₖ rowₖ · ((3072 qₖ + 2^127) mod 2^128)`: `qₖ` the numerators of `kernelQPoly k` over `64^k` (residues
modulo `2^128`), `q₀ = 1`, `q₁ = qb`, `qₖ₊₂ = 2 qb qₖ₊₁ - aa qₖ`. -/
def momAcc (qb2 aa : Nat) : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | row :: rs, q0, q1, acc =>
    momAcc qb2 aa rs q1 (msubL (mmulL qb2 q1) (mmulL aa q0)) (Nat.add acc (Nat.mul row (Nat.land (Nat.add half128 (mmulL 3072 q0)) mask128)))

@[implemented_by momAcc]
def momAccR (qb2 aa : Nat) : List Nat → Nat → Nat → Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat → Nat → Nat) (fun _ _ acc => acc)
    (fun row _ ih q0 q1 acc =>
      ih q1 (msubL (mmulL qb2 q1) (mmulL aa q0)) (Nat.add acc (Nat.mul row (Nat.land (Nat.add half128 (mmulL 3072 q0)) mask128))))

/-- sums of the moment blocks over pairs: the weighted sum and the sum of the sums of the rows -/
structure MA where
  acc : Nat
  cs : Nat

def momE (e : PairE) (qb aa : Nat) (a : MA) : MA :=
  ⟨momAccR (mmulL 2 qb) aa e.rows 1 qb a.acc, Nat.add a.cs e.sum⟩

/-- the pair of the coordinates with the indices `ia`, `ib`; `ic` the third one (`qb = 8 Y_c - Y_a Y_b`,
`aa = (64 - Y_a²)(64 - Y_b²)` for `Y = i - 8`, as residues modulo `2^128`) -/
def momPair (tab : List (List PairE)) (ia ib ic : Nat) (a : MA) : MA :=
  momE ((tab.getD (cond (Nat.ble ia ib) ia ib) []).getD (cond (Nat.ble ia ib) (Nat.sub ib ia) (Nat.sub ia ib)) ⟨[], 0⟩)
    (msubL (mmulL 8 (msubL ic 8)) (mmulL (msubL ia 8) (msubL ib 8)))
    (mmulL (msubL 64 (mmulL (msubL ia 8) (msubL ia 8))) (msubL 64 (mmulL (msubL ib 8) (msubL ib 8)))) a

def powList (x : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, cur => cur :: powList x n (Nat.mul cur x)

def addL : List Nat → List Nat → List Nat
  | a :: as, b :: bs => Nat.add a b :: addL as bs
  | as, [] => as
  | [], bs => bs

/-- bound of `|qb| = |8 Y_c - Y_a Y_b|` for `|Y| ≤ R` -/
def qbB (R : Nat) : Nat := Nat.add (Nat.mul 8 R) (Nat.mul R R)

/-- bounds of `|qₖ|` for `2 |qb| ≤ c2`, `|aa| ≤ 4096`: `b₀, b₁, c2 b₁ + 4096 b₀, …` -/
def qbnd (c2 : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, b0, b1 => b0 :: qbnd c2 n b1 (Nat.add (Nat.mul c2 b1) (Nat.mul 4096 b0))

/-- the bounds of `|qₖ|`, `k < n`, at the points with `|Y| ≤ R` -/
def qbndR (R n : Nat) : List Nat := qbnd (Nat.mul 2 (qbB R)) n 1 (qbB R)

/-! ## The prepared data -/

structure Prep where
  sh : Shp
  /-- the largest index `Y + 8` of a coordinate of a point -/
  hi : Nat
  sbs : List SB
  tab : List (List PairE)
  /-- for the values of the grid: the row of the terms that depend on one coordinate (rounded, biased) -/
  Es : List Nat
  errE : List Nat
  rbE : List Nat
  rmM : Nat
  maskKM : Nat
  /-- bias plus the modulus of the rows of the moment blocks -/
  cMom : Nat
  biasMR : Nat
  biasScal : Nat
  rhoBias : Nat
  errConst : Nat
  rbS : Nat
  ok : Bool

/-- the target of one coordinate in the block `0`: `1024 ∑ⱼ hⱼ U^j / 8^j` (`j = 1, …, D`), scale `2^-(2 S1)` -/
def targetSc (U : Int) (sT D : Nat) : Nat → Nat → Sc → List Sc
  | 0, _, _ => []
  | n + 1, j, cur => (cur.1, Nat.mul cur.2 (Nat.mul (Nat.mul 1024 (Nat.pow 8 (D - j))) (Nat.pow 2 sT))) ::
      targetSc U sT D n (j + 1) (scMul cur (scI U))

def hErr : List Sc → List TM → Nat
  | s :: ss, T :: Ts => Nat.add (Nat.mul s.2 T.e) (hErr ss Ts)
  | _, _ => 0

def hBound : List Sc → List TM → Nat
  | s :: ss, T :: Ts => Nat.add (Nat.mul s.2 T.s) (hBound ss Ts)
  | _, _ => 0

/-- the residues `r₀, -r₁, r₂, -r₃, …` modulo `twoK` (`odd`: the first one is negated) -/
def negAlt (twoK : Nat) : List Nat → Bool → List Nat
  | [], _ => []
  | r :: rs, odd => cond odd (Nat.sub twoK r) r :: negAlt twoK rs (!odd)

/-- The terms of one coordinate `U`: the diagonal pairs of the moment blocks (weights `512 (64 - U²)^k`; outside
of the cube `64 - U²` is negative: the weights are `512 |64 - U²|^k` and the rows of the odd `k` are negated),
the pairs with `1` (`k = 0`) and the target. Result: the row (rounded, biased), its error, the bound of its
coefficients. -/
def eRow (c : Ctx) (sh : Shp) (S1 dh : Nat) (tab : List (List PairE)) (hs : List TM) (peM sM : List Nat)
    (rmM cMom maskKM eDiv : Nat) (iu : Nat) : Nat × Nat × Nat :=
  let U : Int := Int.ofNat iu - 8
  let d := Int.natAbs (64 - U * U)
  let ws := (powList d dh 1).map (fun x => Nat.mul 512 x)
  let d1 := dotGoR ws (cond (Nat.ble iu 16) ((tab.getD iu []).getD 0 ⟨[], 0⟩).rows
    (negAlt (Nat.add maskKM 1) ((tab.getD iu []).getD 0 ⟨[], 0⟩).rows false)) 0
  let d2 := dotGoR [1024] ((tab.getD (cond (Nat.ble iu 16) iu 16) []).getD
    (cond (Nat.ble iu 16) (Nat.sub 16 iu) (Nat.sub iu 16)) ⟨[], 0⟩).rows d1
  let tsc := targetSc U (Nat.sub (Nat.mul 2 S1) (Nat.add c.S (Nat.mul 6 dh))) (Nat.mul 2 dh) (Nat.mul 2 dh) 1 (scI U)
  let m := linGoR tsc (hs.map (tmSN c)) 0 0
  let wsE := addL ws [1024]
  (Nat.shiftRight (Nat.land (Nat.land (Nat.add (Nat.add d2 m.p) (Nat.sub cMom (Nat.land m.n maskKM))) maskKM) rmM) sh.r,
   Nat.add (cdivN (dotN wsE peM) eDiv) (Nat.add (cdivN (hErr tsc hs) (Nat.pow 2 sh.r)) sh.g),
   Nat.add (Nat.shiftRight (Nat.add (dotN wsE sM) (hBound tsc hs)) sh.r) 1)

def eRows (c : Ctx) (sh : Shp) (S1 dh : Nat) (tab : List (List PairE)) (hs : List TM) (peM sM : List Nat)
    (rmM cMom maskKM eDiv : Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, iu => eRow c sh S1 dh tab hs peM sM rmM cMom maskKM eDiv iu ::
      eRows c sh S1 dh tab hs peM sM rmM cMom maskKM eDiv n (iu + 1)

/-- number of blocks of the moment directions plus one (the block of the right-hand side) -/
def nMom (ms : List MSpec) : Nat := Nat.add 1 (sumN (ms.map (fun S => S.gath.length)))

/-- the scalar blocks; `base`: the block of the first direction of the next one in the row of a point -/
def sblocks (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) : List SSpec → Nat → List SB
  | [], _ => []
  | S :: Ss, base => sblock c sh cert fp base S :: sblocks c sh cert fp Ss (Nat.add base S.gath.length)

def mblocks (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) : List MSpec → Nat → List MB
  | [], _ => []
  | S :: Ss, k => mblock c sh cert IR2 A cts k S :: mblocks c sh cert IR2 A cts Ss (k + 1)

def mpairs (sh : Shp) : List MSpec → List MB → Nat → List MP
  | S :: Ss, B :: Bs, base =>
    ⟨S.n, S.gath, Nat.mul sh.G base, gathMBias sh S.gath (Nat.mul sh.G base) 0 0, momPhi B⟩ ::
      mpairs sh Ss Bs (Nat.add base S.gath.length)
  | _, _, _ => []

def sumS : List TM → Nat
  | [] => 0
  | T :: Ts => Nat.add T.s (sumS Ts)

/-- conditions on the parameters -/
def paramsOk (c2 : Ctx) (cert : Cert2) : Bool :=
  Nat.ble (Nat.add cert.cb 3) c2.W && Nat.ble (Nat.add cert.cbU 3) c2.W && Nat.ble (Nat.add cert.cbC 3) c2.W &&
  Nat.ble (Nat.add cert.r 1) c2.W && Nat.ble cert.r (Nat.mul 2 cert.S1) &&
  Nat.ble (Nat.add (Nat.mul 2 c2.m) cert.nC) (Nat.add cert.g 2) && Nat.blt 0 cert.nC && Nat.ble 66 c2.W &&
  Nat.beq cert.ms.length cert.d && Nat.ble cert.g 256 && Nat.ble (Nat.add cert.g 9) c2.W &&
  Nat.ble 8 cert.cube && Nat.ble cert.cube 10

def prepare2 (c2 : Ctx) (A2 : TM) (hs : List TM) (cert : Cert2) : Prep :=
  let sh := mkShp c2.W cert.g cert.r
  let IR2 := ir2TM c2 cert.r2
  let cts := contactTMs c2 IR2 A2
  let fp := cert.fams.map (famPrep2 c2 sh cert cts)
  let nm := nMom cert.ms
  let sbs := sblocks c2 sh cert fp cert.ss nm
  let mbs := mblocks c2 sh cert IR2 A2 cts cert.ms 0
  let twoKM := Nat.pow 2 (Nat.mul sh.W (Nat.add (Nat.mul nm sh.g) 1))
  let maskKM := Nat.sub twoKM 1
  let tab := pairTab sh twoKM (mpairs sh cert.ms mbs 1) 19 0
  -- errors and bounds of the products of the moment blocks
  let sc := Nat.pow 2 (Nat.mul 2 c2.S)
  let st := mbs.map (·.sphi)
  let peM := ((mbs.zip st).zip cert.ms).map (fun x =>
    Nat.mul (Nat.add x.2.gath.length 1)
      (Nat.mul (Nat.mul 2 x.1.1.eps) (Nat.add (Nat.mul (Nat.mul 2 x.1.2) sc) x.1.1.eps)))
  let sM := st.map (fun s => Nat.mul 2 (Nat.mul s s))
  let eDiv := Nat.pow 2 (Nat.add (Nat.mul 4 c2.S) sh.r)
  let rmM := Nat.mul (Nat.sub (Nat.pow 2 sh.W) (Nat.pow 2 sh.r)) (ones sh.W (Nat.mul nm sh.g))
  let biasM := biasOf sh.W (Nat.mul nm sh.g)
  let cMom := Nat.add biasM twoKM
  let es := eRows c2 sh cert.S1 cert.d tab hs peM sM rmM cMom maskKM eDiv 19 0
  -- the three pairs of a point: weights `3072 |qₖ|` at most `9216 bₖ`
  let wB := (qbndR cert.cube cert.d).map (fun b => Nat.mul 9216 b)
  let nblk := Nat.add 1 cert.es.length
  { sh := sh, hi := Nat.add 8 cert.cube, sbs := sbs, tab := tab, Es := es.map (·.1), errE := es.map (·.2.1), rbE := es.map (·.2.2),
    rmM := rmM, maskKM := maskKM, cMom := cMom, biasMR := Nat.shiftRight biasM sh.r,
    biasScal := sumN (sbs.map (fun B => Nat.shiftLeft B.biasL B.base)),
    rhoBias := Nat.mul sbs.length sh.hbR,
    errConst := Nat.add (Nat.mul (Nat.mul 8 sh.g) nblk) (cdivN (dotN wB peM) eDiv),
    rbS := Nat.add (sumN (sbs.map (fun B => Nat.add (Nat.shiftRight (Nat.mul (wBound cert.cube) (Nat.mul B.sphi B.sphi)) sh.r) 1)))
      (Nat.add (Nat.shiftRight (dotN wB sM) sh.r) 1),
    ok := allB (fp.map (·.ok)) && allB (sbs.map (·.ok)) && allB (mbs.map (·.ok)) && (ir2TM c2 cert.r2).ok &&
      A2.ok && allOk hs && Nat.beq hs.length (Nat.mul 2 cert.d) && Nat.ble (Nat.add c2.S (Nat.mul 6 cert.d)) (Nat.mul 2 cert.S1) &&
      Nat.blt (dotN wB sM) (Nat.pow 2 (Nat.sub sh.W 2)) &&
      Nat.blt (Nat.add (dotN (addL ((powList 64 cert.d 1).map (fun x => Nat.mul 512 x)) [1024]) sM)
          (Nat.mul (Nat.mul (Nat.mul 1024 (Nat.pow cert.cube (Nat.mul 2 cert.d)))
            (Nat.pow 2 (Nat.sub (Nat.mul 2 cert.S1) (Nat.add c2.S (Nat.mul 6 cert.d))))) (sumS hs)))
        (Nat.pow 2 (Nat.sub sh.W 2)) &&
      paramsOk c2 cert &&
      Nat.beq (Nat.add nm (sumN (cert.ss.map (fun S => S.gath.length)))) (Nat.add cert.es.length 1) }

/-! ## The row of a point -/

/-- the row of the moment blocks from the sums over the pairs: rounded, biased -/
def momRow (P : Prep) (a : MA) : Nat :=
  Nat.shiftRight (Nat.land (Nat.land (Nat.add a.acc (Nat.sub P.cMom (Nat.land (Nat.mul half128 a.cs) P.maskKM))) P.maskKM) P.rmM) P.sh.r

/-- the scalar blocks: the row, the sum of the blocks of `T₀`, the errors of the directions and of the traces -/
def scalGo (sh : Shp) (pt : PtC) : List SB → Nat → Nat → Nat → Nat → PN × Nat × Nat
  | [], p, rho, eM, eR => (⟨p, rho⟩, eM, eR)
  | B :: Bs, p, rho, eM, eR =>
    scalGo sh pt Bs (Nat.add p (Nat.shiftLeft (evalS sh B pt).1 B.base)) (Nat.add rho (evalS sh B pt).2.1)
      (Nat.add eM (Nat.mul B.cnt (evalS sh B pt).2.2)) (Nat.add eR (evalS sh B pt).2.2)

/-- the index `Y + 8` of a coordinate is at most `hi` -/
def inCube (hi i : Nat) : Bool := Nat.ble i hi

/-- The row of the point with the indices `Y + 8` (without the difference to the origin): the number, the error
of its directions (sum over the blocks) and of its block `0` (units of the row), the bound of its coefficients
and the flag. -/
def pointRow (P : Prep) (i0 i1 i2 : Nat) : PN × Nat × Nat × Nat × Bool :=
  let a := momPair P.tab i1 i2 i0 (momPair P.tab i0 i2 i1 (momPair P.tab i0 i1 i2 ⟨0, 0⟩))
  let p0 := Nat.add (Nat.add (momRow P a) (P.Es.getD i0 0)) (Nat.add (P.Es.getD i1 0) (P.Es.getD i2 0))
  let sc := scalGo P.sh (mkPt i0 i1 i2) P.sbs (Nat.add p0 P.rhoBias) 0 0 0
  let em := Nat.add P.errConst (Nat.add (Nat.add (P.errE.getD i0 0) (P.errE.getD i1 0)) (P.errE.getD i2 0))
  (⟨sc.1.p, Nat.add (Nat.add (Nat.mul 4 P.biasMR) P.biasScal) sc.1.n⟩,
   Nat.add em sc.2.1, Nat.add em sc.2.2,
   Nat.add P.rbS (Nat.add (Nat.add (P.rbE.getD i0 0) (P.rbE.getD i1 0)) (P.rbE.getD i2 0)),
   inCube P.hi i0 && inCube P.hi i1 && inCube P.hi i2)

/-- The row of the point with the index `i` of the certificate from its plain row `r`: the difference to the row
of the origin `o`, as a residue modulo `twoK`, with the errors of the point (of the directions, of the block `0`;
with the errors of the origin `oM`, `oR`) in the slots of the point, so that the test rows contain the witness
weighted with the errors. The flag: the errors and the bound of the coefficients are below the bounds `eB`, `rbB`
of the certificate. -/
def pointFin (o : PN) (oM oR wpos wlen stp twoK eB rbB : Nat) (r : PN × Nat × Nat × Nat × Bool) (i : Nat) : Nat × Bool :=
  (resOf twoK (PN.norm ⟨Nat.add (Nat.add r.1.p o.n)
      (Nat.add (Nat.shiftLeft (Nat.add r.2.1 oM) (Nat.add wpos (Nat.mul stp i)))
        (Nat.shiftLeft (Nat.add r.2.2.1 oR) (Nat.add (Nat.add wpos (Nat.mul stp i)) wlen))), Nat.add r.1.n o.p⟩),
   Nat.ble (Nat.add r.2.1 oM) eB && Nat.ble (Nat.add r.2.2.1 oR) eB && Nat.ble r.2.2.2.1 rbB && r.2.2.2.2)

/-- the rows of the points `ys` (indices `i, i + 1, …`) are the given rows, and their flags hold -/
def rowsGo (P : Prep) (o : PN) (oM oR wpos wlen stp twoK eB rbB : Nat) : List (Nat × Nat × Nat) → List Nat → Nat → Bool
  | y :: ys, row :: rows, i =>
    Nat.beq (pointFin o oM oR wpos wlen stp twoK eB rbB (pointRow P y.1 y.2.1 y.2.2) i).1 row &&
      (pointFin o oM oR wpos wlen stp twoK eB rbB (pointRow P y.1 y.2.1 y.2.2) i).2 &&
      rowsGo P o oM oR wpos wlen stp twoK eB rbB ys rows (i + 1)
  | [], [], _ => true
  | _, _, _ => false

/-- the rows of the points `ys` (indices `i, i + 1, …`): for the evaluation outside of the kernel -/
def rowsEvalGo (P : Prep) (o : PN) (oM oR wpos wlen stp twoK : Nat) : List (Nat × Nat × Nat) → Nat → List Nat
  | [], _ => []
  | y :: ys, i => (pointFin o oM oR wpos wlen stp twoK 0 0 (pointRow P y.1 y.2.1 y.2.2) i).1 ::
      rowsEvalGo P o oM oR wpos wlen stp twoK ys (i + 1)

/-- the layout of the rows of the test: numbers of directions and of points, the bit offset and the bits of the
slots of the errors, the number of slots, the bits of the modulus -/
structure Lay where
  nd : Nat
  npt : Nat
  wpos : Nat
  wlen : Nat
  nsl : Nat
  KT : Nat

def mkLay (sh : Shp) (cert : Cert2) : Lay :=
  ⟨cert.es.length, cert.pts.length, Nat.mul sh.G (Nat.add cert.es.length 1), Nat.mul (Nat.mul sh.W cert.nC) cert.pts.length,
   Nat.add (Nat.mul (Nat.add cert.es.length 1) sh.g) (Nat.mul (Nat.mul 2 cert.nC) cert.pts.length),
   Nat.mul sh.W (Nat.add (Nat.add (Nat.mul (Nat.add cert.es.length 1) sh.g) (Nat.mul (Nat.mul 2 cert.nC) cert.pts.length)) 1)⟩

/-! ## Stage C

The rows of the points are residues modulo `2^KT`; the literals of the witness are the packed coefficients plus
`2^cbC` in every slot. So a test row is a sum of naturals, minus the constant `(2^cbC ∑ₖ 2^(W k)) ∑ rows`.

The polynomials of a test row (the blocks of the directions and of the right-hand side) are bounded on `[-1, 1]`
by the sums of the absolute values of their Chebyshev coefficients, which see the cancellation that the sums of
the coefficients of the powers do not see. -/

/-! ### Chebyshev coefficients

For a number whose blocks (of `g` slots) hold the coefficients `cₖ ≥ 0` of polynomials `∑ cₖ xᵏ`, the Horner
scheme `A ↦ 2 x A + 2^(g-1-k) cₖ` in the basis `Tⱼ` (`2 x Tⱼ = Tⱼ₊₁ + T_|j-1|`) gives the blocks with the
coefficients `aⱼ` of `2^(g-1) ∑ cₖ xᵏ = ∑ aⱼ Tⱼ(x)`, for all blocks at once. -/

/-- `A ↦ 2 x A + c`: `m0` the mask of the slots `0` of the blocks -/
def chebStep (W m0 A c : Nat) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (Nat.add A (Nat.land A m0)) W) (Nat.shiftRight (Nat.sub A (Nat.land A m0)) W)) c

/-- the coefficient `k` of all blocks, in the slots `0`, times `2^(g-1-k)` -/
def chebCoef (W g m0 X k : Nat) : Nat :=
  Nat.shiftLeft (Nat.land (Nat.shiftRight X (Nat.mul W k)) m0) (Nat.sub (Nat.sub g 1) k)

def chebGo (W g m0 X : Nat) : Nat → Nat → Nat
  | 0, A => A
  | k + 1, A => chebGo W g m0 X k (chebStep W m0 A (chebCoef W g m0 X k))

@[implemented_by chebGo]
def chebGoR (W g m0 X : Nat) : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun A => A) (fun k ih A => ih (chebStep W m0 A (chebCoef W g m0 X k)))

/-- the Chebyshev coefficients (times `2^(g-1)`) of the blocks of `X` -/
def cheb (W g m0 X : Nat) : Nat := chebGoR W g m0 X g 0

/-- the mask of the blocks `j + 1` with the exponent `e` -/
def maskE (sh : Shp) (e : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, j => Nat.add (cond (Nat.beq x e) (Nat.shiftLeft sh.maskG (Nat.mul sh.G (j + 1))) 0) (maskE sh e xs (j + 1))

def masksE (sh : Shp) (es : List Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, e => maskE sh e es 0 :: masksE sh es n (e + 1)

/-- weighted sums of the masked digit sums: `∑ₑ 2^(emax - e) Nₑ` -/
def wsum (modW A : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | m :: ms, e => Nat.add (Nat.shiftLeft (dsum modW A m) e) (wsum modW A ms (Nat.sub e 1))

structure TestC where
  sh : Shp
  rows : List Nat
  maskK : Nat
  /-- `(small bias) + 2 · 2^KT - (2^cbC ∑ₖ 2^(W k)) ∑ rows mod 2^KT` -/
  cT : Nat
  bias : Nat
  maskAll : Nat
  /-- the slots `0` of the blocks of the directions and of the right-hand side -/
  m0 : Nat
  /-- the blocks of the directions and of the right-hand side -/
  maskLo : Nat
  /-- the bias of the transformed row minus the transformed small bias -/
  cB : Nat
  masks : List Nat
  maskWM : Nat
  maskWR : Nat
  emax : Nat
  /-- `g - 1`: the Chebyshev coefficients are scaled by `2^(g-1)` -/
  gsh : Nat
  one : Nat
  /-- bits that a literal of the witness does not have -/
  hiC : Nat
  limC : Nat

def litsOk (hi lim : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => Nat.beq (Nat.land b hi) 0 && Nat.blt b lim && litsOk hi lim bs

@[implemented_by litsOk]
def litsOkR (hi lim : Nat) : List Nat → Bool :=
  @List.rec Nat (fun _ => Bool) true (fun b _ ih => Nat.beq (Nat.land b hi) 0 && Nat.blt b lim && ih)

/-- the row `i` of the test with the small bias: the blocks of the right-hand side and of the directions, then
the slots of the errors -/
def testX (T : TestC) (ci : List Nat) (e i : Nat) : Nat :=
  Nat.land (Nat.sub (Nat.add (dotGoR ci T.rows 0) T.cT) (Nat.shiftLeft (Nat.shiftLeft T.one e) (Nat.mul T.sh.G (i + 1)))) T.maskK

/-- the packed magnitudes of the row `i` of the test: Chebyshev coefficients (times `2^(g-1)`) in the blocks of
the right-hand side and of the directions, the plain coefficients in the slots of the errors -/
def testRow (T : TestC) (ci : List Nat) (e i : Nat) : Nat :=
  pabsB T.sh.W T.bias T.maskAll
    (Nat.add (Nat.add (cheb T.sh.W T.sh.g T.m0 (Nat.land (testX T ci e i) T.maskLo))
      (Nat.sub (testX T ci e i) (Nat.land (testX T ci e i) T.maskLo))) T.cB)

def qOf (T : TestC) (A : Nat) : Nat :=
  Nat.add (wsum T.sh.modW A T.masks T.emax) (Nat.shiftLeft (dsum T.sh.modW A T.maskWM) (Nat.add T.emax T.gsh))

def eOf (T : TestC) (A : Nat) : Nat :=
  Nat.add (dsum T.sh.modW A T.sh.maskG) (Nat.shiftLeft (dsum T.sh.modW A T.maskWR) T.gsh)

/-- The rows `i, i + 1, …` of the test: `Q_i` and `E_i` are at most the bounds, and the digits of the witness. -/
def testGo (T : TestC) (qB eT : Nat) : List (List Nat) → List Nat → Nat → Bool
  | ci :: cs, e :: es, i =>
    Nat.ble (qOf T (testRow T ci e i)) qB && Nat.ble (eOf T (testRow T ci e i)) eT &&
      litsOkR T.hiC T.limC ci && Nat.beq ci.length T.rows.length && testGo T qB eT cs es (i + 1)
  | [], [], _ => true
  | _, _, _ => false

/-- `Q_i` and `E_i` of the rows of the test: for the evaluation outside of the kernel -/
def testEvalGo (T : TestC) : List (List Nat) → List Nat → Nat → List (Nat × Nat)
  | ci :: cs, e :: es, i => (qOf T (testRow T ci e i), eOf T (testRow T ci e i)) :: testEvalGo T cs es (i + 1)
  | _, _, _ => []

/-- the bit of the small bias of the test rows -/
def sbit (sh : Shp) : Nat := Nat.sub sh.W (Nat.add sh.g 9)

/-- the data of the test from the rows of the points; `nd`: the number of directions -/
def mkTestC (sh : Shp) (cert : Cert2) (rows : List Nat) (nd nsl wpos wlen KT : Nat) : TestC :=
  let twoK := Nat.pow 2 KT
  let maskK := Nat.sub twoK 1
  let bias := biasOf sh.W nsl
  let nlo := Nat.mul (Nat.add nd 1) sh.g
  let biasS := Nat.mul (Nat.pow 2 (sbit sh)) (ones sh.W nsl)
  let biasSLo := Nat.mul (Nat.pow 2 (sbit sh)) (ones sh.W nlo)
  let m0 := Nat.mul sh.modW (ones sh.G (Nat.add nd 1))
  let om := Nat.mul (Nat.pow 2 cert.cbC) (ones sh.W cert.nC)
  { sh := sh, rows := rows, maskK := maskK,
    cT := Nat.add (Nat.add biasS twoK) (Nat.sub twoK (Nat.land (Nat.mul om (sumN rows)) maskK)),
    bias := bias, maskAll := Nat.sub (Nat.pow 2 (Nat.mul sh.W nsl)) 1,
    m0 := m0, maskLo := Nat.sub (Nat.pow 2 wpos) 1,
    cB := Nat.sub (Nat.sub bias (cheb sh.W sh.g m0 biasSLo)) (Nat.sub biasS biasSLo),
    masks := masksE sh cert.es (cert.emax + 1) 0, maskWM := Nat.shiftLeft (Nat.sub (Nat.pow 2 wlen) 1) wpos,
    maskWR := Nat.shiftLeft (Nat.sub (Nat.pow 2 wlen) 1) (Nat.add wpos wlen),
    emax := cert.emax, gsh := Nat.sub sh.g 1, one := Nat.pow 2 (Nat.add (Nat.sub (Nat.mul 2 cert.S1) sh.r) cert.SC),
    hiC := Nat.mul (Nat.sub (Nat.pow 2 sh.W) (Nat.pow 2 (Nat.add cert.cbC 1))) (ones sh.W cert.nC),
    limC := Nat.pow 2 (Nat.mul sh.W cert.nC) }

/-! ## The models of the cell in the short context, on a part of the cell

The part is `x = (p + y) / 2^t`, `y ∈ [-1, 1]`, for an integer `p` with `|p| < 2^t` (the whole cell: `t = 0`,
`p = 0`). The polynomial of a model is substituted exactly (Horner scheme on the rows with the slots of the
context of the cell), then rounded to the scale of the short context; the coefficients of the orders above the
order of the short context go to the error (the order of the short context may also be larger than that of the
cell). -/

/-- `Q ↦ Q (p + y) + d` for rows with slots of `W` bits (`y ↔ 2^W`), `p = ±q` -/
def subStep (W : Nat) (p : Sc) (Q : PN) (d : SN) : PN :=
  addS d.ng d.m
    (cond p.1
      ⟨Nat.add (Nat.shiftLeft Q.p W) (Nat.mul Q.n p.2), Nat.add (Nat.shiftLeft Q.n W) (Nat.mul Q.p p.2)⟩
      ⟨Nat.add (Nat.shiftLeft Q.p W) (Nat.mul Q.p p.2), Nat.add (Nat.shiftLeft Q.n W) (Nat.mul Q.n p.2)⟩)

/-- the coefficient `k` of a biased row (slots of `W` bits), times `2^e` -/
def coefSN (W X k e : Nat) : SN :=
  ⟨(unbias (Nat.pow 2 (Nat.sub W 1)) (Nat.land (Nat.shiftRight X (Nat.mul W k)) (Nat.sub (Nat.pow 2 W) 1))).ng,
   Nat.shiftLeft (unbias (Nat.pow 2 (Nat.sub W 1)) (Nat.land (Nat.shiftRight X (Nat.mul W k)) (Nat.sub (Nat.pow 2 W) 1))).m e⟩

/-- The Horner scheme of the substitution: the row of `2^(t N) T((p + y) / 2^t)` from the biased row `X` of `T`
(order `N`). -/
def subGo (W N t : Nat) (p : Sc) (X : Nat) : Nat → PN → PN
  | 0, Q => Q
  | k + 1, Q => subGo W N t p X k (subStep W p Q (coefSN W X k (Nat.mul t (Nat.sub N k))))

/-- the coefficients `k < n` of a biased row (slots of `W` bits), rounded by `sh` bits to slots of `W2` bits:
positive and negative parts -/
def roundGo (W W2 sh X : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    ((Nat.add (roundGo W W2 sh X n).1
        (cond (coefSN W X n 0).ng 0 (Nat.shiftLeft (Nat.shiftRight (coefSN W X n 0).m sh) (Nat.mul W2 n)))),
     (Nat.add (roundGo W W2 sh X n).2
        (cond (coefSN W X n 0).ng (Nat.shiftLeft (cdiv sh (coefSN W X n 0).m) (Nat.mul W2 n)) 0)))

/-- `∑ |coefficient k|` for `k = a, …, a + n - 1` -/
def tailGo (W X : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => Nat.add (coefSN W X k 0).m (tailGo W X n (k + 1))

/-- The model `A` of the context `c` as a model of the context `c2` on the part `x = (p + y) / 2^t` of the cell. -/
def convA (c c2 : Ctx) (t : Nat) (p : Sc) (A : TM) : TM :=
  let bias := biasOf c.W c.m
  let a := tmSN c A
  let R := subGo c.W c.N t p (biased bias ⟨cond a.ng 0 a.m, cond a.ng a.m 0⟩) c.m ⟨0, 0⟩
  let Xr := biased bias R
  let sh := Nat.sub (Nat.add c.S (Nat.mul t c.N)) c2.S
  let r := roundGo c.W c2.W sh Xr (Nat.min c2.m c.m)
  let T := ofPQ c2 r.1 r.2
    (Nat.add (cdiv sh (Nat.add (Nat.shiftLeft A.e (Nat.mul t c.N)) (tailGo c.W Xr (Nat.sub c.m c2.m) c2.m))) c2.m)
  ⟨T.v, T.a, T.s, T.e, T.ok && A.ok && Nat.ble c2.S c.S && Nat.blt p.2 (Nat.pow 2 t) &&
    Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.add t 1) c.N) c.B) 2) c.W⟩

/-! ## The check, in parts

The kernel keeps all intermediate numbers of one declaration, so the check is made of parts that are evaluated
in separate declarations: the rows of a group of points are compared with given rows (`checkB`), the test is run
for a group of its rows (`checkC`), and the conditions that do not depend on the rows are in `checkF`. -/

/-- The prepared data of the part `x = (p + y) / 2^t` of the cell. `c`: the context of the models of the cell,
`c2`: the short context; `hsC`: the coefficients `1, …, 2 d` of the target (models of the context `c`), `A`: the
model of the height. -/
def prepCell (c c2 : Ctx) (t : Nat) (p : Sc) (hsC : List TM) (A : TM) (cert : Cert2) : Prep :=
  prepare2 c2 (convA c c2 t p A) (hsC.map (convA c c2 t p)) cert

/-- **Part B of the check**: the rows of the points `lo, …, lo + cnt - 1` are the given rows. -/
def checkB (c c2 : Ctx) (t : Nat) (p : Sc) (hsC : List TM) (A : TM) (cert : Cert2) (lo cnt : Nat) (rows : List Nat) : Bool :=
  (prepCell c c2 t p hsC A cert).ok && (pointRow (prepCell c c2 t p hsC A cert) 8 8 8).2.2.2.2 &&
    Nat.ble (pointRow (prepCell c c2 t p hsC A cert) 8 8 8).2.2.2.1 cert.rbB &&
    rowsGo (prepCell c c2 t p hsC A cert) (pointRow (prepCell c c2 t p hsC A cert) 8 8 8).1
      (pointRow (prepCell c c2 t p hsC A cert) 8 8 8).2.1 (pointRow (prepCell c c2 t p hsC A cert) 8 8 8).2.2.1
      (mkLay (prepCell c c2 t p hsC A cert).sh cert).wpos (mkLay (prepCell c c2 t p hsC A cert).sh cert).wlen
      (Nat.mul (prepCell c c2 t p hsC A cert).sh.W cert.nC) (Nat.pow 2 (mkLay (prepCell c c2 t p hsC A cert).sh cert).KT)
      cert.eB cert.rbB ((cert.pts.drop lo).take cnt) rows lo

/-- the rows of the points `lo, …, lo + cnt - 1`: for the evaluation outside of the kernel -/
def rowsEval (c c2 : Ctx) (t : Nat) (p : Sc) (hsC : List TM) (A : TM) (cert : Cert2) (lo cnt : Nat) : List Nat :=
  let pr := prepCell c c2 t p hsC A cert
  let o := pointRow pr 8 8 8
  let L := mkLay pr.sh cert
  rowsEvalGo pr o.1 o.2.1 o.2.2.1 L.wpos L.wlen (Nat.mul pr.sh.W cert.nC) (Nat.pow 2 L.KT) ((cert.pts.drop lo).take cnt) lo

/-- the data of the test for the rows of the points of the certificate -/
def testOf (c2 : Ctx) (cert : Cert2) (rows : List Nat) : TestC :=
  mkTestC (mkShp c2.W cert.g cert.r) cert rows (mkLay (mkShp c2.W cert.g cert.r) cert).nd
    (mkLay (mkShp c2.W cert.g cert.r) cert).nsl (mkLay (mkShp c2.W cert.g cert.r) cert).wpos
    (mkLay (mkShp c2.W cert.g cert.r) cert).wlen (mkLay (mkShp c2.W cert.g cert.r) cert).KT

/-- **Part C of the check**: the rows `lo, …, lo + cnt - 1` of the test. -/
def checkC (c2 : Ctx) (cert : Cert2) (rows : List Nat) (lo cnt : Nat) : Bool :=
  testGo (testOf c2 cert rows) cert.qB cert.eT ((cert.C.drop lo).take cnt) ((cert.es.drop lo).take cnt) lo

/-- **The conditions of the check that do not depend on the rows**: the layout of the scalar blocks, the numbers
of directions, points and rows,
the bound of the digits of the test rows, and the final inequality `q + 2 n E < 1`. -/
def checkF (c2 : Ctx) (cert : Cert2) (nrows : Nat) : Bool :=
  layoutOk cert && Nat.beq cert.es.length cert.pts.length && Nat.beq cert.C.length cert.es.length && Nat.beq nrows cert.es.length &&
    Nat.ble (natMax cert.es) cert.emax &&
    Nat.blt (Nat.mul (mkLay (mkShp c2.W cert.g cert.r) cert).nsl
        (Nat.add (Nat.mul (Nat.mul (Nat.mul cert.pts.length cert.nC) (Nat.pow 2 (Nat.add cert.cbC 1)))
            (Nat.mul 2 (Nat.add cert.rbB cert.eB)))
          (Nat.shiftLeft (Nat.pow 2 (Nat.add (Nat.sub (Nat.mul 2 cert.S1) cert.r) cert.SC)) cert.emax)))
      (Nat.pow 2 (sbit (mkShp c2.W cert.g cert.r))) &&
    Nat.blt (Nat.add cert.qB (Nat.mul (Nat.mul cert.es.length (Nat.pow 2 cert.emax)) cert.eT))
      (Nat.shiftLeft (Nat.shiftLeft (Nat.pow 2 (Nat.add (Nat.sub (Nat.mul 2 cert.S1) cert.r) cert.SC)) cert.emax) (Nat.sub cert.g 1))

end Direct8.V2
