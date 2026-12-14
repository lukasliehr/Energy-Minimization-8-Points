import Direct8.Kernel
import Direct8.V2.Basic


/-!
# Version 2, stage A: the data of the certificate and its consistency with the kernel features

The certificate gives, for every Gram block, the polynomial matrix `N L` directly (rows: raw features, scaled;
columns: the transformed kernel features). Its rows of the free features are `L` (lower triangular with a
positive diagonal, which is checked). The rows of the pivot features are data too; they are right if the
transformed features vanish at the contact triples, and the check of this gives the error bound of these rows,
with a witness of the inverse of the contact matrix.

Every number whose digits are read is bounded before: the flags contain these bounds.
-/

set_option autoImplicit false

namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8

/-! ## The certificate -/

/-- A scalar block. The raw features are those of `groups`, in the order in which the scalars are generated.
`rows`: for every raw feature the blocks `2 m + sign` of its row, columns ascending. `free`: the rows of the free
features, in the order of the block (the factor `L`). `gath`: the directions, (from the Hankel product, source
block); the direction `e` of the list is the block `base + e` of the row of a point. -/
structure SSpec where
  n : Nat
  wk : Nat
  third : Bool
  par : Bool
  fam : Nat
  groups : List Grp
  free : List Nat
  rows : List (List Nat)
  gath : List (Bool × Nat)

/-- A moment block. `gath`: the directions, (source block `i + n k`, diagonal). -/
structure MSpec where
  n : Nat
  rows : List (List Nat)
  gath : List (Nat × Bool)

/-- A contact family: pivot features (as groups), contact rows `(l₀, l₁, l₂, component)` and the witness of the
inverse of the contact matrix (for every pivot the list over the contact rows). -/
structure Fam2 where
  par : Bool
  groups : List Grp
  rows : List (Nat × Nat × Nat × Bool)
  U : List (List Nat)

structure Cert2 where
  /-- half of the degree of the cell -/
  d : Nat
  g : Nat
  r : Nat
  S1 : Nat
  SU : Nat
  cb : Nat
  cbU : Nat
  r2 : Nat
  fams : List Fam2
  /-- witnesses of the reciprocals of the moment pivots: positive and negative part -/
  rw : List (Nat × Nat)
  mpiv : List Nat
  ms : List MSpec
  ss : List SSpec
  /-- the points `(Y + 8)`, `Y / 8` the coordinates -/
  pts : List (Nat × Nat × Nat)
  /-- the points have the coordinates `Y ∈ {-8, …, cube}`, `8 ≤ cube ≤ 10` (`cube = 8`: the cube `[-1, 1]³`;
  larger: values outside of it. The degree 18 needs one: the 17 values of the cube do not determine a compatible
  polynomial of the degree 18) -/
  cube : Nat := 8
  es : List Nat
  emax : Nat
  nC : Nat
  SC : Nat
  cbC : Nat
  C : List (List Nat)
  /-- bounds of the coefficients and of the errors of the rows of the points -/
  rbB : Nat
  eB : Nat
  /-- bounds of the rows of the test: the sums of the directions and the right-hand sides -/
  qB : Nat
  eT : Nat

/-! ## The raw features of the groups -/

def tagsI (kind j k : Nat) : Nat → Nat → List Ft → List Ft
  | 0, _, rest => rest
  | n + 1, i, rest => ⟨kind, i, j, k⟩ :: tagsI kind j k n (i + 1) rest

def tagsJ (kind k : Nat) : List Nat → Nat → List Ft → List Ft
  | [], _, rest => rest
  | c :: cs, j, rest => tagsI kind j k c 0 (tagsJ kind k cs (j + 1) rest)

def tagsK (kind : Nat) : List (List Nat) → Nat → List Ft → List Ft
  | [], _, rest => rest
  | cs :: css, k, rest => tagsJ kind k cs 0 (tagsK kind css (k + 1) rest)

/-- the raw features of a list of groups, in the order of `groupsSc` -/
def groupTags : List Grp → List Ft
  | [] => []
  | gr :: grs => tagsK gr.1 gr.2 0 (groupTags grs)

/-- the kinds of the groups fit the generators: `4, 5` for the parity families, `0 … 3` for the others -/
def kindsOk (par : Bool) : List Grp → Bool
  | [] => true
  | gr :: grs => cond par (Nat.ble 4 gr.1 && Nat.ble gr.1 5) (Nat.ble gr.1 3) && kindsOk par grs

/-! ## Features with Taylor models (at the contact triples) -/

def runIT (c : Ctx) (g : TM) : Nat → TM → List TM → List TM
  | 0, _, rest => rest
  | n + 1, x, rest => x :: runIT c g n (rmul c x g) rest

def runJT (c : Ctx) (g h : TM) : List Nat → TM → List TM → List TM
  | [], _, rest => rest
  | m :: ms, x, rest => runIT c g m x (runJT c g h ms (rmul c x h) rest)

def runKT (c : Ctx) (g h k : TM) : List (List Nat) → TM → List TM → List TM
  | [], _, rest => rest
  | ms :: mss, x, rest => runJT c g h ms x (runKT c g h k mss (rmul c x k) rest)

structure GenT where
  g : TM
  h : TM
  k : TM
  st : List TM

def groupsT (c : Ctx) (ge : GenT) : List Grp → List TM
  | [] => []
  | gr :: grs => runKT c ge.g ge.h ge.k gr.2 (ge.st.getD gr.1 zeroTM) (groupsT c ge grs)

/-- The generators and the start values at the contact triple of a row. -/
def genT (c : Ctx) (cts : List TM) (par : Bool) (r : Nat × Nat × Nat × Bool) : GenT :=
  let y0 := cts.getD r.1 zeroTM
  let y1 := cts.getD r.2.1 zeroTM
  let y2 := cts.getD r.2.2.1 zeroTM
  let pm := refresh c (tsub c y1 y2)
  cond par
    ⟨y0, refresh c (add c y1 y2), rmul c y1 y2, [tone c, tone c, tone c, tone c, tone c, pm]⟩
    (let s1 := refresh c (add c (add c y0 y1) y2)
     let th := tthird c s1
     let p0 := refresh c (tsub c y0 th)
     let p1 := refresh c (tsub c y1 th)
     let p2 := refresh c (tsub c y2 th)
     let sq := add c (add c (rmul c p0 p0) (rmul c p1 p1)) (rmul c p2 p2)
     ⟨s1, refresh c (add c (add c (rmul c y0 y1) (rmul c y0 y2)) (rmul c y1 y2)), rmul c (rmul c y0 y1) y2,
      [tone c, rmul c (rmul c (tsub c y0 y1) (tsub c y0 y2)) pm, cond r.2.2.2 pm p0,
       cond r.2.2.2 (rmul c pm (add c p1 p2)) (refresh c (tsub c (rmul c p0 p0) (tthird c sq)))]⟩)

/-- The scale of a raw feature: its value at `Y / 8` is an integer over `kap`. -/
def kap (f : Ft) : Nat :=
  match f.kind with
  | 0 => Nat.pow 8 (f.i + 2 * f.j + 3 * f.k)
  | 1 => Nat.pow 8 (3 + f.i + 2 * f.j + 3 * f.k)
  | 2 => Nat.mul 27 (Nat.pow 8 (1 + f.i + 2 * f.j + 3 * f.k))
  | 3 => Nat.mul 27 (Nat.pow 8 (2 + f.i + 2 * f.j + 3 * f.k))
  | 4 => Nat.pow 8 (f.i + f.j + 2 * f.k)
  | _ => Nat.pow 8 (1 + f.i + f.j + 2 * f.k)

/-- the signed integer of the polynomial of a model -/
def tmSN (c : Ctx) (T : TM) : SN :=
  cond (Nat.blt T.v (Nat.pow 2 (Nat.sub c.K 1))) ⟨false, T.v⟩ ⟨true, Nat.sub c.twoK T.v⟩

/-- the scaled values as scalars -/
def tmScalars (c : Ctx) : List TM → List Nat → List Sc
  | T :: Ts, k :: ks => ((tmSN c T).ng, Nat.mul (tmSN c T).m k) :: tmScalars c Ts ks
  | _, _ => []

/-- `∑ κ e`: the errors of the scaled values -/
def tmErr : List TM → List Nat → Nat
  | T :: Ts, k :: ks => Nat.add (Nat.mul k T.e) (tmErr Ts ks)
  | _, _ => 0

/-- the errors `κ e` of the scaled values -/
def tmErrL : List TM → List Nat → List Nat
  | T :: Ts, k :: ks => Nat.mul k T.e :: tmErrL Ts ks
  | _, _ => []

/-- the bounds `κ s` of the sums of the coefficients of the scaled values -/
def tmBoundL : List TM → List Nat → List Nat
  | T :: Ts, k :: ks => Nat.mul k T.s :: tmBoundL Ts ks
  | _, _ => []

/-- `∑ aₖ bₖ` -/
def dotN : List Nat → List Nat → Nat
  | a :: as, b :: bs => Nat.add (Nat.mul a b) (dotN as bs)
  | _, _ => 0

def tmOk : List TM → Bool
  | [] => true
  | T :: Ts => T.ok && tmOk Ts

/-- `(p, n) + ∑ ±qᵥ 2^(G v)` for scalars -/
def packSc (G : Nat) : List Sc → Nat → Nat → Nat → PN
  | [], _, p, n => ⟨p, n⟩
  | s :: ss, off, p, n =>
    cond s.1 (packSc G ss (Nat.add off G) p (Nat.add n (Nat.shiftLeft s.2 off)))
      (packSc G ss (Nat.add off G) (Nat.add p (Nat.shiftLeft s.2 off)) n)

def litSc (b : Nat) : Sc := (Nat.beq (Nat.land b 1) 1, Nat.shiftRight b 1)

def cdivN (a b : Nat) : Nat := Nat.div (Nat.add a (Nat.sub b 1)) b

def sumN : List Nat → Nat
  | [] => 0
  | a :: as => Nat.add a (sumN as)

/-! ## The contact families -/

/-- generators that bound the scalars at all points with `|Y| ≤ R`: `R, 2 R, R²` and the start values
`1, 2 R` of the parity families, `3 R, 3 R², R³` and `1, 8 R³, 54 R, 216 R²` of the invariant ones -/
def boundGen (R : Nat) (par : Bool) : Gen :=
  cond par
    ⟨(false, R), (false, Nat.mul 2 R), (false, Nat.mul R R),
      [(false, 1), (false, 1), (false, 1), (false, 1), (false, 1), (false, Nat.mul 2 R)]⟩
    ⟨(false, Nat.mul 3 R), (false, Nat.mul 3 (Nat.mul R R)), (false, Nat.mul R (Nat.mul R R)),
      [(false, 1), (false, Nat.mul 8 (Nat.mul R (Nat.mul R R))), (false, Nat.mul 54 R), (false, Nat.mul 216 (Nat.mul R R))]⟩

/-- the triples of contact labels: the permutations of the representatives of the five orbits -/
def contactLabels : List (Nat × Nat × Nat) :=
  [(0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0), (0, 3, 3), (3, 0, 3), (3, 3, 0),
   (0, 2, 3), (0, 3, 2), (2, 0, 3), (2, 3, 0), (3, 0, 2), (3, 2, 0),
   (1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 1, 2), (3, 2, 1)]

def lblMem (a b c : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | t :: ts => (Nat.beq t.1 a && Nat.beq t.2.1 b && Nat.beq t.2.2 c) || lblMem a b c ts

def labelsOk : List (Nat × Nat × Nat × Bool) → Bool
  | [] => true
  | r :: rs => lblMem r.1 r.2.1 r.2.2.1 contactLabels && labelsOk rs

/-- generators at the contact rows, the bound of the columns of `U` and the flag of the family -/
structure FamP where
  gens : List GenT
  par : Bool
  un : Nat
  qn : Nat
  /-- the pivot features and, for each, the bound of its row of the inverse of the contact matrix -/
  tags : List Ft
  cuL : List Nat
  ok : Bool

/-- The rows of `U V - I` for the pivots `j, j + 1, …`: the maximum of their norms (with the errors of the
values), the maximum of the norms of the rows of `U`, these norms, and the flag: the digits of `U`, and the
bound of the sum of the digits of the products (`tmax` bounds the sum of the coefficients of the scaled values
of a contact row). -/
def famCols (sh : Shp) (dU : DigC) (nR : Nat) (one emax tmax : Nat) (vcols : List SN) :
    List (List Nat) → Nat → Nat × Nat × List Nat × Bool
  | [], _ => (0, 0, [], true)
  | u :: us, j =>
    let col := linGoR (u.map litSc) vcols 0 0
    let nrm := normOf sh.W (Nat.mul nR sh.g) ⟨col.p, Nat.add col.n (Nat.shiftLeft one (Nat.mul sh.G j))⟩
    let cu := normOf sh.W (Nat.mul nR sh.g) (packGo sh.G false u 0 0 0)
    let r := famCols sh dU nR one emax tmax vcols us (j + 1)
    (Nat.max (Nat.add nrm (Nat.mul cu emax)) r.1, Nat.max cu r.2.1, cu :: r.2.2.1,
     allB (u.map (digitsOk dU)) && Nat.beq u.length nR &&
      Nat.blt (Nat.add (Nat.mul cu tmax) one) (Nat.pow 2 (Nat.sub sh.W 2)) && r.2.2.2)

def famPrep2 (c : Ctx) (sh : Shp) (cert : Cert2) (cts : List TM) (F : Fam2) : FamP :=
  let tags := groupTags F.groups
  let gens := F.rows.map (genT c cts F.par)
  let kaps := tags.map kap
  let pv := gens.map (fun ge => groupsT c ge F.groups)
  let vcols := pv.map (fun ts => (packSc sh.G (tmScalars c ts kaps) 0 0 0).norm)
  let emax := natMax (pv.map (fun ts => tmErr ts kaps))
  let tmax := natMax (pv.map (fun ts => sumN (tmBoundL ts kaps)))
  let one := Nat.pow 2 (Nat.add cert.SU c.S)
  let r := famCols sh (mkDigC sh.W c.m cert.cbU) F.rows.length one emax tmax vcols F.U 0
  let slack := Nat.add (cdivN (Nat.mul r.2.1 (Nat.mul 2 r.1)) one) 1
  ⟨gens, F.par, r.2.1, r.1, tags, r.2.2.1.map (fun cu => Nat.add cu slack),
   allB (pv.map tmOk) && r.2.2.2 && Nat.ble (Nat.mul 2 r.1) one &&
    Nat.beq F.U.length F.rows.length && Nat.beq tags.length F.rows.length && kindsOk F.par F.groups &&
    labelsOk F.rows &&
    Nat.blt (Nat.mul (Nat.mul F.rows.length c.m) (Nat.pow 2 cert.cbU)) (Nat.pow 2 (Nat.sub sh.W 2))⟩

/-! ## The scalar blocks -/

structure SB where
  n : Nat
  wk : Nat
  third : Bool
  par : Bool
  /-- The rows, nested as the scalars are generated. A row: the residue modulo `2^K` (`K = n G + W`) of the
  number with the column `k` in the slots `0 … hs-1` of the block `k` and the column `n-1-k` in the slots
  `hs … 2hs-1`. -/
  grows : List GRows
  /-- the numbers `(norm of the row) + 2^W (bound of the error of the row)`, nested in the same way -/
  nrows : List GRows
  maskK : Nat
  /-- `bias - 2^63 ∑ Z` modulo `2^K` -/
  c0 : Nat
  maskA : Nat
  maskR : Nat
  shR : Nat
  biasA : Nat
  /-- `2^63 ∑` (rows of the norms) -/
  cM : Nat
  hasH : Bool
  gath : List (Bool × Nat)
  tsrc : Nat
  base : Nat
  biasT : Nat
  biasL : Nat
  cnt : Nat
  phi : Nat
  /-- bound of the sum of the coefficients of the transformed features at a point -/
  sphi : Nat
  sclE : Nat
  divE : Nat
  ok : Bool

def ftEq (a b : Ft) : Bool := Nat.beq a.kind b.kind && Nat.beq a.i b.i && Nat.beq a.j b.j && Nat.beq a.k b.k

def ftMem (f : Ft) : List Ft → Bool
  | [] => false
  | t :: ts => ftEq t f || ftMem f ts

/-- the bound of the row of a pivot feature, `0` for the other features -/
def cuOf : List Ft → List Nat → Ft → Nat
  | t :: ts, c :: cs, f => cond (ftEq t f) c (cuOf ts cs f)
  | _, _, _ => 0

def rowsOk (d : DigC) (n : Nat) : List (List Nat) → Bool
  | [] => true
  | bs :: r => Nat.ble bs.length n && allB (bs.map (digitsOk d)) && rowsOk d n r

/-- The rows `free[0], free[1], …` are the rows `i, i + 1, …` of a lower triangular matrix whose diagonal
entries are positive on `[-1, 1]`. -/
def triOk (W hs : Nat) (rows : List (List Nat)) : List Nat → Nat → Bool
  | [], _ => true
  | m :: ms, i =>
    Nat.beq (rows.getD m []).length (i + 1) && diagOk W hs ((rows.getD m []).getD i 0) && triOk W hs rows ms (i + 1)

/-- every row is a free row or the row of a pivot feature of the family, not both -/
def coverOk (free : List Nat) (ftags : List Ft) : List Ft → Nat → Bool
  | [], _ => true
  | t :: ts, m => bxor (natMem m free) (ftMem t ftags) && coverOk free ftags ts (m + 1)

/-- The values of the transformed features at the contact rows: the maximum of the norms with the errors, and
the flag (with the bound of the digits). -/
def contactMax (c : Ctx) (sh : Shp) (n : Nat) (groups : List Grp) (kaps : List Nat) (asc : List SN) (rowN : List Nat) :
    List GenT → Nat × Bool
  | [] => (0, true)
  | ge :: ges =>
    let ts := groupsT c ge groups
    let ph := linGoR (tmScalars c ts kaps) asc 0 0
    let r := contactMax c sh n groups kaps asc rowN ges
    (Nat.max (Nat.add (normOf sh.W (Nat.mul n sh.g) ph) (dotN (tmErrL ts kaps) rowN)) r.1,
     tmOk ts && Nat.blt (dotN (tmBoundL ts kaps) rowN) (Nat.pow 2 (Nat.sub sh.W 2)) && r.2)

/-- bound of the weights of a block, over all points with `|Y| ≤ R` (`8 ≤ R ≤ 10`): `8 (512 + 2 R³ + 24 R²)` -/
def wBound (R : Nat) : Nat := Nat.add 4096 (Nat.add (Nat.mul 16 (Nat.mul R (Nat.mul R R))) (Nat.mul 192 (Nat.mul R R)))

structure RowsZ where
  rows : List Nat
  metas : List Nat
  sumZ : Nat
  sumM : Nat

/-- the rows of a block (see `SB.grows`, `SB.nrows`) and their sums -/
def zrowsOf (sh : Shp) (n hs twoK maskK : Nat) : List (List Nat) → List Nat → List Nat → RowsZ
  | bs :: r, nm :: nms, cu :: cus =>
    let a := packGo sh.G false bs 0 0 0
    let v := packGo sh.G true bs (Nat.add (Nat.mul sh.G (Nat.sub n 1)) (Nat.mul sh.W hs)) a.p a.n
    let z := resOf twoK (PN.norm v)
    let me := Nat.add nm (Nat.shiftLeft cu sh.W)
    let rr := zrowsOf sh n hs twoK maskK r nms cus
    ⟨z :: rr.rows, me :: rr.metas, Nat.add z rr.sumZ, Nat.add me rr.sumM⟩
  | _, _, _ => ⟨[], [], 0, 0⟩

def anyH : List (Bool × Nat) → Bool
  | [] => false
  | e :: es => e.1 || anyH es

/-- the sources of the directions are blocks of the products -/
def srcOk (lim : Nat) : List (Bool × Nat) → Bool
  | [] => true
  | e :: es => Nat.blt e.2 lim && srcOk lim es

def sblock (c : Ctx) (sh : Shp) (cert : Cert2) (fp : List FamP) (base : Nat) (S : SSpec) : SB :=
  let hs := c.m
  let tags := groupTags S.groups
  let asc := S.rows.map (fun bs => (packGo sh.G false bs 0 0 0).norm)
  let rowN := asc.map (fun a => normOf sh.W (Nat.mul S.n sh.g) ⟨cond a.ng 0 a.m, cond a.ng a.m 0⟩)
  let f := fp.getD S.fam ⟨[], false, 0, 0, [], [], false⟩
  let cm := contactMax c sh S.n S.groups (tags.map kap) asc rowN f.gens
  let zbs := (groupsSc (boundGen cert.cube S.par) S.groups).map (·.2)
  let s := dotN zbs rowN
  let cuRow := tags.map (cuOf f.tags f.cuL)
  let K := Nat.add (Nat.mul sh.G S.n) sh.W
  let twoK := Nat.pow 2 K
  let maskK := Nat.sub twoK 1
  let rz := zrowsOf sh S.n hs twoK maskK S.rows rowN cuRow
  let shR := Nat.mul sh.W hs
  let maskA := Nat.mul (Nat.sub (Nat.pow 2 shR) 1) (ones sh.G S.n)
  let biasA := Nat.mul (Nat.mul (Nat.pow 2 (Nat.sub sh.W 1)) (ones sh.W hs)) (ones sh.G S.n)
  { n := S.n, wk := S.wk, third := S.third, par := S.par,
    grows := nestG S.groups rz.rows, nrows := nestG S.groups rz.metas, maskK := maskK,
    c0 := Nat.land (Nat.add (Nat.add biasA (Nat.shiftLeft biasA shR)) (Nat.sub twoK (Nat.land (Nat.mul half64 rz.sumZ) maskK))) maskK,
    maskA := maskA, maskR := Nat.shiftLeft maskA shR, shR := shR, biasA := biasA,
    cM := Nat.mul half64 rz.sumM,
    hasH := anyH S.gath,
    gath := S.gath.map (fun e => (e.1, Nat.mul sh.G e.2)),
    tsrc := Nat.mul sh.G (Nat.sub S.n 1), base := Nat.mul sh.G base,
    biasT := biasOf sh.W (Nat.mul (Nat.sub (Nat.mul 2 S.n) 1) sh.g),
    biasL := Nat.mul sh.hbR (ones sh.G S.gath.length), cnt := S.gath.length,
    phi := cm.1, sphi := s, sclE := Nat.pow 2 (Nat.add c.S cert.SU),
    divE := Nat.pow 2 (Nat.add (Nat.mul 2 (Nat.add c.S cert.SU)) sh.r),
    ok := f.ok && cm.2 && cond (bxor f.par S.par) false true && kindsOk S.par S.groups &&
      rowsOk (mkDigC sh.W hs cert.cb) S.n S.rows && Nat.beq S.rows.length tags.length &&
      Nat.blt (Nat.mul (wBound cert.cube) (Nat.mul s s)) (Nat.pow 2 (Nat.sub sh.W 2)) &&
      allB (zbs.map (fun z => Nat.blt z (Nat.pow 2 62))) &&
      triOk sh.W hs S.rows S.free 0 && Nat.beq S.free.length S.n && coverOk S.free f.tags tags 0 &&
      srcOk (Nat.sub (Nat.mul 2 S.n) 1) S.gath && Nat.blt 0 S.n &&
      Nat.blt (Nat.mul (Nat.mul S.n hs) (Nat.pow 2 cert.cb)) (Nat.pow 2 (Nat.sub sh.W 2)) }

/-! ## The moment blocks: the pivot rows -/

/-- `momentP k i` for `i ≤ d - k` (Taylor models), as in the first version. -/
def momentPL (c : Ctx) (d : Nat) (IR2 A : TM) (cts : List TM) (k : Nat) : List TM :=
  let ap := powers (rmul c) (tone c) A d
  let pA := powers (rmul c) (tone c) (cts.getD 0 zeroTM) d
  let pB := powers (rmul c) (tone c) (cts.getD 1 zeroTM) d
  let pC := powers (rmul c) (tone c) (cts.getD 2 zeroTM) d
  let pD := powers (rmul c) (tone c) (cts.getD 3 zeroTM) d
  let ir := powers (rmul c) (tone c) IR2 d
  let onep := powers (rmul c) (tone c) (tone c) d
  let cC := powers (rmul c) (tone c) (neg c (addC c false c.twoS 0 IR2)) d
  let cD := powers (rmul c) (tone c) (addC c true c.twoS 0 IR2) d
  momentPs c k ap pA pB pC pD (momentR c k onep onep ap) (momentR c k cC ir ap) (momentR c k cD ir ap) (d - k + 1)

/-- the scales `8^(r + k)` of the rows of the moment block `k` -/
def momKaps (k : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, r => Nat.pow 8 (r + k) :: momKaps k n (r + 1)

/-- `cur, R cur, R² cur, …` -/
def powersR (R : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, cur => cur :: powersR R n (Nat.mul cur R)

/-- the free rows of a moment block: `r, r + 1, …` (`c` of them) without the pivot `p` -/
def momFree (p : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | c + 1, r => cond (Nat.beq r p) (momFree p c (r + 1)) (r :: momFree p c (r + 1))

/-- the sources of the diagonal entries -/
def diagSrc (n : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | c + 1, i => Nat.mul i (n + 1) :: diagSrc n c (i + 1)

def flagged : List (Nat × Bool) → List Nat
  | [] => []
  | e :: es => cond e.2 (e.1 :: flagged es) (flagged es)

def srcOkM (lim : Nat) : List (Nat × Bool) → Bool
  | [] => true
  | e :: es => Nat.blt e.1 lim && srcOkM lim es

/-- the keys `(k, p)` of the moment pivots of the Lean proof (`momentPivotKey`) -/
def pivKeyOk (k p : Nat) : Bool :=
  (Nat.beq k 0 && Nat.beq p 0) || (Nat.beq k 1 && Nat.beq p 3) || (Nat.beq k 2 && Nat.beq p 2) ||
    (Nat.beq k 3 && Nat.beq p 1) || (Nat.beq k 4 && Nat.beq p 0) || (Nat.beq k 5 && Nat.beq p 0) ||
    (Nat.beq k 1 && Nat.beq p 1) || (Nat.beq k 2 && Nat.beq p 0) || (Nat.beq k 6 && Nat.beq p 0) ||
    (Nat.beq k 7 && Nat.beq p 0) || (Nat.beq k 8 && Nat.beq p 0)

/-- A moment block: rows (ascending layout, layout with the stride `n`), the error of the transformed features
at the values of the grid (units `2^-(S1 + 2 S)`; the error of the row of the pivot `p` enters with `(U / 8)^p`,
`|U| ≤ cube`), the bound of the sum of the coefficients of the transformed features at a value of the grid. -/
structure MB where
  n : Nat
  asc : List SN
  str : List SN
  eps : Nat
  sphi : Nat
  ok : Bool

def mblock (c : Ctx) (sh : Shp) (cert : Cert2) (IR2 A : TM) (cts : List TM) (k : Nat) (S : MSpec) : MB :=
  let asc := S.rows.map (fun bs => (packGo sh.G false bs 0 0 0).norm)
  let rowN := asc.map (fun a => normOf sh.W (Nat.mul S.n sh.g) ⟨cond a.ng 0 a.m, cond a.ng a.m 0⟩)
  let Ps := momentPL c cert.d IR2 A cts k
  let kaps := momKaps k (S.n + 1) 0
  let res := linGoR (tmScalars c Ps kaps) asc 0 0
  let rn := Nat.add (normOf sh.W (Nat.mul S.n sh.g) res) (dotN (tmErrL Ps kaps) rowN)
  let p := cert.mpiv.getD k 0
  let w := cert.rw.getD k (0, 0)
  let ri := recip c (Ps.getD p zeroTM) (ofPQ c w.1 w.2 0)
  { n := S.n, asc := asc,
    str := S.rows.map (fun bs => (packGo (Nat.mul sh.G S.n) false bs 0 0 0).norm),
    eps := cdivN (Nat.mul (Nat.mul rn (rangeX c ri)) (Nat.pow cert.cube p)) (Nat.pow 8 (Nat.add k p)),
    sphi := dotN (powersR cert.cube (S.n + 1) 1) rowN,
    ok := tmOk Ps && ri.ok && rowsOk (mkDigC sh.W c.m cert.cb) S.n S.rows && Nat.beq S.rows.length (S.n + 1) &&
      Nat.beq (Nat.add S.n k) cert.d && Nat.ble p S.n && pivKeyOk k p &&
      Nat.blt (dotN (tmBoundL Ps kaps) rowN) (Nat.pow 2 (Nat.sub sh.W 2)) &&
      triOk sh.W c.m S.rows (momFree p (S.n + 1) 0) 0 &&
      natListEq (flagged S.gath) (diagSrc S.n S.n 0) && srcOkM (Nat.mul S.n S.n) S.gath &&
      Nat.blt (Nat.mul (Nat.mul S.n c.m) (Nat.pow 2 cert.cb)) (Nat.pow 2 (Nat.sub sh.W 2)) }

end Direct8.V2
