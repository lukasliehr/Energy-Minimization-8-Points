import ThomsonCompact.Target.Core


/-!
# Version 2 of the direct check: exact integer rows (kernel code, `Init` only)

A *row* is an integer `∑ₖ cₖ 2^(W k)`: a list of polynomials in `x` (the *blocks*, `g` slots each) with integer
coefficients. All operations on rows are exact operations on integers (sums, products with scalars, products of
rows), so their meaning is a ring identity; digits are read only where a block is taken out of a row or where a
norm is computed.

Signed integers are pairs of naturals: `PN` is the difference `p - n`, `SN` is sign and magnitude.
-/

set_option autoImplicit false

namespace Direct8.V2
open ThomsonCompact.Packed

/-- A scalar `±q`. -/
abbrev Sc := Bool × Nat

/-- sign and magnitude -/
structure SN where
  ng : Bool
  m : Nat

/-- the difference `p - n` -/
structure PN where
  p : Nat
  n : Nat

def bxor (a b : Bool) : Bool := cond a (cond b false true) b

def PN.norm (a : PN) : SN := cond (Nat.ble a.n a.p) ⟨false, Nat.sub a.p a.n⟩ ⟨true, Nat.sub a.n a.p⟩

def scMul (a b : Sc) : Sc := (bxor a.1 b.1, Nat.mul a.2 b.2)

def scI : Int → Sc
  | Int.ofNat n => (false, n)
  | Int.negSucc n => (true, Nat.succ n)

/-- a literal `2 m + sign` -/
def snLit (b : Nat) : SN := ⟨Nat.beq (Nat.land b 1) 1, Nat.shiftRight b 1⟩

/-! ## Linear combinations -/

/-- `(p, n) + ∑ ±qᵢ · rowᵢ` -/
def linGo : List Sc → List SN → Nat → Nat → PN
  | s :: qs, r :: rs, p, n =>
    cond (bxor s.1 r.ng) (linGo qs rs p (Nat.add n (Nat.mul r.m s.2))) (linGo qs rs (Nat.add p (Nat.mul r.m s.2)) n)
  | _, _, p, n => ⟨p, n⟩

/-- `linGo` with recursors: the form that the kernel evaluates fastest. -/
@[implemented_by linGo]
def linGoR : List Sc → List SN → Nat → Nat → PN :=
  @List.rec Sc (fun _ => List SN → Nat → Nat → PN) (fun _ p n => ⟨p, n⟩)
    (fun s _ ih rs p n => @List.casesOn SN (fun _ => PN) rs ⟨p, n⟩
      (fun r rs' => cond (bxor s.1 r.ng) (ih rs' p (Nat.add n (Nat.mul r.m s.2)))
        (ih rs' (Nat.add p (Nat.mul r.m s.2)) n)))

def lin (qs : List Sc) (rows : List SN) : PN := linGoR qs rows 0 0

/-- `∑ |qᵢ|` -/
def sumAbs : List Sc → Nat
  | [] => 0
  | s :: qs => Nat.add s.2 (sumAbs qs)

/-! ## Rows from lists of blocks -/

/-- `(p, n) + ∑ₖ ±blockₖ 2^(pos k)`: the positions start at `off` and move by `stp` (downwards if `down`). -/
def packGo (stp : Nat) (down : Bool) : List Nat → Nat → Nat → Nat → PN
  | [], _, p, n => ⟨p, n⟩
  | b :: bs, off, p, n =>
    let m := Nat.shiftLeft (Nat.shiftRight b 1) off
    let off' := cond down (Nat.sub off stp) (Nat.add off stp)
    cond (Nat.beq (Nat.land b 1) 1) (packGo stp down bs off' p (Nat.add n m)) (packGo stp down bs off' (Nat.add p m) n)

/-! ## Digits

The digits of a row are read from the biased number `row + H ∑ₖ 2^(W k)` (`H = 2^(W-1)`), whose digits are the
coefficients plus `H`. -/

/-- parameters of the rows -/
structure Shp where
  W : Nat
  g : Nat
  /-- bits of a block -/
  G : Nat
  /-- rounding of the blocks that are taken out of products (bits) -/
  r : Nat
  maskG : Nat
  modW : Nat
  /-- `2^(W-1)` in the slots of one block -/
  hbG : Nat
  /-- the mask of the rounding in the slots of one block -/
  rmG : Nat
  /-- the bias of a rounded block -/
  hbR : Nat

def mkShp (W g r : Nat) : Shp :=
  let G := Nat.mul W g
  let hb := Nat.mul (Nat.pow 2 (Nat.sub W 1)) (ones W g)
  { W := W, g := g, G := G, r := r, maskG := Nat.sub (Nat.pow 2 G) 1, modW := Nat.sub (Nat.pow 2 W) 1,
    hbG := hb, rmG := Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 r)) (ones W g), hbR := Nat.shiftRight hb r }

/-- the bias of a row with `n` slots -/
def biasOf (W n : Nat) : Nat := Nat.mul (Nat.pow 2 (Nat.sub W 1)) (ones W n)

/-- the biased number of `p - n` -/
def biased (bias : Nat) (a : PN) : Nat := Nat.sub (Nat.add bias a.p) a.n

/-- The block at the bit offset `src` of a biased row, rounded down by `r` bits in every slot (biased with
`hbR`). -/
def takeR (sh : Shp) (X src : Nat) : Nat :=
  Nat.shiftRight (Nat.land (Nat.land (Nat.shiftRight X src) sh.maskG) sh.rmG) sh.r

/-- packed magnitudes of the digits of a biased number with `n` slots (the formula of `Packed.pabs`) -/
def pabsB (W : Nat) (bias maskAll X : Nat) : Nat :=
  let h := Nat.land X bias
  let pm := Nat.mul (Nat.shiftRight h (Nat.sub W 1)) (Nat.sub (Nat.pow 2 W) 1)
  Nat.add (Nat.sub (Nat.land X pm) h) (Nat.sub (Nat.sub bias h) (Nat.land X (Nat.sub maskAll pm)))

/-- sum of the digits of the slots of a mask -/
def dsum (modW A mask : Nat) : Nat := Nat.mod (Nat.land A mask) modW

/-- `∑ |coefficients|` of a signed number with `n` slots -/
def normOf (W n : Nat) (a : PN) : Nat :=
  let bias := biasOf W n
  Nat.mod (pabsB W bias (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (biased bias a)) (Nat.sub (Nat.pow 2 W) 1)

/-- constants of the test of the digits of a literal -/
structure DigC where
  o : Nat
  hi : Nat

def mkDigC (W n cb : Nat) : DigC :=
  ⟨Nat.mul (Nat.pow 2 cb) (ones W n), Nat.mul (Nat.sub (Nat.pow 2 W) (Nat.pow 2 (Nat.add cb 1))) (ones W n)⟩

/-- all digits of a literal `2 m + sign` (`n` slots) are below `2^cb` in absolute value: the literal plus
`2^cb` in every slot has no bit above `cb` in any slot -/
def digitsOk (d : DigC) (b : Nat) : Bool :=
  Nat.ble (Nat.shiftRight b 1) d.o &&
    Nat.beq (Nat.land (cond (Nat.beq (Nat.land b 1) 1) (Nat.sub d.o (Nat.shiftRight b 1)) (Nat.add d.o (Nat.shiftRight b 1))) d.hi) 0

/-! ## Scalars of the features at an integer point

The raw features of a family are products `start · g^i h^j k^l` of three generators; the lists run over `l`,
then `j`, then `i`, with the numbers of `i` given by a shape. -/

/-- `x, x g, x g², …` (`n` terms), then `rest` -/
def runI (g : Sc) : Nat → Sc → List Sc → List Sc
  | 0, _, rest => rest
  | n + 1, x, rest => x :: runI g n (scMul x g) rest

def runJ (g h : Sc) : List Nat → Sc → List Sc → List Sc
  | [], _, rest => rest
  | c :: cs, x, rest => runI g c x (runJ g h cs (scMul x h) rest)

def runK (g h k : Sc) : List (List Nat) → Sc → List Sc → List Sc
  | [], _, rest => rest
  | cs :: css, x, rest => runJ g h cs x (runK g h k css (scMul x k) rest)

/-- generators and start values (by the kind of the start) of one evaluation of a family -/
structure Gen where
  g : Sc
  h : Sc
  k : Sc
  st : List Sc

/-- a group of raw features: the kind of the start and the shape -/
abbrev Grp := Nat × List (List Nat)

def groupsSc (ge : Gen) : List Grp → List Sc
  | [] => []
  | gr :: grs => runK ge.g ge.h ge.k gr.2 (ge.st.getD gr.1 (false, 0)) (groupsSc ge grs)

/-! ## Small signed integers as residues modulo `2^64` -/

def m64 : Nat := 18446744073709551616
def mask64 : Nat := 18446744073709551615
def half64 : Nat := 9223372036854775808

def madd (a b : Nat) : Nat := Nat.land (Nat.add a b) mask64
def mmul (a b : Nat) : Nat := Nat.land (Nat.mul a b) mask64
def msub (a b : Nat) : Nat := Nat.land (Nat.add a (Nat.sub m64 b)) mask64
/-- sign and magnitude of a residue -/
def mSc (x : Nat) : Sc := cond (Nat.blt x half64) (false, x) (true, Nat.sub m64 x)

/-! ## Linear combinations with the scalars of a family, without signs

The scalars `z` are residues modulo `2^64`; a row `Z` (a residue modulo a power of two, with further slots
above it) is multiplied by `z + 2^63` (the residue plus `2^63` modulo `2^64`), a natural number. So the sum is a
sum of naturals, and the signed sum is `acc - 2^63 ∑ Z` modulo the power of two. The rows are nested as the
scalars are generated: groups, then the exponents of `k`, of `h`, of `g`. -/

/-- `acc + ∑ₜ Zₜ · ((x gᵗ + 2^63) mod 2^64)` -/
def accI (g : Nat) : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | Z :: rs, x, acc => accI g rs (Nat.land (Nat.mul x g) mask64) (Nat.add acc (Nat.mul Z (Nat.land (Nat.add half64 x) mask64)))

@[implemented_by accI]
def accIR (g : Nat) : List Nat → Nat → Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun Z _ ih x acc => ih (Nat.land (Nat.mul x g) mask64) (Nat.add acc (Nat.mul Z (Nat.land (Nat.add half64 x) mask64))))

def accJ (g h : Nat) : List (List Nat) → Nat → Nat → Nat
  | [], _, acc => acc
  | rj :: r, x, acc => accJ g h r (Nat.land (Nat.mul x h) mask64) (accIR g rj x acc)

@[implemented_by accJ]
def accJR (g h : Nat) : List (List Nat) → Nat → Nat → Nat :=
  @List.rec (List Nat) (fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun rj _ ih x acc => ih (Nat.land (Nat.mul x h) mask64) (accIR g rj x acc))

def accK (g h k : Nat) : List (List (List Nat)) → Nat → Nat → Nat
  | [], _, acc => acc
  | rk :: r, x, acc => accK g h k r (Nat.land (Nat.mul x k) mask64) (accJR g h rk x acc)

/-- generators and start values (by the kind of the start) as residues -/
structure GenM where
  g : Nat
  h : Nat
  k : Nat
  st : List Nat

/-- the rows of a group, nested, with the kind of its start -/
abbrev GRows := Nat × List (List (List Nat))

@[implemented_by accK]
def accKR (g h k : Nat) : List (List (List Nat)) → Nat → Nat → Nat :=
  @List.rec (List (List Nat)) (fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun rk _ ih x acc => ih (Nat.land (Nat.mul x k) mask64) (accJR g h rk x acc))

def accG (g h k : Nat) (st : List Nat) : List GRows → Nat → Nat
  | [], acc => acc
  | gr :: grs, acc => accG g h k st grs (accKR g h k gr.2 (st.getD gr.1 0) acc)

@[implemented_by accG]
def accGR (g h k : Nat) (st : List Nat) : List GRows → Nat → Nat :=
  @List.rec GRows (fun _ => Nat → Nat) (fun acc => acc)
    (fun gr _ ih acc => ih (accKR g h k gr.2 (st.getD gr.1 0) acc))

/-- split a list of rows as a shape: for every `k` the lists over `j` of the rows over `i` -/
def nestJ : List Nat → List Nat → List (List Nat) × List Nat
  | [], rows => ([], rows)
  | c :: cs, rows => let r := nestJ cs (rows.drop c); (rows.take c :: r.1, r.2)

def nestK : List (List Nat) → List Nat → List (List (List Nat)) × List Nat
  | [], rows => ([], rows)
  | cs :: css, rows => let a := nestJ cs rows; let r := nestK css a.2; (a.1 :: r.1, r.2)

def nestG : List Grp → List Nat → List GRows
  | [], _ => []
  | gr :: grs, rows => let a := nestK gr.2 rows; (gr.1, a.1) :: nestG grs a.2

/-- `acc + ∑ lᵢ · rowᵢ` -/
def dotGo : List Nat → List Nat → Nat → Nat
  | l :: ls, r :: rs, acc => dotGo ls rs (Nat.add acc (Nat.mul r l))
  | _, _, acc => acc

@[implemented_by dotGo]
def dotGoR : List Nat → List Nat → Nat → Nat :=
  @List.rec Nat (fun _ => List Nat → Nat → Nat) (fun _ acc => acc)
    (fun l _ ih rs acc => @List.casesOn Nat (fun _ => Nat) rs acc (fun r rs' => ih rs' (Nat.add acc (Nat.mul r l))))

/-- the residue of a signed number modulo `2^K` (`twoK = 2^K`) -/
def resOf (twoK : Nat) (a : SN) : Nat := cond a.ng (Nat.sub twoK a.m) a.m

/-- sign and magnitude of a biased number -/
def unbias (bias X : Nat) : SN := cond (Nat.ble bias X) ⟨false, Nat.sub X bias⟩ ⟨true, Nat.sub bias X⟩

def addS (ng : Bool) (m : Nat) (a : PN) : PN := cond ng ⟨a.p, Nat.add a.n m⟩ ⟨Nat.add a.p m, a.n⟩

def natMax : List Nat → Nat
  | [] => 0
  | a :: as => Nat.max a (natMax as)

def allB : List Bool → Bool
  | [] => true
  | a :: as => a && allB as

def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && natListEq as bs
  | _, _ => false

def natMem (m : Nat) : List Nat → Bool
  | [] => false
  | a :: as => Nat.beq a m || natMem m as

/-- the magnitudes of residues -/
def absL : List Nat → List Nat
  | [] => []
  | x :: xs => (mSc x).2 :: absL xs

/-- the generators of the magnitudes of the scalars of a family -/
def absGen (ge : GenM) : GenM := ⟨(mSc ge.g).2, (mSc ge.h).2, (mSc ge.k).2, absL ge.st⟩

/-- The polynomial of the literal `2 m + sign` (`n` slots) is positive on `[-1, 1]`: twice its constant
coefficient exceeds the sum of the absolute values of its coefficients. -/
def diagOk (W n : Nat) (b : Nat) : Bool :=
  let bias := biasOf W n
  let ng := Nat.beq (Nat.land b 1) 1
  let X := biased bias ⟨cond ng 0 (Nat.shiftRight b 1), cond ng (Nat.shiftRight b 1) 0⟩
  Nat.blt (Nat.mod (pabsB W bias (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) X) (Nat.sub (Nat.pow 2 W) 1))
    (Nat.mul 2 (Nat.sub (Nat.land X (Nat.sub (Nat.pow 2 W) 1)) (Nat.pow 2 (Nat.sub W 1))))

end Direct8.V2
