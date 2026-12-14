import ThomsonCompact.Target.Core


/-!
# Direct check of the height model of a cell

The height `a(s)` of the antiprism is the root of the stationarity equation

    F(s, a) = 16 d_A^(-q) + 16 d_B^(-q) - 8 (2 + √2) d_C^(-q) - 8 (2 - √2) d_D^(-q),   q = 1 + s / 2,

with the squared distances `d_A = 2 (1 - a)`, `d_B = 2 d_A`, `d_C, d_D = 2 ((1 + a) ∓ (1 - a) / √2)`.
For a polynomial `p` (the data of the height model) and a bound `e` the check evaluates, with the packed Taylor
models of the existing proof,

    H(s, a) = F(s, a) / (16 d_C^(-q))
            = exp(-q (l_A - l_C)) + exp(-q (l_A + log 2 - l_C)) - (1 - 1/√2) exp(-q (l_D - l_C)) - (1 + 1/√2)

(`l = log d`) at `a = p - e` and `a = p + e` on the whole cell and tests `H(s, p - e) < 0 < H(s, p + e)`. The
equation has one root in `(0, 1)`, so it lies between `p - e` and `p + e` (`Sound.lean`). The division by
`d_C^(-q)` keeps the values of the order 1 (the terms of `F` vary over a cell by large factors).
-/

set_option autoImplicit false

namespace Direct8.Root
open ThomsonCompact.Packed ThomsonCompact.Target

/-- `d_A = 2 (1 - a)` -/
def dAT (c : Ctx) (A : TM) : TM := smul c false (Nat.mul 2 c.twoS) 0 (oneSub c A)

/-- `(1 - a) / √2` -/
def wT (c : Ctx) (IR2 A : TM) : TM := mul c IR2 (oneSub c A)

/-- `1 + a` -/
def uT (c : Ctx) (A : TM) : TM := addC c false c.twoS 0 A

/-- `d_C = 2 ((1 + a) - (1 - a) / √2)` -/
def dCT (c : Ctx) (IR2 A : TM) : TM :=
  smul c false (Nat.mul 2 c.twoS) 0 (add c (uT c A) (neg c (wT c IR2 A)))

/-- `d_D = 2 ((1 + a) + (1 - a) / √2)` -/
def dDT (c : Ctx) (IR2 A : TM) : TM :=
  smul c false (Nat.mul 2 c.twoS) 0 (add c (uT c A) (wT c IR2 A))

def lAT (c : Ctx) (P : Par) (A : TM) : TM := logTM c P.nL P.nE P.jE P.cA P.gA P.lA (dAT c A)

def lCT (c : Ctx) (P : Par) (A : TM) : TM :=
  logTM c P.nL P.nE P.jE P.cC P.gC P.lC (dCT c (ir2TM c P.r2) A)

def lDT (c : Ctx) (P : Par) (A : TM) : TM :=
  logTM c P.nL P.nE P.jE P.cD P.gD P.lD (dDT c (ir2TM c P.r2) A)

/-- `q = (s + 2) / 2` -/
def qT (c : Ctx) (sT : TM) : TM :=
  smul c false (Nat.pow 2 (Nat.sub c.S 1)) 0 (addC c false (Nat.mul 2 c.twoS) 0 sT)

/-- `exp (-q l)` -/
def powE (c : Ctx) (nX jX : Nat) (Q L : TM) : TM := expR c nX jX (neg c (mul c Q L))

def eAT (c : Ctx) (P : Par) (nX jX : Nat) (sT A : TM) : TM :=
  powE c nX jX (qT c sT) (add c (lAT c P A) (neg c (lCT c P A)))

def eBT (c : Ctx) (P : Par) (nX jX : Nat) (sT A : TM) : TM :=
  powE c nX jX (qT c sT) (add c (add c (lAT c P A) (ln2TM c P)) (neg c (lCT c P A)))

def eDT (c : Ctx) (P : Par) (nX jX : Nat) (sT A : TM) : TM :=
  powE c nX jX (qT c sT) (add c (lDT c P A) (neg c (lCT c P A)))

/-- `H(s, a)` -/
def rootH (c : Ctx) (P : Par) (nX jX : Nat) (sT A : TM) : TM :=
  add c (add c (eAT c P nX jX sT A) (eBT c P nX jX sT A))
    (neg c (add c (add c (eDT c P nX jX sT A) (neg c (mul c (ir2TM c P.r2) (eDT c P nX jX sT A))))
      (addC c false c.twoS 0 (ir2TM c P.r2))))

/-- the flags of the Taylor models of `rootH` -/
def hOk (c : Ctx) (P : Par) (nX jX : Nat) (sT A : TM) : Bool :=
  (ir2TM c P.r2).ok && (ln2TM c P).ok && Nat.ble 1 c.S &&
  (dAT c A).ok && (dCT c (ir2TM c P.r2) A).ok && (dDT c (ir2TM c P.r2) A).ok &&
  (lAT c P A).ok && (lCT c P A).ok && (lDT c P A).ok && (qT c sT).ok &&
  (eAT c P nX jX sT A).ok && (eBT c P nX jX sT A).ok && (eDT c P nX jX sT A).ok &&
  (rootH c P nX jX sT A).ok

/-- `T > 0` on `[-1, 1]`: the range of `T - κ 2^-S` is below `κ 2^-S` -/
def posOK (c : Ctx) (κ : Nat) (T : TM) : Bool :=
  (addC c true κ 0 T).ok && Nat.blt (rangeX c (addC c true κ 0 T)) κ

/-- `T < 0` on `[-1, 1]` -/
def negOK (c : Ctx) (κ : Nat) (T : TM) : Bool := posOK c κ (neg c T)

/-- `p - e 2^-S` -/
def loT (c : Ctx) (aP aQ e : Nat) : TM := addC c true e 0 (ofPQ c aP aQ 0)

/-- `p + e 2^-S` -/
def hiT (c : Ctx) (aP aQ e : Nat) : TM := addC c false e 0 (ofPQ c aP aQ 0)

/-- **The check of the height model** `ofPQ c1 aP aQ e` of a cell: `c1` the context of the cell, `c` the context
of the check (the same slots, an order at least that of `c1`), `sT` the exponent, `κa`, `κlo`, `κhi` about the
values of `p - e`, `-H(s, p - e)`, `H(s, p + e)` at the centre. -/
def rootCheck (c1 c : Ctx) (P : Par) (nX jX κa κlo κhi aP aQ e : Nat) (sT : TM) : Bool :=
  (ofPQ c1 aP aQ e).ok && (ofPQ c aP aQ 0).ok && (loT c aP aQ e).ok && (hiT c aP aQ e).ok &&
  posOK c κa (loT c aP aQ e) &&
  hOk c P nX jX sT (loT c aP aQ e) && negOK c κlo (rootH c P nX jX sT (loT c aP aQ e)) &&
  hOk c P nX jX sT (hiT c aP aQ e) && posOK c κhi (rootH c P nX jX sT (hiT c aP aQ e))

end Direct8.Root
