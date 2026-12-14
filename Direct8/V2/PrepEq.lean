import Direct8.V2.Stage2


/-!
# Part B of the check from the prepared data

Every part `checkB` of the check evaluates the prepared data of the cell (`prepCell`: stage A and the tables of the
moment blocks), which is most of the time of such a part. Here the prepared data is a value: one part of the
check states that `prepCell … = P` for a literal `P` (the kernel evaluates `prepCell` once and compares), and the
parts of the rows start from `P` (`checkBP`).
-/

set_option autoImplicit false

namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8

deriving instance DecidableEq for Shp
deriving instance DecidableEq for PairE
deriving instance DecidableEq for SB
deriving instance DecidableEq for Prep

/-- **Part B of the check from the prepared data** `P`: the rows of the points `lo, …, lo + cnt - 1` are the
given rows. -/
def checkBP (P : Prep) (cert : Cert2) (lo cnt : Nat) (rows : List Nat) : Bool :=
  P.ok && (pointRow P 8 8 8).2.2.2.2 &&
    Nat.ble (pointRow P 8 8 8).2.2.2.1 cert.rbB &&
    rowsGo P (pointRow P 8 8 8).1
      (pointRow P 8 8 8).2.1 (pointRow P 8 8 8).2.2.1
      (mkLay P.sh cert).wpos (mkLay P.sh cert).wlen
      (Nat.mul P.sh.W cert.nC) (Nat.pow 2 (mkLay P.sh cert).KT)
      cert.eB cert.rbB ((cert.pts.drop lo).take cnt) rows lo

theorem checkB_eq (c c2 : Ctx) (t : Nat) (p : Sc) (hsC : List TM) (A : TM) (cert : Cert2) (lo cnt : Nat)
    (rows : List Nat) :
    checkB c c2 t p hsC A cert lo cnt rows = checkBP (prepCell c c2 t p hsC A cert) cert lo cnt rows := rfl

/-- a part of the rows from the part of the prepared data -/
theorem checkB_of_prep {c c2 : Ctx} {t : Nat} {p : Sc} {hsC : List TM} {A : TM} {cert : Cert2} {lo cnt : Nat}
    {rows : List Nat} {P : Prep} (hP : prepCell c c2 t p hsC A cert = P)
    (h : checkBP P cert lo cnt rows = true) : checkB c c2 t p hsC A cert lo cnt rows = true := by
  rw [checkB_eq, hP]; exact h

end Direct8.V2
