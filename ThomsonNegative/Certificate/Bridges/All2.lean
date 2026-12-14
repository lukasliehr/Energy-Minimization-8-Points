import ThomsonNegative.Structure.All1
import ThomsonNegative.Certificate.Bridges.All1

/-! Amalgamation (`tools/pilot/merge.py`) of 10 modules, in this order:
  ThomsonNegative.Certificate.Bridges.PowerSums
  ThomsonNegative.Certificate.Bridges.RawMoment
  ThomsonNegative.Certificate.Bridges.PowerTables
  ThomsonNegative.Certificate.Bridges.RawTables
  ThomsonNegative.Certificate.Bridges.RawSymmetry
  ThomsonNegative.Certificate.Bridges.RawEntries0_01
  ThomsonNegative.Certificate.Bridges.RawEntries1_01
  ThomsonNegative.Certificate.Bridges.RawEntries6_00
  ThomsonNegative.Certificate.Bridges.RawEntries6_01
  ThomsonNegative.Certificate.Bridges.RawEntries6_02
-/

-- ===================== ThomsonNegative.Certificate.Bridges.PowerSums =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
open MvPolynomial
open ThomsonNegative.Geometry.GenericMoments

def rawPowerSum (n : ℕ) : Poly3 := MvPolynomial.X 0^n+MvPolynomial.X 1^n+MvPolynomial.X 2^n

def coordinatePowerSum : ℕ → Poly3
  | 0 => C 3
  | 1 => MvPolynomial.X 0
  | 2 => MvPolynomial.X 0^2-C 2*MvPolynomial.X 1
  | n+3 => MvPolynomial.X 0*coordinatePowerSum (n+2)-MvPolynomial.X 1*coordinatePowerSum (n+1)+MvPolynomial.X 2*coordinatePowerSum n

lemma rawPowerSum_recurrence (n : ℕ) :
    rawPowerSum (n+3)=sigma*rawPowerSum (n+2)-e2*rawPowerSum (n+1)+e3*rawPowerSum n := by
  simp only [rawPowerSum,sigma,e2,e3,pow_add]
  ring

lemma coordinatePowerSum_subst (n : ℕ) : invariantSubst (coordinatePowerSum n)=rawPowerSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · apply MvPolynomial.funext
      intro x
      norm_num [coordinatePowerSum,rawPowerSum,invariantSubst]
    rcases n with _ | n
    · simp [coordinatePowerSum,rawPowerSum,invariantSubst,sigma]
    rcases n with _ | n
    · apply MvPolynomial.funext
      intro x
      simp [coordinatePowerSum,rawPowerSum,invariantSubst,sigma,e2]
      ring
    · rw [coordinatePowerSum]
      simp only [map_add,map_sub,map_mul]
      rw [ih (n+2) (by omega),ih (n+1) (by omega),ih n (by omega)]
      simpa only [invariantSubst,MvPolynomial.aeval_X,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using (rawPowerSum_recurrence n).symm

def r0Coordinates (i j : ℕ) : Poly3 :=
  coordinatePowerSum i*coordinatePowerSum j-C (2/3:ℝ)*coordinatePowerSum (i+j)+
    C (1/3:ℝ)*(coordinatePowerSum i+coordinatePowerSum j)+C (1/7:ℝ)

lemma r0Coordinates_subst (i j : ℕ) : invariantSubst (r0Coordinates i j)=kernelRPolynomial 0 i j := by
  simp only [r0Coordinates,map_add,map_sub,map_mul,coordinatePowerSum_subst]
  apply MvPolynomial.funext
  intro x
  rw [kernelRPolynomial_eval]
  simp [rawPowerSum,invariantSubst,Rfun,Sfun,symEval,kernelQ,pow_add]
  ring

#print axioms coordinatePowerSum_subst
#print axioms r0Coordinates_subst
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawMoment =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
open MvPolynomial

def rawProject (p : Poly3) : Poly3 :=
  C 6*reynoldsPolynomial p+repeatPolynomial 0 (reynoldsPolynomial p)+
    repeatPolynomial 1 (reynoldsPolynomial p)+repeatPolynomial 2 (reynoldsPolynomial p)

lemma rawProject_add (p q : Poly3) : rawProject (p+q)=rawProject p+rawProject q := by
  simp only [rawProject,reynolds_add,map_add,mul_add]
  ring

lemma rawProject_C_mul (c : ℝ) (p : Poly3) : rawProject (C c*p)=C c*rawProject p := by
  simp only [rawProject,reynolds_C_mul,map_mul,repeatPolynomial,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  ring

lemma rawProject_zero : rawProject 0=0 := by simp [rawProject,reynoldsPolynomial]

def orbitCoordinates (a b c : Nat) : Poly3 :=
  coordinatePowerSum a*coordinatePowerSum b*coordinatePowerSum c-
    coordinatePowerSum (a+b)*coordinatePowerSum c-
    coordinatePowerSum (a+c)*coordinatePowerSum b-
    coordinatePowerSum (b+c)*coordinatePowerSum a+
    C 2*coordinatePowerSum (a+b+c)+
    C (1/3:ℝ)*(coordinatePowerSum (a+b)+coordinatePowerSum (a+c)+coordinatePowerSum (b+c))

lemma orbitCoordinates_subst (a b c : Nat) :
    invariantSubst (orbitCoordinates a b c)=
      rawProject (MvPolynomial.X 0^a*MvPolynomial.X 1^b*MvPolynomial.X 2^c) := by
  simp only [orbitCoordinates,map_add,map_sub,map_mul,coordinatePowerSum_subst]
  apply MvPolynomial.funext
  intro x
  simp [rawProject,reynoldsPolynomial_eval,repeatPolynomial_eval,
    ThomsonNegative.Geometry.GenericMoments.symEval,rawPowerSum,invariantSubst,pow_add]
  ring

abbrev RawTerm := Int × (Nat × Nat × Nat)

def termPolynomial (i j : Nat) (t : RawTerm) : Poly3 :=
  C (t.1:ℝ)*(MvPolynomial.X 0^(i+t.2.1)*MvPolynomial.X 1^(j+t.2.2.1)*MvPolynomial.X 2^t.2.2.2)

def termCoordinates (i j : Nat) (t : RawTerm) : Poly3 :=
  C (t.1:ℝ)*orbitCoordinates (i+t.2.1) (j+t.2.2.1) t.2.2.2

def termsPolynomial (i j : Nat) : List RawTerm → Poly3
  | [] => 0
  | t::ts => termPolynomial i j t+termsPolynomial i j ts

def termsCoordinates (i j : Nat) : List RawTerm → Poly3
  | [] => 0
  | t::ts => termCoordinates i j t+termsCoordinates i j ts

lemma termsCoordinates_subst (i j : Nat) (ts : List RawTerm) :
    invariantSubst (termsCoordinates i j ts)=rawProject (termsPolynomial i j ts) := by
  induction ts with
  | nil => simp [termsCoordinates,termsPolynomial,rawProject_zero]
  | cons t ts ih =>
    simp only [termsCoordinates,termsPolynomial,map_add,rawProject_add,ih]
    congr 1
    change invariantSubst (C (t.1:ℝ)*orbitCoordinates _ _ _)=rawProject (C (t.1:ℝ)*_)
    rw [map_mul,rawProject_C_mul,orbitCoordinates_subst]
    simp [invariantSubst]

lemma termsPolynomial_shift (i j : Nat) (ts : List RawTerm) :
    termsPolynomial i j ts=MvPolynomial.X 0^i*MvPolynomial.X 1^j*termsPolynomial 0 0 ts := by
  induction ts with
  | nil => simp [termsPolynomial]
  | cons t ts ih => simp only [termsPolynomial,termPolynomial,ih,zero_add,pow_add]; ring

lemma rawMoment_from_terms (k i j : Nat) (ts : List RawTerm)
    (h : termsPolynomial 0 0 ts=kernelQPolynomial k) :
    invariantSubst (termsCoordinates i j ts+C ((if k=0 then 1 else 0)/7:ℝ))=
      kernelRPolynomial k i j := by
  rw [map_add,termsCoordinates_subst,termsPolynomial_shift,h]
  simp [rawProject,kernelRPolynomial,kernelSPolynomial,invariantSubst]

end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.PowerTables =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 1000000
def powerTable00 : Poly3 := MvPolynomial.C (3:ℝ)*coordinateMonomial (0,0,0)
theorem powerTable00_eq : powerTable00=coordinatePowerSum 0 := by
  rw [coordinatePowerSum]
  apply MvPolynomial.funext
  intro x
  simp [powerTable00,coordinateMonomial] <;> ring
def powerTable01 : Poly3 := MvPolynomial.C (1:ℝ)*coordinateMonomial (1,0,0)
theorem powerTable01_eq : powerTable01=coordinatePowerSum 1 := by
  rw [coordinatePowerSum]
  apply MvPolynomial.funext
  intro x
  simp [powerTable01,coordinateMonomial] <;> ring
def powerTable02 : Poly3 := MvPolynomial.C (-2:ℝ)*coordinateMonomial (0,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (2,0,0)
theorem powerTable02_eq : powerTable02=coordinatePowerSum 2 := by
  rw [coordinatePowerSum]
  apply MvPolynomial.funext
  intro x
  simp [powerTable02,coordinateMonomial] <;> ring
def powerTable03 : Poly3 := MvPolynomial.C (3:ℝ)*coordinateMonomial (0,0,1) + MvPolynomial.C (-3:ℝ)*coordinateMonomial (1,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (3,0,0)
theorem powerTable03_eq : powerTable03=coordinatePowerSum 3 := by
  rw [coordinatePowerSum]
  rw [← powerTable02_eq, ← powerTable01_eq, ← powerTable00_eq]
  apply MvPolynomial.funext
  intro x
  simp [powerTable03,powerTable02,powerTable01,powerTable00,coordinateMonomial] <;> ring
def powerTable04 : Poly3 := MvPolynomial.C (2:ℝ)*coordinateMonomial (0,2,0) + MvPolynomial.C (4:ℝ)*coordinateMonomial (1,0,1) + MvPolynomial.C (-4:ℝ)*coordinateMonomial (2,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (4,0,0)
theorem powerTable04_eq : powerTable04=coordinatePowerSum 4 := by
  rw [coordinatePowerSum]
  rw [← powerTable03_eq, ← powerTable02_eq, ← powerTable01_eq]
  apply MvPolynomial.funext
  intro x
  simp [powerTable04,powerTable03,powerTable02,powerTable01,coordinateMonomial] <;> ring
def powerTable05 : Poly3 := MvPolynomial.C (-5:ℝ)*coordinateMonomial (0,1,1) + MvPolynomial.C (5:ℝ)*coordinateMonomial (1,2,0) + MvPolynomial.C (5:ℝ)*coordinateMonomial (2,0,1) + MvPolynomial.C (-5:ℝ)*coordinateMonomial (3,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (5,0,0)
theorem powerTable05_eq : powerTable05=coordinatePowerSum 5 := by
  rw [coordinatePowerSum]
  rw [← powerTable04_eq, ← powerTable03_eq, ← powerTable02_eq]
  apply MvPolynomial.funext
  intro x
  simp [powerTable05,powerTable04,powerTable03,powerTable02,coordinateMonomial] <;> ring
def powerTable06 : Poly3 := MvPolynomial.C (3:ℝ)*coordinateMonomial (0,0,2) + MvPolynomial.C (-2:ℝ)*coordinateMonomial (0,3,0) + MvPolynomial.C (-12:ℝ)*coordinateMonomial (1,1,1) + MvPolynomial.C (9:ℝ)*coordinateMonomial (2,2,0) + MvPolynomial.C (6:ℝ)*coordinateMonomial (3,0,1) + MvPolynomial.C (-6:ℝ)*coordinateMonomial (4,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (6,0,0)
theorem powerTable06_eq : powerTable06=coordinatePowerSum 6 := by
  rw [coordinatePowerSum]
  rw [← powerTable05_eq, ← powerTable04_eq, ← powerTable03_eq]
  apply MvPolynomial.funext
  intro x
  simp [powerTable06,powerTable05,powerTable04,powerTable03,coordinateMonomial] <;> ring
def powerTable07 : Poly3 := MvPolynomial.C (7:ℝ)*coordinateMonomial (0,2,1) + MvPolynomial.C (7:ℝ)*coordinateMonomial (1,0,2) + MvPolynomial.C (-7:ℝ)*coordinateMonomial (1,3,0) + MvPolynomial.C (-21:ℝ)*coordinateMonomial (2,1,1) + MvPolynomial.C (14:ℝ)*coordinateMonomial (3,2,0) + MvPolynomial.C (7:ℝ)*coordinateMonomial (4,0,1) + MvPolynomial.C (-7:ℝ)*coordinateMonomial (5,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (7,0,0)
theorem powerTable07_eq : powerTable07=coordinatePowerSum 7 := by
  rw [coordinatePowerSum]
  rw [← powerTable06_eq, ← powerTable05_eq, ← powerTable04_eq]
  apply MvPolynomial.funext
  intro x
  simp [powerTable07,powerTable06,powerTable05,powerTable04,coordinateMonomial] <;> ring
def powerTable08 : Poly3 := MvPolynomial.C (-8:ℝ)*coordinateMonomial (0,1,2) + MvPolynomial.C (2:ℝ)*coordinateMonomial (0,4,0) + MvPolynomial.C (24:ℝ)*coordinateMonomial (1,2,1) + MvPolynomial.C (12:ℝ)*coordinateMonomial (2,0,2) + MvPolynomial.C (-16:ℝ)*coordinateMonomial (2,3,0) + MvPolynomial.C (-32:ℝ)*coordinateMonomial (3,1,1) + MvPolynomial.C (20:ℝ)*coordinateMonomial (4,2,0) + MvPolynomial.C (8:ℝ)*coordinateMonomial (5,0,1) + MvPolynomial.C (-8:ℝ)*coordinateMonomial (6,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (8,0,0)
theorem powerTable08_eq : powerTable08=coordinatePowerSum 8 := by
  rw [coordinatePowerSum]
  rw [← powerTable07_eq, ← powerTable06_eq, ← powerTable05_eq]
  apply MvPolynomial.funext
  intro x
  simp [powerTable08,powerTable07,powerTable06,powerTable05,coordinateMonomial] <;> ring
def powerTable09 : Poly3 := MvPolynomial.C (3:ℝ)*coordinateMonomial (0,0,3) + MvPolynomial.C (-9:ℝ)*coordinateMonomial (0,3,1) + MvPolynomial.C (-27:ℝ)*coordinateMonomial (1,1,2) + MvPolynomial.C (9:ℝ)*coordinateMonomial (1,4,0) + MvPolynomial.C (54:ℝ)*coordinateMonomial (2,2,1) + MvPolynomial.C (18:ℝ)*coordinateMonomial (3,0,2) + MvPolynomial.C (-30:ℝ)*coordinateMonomial (3,3,0) + MvPolynomial.C (-45:ℝ)*coordinateMonomial (4,1,1) + MvPolynomial.C (27:ℝ)*coordinateMonomial (5,2,0) + MvPolynomial.C (9:ℝ)*coordinateMonomial (6,0,1) + MvPolynomial.C (-9:ℝ)*coordinateMonomial (7,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (9,0,0)
theorem powerTable09_eq : powerTable09=coordinatePowerSum 9 := by
  rw [coordinatePowerSum]
  rw [← powerTable08_eq, ← powerTable07_eq, ← powerTable06_eq]
  apply MvPolynomial.funext
  intro x
  simp [powerTable09,powerTable08,powerTable07,powerTable06,coordinateMonomial] <;> ring
def powerTable10 : Poly3 := MvPolynomial.C (15:ℝ)*coordinateMonomial (0,2,2) + MvPolynomial.C (-2:ℝ)*coordinateMonomial (0,5,0) + MvPolynomial.C (10:ℝ)*coordinateMonomial (1,0,3) + MvPolynomial.C (-40:ℝ)*coordinateMonomial (1,3,1) + MvPolynomial.C (-60:ℝ)*coordinateMonomial (2,1,2) + MvPolynomial.C (25:ℝ)*coordinateMonomial (2,4,0) + MvPolynomial.C (100:ℝ)*coordinateMonomial (3,2,1) + MvPolynomial.C (25:ℝ)*coordinateMonomial (4,0,2) + MvPolynomial.C (-50:ℝ)*coordinateMonomial (4,3,0) + MvPolynomial.C (-60:ℝ)*coordinateMonomial (5,1,1) + MvPolynomial.C (35:ℝ)*coordinateMonomial (6,2,0) + MvPolynomial.C (10:ℝ)*coordinateMonomial (7,0,1) + MvPolynomial.C (-10:ℝ)*coordinateMonomial (8,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (10,0,0)
theorem powerTable10_eq : powerTable10=coordinatePowerSum 10 := by
  rw [coordinatePowerSum]
  rw [← powerTable09_eq, ← powerTable08_eq, ← powerTable07_eq]
  apply MvPolynomial.funext
  intro x
  simp [powerTable10,powerTable09,powerTable08,powerTable07,coordinateMonomial] <;> ring
def powerTable11 : Poly3 := MvPolynomial.C (-11:ℝ)*coordinateMonomial (0,1,3) + MvPolynomial.C (11:ℝ)*coordinateMonomial (0,4,1) + MvPolynomial.C (66:ℝ)*coordinateMonomial (1,2,2) + MvPolynomial.C (-11:ℝ)*coordinateMonomial (1,5,0) + MvPolynomial.C (22:ℝ)*coordinateMonomial (2,0,3) + MvPolynomial.C (-110:ℝ)*coordinateMonomial (2,3,1) + MvPolynomial.C (-110:ℝ)*coordinateMonomial (3,1,2) + MvPolynomial.C (55:ℝ)*coordinateMonomial (3,4,0) + MvPolynomial.C (165:ℝ)*coordinateMonomial (4,2,1) + MvPolynomial.C (33:ℝ)*coordinateMonomial (5,0,2) + MvPolynomial.C (-77:ℝ)*coordinateMonomial (5,3,0) + MvPolynomial.C (-77:ℝ)*coordinateMonomial (6,1,1) + MvPolynomial.C (44:ℝ)*coordinateMonomial (7,2,0) + MvPolynomial.C (11:ℝ)*coordinateMonomial (8,0,1) + MvPolynomial.C (-11:ℝ)*coordinateMonomial (9,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (11,0,0)
theorem powerTable11_eq : powerTable11=coordinatePowerSum 11 := by
  rw [coordinatePowerSum]
  rw [← powerTable10_eq, ← powerTable09_eq, ← powerTable08_eq]
  apply MvPolynomial.funext
  intro x
  simp [powerTable11,powerTable10,powerTable09,powerTable08,coordinateMonomial] <;> ring
def powerTable12 : Poly3 := MvPolynomial.C (3:ℝ)*coordinateMonomial (0,0,4) + MvPolynomial.C (-24:ℝ)*coordinateMonomial (0,3,2) + MvPolynomial.C (2:ℝ)*coordinateMonomial (0,6,0) + MvPolynomial.C (-48:ℝ)*coordinateMonomial (1,1,3) + MvPolynomial.C (60:ℝ)*coordinateMonomial (1,4,1) + MvPolynomial.C (180:ℝ)*coordinateMonomial (2,2,2) + MvPolynomial.C (-36:ℝ)*coordinateMonomial (2,5,0) + MvPolynomial.C (40:ℝ)*coordinateMonomial (3,0,3) + MvPolynomial.C (-240:ℝ)*coordinateMonomial (3,3,1) + MvPolynomial.C (-180:ℝ)*coordinateMonomial (4,1,2) + MvPolynomial.C (105:ℝ)*coordinateMonomial (4,4,0) + MvPolynomial.C (252:ℝ)*coordinateMonomial (5,2,1) + MvPolynomial.C (42:ℝ)*coordinateMonomial (6,0,2) + MvPolynomial.C (-112:ℝ)*coordinateMonomial (6,3,0) + MvPolynomial.C (-96:ℝ)*coordinateMonomial (7,1,1) + MvPolynomial.C (54:ℝ)*coordinateMonomial (8,2,0) + MvPolynomial.C (12:ℝ)*coordinateMonomial (9,0,1) + MvPolynomial.C (-12:ℝ)*coordinateMonomial (10,1,0) + MvPolynomial.C (1:ℝ)*coordinateMonomial (12,0,0)
theorem powerTable12_eq : powerTable12=coordinatePowerSum 12 := by
  rw [coordinatePowerSum]
  rw [← powerTable11_eq, ← powerTable10_eq, ← powerTable09_eq]
  apply MvPolynomial.funext
  intro x
  simp [powerTable12,powerTable11,powerTable10,powerTable09,coordinateMonomial] <;> ring
#print axioms powerTable12_eq
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawTables =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
@[simp] theorem fullTag_000 : fullTag (0:Fin 102)=(0,0,0) := rfl
@[simp] theorem fullTag_001 : fullTag (1:Fin 102)=(1,0,0) := rfl
@[simp] theorem fullTag_002 : fullTag (2:Fin 102)=(0,1,0) := rfl
@[simp] theorem fullTag_003 : fullTag (3:Fin 102)=(2,0,0) := rfl
@[simp] theorem fullTag_004 : fullTag (4:Fin 102)=(0,0,1) := rfl
@[simp] theorem fullTag_005 : fullTag (5:Fin 102)=(1,1,0) := rfl
@[simp] theorem fullTag_006 : fullTag (6:Fin 102)=(3,0,0) := rfl
@[simp] theorem fullTag_007 : fullTag (7:Fin 102)=(0,2,0) := rfl
@[simp] theorem fullTag_008 : fullTag (8:Fin 102)=(1,0,1) := rfl
@[simp] theorem fullTag_009 : fullTag (9:Fin 102)=(2,1,0) := rfl
@[simp] theorem fullTag_010 : fullTag (10:Fin 102)=(4,0,0) := rfl
@[simp] theorem fullTag_011 : fullTag (11:Fin 102)=(0,1,1) := rfl
@[simp] theorem fullTag_012 : fullTag (12:Fin 102)=(1,2,0) := rfl
@[simp] theorem fullTag_013 : fullTag (13:Fin 102)=(2,0,1) := rfl
@[simp] theorem fullTag_014 : fullTag (14:Fin 102)=(3,1,0) := rfl
@[simp] theorem fullTag_015 : fullTag (15:Fin 102)=(5,0,0) := rfl
@[simp] theorem fullTag_016 : fullTag (16:Fin 102)=(0,0,2) := rfl
@[simp] theorem fullTag_017 : fullTag (17:Fin 102)=(0,3,0) := rfl
@[simp] theorem fullTag_018 : fullTag (18:Fin 102)=(1,1,1) := rfl
@[simp] theorem fullTag_019 : fullTag (19:Fin 102)=(2,2,0) := rfl
@[simp] theorem fullTag_020 : fullTag (20:Fin 102)=(3,0,1) := rfl
@[simp] theorem fullTag_021 : fullTag (21:Fin 102)=(4,1,0) := rfl
@[simp] theorem fullTag_022 : fullTag (22:Fin 102)=(6,0,0) := rfl
@[simp] theorem fullTag_023 : fullTag (23:Fin 102)=(0,2,1) := rfl
@[simp] theorem fullTag_024 : fullTag (24:Fin 102)=(1,0,2) := rfl
@[simp] theorem fullTag_025 : fullTag (25:Fin 102)=(1,3,0) := rfl
@[simp] theorem fullTag_026 : fullTag (26:Fin 102)=(2,1,1) := rfl
@[simp] theorem fullTag_027 : fullTag (27:Fin 102)=(3,2,0) := rfl
@[simp] theorem fullTag_028 : fullTag (28:Fin 102)=(4,0,1) := rfl
@[simp] theorem fullTag_029 : fullTag (29:Fin 102)=(5,1,0) := rfl
@[simp] theorem fullTag_030 : fullTag (30:Fin 102)=(7,0,0) := rfl
@[simp] theorem fullTag_031 : fullTag (31:Fin 102)=(0,1,2) := rfl
@[simp] theorem fullTag_032 : fullTag (32:Fin 102)=(0,4,0) := rfl
@[simp] theorem fullTag_033 : fullTag (33:Fin 102)=(1,2,1) := rfl
@[simp] theorem fullTag_034 : fullTag (34:Fin 102)=(2,0,2) := rfl
@[simp] theorem fullTag_035 : fullTag (35:Fin 102)=(2,3,0) := rfl
@[simp] theorem fullTag_036 : fullTag (36:Fin 102)=(3,1,1) := rfl
@[simp] theorem fullTag_037 : fullTag (37:Fin 102)=(4,2,0) := rfl
@[simp] theorem fullTag_038 : fullTag (38:Fin 102)=(5,0,1) := rfl
@[simp] theorem fullTag_039 : fullTag (39:Fin 102)=(6,1,0) := rfl
@[simp] theorem fullTag_040 : fullTag (40:Fin 102)=(8,0,0) := rfl
@[simp] theorem fullTag_041 : fullTag (41:Fin 102)=(0,0,3) := rfl
@[simp] theorem fullTag_042 : fullTag (42:Fin 102)=(0,3,1) := rfl
@[simp] theorem fullTag_043 : fullTag (43:Fin 102)=(1,1,2) := rfl
@[simp] theorem fullTag_044 : fullTag (44:Fin 102)=(1,4,0) := rfl
@[simp] theorem fullTag_045 : fullTag (45:Fin 102)=(2,2,1) := rfl
@[simp] theorem fullTag_046 : fullTag (46:Fin 102)=(3,0,2) := rfl
@[simp] theorem fullTag_047 : fullTag (47:Fin 102)=(3,3,0) := rfl
@[simp] theorem fullTag_048 : fullTag (48:Fin 102)=(4,1,1) := rfl
@[simp] theorem fullTag_049 : fullTag (49:Fin 102)=(5,2,0) := rfl
@[simp] theorem fullTag_050 : fullTag (50:Fin 102)=(6,0,1) := rfl
@[simp] theorem fullTag_051 : fullTag (51:Fin 102)=(7,1,0) := rfl
@[simp] theorem fullTag_052 : fullTag (52:Fin 102)=(9,0,0) := rfl
@[simp] theorem fullTag_053 : fullTag (53:Fin 102)=(0,2,2) := rfl
@[simp] theorem fullTag_054 : fullTag (54:Fin 102)=(0,5,0) := rfl
@[simp] theorem fullTag_055 : fullTag (55:Fin 102)=(1,0,3) := rfl
@[simp] theorem fullTag_056 : fullTag (56:Fin 102)=(1,3,1) := rfl
@[simp] theorem fullTag_057 : fullTag (57:Fin 102)=(2,1,2) := rfl
@[simp] theorem fullTag_058 : fullTag (58:Fin 102)=(2,4,0) := rfl
@[simp] theorem fullTag_059 : fullTag (59:Fin 102)=(3,2,1) := rfl
@[simp] theorem fullTag_060 : fullTag (60:Fin 102)=(4,0,2) := rfl
@[simp] theorem fullTag_061 : fullTag (61:Fin 102)=(4,3,0) := rfl
@[simp] theorem fullTag_062 : fullTag (62:Fin 102)=(5,1,1) := rfl
@[simp] theorem fullTag_063 : fullTag (63:Fin 102)=(6,2,0) := rfl
@[simp] theorem fullTag_064 : fullTag (64:Fin 102)=(7,0,1) := rfl
@[simp] theorem fullTag_065 : fullTag (65:Fin 102)=(8,1,0) := rfl
@[simp] theorem fullTag_066 : fullTag (66:Fin 102)=(10,0,0) := rfl
@[simp] theorem fullTag_067 : fullTag (67:Fin 102)=(0,1,3) := rfl
@[simp] theorem fullTag_068 : fullTag (68:Fin 102)=(0,4,1) := rfl
@[simp] theorem fullTag_069 : fullTag (69:Fin 102)=(1,2,2) := rfl
@[simp] theorem fullTag_070 : fullTag (70:Fin 102)=(1,5,0) := rfl
@[simp] theorem fullTag_071 : fullTag (71:Fin 102)=(2,0,3) := rfl
@[simp] theorem fullTag_072 : fullTag (72:Fin 102)=(2,3,1) := rfl
@[simp] theorem fullTag_073 : fullTag (73:Fin 102)=(3,1,2) := rfl
@[simp] theorem fullTag_074 : fullTag (74:Fin 102)=(3,4,0) := rfl
@[simp] theorem fullTag_075 : fullTag (75:Fin 102)=(4,2,1) := rfl
@[simp] theorem fullTag_076 : fullTag (76:Fin 102)=(5,0,2) := rfl
@[simp] theorem fullTag_077 : fullTag (77:Fin 102)=(5,3,0) := rfl
@[simp] theorem fullTag_078 : fullTag (78:Fin 102)=(6,1,1) := rfl
@[simp] theorem fullTag_079 : fullTag (79:Fin 102)=(7,2,0) := rfl
@[simp] theorem fullTag_080 : fullTag (80:Fin 102)=(8,0,1) := rfl
@[simp] theorem fullTag_081 : fullTag (81:Fin 102)=(9,1,0) := rfl
@[simp] theorem fullTag_082 : fullTag (82:Fin 102)=(11,0,0) := rfl
@[simp] theorem fullTag_083 : fullTag (83:Fin 102)=(0,0,4) := rfl
@[simp] theorem fullTag_084 : fullTag (84:Fin 102)=(0,3,2) := rfl
@[simp] theorem fullTag_085 : fullTag (85:Fin 102)=(0,6,0) := rfl
@[simp] theorem fullTag_086 : fullTag (86:Fin 102)=(1,1,3) := rfl
@[simp] theorem fullTag_087 : fullTag (87:Fin 102)=(1,4,1) := rfl
@[simp] theorem fullTag_088 : fullTag (88:Fin 102)=(2,2,2) := rfl
@[simp] theorem fullTag_089 : fullTag (89:Fin 102)=(2,5,0) := rfl
@[simp] theorem fullTag_090 : fullTag (90:Fin 102)=(3,0,3) := rfl
@[simp] theorem fullTag_091 : fullTag (91:Fin 102)=(3,3,1) := rfl
@[simp] theorem fullTag_092 : fullTag (92:Fin 102)=(4,1,2) := rfl
@[simp] theorem fullTag_093 : fullTag (93:Fin 102)=(4,4,0) := rfl
@[simp] theorem fullTag_094 : fullTag (94:Fin 102)=(5,2,1) := rfl
@[simp] theorem fullTag_095 : fullTag (95:Fin 102)=(6,0,2) := rfl
@[simp] theorem fullTag_096 : fullTag (96:Fin 102)=(6,3,0) := rfl
@[simp] theorem fullTag_097 : fullTag (97:Fin 102)=(7,1,1) := rfl
@[simp] theorem fullTag_098 : fullTag (98:Fin 102)=(8,2,0) := rfl
@[simp] theorem fullTag_099 : fullTag (99:Fin 102)=(9,0,1) := rfl
@[simp] theorem fullTag_100 : fullTag (100:Fin 102)=(10,1,0) := rfl
@[simp] theorem fullTag_101 : fullTag (101:Fin 102)=(12,0,0) := rfl
def qTerms0 : List RawTerm := [(1,(0,0,0))]




def qTerms1 : List RawTerm := [(1,(0,0,1)),(-1,(1,1,0))]
theorem qTerms1_eq : termsPolynomial 0 0 qTerms1=kernelQPolynomial 1 := by
  apply MvPolynomial.funext
  intro x
  simp [qTerms1,termsPolynomial,termPolynomial,kernelQPolynomial] <;> ring
def qTerms2 : List RawTerm := [(-1,(0,0,0)),(2,(0,0,2)),(1,(0,2,0)),(-4,(1,1,1)),(1,(2,0,0)),(1,(2,2,0))]
theorem qTerms2_eq : termsPolynomial 0 0 qTerms2=kernelQPolynomial 2 := by
  apply MvPolynomial.funext
  intro x
  simp [qTerms2,termsPolynomial,termPolynomial,kernelQPolynomial] <;> ring
def qTerms3 : List RawTerm := [(-3,(0,0,1)),(4,(0,0,3)),(3,(0,2,1)),(3,(1,1,0)),(-12,(1,1,2)),(-3,(1,3,0)),(3,(2,0,1)),(9,(2,2,1)),(-3,(3,1,0)),(-1,(3,3,0))]
theorem qTerms3_eq : termsPolynomial 0 0 qTerms3=kernelQPolynomial 3 := by
  apply MvPolynomial.funext
  intro x
  simp [qTerms3,termsPolynomial,termPolynomial,kernelQPolynomial] <;> ring
def qTerms4 : List RawTerm := [(1,(0,0,0)),(-8,(0,0,2)),(8,(0,0,4)),(-2,(0,2,0)),(8,(0,2,2)),(1,(0,4,0)),(16,(1,1,1)),(-32,(1,1,3)),(-16,(1,3,1)),(-2,(2,0,0)),(8,(2,0,2)),(-4,(2,2,0)),(40,(2,2,2)),(6,(2,4,0)),(-16,(3,1,1)),(-16,(3,3,1)),(1,(4,0,0)),(6,(4,2,0)),(1,(4,4,0))]
theorem qTerms4_eq : termsPolynomial 0 0 qTerms4=kernelQPolynomial 4 := by
  apply MvPolynomial.funext
  intro x
  simp [qTerms4,termsPolynomial,termPolynomial,kernelQPolynomial] <;> ring
def qTerms5 : List RawTerm := [(5,(0,0,1)),(-20,(0,0,3)),(16,(0,0,5)),(-10,(0,2,1)),(20,(0,2,3)),(5,(0,4,1)),(-5,(1,1,0)),(60,(1,1,2)),(-80,(1,1,4)),(10,(1,3,0)),(-60,(1,3,2)),(-5,(1,5,0)),(-10,(2,0,1)),(20,(2,0,3)),(-40,(2,2,1)),(140,(2,2,3)),(50,(2,4,1)),(10,(3,1,0)),(-60,(3,1,2)),(-100,(3,3,2)),(-10,(3,5,0)),(5,(4,0,1)),(50,(4,2,1)),(25,(4,4,1)),(-5,(5,1,0)),(-10,(5,3,0)),(-1,(5,5,0))]
theorem qTerms5_eq : termsPolynomial 0 0 qTerms5=kernelQPolynomial 5 := by
  apply MvPolynomial.funext
  intro x
  simp [qTerms5,termsPolynomial,termPolynomial,kernelQPolynomial] <;> ring
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawSymmetry =====================
section


noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
open ThomsonNegative.Geometry.GenericMoments

lemma kernelS_index_symm (k i j : Nat) (u v t : ℝ) : Sfun k i j u v t=Sfun k j i u v t := by
  simp only [Sfun,symEval]
  rw [kernelQ_swap k v u t,kernelQ_swap k t u v,kernelQ_swap k t v u]
  ring

lemma kernelRPolynomial_index_symm (k i j : Nat) : kernelRPolynomial k i j=kernelRPolynomial k j i := by
  apply MvPolynomial.funext
  intro x
  simp only [kernelRPolynomial_eval,Rfun,kernelS_index_symm k i j]

lemma rawPlusPolynomial_symm (i j : Fin 16) : rawPlusPolynomial i j=rawPlusPolynomial j i := by
  unfold rawPlusPolynomial
  rw [mul_comm]

lemma rawStandardPolynomial_symm (i j : Fin 18) : rawStandardPolynomial i j=rawStandardPolynomial j i := by
  unfold rawStandardPolynomial
  congr 1
  ring

end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries0_01 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_0_03_05 : SparseEntry := [(0,3),(4,21),(5,-21),(6,7),(11,-35),(12,35),(13,35),(14,-35),(15,7),(31,-203),(32,-28),(33,294),(34,147),(35,-91),(36,-287),(37,140),(38,56),(39,-56),(40,7)]
theorem rawEntry_0_03_05_data : ∀r : Fin 102, RawData.coefficient 0 r.val 3 5=sparseCoefficient rawEntry_0_03_05 r := by decide +kernel
theorem rawEntry_0_03_05_coordinates : sparsePolynomial 21 rawEntry_0_03_05=r0Coordinates 3 5 := by
  norm_num only [r0Coordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_0_03_05, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_0_03_05_physical : invariantSubst (rawCoordinate 0 3 5)=kernelRPolynomial 0 3 5 := by
  rw [rawCoordinate_sparse 0 3 5 rawEntry_0_03_05 rawEntry_0_03_05_data]
  change invariantSubst (sparsePolynomial 21 rawEntry_0_03_05)=_
  rw [rawEntry_0_03_05_coordinates]
  exact r0Coordinates_subst 3 5
theorem rawEntry_0_05_03_data : ∀r : Fin 102, RawData.coefficient 0 r.val 5 3=sparseCoefficient rawEntry_0_03_05 r := by decide +kernel
theorem rawEntry_0_05_03_physical : invariantSubst (rawCoordinate 0 5 3)=kernelRPolynomial 0 5 3 := by
  have hh : rawCoordinate 0 5 3=rawCoordinate 0 3 5 := by
    rw [rawCoordinate_sparse 0 5 3 rawEntry_0_03_05 rawEntry_0_05_03_data,rawCoordinate_sparse 0 3 5 rawEntry_0_03_05 rawEntry_0_03_05_data]
  rw [hh,rawEntry_0_03_05_physical]
  exact kernelRPolynomial_index_symm 0 3 5
def rawEntry_0_03_06 : SparseEntry := [(0,3),(4,21),(5,-21),(6,7),(16,21),(17,-14),(18,-84),(19,63),(20,42),(21,-42),(22,7),(41,147),(43,-567),(45,567),(46,189),(47,-189),(48,-378),(49,189),(50,63),(51,-63),(52,7)]
theorem rawEntry_0_03_06_data : ∀r : Fin 102, RawData.coefficient 0 r.val 3 6=sparseCoefficient rawEntry_0_03_06 r := by decide +kernel
theorem rawEntry_0_03_06_coordinates : sparsePolynomial 21 rawEntry_0_03_06=r0Coordinates 3 6 := by
  norm_num only [r0Coordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_0_03_06, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_0_03_06_physical : invariantSubst (rawCoordinate 0 3 6)=kernelRPolynomial 0 3 6 := by
  rw [rawCoordinate_sparse 0 3 6 rawEntry_0_03_06 rawEntry_0_03_06_data]
  change invariantSubst (sparsePolynomial 21 rawEntry_0_03_06)=_
  rw [rawEntry_0_03_06_coordinates]
  exact r0Coordinates_subst 3 6
theorem rawEntry_0_06_03_data : ∀r : Fin 102, RawData.coefficient 0 r.val 6 3=sparseCoefficient rawEntry_0_03_06 r := by decide +kernel
theorem rawEntry_0_06_03_physical : invariantSubst (rawCoordinate 0 6 3)=kernelRPolynomial 0 6 3 := by
  have hh : rawCoordinate 0 6 3=rawCoordinate 0 3 6 := by
    rw [rawCoordinate_sparse 0 6 3 rawEntry_0_03_06 rawEntry_0_06_03_data,rawCoordinate_sparse 0 3 6 rawEntry_0_03_06 rawEntry_0_03_06_data]
  rw [hh,rawEntry_0_03_06_physical]
  exact kernelRPolynomial_index_symm 0 3 6
def rawEntry_0_04_04 : SparseEntry := [(0,3),(7,28),(8,56),(9,-56),(10,14),(31,112),(32,56),(34,168),(35,-112),(36,-224),(37,140),(38,56),(39,-56),(40,7)]
theorem rawEntry_0_04_04_data : ∀r : Fin 102, RawData.coefficient 0 r.val 4 4=sparseCoefficient rawEntry_0_04_04 r := by decide +kernel
theorem rawEntry_0_04_04_coordinates : sparsePolynomial 21 rawEntry_0_04_04=r0Coordinates 4 4 := by
  norm_num only [r0Coordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_0_04_04, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_0_04_04_physical : invariantSubst (rawCoordinate 0 4 4)=kernelRPolynomial 0 4 4 := by
  rw [rawCoordinate_sparse 0 4 4 rawEntry_0_04_04 rawEntry_0_04_04_data]
  change invariantSubst (sparsePolynomial 21 rawEntry_0_04_04)=_
  rw [rawEntry_0_04_04_coordinates]
  exact r0Coordinates_subst 4 4
def rawEntry_0_04_05 : SparseEntry := [(0,3),(7,14),(8,28),(9,-28),(10,7),(11,-35),(12,35),(13,35),(14,-35),(15,7),(41,-42),(42,-84),(43,-42),(44,84),(45,294),(46,168),(47,-210),(48,-315),(49,189),(50,63),(51,-63),(52,7)]
theorem rawEntry_0_04_05_data : ∀r : Fin 102, RawData.coefficient 0 r.val 4 5=sparseCoefficient rawEntry_0_04_05 r := by decide +kernel
theorem rawEntry_0_04_05_coordinates : sparsePolynomial 21 rawEntry_0_04_05=r0Coordinates 4 5 := by
  norm_num only [r0Coordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_0_04_05, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_0_04_05_physical : invariantSubst (rawCoordinate 0 4 5)=kernelRPolynomial 0 4 5 := by
  rw [rawCoordinate_sparse 0 4 5 rawEntry_0_04_05 rawEntry_0_04_05_data]
  change invariantSubst (sparsePolynomial 21 rawEntry_0_04_05)=_
  rw [rawEntry_0_04_05_coordinates]
  exact r0Coordinates_subst 4 5
theorem rawEntry_0_05_04_data : ∀r : Fin 102, RawData.coefficient 0 r.val 5 4=sparseCoefficient rawEntry_0_04_05 r := by decide +kernel
theorem rawEntry_0_05_04_physical : invariantSubst (rawCoordinate 0 5 4)=kernelRPolynomial 0 5 4 := by
  have hh : rawCoordinate 0 5 4=rawCoordinate 0 4 5 := by
    rw [rawCoordinate_sparse 0 5 4 rawEntry_0_04_05 rawEntry_0_05_04_data,rawCoordinate_sparse 0 4 5 rawEntry_0_04_05 rawEntry_0_04_05_data]
  rw [hh,rawEntry_0_04_05_physical]
  exact kernelRPolynomial_index_symm 0 4 5
def rawEntry_0_04_06 : SparseEntry := [(0,3),(7,14),(8,28),(9,-28),(10,7),(16,21),(17,-14),(18,-84),(19,63),(20,42),(21,-42),(22,7),(53,-84),(54,-56),(55,112),(56,-112),(57,-420),(58,196),(59,616),(60,217),(61,-350),(62,-420),(63,245),(64,70),(65,-70),(66,7)]
theorem rawEntry_0_04_06_data : ∀r : Fin 102, RawData.coefficient 0 r.val 4 6=sparseCoefficient rawEntry_0_04_06 r := by decide +kernel
theorem rawEntry_0_04_06_coordinates : sparsePolynomial 21 rawEntry_0_04_06=r0Coordinates 4 6 := by
  norm_num only [r0Coordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_0_04_06, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_0_04_06_physical : invariantSubst (rawCoordinate 0 4 6)=kernelRPolynomial 0 4 6 := by
  rw [rawCoordinate_sparse 0 4 6 rawEntry_0_04_06 rawEntry_0_04_06_data]
  change invariantSubst (sparsePolynomial 21 rawEntry_0_04_06)=_
  rw [rawEntry_0_04_06_coordinates]
  exact r0Coordinates_subst 4 6
theorem rawEntry_0_06_04_data : ∀r : Fin 102, RawData.coefficient 0 r.val 6 4=sparseCoefficient rawEntry_0_04_06 r := by decide +kernel
theorem rawEntry_0_06_04_physical : invariantSubst (rawCoordinate 0 6 4)=kernelRPolynomial 0 6 4 := by
  have hh : rawCoordinate 0 6 4=rawCoordinate 0 4 6 := by
    rw [rawCoordinate_sparse 0 6 4 rawEntry_0_04_06 rawEntry_0_06_04_data,rawCoordinate_sparse 0 4 6 rawEntry_0_04_06 rawEntry_0_04_06_data]
  rw [hh,rawEntry_0_04_06_physical]
  exact kernelRPolynomial_index_symm 0 4 6
def rawEntry_0_05_05 : SparseEntry := [(0,3),(11,-70),(12,70),(13,70),(14,-70),(15,14),(53,315),(54,28),(55,-140),(56,-490),(57,-210),(58,175),(59,700),(60,175),(61,-350),(62,-420),(63,245),(64,70),(65,-70),(66,7)]
theorem rawEntry_0_05_05_data : ∀r : Fin 102, RawData.coefficient 0 r.val 5 5=sparseCoefficient rawEntry_0_05_05 r := by decide +kernel
theorem rawEntry_0_05_05_coordinates : sparsePolynomial 21 rawEntry_0_05_05=r0Coordinates 5 5 := by
  norm_num only [r0Coordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_0_05_05, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_0_05_05_physical : invariantSubst (rawCoordinate 0 5 5)=kernelRPolynomial 0 5 5 := by
  rw [rawCoordinate_sparse 0 5 5 rawEntry_0_05_05 rawEntry_0_05_05_data]
  change invariantSubst (sparsePolynomial 21 rawEntry_0_05_05)=_
  rw [rawEntry_0_05_05_coordinates]
  exact r0Coordinates_subst 5 5
def rawEntry_0_05_06 : SparseEntry := [(0,3),(11,-35),(12,35),(13,35),(14,-35),(15,7),(16,21),(17,-14),(18,-84),(19,63),(20,42),(21,-42),(22,7),(67,-161),(68,56),(69,651),(70,-56),(71,7),(72,-875),(73,-665),(74,385),(75,1155),(76,231),(77,-539),(78,-539),(79,308),(80,77),(81,-77),(82,7)]
theorem rawEntry_0_05_06_data : ∀r : Fin 102, RawData.coefficient 0 r.val 5 6=sparseCoefficient rawEntry_0_05_06 r := by decide +kernel
theorem rawEntry_0_05_06_coordinates : sparsePolynomial 21 rawEntry_0_05_06=r0Coordinates 5 6 := by
  norm_num only [r0Coordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_0_05_06, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_0_05_06_physical : invariantSubst (rawCoordinate 0 5 6)=kernelRPolynomial 0 5 6 := by
  rw [rawCoordinate_sparse 0 5 6 rawEntry_0_05_06 rawEntry_0_05_06_data]
  change invariantSubst (sparsePolynomial 21 rawEntry_0_05_06)=_
  rw [rawEntry_0_05_06_coordinates]
  exact r0Coordinates_subst 5 6
theorem rawEntry_0_06_05_data : ∀r : Fin 102, RawData.coefficient 0 r.val 6 5=sparseCoefficient rawEntry_0_05_06 r := by decide +kernel
theorem rawEntry_0_06_05_physical : invariantSubst (rawCoordinate 0 6 5)=kernelRPolynomial 0 6 5 := by
  have hh : rawCoordinate 0 6 5=rawCoordinate 0 5 6 := by
    rw [rawCoordinate_sparse 0 6 5 rawEntry_0_05_06 rawEntry_0_06_05_data,rawCoordinate_sparse 0 5 6 rawEntry_0_05_06 rawEntry_0_05_06_data]
  rw [hh,rawEntry_0_05_06_physical]
  exact kernelRPolynomial_index_symm 0 5 6
def rawEntry_0_06_06 : SparseEntry := [(0,3),(16,42),(17,-28),(18,-168),(19,126),(20,84),(21,-84),(22,14),(83,147),(84,84),(85,56),(86,-840),(87,168),(88,1638),(89,-252),(90,196),(91,-1680),(92,-1260),(93,735),(94,1764),(95,294),(96,-784),(97,-672),(98,378),(99,84),(100,-84),(101,7)]
theorem rawEntry_0_06_06_data : ∀r : Fin 102, RawData.coefficient 0 r.val 6 6=sparseCoefficient rawEntry_0_06_06 r := by decide +kernel
theorem rawEntry_0_06_06_coordinates : sparsePolynomial 21 rawEntry_0_06_06=r0Coordinates 6 6 := by
  norm_num only [r0Coordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_0_06_06, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_0_06_06_physical : invariantSubst (rawCoordinate 0 6 6)=kernelRPolynomial 0 6 6 := by
  rw [rawCoordinate_sparse 0 6 6 rawEntry_0_06_06 rawEntry_0_06_06_data]
  change invariantSubst (sparsePolynomial 21 rawEntry_0_06_06)=_
  rw [rawEntry_0_06_06_coordinates]
  exact r0Coordinates_subst 6 6
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries1_01 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_1_05_05 : SparseEntry := [(53,15),(54,-2),(55,10),(56,-40),(57,-60),(58,25),(59,100),(60,25),(61,-50),(62,-60),(63,35),(64,10),(65,-10),(66,1),(67,24),(68,6),(69,-24),(71,12),(83,-21),(84,-12),(85,-8),(86,120),(87,-24),(88,-234),(89,36),(90,-28),(91,240),(92,180),(93,-105),(94,-252),(95,-42),(96,112),(97,96),(98,-54),(99,-12),(100,12),(101,-1)]
theorem rawEntry_1_05_05_data : ∀r : Fin 102, RawData.coefficient 1 r.val 5 5=sparseCoefficient rawEntry_1_05_05 r := by decide +kernel
theorem rawEntry_1_05_05_coordinates : sparsePolynomial 3 rawEntry_1_05_05=termsCoordinates 5 5 qTerms1 := by
  norm_num only [qTerms1,termsCoordinates,termCoordinates,orbitCoordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_1_05_05, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_1_05_05_physical : invariantSubst (rawCoordinate 1 5 5)=kernelRPolynomial 1 5 5 := by
  rw [rawCoordinate_sparse 1 5 5 rawEntry_1_05_05 rawEntry_1_05_05_data]
  change invariantSubst (sparsePolynomial 3 rawEntry_1_05_05)=_
  rw [rawEntry_1_05_05_coordinates]
  simpa using (rawMoment_from_terms 1 5 5 qTerms1 qTerms1_eq)
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries6_00 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_6_00_00 : SparseEntry := [(0,1)]
theorem rawEntry_6_00_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 0=sparseCoefficient rawEntry_6_00_00 r := by decide +kernel
theorem rawEntry_6_00_00_coordinates : sparsePolynomial 1 rawEntry_6_00_00=rawPlusCoordinates 0 0 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_00,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_00_physical : invariantSubst (rawCoordinate 6 0 0)=rawPlusPolynomial 0 0 := by
  rw [rawCoordinate_sparse 6 0 0 rawEntry_6_00_00 rawEntry_6_00_00_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_00)=_
  rw [rawEntry_6_00_00_coordinates]
  exact rawPlus_subst 0 0
def rawEntry_6_00_01 : SparseEntry := [(1,1)]
theorem rawEntry_6_00_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 1=sparseCoefficient rawEntry_6_00_01 r := by decide +kernel
theorem rawEntry_6_00_01_coordinates : sparsePolynomial 1 rawEntry_6_00_01=rawPlusCoordinates 0 1 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_01,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_01_physical : invariantSubst (rawCoordinate 6 0 1)=rawPlusPolynomial 0 1 := by
  rw [rawCoordinate_sparse 6 0 1 rawEntry_6_00_01 rawEntry_6_00_01_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_01)=_
  rw [rawEntry_6_00_01_coordinates]
  exact rawPlus_subst 0 1
theorem rawEntry_6_01_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 0=sparseCoefficient rawEntry_6_00_01 r := by decide +kernel
theorem rawEntry_6_01_00_physical : invariantSubst (rawCoordinate 6 1 0)=rawPlusPolynomial 1 0 := by
  have hh : rawCoordinate 6 1 0=rawCoordinate 6 0 1 := by
    rw [rawCoordinate_sparse 6 1 0 rawEntry_6_00_01 rawEntry_6_01_00_data,rawCoordinate_sparse 6 0 1 rawEntry_6_00_01 rawEntry_6_00_01_data]
  rw [hh,rawEntry_6_00_01_physical]
  exact rawPlusPolynomial_symm 0 1
def rawEntry_6_00_02 : SparseEntry := [(2,1)]
theorem rawEntry_6_00_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 2=sparseCoefficient rawEntry_6_00_02 r := by decide +kernel
theorem rawEntry_6_00_02_coordinates : sparsePolynomial 1 rawEntry_6_00_02=rawPlusCoordinates 0 2 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_02,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_02_physical : invariantSubst (rawCoordinate 6 0 2)=rawPlusPolynomial 0 2 := by
  rw [rawCoordinate_sparse 6 0 2 rawEntry_6_00_02 rawEntry_6_00_02_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_02)=_
  rw [rawEntry_6_00_02_coordinates]
  exact rawPlus_subst 0 2
theorem rawEntry_6_02_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 0=sparseCoefficient rawEntry_6_00_02 r := by decide +kernel
theorem rawEntry_6_02_00_physical : invariantSubst (rawCoordinate 6 2 0)=rawPlusPolynomial 2 0 := by
  have hh : rawCoordinate 6 2 0=rawCoordinate 6 0 2 := by
    rw [rawCoordinate_sparse 6 2 0 rawEntry_6_00_02 rawEntry_6_02_00_data,rawCoordinate_sparse 6 0 2 rawEntry_6_00_02 rawEntry_6_00_02_data]
  rw [hh,rawEntry_6_00_02_physical]
  exact rawPlusPolynomial_symm 0 2
def rawEntry_6_00_03 : SparseEntry := [(3,1)]
theorem rawEntry_6_00_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 3=sparseCoefficient rawEntry_6_00_03 r := by decide +kernel
theorem rawEntry_6_00_03_coordinates : sparsePolynomial 1 rawEntry_6_00_03=rawPlusCoordinates 0 3 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_03,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_03_physical : invariantSubst (rawCoordinate 6 0 3)=rawPlusPolynomial 0 3 := by
  rw [rawCoordinate_sparse 6 0 3 rawEntry_6_00_03 rawEntry_6_00_03_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_03)=_
  rw [rawEntry_6_00_03_coordinates]
  exact rawPlus_subst 0 3
theorem rawEntry_6_03_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 0=sparseCoefficient rawEntry_6_00_03 r := by decide +kernel
theorem rawEntry_6_03_00_physical : invariantSubst (rawCoordinate 6 3 0)=rawPlusPolynomial 3 0 := by
  have hh : rawCoordinate 6 3 0=rawCoordinate 6 0 3 := by
    rw [rawCoordinate_sparse 6 3 0 rawEntry_6_00_03 rawEntry_6_03_00_data,rawCoordinate_sparse 6 0 3 rawEntry_6_00_03 rawEntry_6_00_03_data]
  rw [hh,rawEntry_6_00_03_physical]
  exact rawPlusPolynomial_symm 0 3
def rawEntry_6_00_04 : SparseEntry := [(4,1)]
theorem rawEntry_6_00_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 4=sparseCoefficient rawEntry_6_00_04 r := by decide +kernel
theorem rawEntry_6_00_04_coordinates : sparsePolynomial 1 rawEntry_6_00_04=rawPlusCoordinates 0 4 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_04,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_04_physical : invariantSubst (rawCoordinate 6 0 4)=rawPlusPolynomial 0 4 := by
  rw [rawCoordinate_sparse 6 0 4 rawEntry_6_00_04 rawEntry_6_00_04_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_04)=_
  rw [rawEntry_6_00_04_coordinates]
  exact rawPlus_subst 0 4
theorem rawEntry_6_04_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 0=sparseCoefficient rawEntry_6_00_04 r := by decide +kernel
theorem rawEntry_6_04_00_physical : invariantSubst (rawCoordinate 6 4 0)=rawPlusPolynomial 4 0 := by
  have hh : rawCoordinate 6 4 0=rawCoordinate 6 0 4 := by
    rw [rawCoordinate_sparse 6 4 0 rawEntry_6_00_04 rawEntry_6_04_00_data,rawCoordinate_sparse 6 0 4 rawEntry_6_00_04 rawEntry_6_00_04_data]
  rw [hh,rawEntry_6_00_04_physical]
  exact rawPlusPolynomial_symm 0 4
def rawEntry_6_00_05 : SparseEntry := [(5,1)]
theorem rawEntry_6_00_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 5=sparseCoefficient rawEntry_6_00_05 r := by decide +kernel
theorem rawEntry_6_00_05_coordinates : sparsePolynomial 1 rawEntry_6_00_05=rawPlusCoordinates 0 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_05,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_05_physical : invariantSubst (rawCoordinate 6 0 5)=rawPlusPolynomial 0 5 := by
  rw [rawCoordinate_sparse 6 0 5 rawEntry_6_00_05 rawEntry_6_00_05_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_05)=_
  rw [rawEntry_6_00_05_coordinates]
  exact rawPlus_subst 0 5
theorem rawEntry_6_05_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 0=sparseCoefficient rawEntry_6_00_05 r := by decide +kernel
theorem rawEntry_6_05_00_physical : invariantSubst (rawCoordinate 6 5 0)=rawPlusPolynomial 5 0 := by
  have hh : rawCoordinate 6 5 0=rawCoordinate 6 0 5 := by
    rw [rawCoordinate_sparse 6 5 0 rawEntry_6_00_05 rawEntry_6_05_00_data,rawCoordinate_sparse 6 0 5 rawEntry_6_00_05 rawEntry_6_00_05_data]
  rw [hh,rawEntry_6_00_05_physical]
  exact rawPlusPolynomial_symm 0 5
def rawEntry_6_00_06 : SparseEntry := [(6,1)]
theorem rawEntry_6_00_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 6=sparseCoefficient rawEntry_6_00_06 r := by decide +kernel
theorem rawEntry_6_00_06_coordinates : sparsePolynomial 1 rawEntry_6_00_06=rawPlusCoordinates 0 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_06,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_06_physical : invariantSubst (rawCoordinate 6 0 6)=rawPlusPolynomial 0 6 := by
  rw [rawCoordinate_sparse 6 0 6 rawEntry_6_00_06 rawEntry_6_00_06_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_06)=_
  rw [rawEntry_6_00_06_coordinates]
  exact rawPlus_subst 0 6
theorem rawEntry_6_06_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 0=sparseCoefficient rawEntry_6_00_06 r := by decide +kernel
theorem rawEntry_6_06_00_physical : invariantSubst (rawCoordinate 6 6 0)=rawPlusPolynomial 6 0 := by
  have hh : rawCoordinate 6 6 0=rawCoordinate 6 0 6 := by
    rw [rawCoordinate_sparse 6 6 0 rawEntry_6_00_06 rawEntry_6_06_00_data,rawCoordinate_sparse 6 0 6 rawEntry_6_00_06 rawEntry_6_00_06_data]
  rw [hh,rawEntry_6_00_06_physical]
  exact rawPlusPolynomial_symm 0 6
def rawEntry_6_00_07 : SparseEntry := [(7,1)]
theorem rawEntry_6_00_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 7=sparseCoefficient rawEntry_6_00_07 r := by decide +kernel
theorem rawEntry_6_00_07_coordinates : sparsePolynomial 1 rawEntry_6_00_07=rawPlusCoordinates 0 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_07,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_07_physical : invariantSubst (rawCoordinate 6 0 7)=rawPlusPolynomial 0 7 := by
  rw [rawCoordinate_sparse 6 0 7 rawEntry_6_00_07 rawEntry_6_00_07_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_07)=_
  rw [rawEntry_6_00_07_coordinates]
  exact rawPlus_subst 0 7
theorem rawEntry_6_07_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 0=sparseCoefficient rawEntry_6_00_07 r := by decide +kernel
theorem rawEntry_6_07_00_physical : invariantSubst (rawCoordinate 6 7 0)=rawPlusPolynomial 7 0 := by
  have hh : rawCoordinate 6 7 0=rawCoordinate 6 0 7 := by
    rw [rawCoordinate_sparse 6 7 0 rawEntry_6_00_07 rawEntry_6_07_00_data,rawCoordinate_sparse 6 0 7 rawEntry_6_00_07 rawEntry_6_00_07_data]
  rw [hh,rawEntry_6_00_07_physical]
  exact rawPlusPolynomial_symm 0 7
def rawEntry_6_00_08 : SparseEntry := [(8,1)]
theorem rawEntry_6_00_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 8=sparseCoefficient rawEntry_6_00_08 r := by decide +kernel
theorem rawEntry_6_00_08_coordinates : sparsePolynomial 1 rawEntry_6_00_08=rawPlusCoordinates 0 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_08,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_08_physical : invariantSubst (rawCoordinate 6 0 8)=rawPlusPolynomial 0 8 := by
  rw [rawCoordinate_sparse 6 0 8 rawEntry_6_00_08 rawEntry_6_00_08_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_08)=_
  rw [rawEntry_6_00_08_coordinates]
  exact rawPlus_subst 0 8
theorem rawEntry_6_08_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 0=sparseCoefficient rawEntry_6_00_08 r := by decide +kernel
theorem rawEntry_6_08_00_physical : invariantSubst (rawCoordinate 6 8 0)=rawPlusPolynomial 8 0 := by
  have hh : rawCoordinate 6 8 0=rawCoordinate 6 0 8 := by
    rw [rawCoordinate_sparse 6 8 0 rawEntry_6_00_08 rawEntry_6_08_00_data,rawCoordinate_sparse 6 0 8 rawEntry_6_00_08 rawEntry_6_00_08_data]
  rw [hh,rawEntry_6_00_08_physical]
  exact rawPlusPolynomial_symm 0 8
def rawEntry_6_00_09 : SparseEntry := [(9,1)]
theorem rawEntry_6_00_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 9=sparseCoefficient rawEntry_6_00_09 r := by decide +kernel
theorem rawEntry_6_00_09_coordinates : sparsePolynomial 1 rawEntry_6_00_09=rawPlusCoordinates 0 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_09,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_09_physical : invariantSubst (rawCoordinate 6 0 9)=rawPlusPolynomial 0 9 := by
  rw [rawCoordinate_sparse 6 0 9 rawEntry_6_00_09 rawEntry_6_00_09_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_09)=_
  rw [rawEntry_6_00_09_coordinates]
  exact rawPlus_subst 0 9
theorem rawEntry_6_09_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 0=sparseCoefficient rawEntry_6_00_09 r := by decide +kernel
theorem rawEntry_6_09_00_physical : invariantSubst (rawCoordinate 6 9 0)=rawPlusPolynomial 9 0 := by
  have hh : rawCoordinate 6 9 0=rawCoordinate 6 0 9 := by
    rw [rawCoordinate_sparse 6 9 0 rawEntry_6_00_09 rawEntry_6_09_00_data,rawCoordinate_sparse 6 0 9 rawEntry_6_00_09 rawEntry_6_00_09_data]
  rw [hh,rawEntry_6_00_09_physical]
  exact rawPlusPolynomial_symm 0 9
def rawEntry_6_00_10 : SparseEntry := [(10,1)]
theorem rawEntry_6_00_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 10=sparseCoefficient rawEntry_6_00_10 r := by decide +kernel
theorem rawEntry_6_00_10_coordinates : sparsePolynomial 1 rawEntry_6_00_10=rawPlusCoordinates 0 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_10_physical : invariantSubst (rawCoordinate 6 0 10)=rawPlusPolynomial 0 10 := by
  rw [rawCoordinate_sparse 6 0 10 rawEntry_6_00_10 rawEntry_6_00_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_10)=_
  rw [rawEntry_6_00_10_coordinates]
  exact rawPlus_subst 0 10
theorem rawEntry_6_10_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 0=sparseCoefficient rawEntry_6_00_10 r := by decide +kernel
theorem rawEntry_6_10_00_physical : invariantSubst (rawCoordinate 6 10 0)=rawPlusPolynomial 10 0 := by
  have hh : rawCoordinate 6 10 0=rawCoordinate 6 0 10 := by
    rw [rawCoordinate_sparse 6 10 0 rawEntry_6_00_10 rawEntry_6_10_00_data,rawCoordinate_sparse 6 0 10 rawEntry_6_00_10 rawEntry_6_00_10_data]
  rw [hh,rawEntry_6_00_10_physical]
  exact rawPlusPolynomial_symm 0 10
def rawEntry_6_00_11 : SparseEntry := [(11,1)]
theorem rawEntry_6_00_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 11=sparseCoefficient rawEntry_6_00_11 r := by decide +kernel
theorem rawEntry_6_00_11_coordinates : sparsePolynomial 1 rawEntry_6_00_11=rawPlusCoordinates 0 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_11_physical : invariantSubst (rawCoordinate 6 0 11)=rawPlusPolynomial 0 11 := by
  rw [rawCoordinate_sparse 6 0 11 rawEntry_6_00_11 rawEntry_6_00_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_11)=_
  rw [rawEntry_6_00_11_coordinates]
  exact rawPlus_subst 0 11
theorem rawEntry_6_11_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 0=sparseCoefficient rawEntry_6_00_11 r := by decide +kernel
theorem rawEntry_6_11_00_physical : invariantSubst (rawCoordinate 6 11 0)=rawPlusPolynomial 11 0 := by
  have hh : rawCoordinate 6 11 0=rawCoordinate 6 0 11 := by
    rw [rawCoordinate_sparse 6 11 0 rawEntry_6_00_11 rawEntry_6_11_00_data,rawCoordinate_sparse 6 0 11 rawEntry_6_00_11 rawEntry_6_00_11_data]
  rw [hh,rawEntry_6_00_11_physical]
  exact rawPlusPolynomial_symm 0 11
def rawEntry_6_00_12 : SparseEntry := [(12,1)]
theorem rawEntry_6_00_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 12=sparseCoefficient rawEntry_6_00_12 r := by decide +kernel
theorem rawEntry_6_00_12_coordinates : sparsePolynomial 1 rawEntry_6_00_12=rawPlusCoordinates 0 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_12_physical : invariantSubst (rawCoordinate 6 0 12)=rawPlusPolynomial 0 12 := by
  rw [rawCoordinate_sparse 6 0 12 rawEntry_6_00_12 rawEntry_6_00_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_12)=_
  rw [rawEntry_6_00_12_coordinates]
  exact rawPlus_subst 0 12
theorem rawEntry_6_12_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 0=sparseCoefficient rawEntry_6_00_12 r := by decide +kernel
theorem rawEntry_6_12_00_physical : invariantSubst (rawCoordinate 6 12 0)=rawPlusPolynomial 12 0 := by
  have hh : rawCoordinate 6 12 0=rawCoordinate 6 0 12 := by
    rw [rawCoordinate_sparse 6 12 0 rawEntry_6_00_12 rawEntry_6_12_00_data,rawCoordinate_sparse 6 0 12 rawEntry_6_00_12 rawEntry_6_00_12_data]
  rw [hh,rawEntry_6_00_12_physical]
  exact rawPlusPolynomial_symm 0 12
def rawEntry_6_00_13 : SparseEntry := [(13,1)]
theorem rawEntry_6_00_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 13=sparseCoefficient rawEntry_6_00_13 r := by decide +kernel
theorem rawEntry_6_00_13_coordinates : sparsePolynomial 1 rawEntry_6_00_13=rawPlusCoordinates 0 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_13_physical : invariantSubst (rawCoordinate 6 0 13)=rawPlusPolynomial 0 13 := by
  rw [rawCoordinate_sparse 6 0 13 rawEntry_6_00_13 rawEntry_6_00_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_13)=_
  rw [rawEntry_6_00_13_coordinates]
  exact rawPlus_subst 0 13
theorem rawEntry_6_13_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 0=sparseCoefficient rawEntry_6_00_13 r := by decide +kernel
theorem rawEntry_6_13_00_physical : invariantSubst (rawCoordinate 6 13 0)=rawPlusPolynomial 13 0 := by
  have hh : rawCoordinate 6 13 0=rawCoordinate 6 0 13 := by
    rw [rawCoordinate_sparse 6 13 0 rawEntry_6_00_13 rawEntry_6_13_00_data,rawCoordinate_sparse 6 0 13 rawEntry_6_00_13 rawEntry_6_00_13_data]
  rw [hh,rawEntry_6_00_13_physical]
  exact rawPlusPolynomial_symm 0 13
def rawEntry_6_00_14 : SparseEntry := [(14,1)]
theorem rawEntry_6_00_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 14=sparseCoefficient rawEntry_6_00_14 r := by decide +kernel
theorem rawEntry_6_00_14_coordinates : sparsePolynomial 1 rawEntry_6_00_14=rawPlusCoordinates 0 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_14_physical : invariantSubst (rawCoordinate 6 0 14)=rawPlusPolynomial 0 14 := by
  rw [rawCoordinate_sparse 6 0 14 rawEntry_6_00_14 rawEntry_6_00_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_14)=_
  rw [rawEntry_6_00_14_coordinates]
  exact rawPlus_subst 0 14
theorem rawEntry_6_14_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 0=sparseCoefficient rawEntry_6_00_14 r := by decide +kernel
theorem rawEntry_6_14_00_physical : invariantSubst (rawCoordinate 6 14 0)=rawPlusPolynomial 14 0 := by
  have hh : rawCoordinate 6 14 0=rawCoordinate 6 0 14 := by
    rw [rawCoordinate_sparse 6 14 0 rawEntry_6_00_14 rawEntry_6_14_00_data,rawCoordinate_sparse 6 0 14 rawEntry_6_00_14 rawEntry_6_00_14_data]
  rw [hh,rawEntry_6_00_14_physical]
  exact rawPlusPolynomial_symm 0 14
def rawEntry_6_00_15 : SparseEntry := [(15,1)]
theorem rawEntry_6_00_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 0 15=sparseCoefficient rawEntry_6_00_15 r := by decide +kernel
theorem rawEntry_6_00_15_coordinates : sparsePolynomial 1 rawEntry_6_00_15=rawPlusCoordinates 0 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_00_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_00_15_physical : invariantSubst (rawCoordinate 6 0 15)=rawPlusPolynomial 0 15 := by
  rw [rawCoordinate_sparse 6 0 15 rawEntry_6_00_15 rawEntry_6_00_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_00_15)=_
  rw [rawEntry_6_00_15_coordinates]
  exact rawPlus_subst 0 15
theorem rawEntry_6_15_00_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 0=sparseCoefficient rawEntry_6_00_15 r := by decide +kernel
theorem rawEntry_6_15_00_physical : invariantSubst (rawCoordinate 6 15 0)=rawPlusPolynomial 15 0 := by
  have hh : rawCoordinate 6 15 0=rawCoordinate 6 0 15 := by
    rw [rawCoordinate_sparse 6 15 0 rawEntry_6_00_15 rawEntry_6_15_00_data,rawCoordinate_sparse 6 0 15 rawEntry_6_00_15 rawEntry_6_00_15_data]
  rw [hh,rawEntry_6_00_15_physical]
  exact rawPlusPolynomial_symm 0 15
def rawEntry_6_01_01 : SparseEntry := [(3,1)]
theorem rawEntry_6_01_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 1=sparseCoefficient rawEntry_6_01_01 r := by decide +kernel
theorem rawEntry_6_01_01_coordinates : sparsePolynomial 1 rawEntry_6_01_01=rawPlusCoordinates 1 1 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_01,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_01_physical : invariantSubst (rawCoordinate 6 1 1)=rawPlusPolynomial 1 1 := by
  rw [rawCoordinate_sparse 6 1 1 rawEntry_6_01_01 rawEntry_6_01_01_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_01)=_
  rw [rawEntry_6_01_01_coordinates]
  exact rawPlus_subst 1 1
def rawEntry_6_01_02 : SparseEntry := [(5,1)]
theorem rawEntry_6_01_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 2=sparseCoefficient rawEntry_6_01_02 r := by decide +kernel
theorem rawEntry_6_01_02_coordinates : sparsePolynomial 1 rawEntry_6_01_02=rawPlusCoordinates 1 2 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_02,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_02_physical : invariantSubst (rawCoordinate 6 1 2)=rawPlusPolynomial 1 2 := by
  rw [rawCoordinate_sparse 6 1 2 rawEntry_6_01_02 rawEntry_6_01_02_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_02)=_
  rw [rawEntry_6_01_02_coordinates]
  exact rawPlus_subst 1 2
theorem rawEntry_6_02_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 1=sparseCoefficient rawEntry_6_01_02 r := by decide +kernel
theorem rawEntry_6_02_01_physical : invariantSubst (rawCoordinate 6 2 1)=rawPlusPolynomial 2 1 := by
  have hh : rawCoordinate 6 2 1=rawCoordinate 6 1 2 := by
    rw [rawCoordinate_sparse 6 2 1 rawEntry_6_01_02 rawEntry_6_02_01_data,rawCoordinate_sparse 6 1 2 rawEntry_6_01_02 rawEntry_6_01_02_data]
  rw [hh,rawEntry_6_01_02_physical]
  exact rawPlusPolynomial_symm 1 2
def rawEntry_6_01_03 : SparseEntry := [(6,1)]
theorem rawEntry_6_01_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 3=sparseCoefficient rawEntry_6_01_03 r := by decide +kernel
theorem rawEntry_6_01_03_coordinates : sparsePolynomial 1 rawEntry_6_01_03=rawPlusCoordinates 1 3 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_03,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_03_physical : invariantSubst (rawCoordinate 6 1 3)=rawPlusPolynomial 1 3 := by
  rw [rawCoordinate_sparse 6 1 3 rawEntry_6_01_03 rawEntry_6_01_03_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_03)=_
  rw [rawEntry_6_01_03_coordinates]
  exact rawPlus_subst 1 3
theorem rawEntry_6_03_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 1=sparseCoefficient rawEntry_6_01_03 r := by decide +kernel
theorem rawEntry_6_03_01_physical : invariantSubst (rawCoordinate 6 3 1)=rawPlusPolynomial 3 1 := by
  have hh : rawCoordinate 6 3 1=rawCoordinate 6 1 3 := by
    rw [rawCoordinate_sparse 6 3 1 rawEntry_6_01_03 rawEntry_6_03_01_data,rawCoordinate_sparse 6 1 3 rawEntry_6_01_03 rawEntry_6_01_03_data]
  rw [hh,rawEntry_6_01_03_physical]
  exact rawPlusPolynomial_symm 1 3
def rawEntry_6_01_04 : SparseEntry := [(8,1)]
theorem rawEntry_6_01_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 4=sparseCoefficient rawEntry_6_01_04 r := by decide +kernel
theorem rawEntry_6_01_04_coordinates : sparsePolynomial 1 rawEntry_6_01_04=rawPlusCoordinates 1 4 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_04,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_04_physical : invariantSubst (rawCoordinate 6 1 4)=rawPlusPolynomial 1 4 := by
  rw [rawCoordinate_sparse 6 1 4 rawEntry_6_01_04 rawEntry_6_01_04_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_04)=_
  rw [rawEntry_6_01_04_coordinates]
  exact rawPlus_subst 1 4
theorem rawEntry_6_04_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 1=sparseCoefficient rawEntry_6_01_04 r := by decide +kernel
theorem rawEntry_6_04_01_physical : invariantSubst (rawCoordinate 6 4 1)=rawPlusPolynomial 4 1 := by
  have hh : rawCoordinate 6 4 1=rawCoordinate 6 1 4 := by
    rw [rawCoordinate_sparse 6 4 1 rawEntry_6_01_04 rawEntry_6_04_01_data,rawCoordinate_sparse 6 1 4 rawEntry_6_01_04 rawEntry_6_01_04_data]
  rw [hh,rawEntry_6_01_04_physical]
  exact rawPlusPolynomial_symm 1 4
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries6_01 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_6_01_05 : SparseEntry := [(9,1)]
theorem rawEntry_6_01_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 5=sparseCoefficient rawEntry_6_01_05 r := by decide +kernel
theorem rawEntry_6_01_05_coordinates : sparsePolynomial 1 rawEntry_6_01_05=rawPlusCoordinates 1 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_05,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_05_physical : invariantSubst (rawCoordinate 6 1 5)=rawPlusPolynomial 1 5 := by
  rw [rawCoordinate_sparse 6 1 5 rawEntry_6_01_05 rawEntry_6_01_05_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_05)=_
  rw [rawEntry_6_01_05_coordinates]
  exact rawPlus_subst 1 5
theorem rawEntry_6_05_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 1=sparseCoefficient rawEntry_6_01_05 r := by decide +kernel
theorem rawEntry_6_05_01_physical : invariantSubst (rawCoordinate 6 5 1)=rawPlusPolynomial 5 1 := by
  have hh : rawCoordinate 6 5 1=rawCoordinate 6 1 5 := by
    rw [rawCoordinate_sparse 6 5 1 rawEntry_6_01_05 rawEntry_6_05_01_data,rawCoordinate_sparse 6 1 5 rawEntry_6_01_05 rawEntry_6_01_05_data]
  rw [hh,rawEntry_6_01_05_physical]
  exact rawPlusPolynomial_symm 1 5
def rawEntry_6_01_06 : SparseEntry := [(10,1)]
theorem rawEntry_6_01_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 6=sparseCoefficient rawEntry_6_01_06 r := by decide +kernel
theorem rawEntry_6_01_06_coordinates : sparsePolynomial 1 rawEntry_6_01_06=rawPlusCoordinates 1 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_06,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_06_physical : invariantSubst (rawCoordinate 6 1 6)=rawPlusPolynomial 1 6 := by
  rw [rawCoordinate_sparse 6 1 6 rawEntry_6_01_06 rawEntry_6_01_06_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_06)=_
  rw [rawEntry_6_01_06_coordinates]
  exact rawPlus_subst 1 6
theorem rawEntry_6_06_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 1=sparseCoefficient rawEntry_6_01_06 r := by decide +kernel
theorem rawEntry_6_06_01_physical : invariantSubst (rawCoordinate 6 6 1)=rawPlusPolynomial 6 1 := by
  have hh : rawCoordinate 6 6 1=rawCoordinate 6 1 6 := by
    rw [rawCoordinate_sparse 6 6 1 rawEntry_6_01_06 rawEntry_6_06_01_data,rawCoordinate_sparse 6 1 6 rawEntry_6_01_06 rawEntry_6_01_06_data]
  rw [hh,rawEntry_6_01_06_physical]
  exact rawPlusPolynomial_symm 1 6
def rawEntry_6_01_07 : SparseEntry := [(12,1)]
theorem rawEntry_6_01_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 7=sparseCoefficient rawEntry_6_01_07 r := by decide +kernel
theorem rawEntry_6_01_07_coordinates : sparsePolynomial 1 rawEntry_6_01_07=rawPlusCoordinates 1 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_07,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_07_physical : invariantSubst (rawCoordinate 6 1 7)=rawPlusPolynomial 1 7 := by
  rw [rawCoordinate_sparse 6 1 7 rawEntry_6_01_07 rawEntry_6_01_07_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_07)=_
  rw [rawEntry_6_01_07_coordinates]
  exact rawPlus_subst 1 7
theorem rawEntry_6_07_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 1=sparseCoefficient rawEntry_6_01_07 r := by decide +kernel
theorem rawEntry_6_07_01_physical : invariantSubst (rawCoordinate 6 7 1)=rawPlusPolynomial 7 1 := by
  have hh : rawCoordinate 6 7 1=rawCoordinate 6 1 7 := by
    rw [rawCoordinate_sparse 6 7 1 rawEntry_6_01_07 rawEntry_6_07_01_data,rawCoordinate_sparse 6 1 7 rawEntry_6_01_07 rawEntry_6_01_07_data]
  rw [hh,rawEntry_6_01_07_physical]
  exact rawPlusPolynomial_symm 1 7
def rawEntry_6_01_08 : SparseEntry := [(13,1)]
theorem rawEntry_6_01_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 8=sparseCoefficient rawEntry_6_01_08 r := by decide +kernel
theorem rawEntry_6_01_08_coordinates : sparsePolynomial 1 rawEntry_6_01_08=rawPlusCoordinates 1 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_08,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_08_physical : invariantSubst (rawCoordinate 6 1 8)=rawPlusPolynomial 1 8 := by
  rw [rawCoordinate_sparse 6 1 8 rawEntry_6_01_08 rawEntry_6_01_08_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_08)=_
  rw [rawEntry_6_01_08_coordinates]
  exact rawPlus_subst 1 8
theorem rawEntry_6_08_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 1=sparseCoefficient rawEntry_6_01_08 r := by decide +kernel
theorem rawEntry_6_08_01_physical : invariantSubst (rawCoordinate 6 8 1)=rawPlusPolynomial 8 1 := by
  have hh : rawCoordinate 6 8 1=rawCoordinate 6 1 8 := by
    rw [rawCoordinate_sparse 6 8 1 rawEntry_6_01_08 rawEntry_6_08_01_data,rawCoordinate_sparse 6 1 8 rawEntry_6_01_08 rawEntry_6_01_08_data]
  rw [hh,rawEntry_6_01_08_physical]
  exact rawPlusPolynomial_symm 1 8
def rawEntry_6_01_09 : SparseEntry := [(14,1)]
theorem rawEntry_6_01_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 9=sparseCoefficient rawEntry_6_01_09 r := by decide +kernel
theorem rawEntry_6_01_09_coordinates : sparsePolynomial 1 rawEntry_6_01_09=rawPlusCoordinates 1 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_09,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_09_physical : invariantSubst (rawCoordinate 6 1 9)=rawPlusPolynomial 1 9 := by
  rw [rawCoordinate_sparse 6 1 9 rawEntry_6_01_09 rawEntry_6_01_09_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_09)=_
  rw [rawEntry_6_01_09_coordinates]
  exact rawPlus_subst 1 9
theorem rawEntry_6_09_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 1=sparseCoefficient rawEntry_6_01_09 r := by decide +kernel
theorem rawEntry_6_09_01_physical : invariantSubst (rawCoordinate 6 9 1)=rawPlusPolynomial 9 1 := by
  have hh : rawCoordinate 6 9 1=rawCoordinate 6 1 9 := by
    rw [rawCoordinate_sparse 6 9 1 rawEntry_6_01_09 rawEntry_6_09_01_data,rawCoordinate_sparse 6 1 9 rawEntry_6_01_09 rawEntry_6_01_09_data]
  rw [hh,rawEntry_6_01_09_physical]
  exact rawPlusPolynomial_symm 1 9
def rawEntry_6_01_10 : SparseEntry := [(15,1)]
theorem rawEntry_6_01_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 10=sparseCoefficient rawEntry_6_01_10 r := by decide +kernel
theorem rawEntry_6_01_10_coordinates : sparsePolynomial 1 rawEntry_6_01_10=rawPlusCoordinates 1 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_10_physical : invariantSubst (rawCoordinate 6 1 10)=rawPlusPolynomial 1 10 := by
  rw [rawCoordinate_sparse 6 1 10 rawEntry_6_01_10 rawEntry_6_01_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_10)=_
  rw [rawEntry_6_01_10_coordinates]
  exact rawPlus_subst 1 10
theorem rawEntry_6_10_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 1=sparseCoefficient rawEntry_6_01_10 r := by decide +kernel
theorem rawEntry_6_10_01_physical : invariantSubst (rawCoordinate 6 10 1)=rawPlusPolynomial 10 1 := by
  have hh : rawCoordinate 6 10 1=rawCoordinate 6 1 10 := by
    rw [rawCoordinate_sparse 6 10 1 rawEntry_6_01_10 rawEntry_6_10_01_data,rawCoordinate_sparse 6 1 10 rawEntry_6_01_10 rawEntry_6_01_10_data]
  rw [hh,rawEntry_6_01_10_physical]
  exact rawPlusPolynomial_symm 1 10
def rawEntry_6_01_11 : SparseEntry := [(18,1)]
theorem rawEntry_6_01_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 11=sparseCoefficient rawEntry_6_01_11 r := by decide +kernel
theorem rawEntry_6_01_11_coordinates : sparsePolynomial 1 rawEntry_6_01_11=rawPlusCoordinates 1 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_11_physical : invariantSubst (rawCoordinate 6 1 11)=rawPlusPolynomial 1 11 := by
  rw [rawCoordinate_sparse 6 1 11 rawEntry_6_01_11 rawEntry_6_01_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_11)=_
  rw [rawEntry_6_01_11_coordinates]
  exact rawPlus_subst 1 11
theorem rawEntry_6_11_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 1=sparseCoefficient rawEntry_6_01_11 r := by decide +kernel
theorem rawEntry_6_11_01_physical : invariantSubst (rawCoordinate 6 11 1)=rawPlusPolynomial 11 1 := by
  have hh : rawCoordinate 6 11 1=rawCoordinate 6 1 11 := by
    rw [rawCoordinate_sparse 6 11 1 rawEntry_6_01_11 rawEntry_6_11_01_data,rawCoordinate_sparse 6 1 11 rawEntry_6_01_11 rawEntry_6_01_11_data]
  rw [hh,rawEntry_6_01_11_physical]
  exact rawPlusPolynomial_symm 1 11
def rawEntry_6_01_12 : SparseEntry := [(19,1)]
theorem rawEntry_6_01_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 12=sparseCoefficient rawEntry_6_01_12 r := by decide +kernel
theorem rawEntry_6_01_12_coordinates : sparsePolynomial 1 rawEntry_6_01_12=rawPlusCoordinates 1 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_12_physical : invariantSubst (rawCoordinate 6 1 12)=rawPlusPolynomial 1 12 := by
  rw [rawCoordinate_sparse 6 1 12 rawEntry_6_01_12 rawEntry_6_01_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_12)=_
  rw [rawEntry_6_01_12_coordinates]
  exact rawPlus_subst 1 12
theorem rawEntry_6_12_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 1=sparseCoefficient rawEntry_6_01_12 r := by decide +kernel
theorem rawEntry_6_12_01_physical : invariantSubst (rawCoordinate 6 12 1)=rawPlusPolynomial 12 1 := by
  have hh : rawCoordinate 6 12 1=rawCoordinate 6 1 12 := by
    rw [rawCoordinate_sparse 6 12 1 rawEntry_6_01_12 rawEntry_6_12_01_data,rawCoordinate_sparse 6 1 12 rawEntry_6_01_12 rawEntry_6_01_12_data]
  rw [hh,rawEntry_6_01_12_physical]
  exact rawPlusPolynomial_symm 1 12
def rawEntry_6_01_13 : SparseEntry := [(20,1)]
theorem rawEntry_6_01_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 13=sparseCoefficient rawEntry_6_01_13 r := by decide +kernel
theorem rawEntry_6_01_13_coordinates : sparsePolynomial 1 rawEntry_6_01_13=rawPlusCoordinates 1 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_13_physical : invariantSubst (rawCoordinate 6 1 13)=rawPlusPolynomial 1 13 := by
  rw [rawCoordinate_sparse 6 1 13 rawEntry_6_01_13 rawEntry_6_01_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_13)=_
  rw [rawEntry_6_01_13_coordinates]
  exact rawPlus_subst 1 13
theorem rawEntry_6_13_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 1=sparseCoefficient rawEntry_6_01_13 r := by decide +kernel
theorem rawEntry_6_13_01_physical : invariantSubst (rawCoordinate 6 13 1)=rawPlusPolynomial 13 1 := by
  have hh : rawCoordinate 6 13 1=rawCoordinate 6 1 13 := by
    rw [rawCoordinate_sparse 6 13 1 rawEntry_6_01_13 rawEntry_6_13_01_data,rawCoordinate_sparse 6 1 13 rawEntry_6_01_13 rawEntry_6_01_13_data]
  rw [hh,rawEntry_6_01_13_physical]
  exact rawPlusPolynomial_symm 1 13
def rawEntry_6_01_14 : SparseEntry := [(21,1)]
theorem rawEntry_6_01_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 14=sparseCoefficient rawEntry_6_01_14 r := by decide +kernel
theorem rawEntry_6_01_14_coordinates : sparsePolynomial 1 rawEntry_6_01_14=rawPlusCoordinates 1 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_14_physical : invariantSubst (rawCoordinate 6 1 14)=rawPlusPolynomial 1 14 := by
  rw [rawCoordinate_sparse 6 1 14 rawEntry_6_01_14 rawEntry_6_01_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_14)=_
  rw [rawEntry_6_01_14_coordinates]
  exact rawPlus_subst 1 14
theorem rawEntry_6_14_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 1=sparseCoefficient rawEntry_6_01_14 r := by decide +kernel
theorem rawEntry_6_14_01_physical : invariantSubst (rawCoordinate 6 14 1)=rawPlusPolynomial 14 1 := by
  have hh : rawCoordinate 6 14 1=rawCoordinate 6 1 14 := by
    rw [rawCoordinate_sparse 6 14 1 rawEntry_6_01_14 rawEntry_6_14_01_data,rawCoordinate_sparse 6 1 14 rawEntry_6_01_14 rawEntry_6_01_14_data]
  rw [hh,rawEntry_6_01_14_physical]
  exact rawPlusPolynomial_symm 1 14
def rawEntry_6_01_15 : SparseEntry := [(22,1)]
theorem rawEntry_6_01_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 1 15=sparseCoefficient rawEntry_6_01_15 r := by decide +kernel
theorem rawEntry_6_01_15_coordinates : sparsePolynomial 1 rawEntry_6_01_15=rawPlusCoordinates 1 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_01_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_01_15_physical : invariantSubst (rawCoordinate 6 1 15)=rawPlusPolynomial 1 15 := by
  rw [rawCoordinate_sparse 6 1 15 rawEntry_6_01_15 rawEntry_6_01_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_01_15)=_
  rw [rawEntry_6_01_15_coordinates]
  exact rawPlus_subst 1 15
theorem rawEntry_6_15_01_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 1=sparseCoefficient rawEntry_6_01_15 r := by decide +kernel
theorem rawEntry_6_15_01_physical : invariantSubst (rawCoordinate 6 15 1)=rawPlusPolynomial 15 1 := by
  have hh : rawCoordinate 6 15 1=rawCoordinate 6 1 15 := by
    rw [rawCoordinate_sparse 6 15 1 rawEntry_6_01_15 rawEntry_6_15_01_data,rawCoordinate_sparse 6 1 15 rawEntry_6_01_15 rawEntry_6_01_15_data]
  rw [hh,rawEntry_6_01_15_physical]
  exact rawPlusPolynomial_symm 1 15
def rawEntry_6_02_02 : SparseEntry := [(7,1)]
theorem rawEntry_6_02_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 2=sparseCoefficient rawEntry_6_02_02 r := by decide +kernel
theorem rawEntry_6_02_02_coordinates : sparsePolynomial 1 rawEntry_6_02_02=rawPlusCoordinates 2 2 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_02,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_02_physical : invariantSubst (rawCoordinate 6 2 2)=rawPlusPolynomial 2 2 := by
  rw [rawCoordinate_sparse 6 2 2 rawEntry_6_02_02 rawEntry_6_02_02_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_02)=_
  rw [rawEntry_6_02_02_coordinates]
  exact rawPlus_subst 2 2
def rawEntry_6_02_03 : SparseEntry := [(9,1)]
theorem rawEntry_6_02_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 3=sparseCoefficient rawEntry_6_02_03 r := by decide +kernel
theorem rawEntry_6_02_03_coordinates : sparsePolynomial 1 rawEntry_6_02_03=rawPlusCoordinates 2 3 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_03,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_03_physical : invariantSubst (rawCoordinate 6 2 3)=rawPlusPolynomial 2 3 := by
  rw [rawCoordinate_sparse 6 2 3 rawEntry_6_02_03 rawEntry_6_02_03_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_03)=_
  rw [rawEntry_6_02_03_coordinates]
  exact rawPlus_subst 2 3
theorem rawEntry_6_03_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 2=sparseCoefficient rawEntry_6_02_03 r := by decide +kernel
theorem rawEntry_6_03_02_physical : invariantSubst (rawCoordinate 6 3 2)=rawPlusPolynomial 3 2 := by
  have hh : rawCoordinate 6 3 2=rawCoordinate 6 2 3 := by
    rw [rawCoordinate_sparse 6 3 2 rawEntry_6_02_03 rawEntry_6_03_02_data,rawCoordinate_sparse 6 2 3 rawEntry_6_02_03 rawEntry_6_02_03_data]
  rw [hh,rawEntry_6_02_03_physical]
  exact rawPlusPolynomial_symm 2 3
def rawEntry_6_02_04 : SparseEntry := [(11,1)]
theorem rawEntry_6_02_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 4=sparseCoefficient rawEntry_6_02_04 r := by decide +kernel
theorem rawEntry_6_02_04_coordinates : sparsePolynomial 1 rawEntry_6_02_04=rawPlusCoordinates 2 4 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_04,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_04_physical : invariantSubst (rawCoordinate 6 2 4)=rawPlusPolynomial 2 4 := by
  rw [rawCoordinate_sparse 6 2 4 rawEntry_6_02_04 rawEntry_6_02_04_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_04)=_
  rw [rawEntry_6_02_04_coordinates]
  exact rawPlus_subst 2 4
theorem rawEntry_6_04_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 2=sparseCoefficient rawEntry_6_02_04 r := by decide +kernel
theorem rawEntry_6_04_02_physical : invariantSubst (rawCoordinate 6 4 2)=rawPlusPolynomial 4 2 := by
  have hh : rawCoordinate 6 4 2=rawCoordinate 6 2 4 := by
    rw [rawCoordinate_sparse 6 4 2 rawEntry_6_02_04 rawEntry_6_04_02_data,rawCoordinate_sparse 6 2 4 rawEntry_6_02_04 rawEntry_6_02_04_data]
  rw [hh,rawEntry_6_02_04_physical]
  exact rawPlusPolynomial_symm 2 4
def rawEntry_6_02_05 : SparseEntry := [(12,1)]
theorem rawEntry_6_02_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 5=sparseCoefficient rawEntry_6_02_05 r := by decide +kernel
theorem rawEntry_6_02_05_coordinates : sparsePolynomial 1 rawEntry_6_02_05=rawPlusCoordinates 2 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_05,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_05_physical : invariantSubst (rawCoordinate 6 2 5)=rawPlusPolynomial 2 5 := by
  rw [rawCoordinate_sparse 6 2 5 rawEntry_6_02_05 rawEntry_6_02_05_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_05)=_
  rw [rawEntry_6_02_05_coordinates]
  exact rawPlus_subst 2 5
theorem rawEntry_6_05_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 2=sparseCoefficient rawEntry_6_02_05 r := by decide +kernel
theorem rawEntry_6_05_02_physical : invariantSubst (rawCoordinate 6 5 2)=rawPlusPolynomial 5 2 := by
  have hh : rawCoordinate 6 5 2=rawCoordinate 6 2 5 := by
    rw [rawCoordinate_sparse 6 5 2 rawEntry_6_02_05 rawEntry_6_05_02_data,rawCoordinate_sparse 6 2 5 rawEntry_6_02_05 rawEntry_6_02_05_data]
  rw [hh,rawEntry_6_02_05_physical]
  exact rawPlusPolynomial_symm 2 5
def rawEntry_6_02_06 : SparseEntry := [(14,1)]
theorem rawEntry_6_02_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 6=sparseCoefficient rawEntry_6_02_06 r := by decide +kernel
theorem rawEntry_6_02_06_coordinates : sparsePolynomial 1 rawEntry_6_02_06=rawPlusCoordinates 2 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_06,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_06_physical : invariantSubst (rawCoordinate 6 2 6)=rawPlusPolynomial 2 6 := by
  rw [rawCoordinate_sparse 6 2 6 rawEntry_6_02_06 rawEntry_6_02_06_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_06)=_
  rw [rawEntry_6_02_06_coordinates]
  exact rawPlus_subst 2 6
theorem rawEntry_6_06_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 2=sparseCoefficient rawEntry_6_02_06 r := by decide +kernel
theorem rawEntry_6_06_02_physical : invariantSubst (rawCoordinate 6 6 2)=rawPlusPolynomial 6 2 := by
  have hh : rawCoordinate 6 6 2=rawCoordinate 6 2 6 := by
    rw [rawCoordinate_sparse 6 6 2 rawEntry_6_02_06 rawEntry_6_06_02_data,rawCoordinate_sparse 6 2 6 rawEntry_6_02_06 rawEntry_6_02_06_data]
  rw [hh,rawEntry_6_02_06_physical]
  exact rawPlusPolynomial_symm 2 6
def rawEntry_6_02_07 : SparseEntry := [(17,1)]
theorem rawEntry_6_02_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 7=sparseCoefficient rawEntry_6_02_07 r := by decide +kernel
theorem rawEntry_6_02_07_coordinates : sparsePolynomial 1 rawEntry_6_02_07=rawPlusCoordinates 2 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_07,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_07_physical : invariantSubst (rawCoordinate 6 2 7)=rawPlusPolynomial 2 7 := by
  rw [rawCoordinate_sparse 6 2 7 rawEntry_6_02_07 rawEntry_6_02_07_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_07)=_
  rw [rawEntry_6_02_07_coordinates]
  exact rawPlus_subst 2 7
theorem rawEntry_6_07_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 2=sparseCoefficient rawEntry_6_02_07 r := by decide +kernel
theorem rawEntry_6_07_02_physical : invariantSubst (rawCoordinate 6 7 2)=rawPlusPolynomial 7 2 := by
  have hh : rawCoordinate 6 7 2=rawCoordinate 6 2 7 := by
    rw [rawCoordinate_sparse 6 7 2 rawEntry_6_02_07 rawEntry_6_07_02_data,rawCoordinate_sparse 6 2 7 rawEntry_6_02_07 rawEntry_6_02_07_data]
  rw [hh,rawEntry_6_02_07_physical]
  exact rawPlusPolynomial_symm 2 7
def rawEntry_6_02_08 : SparseEntry := [(18,1)]
theorem rawEntry_6_02_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 8=sparseCoefficient rawEntry_6_02_08 r := by decide +kernel
theorem rawEntry_6_02_08_coordinates : sparsePolynomial 1 rawEntry_6_02_08=rawPlusCoordinates 2 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_08,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_08_physical : invariantSubst (rawCoordinate 6 2 8)=rawPlusPolynomial 2 8 := by
  rw [rawCoordinate_sparse 6 2 8 rawEntry_6_02_08 rawEntry_6_02_08_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_08)=_
  rw [rawEntry_6_02_08_coordinates]
  exact rawPlus_subst 2 8
theorem rawEntry_6_08_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 2=sparseCoefficient rawEntry_6_02_08 r := by decide +kernel
theorem rawEntry_6_08_02_physical : invariantSubst (rawCoordinate 6 8 2)=rawPlusPolynomial 8 2 := by
  have hh : rawCoordinate 6 8 2=rawCoordinate 6 2 8 := by
    rw [rawCoordinate_sparse 6 8 2 rawEntry_6_02_08 rawEntry_6_08_02_data,rawCoordinate_sparse 6 2 8 rawEntry_6_02_08 rawEntry_6_02_08_data]
  rw [hh,rawEntry_6_02_08_physical]
  exact rawPlusPolynomial_symm 2 8
def rawEntry_6_02_09 : SparseEntry := [(19,1)]
theorem rawEntry_6_02_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 9=sparseCoefficient rawEntry_6_02_09 r := by decide +kernel
theorem rawEntry_6_02_09_coordinates : sparsePolynomial 1 rawEntry_6_02_09=rawPlusCoordinates 2 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_09,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_09_physical : invariantSubst (rawCoordinate 6 2 9)=rawPlusPolynomial 2 9 := by
  rw [rawCoordinate_sparse 6 2 9 rawEntry_6_02_09 rawEntry_6_02_09_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_09)=_
  rw [rawEntry_6_02_09_coordinates]
  exact rawPlus_subst 2 9
theorem rawEntry_6_09_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 2=sparseCoefficient rawEntry_6_02_09 r := by decide +kernel
theorem rawEntry_6_09_02_physical : invariantSubst (rawCoordinate 6 9 2)=rawPlusPolynomial 9 2 := by
  have hh : rawCoordinate 6 9 2=rawCoordinate 6 2 9 := by
    rw [rawCoordinate_sparse 6 9 2 rawEntry_6_02_09 rawEntry_6_09_02_data,rawCoordinate_sparse 6 2 9 rawEntry_6_02_09 rawEntry_6_02_09_data]
  rw [hh,rawEntry_6_02_09_physical]
  exact rawPlusPolynomial_symm 2 9
def rawEntry_6_02_10 : SparseEntry := [(21,1)]
theorem rawEntry_6_02_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 10=sparseCoefficient rawEntry_6_02_10 r := by decide +kernel
theorem rawEntry_6_02_10_coordinates : sparsePolynomial 1 rawEntry_6_02_10=rawPlusCoordinates 2 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_10_physical : invariantSubst (rawCoordinate 6 2 10)=rawPlusPolynomial 2 10 := by
  rw [rawCoordinate_sparse 6 2 10 rawEntry_6_02_10 rawEntry_6_02_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_10)=_
  rw [rawEntry_6_02_10_coordinates]
  exact rawPlus_subst 2 10
theorem rawEntry_6_10_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 2=sparseCoefficient rawEntry_6_02_10 r := by decide +kernel
theorem rawEntry_6_10_02_physical : invariantSubst (rawCoordinate 6 10 2)=rawPlusPolynomial 10 2 := by
  have hh : rawCoordinate 6 10 2=rawCoordinate 6 2 10 := by
    rw [rawCoordinate_sparse 6 10 2 rawEntry_6_02_10 rawEntry_6_10_02_data,rawCoordinate_sparse 6 2 10 rawEntry_6_02_10 rawEntry_6_02_10_data]
  rw [hh,rawEntry_6_02_10_physical]
  exact rawPlusPolynomial_symm 2 10
end ThomsonNegative.Certificate.Bridges
end
end

-- ===================== ThomsonNegative.Certificate.Bridges.RawEntries6_02 =====================
section

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_6_02_11 : SparseEntry := [(23,1)]
theorem rawEntry_6_02_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 11=sparseCoefficient rawEntry_6_02_11 r := by decide +kernel
theorem rawEntry_6_02_11_coordinates : sparsePolynomial 1 rawEntry_6_02_11=rawPlusCoordinates 2 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_11_physical : invariantSubst (rawCoordinate 6 2 11)=rawPlusPolynomial 2 11 := by
  rw [rawCoordinate_sparse 6 2 11 rawEntry_6_02_11 rawEntry_6_02_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_11)=_
  rw [rawEntry_6_02_11_coordinates]
  exact rawPlus_subst 2 11
theorem rawEntry_6_11_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 2=sparseCoefficient rawEntry_6_02_11 r := by decide +kernel
theorem rawEntry_6_11_02_physical : invariantSubst (rawCoordinate 6 11 2)=rawPlusPolynomial 11 2 := by
  have hh : rawCoordinate 6 11 2=rawCoordinate 6 2 11 := by
    rw [rawCoordinate_sparse 6 11 2 rawEntry_6_02_11 rawEntry_6_11_02_data,rawCoordinate_sparse 6 2 11 rawEntry_6_02_11 rawEntry_6_02_11_data]
  rw [hh,rawEntry_6_02_11_physical]
  exact rawPlusPolynomial_symm 2 11
def rawEntry_6_02_12 : SparseEntry := [(25,1)]
theorem rawEntry_6_02_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 12=sparseCoefficient rawEntry_6_02_12 r := by decide +kernel
theorem rawEntry_6_02_12_coordinates : sparsePolynomial 1 rawEntry_6_02_12=rawPlusCoordinates 2 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_12_physical : invariantSubst (rawCoordinate 6 2 12)=rawPlusPolynomial 2 12 := by
  rw [rawCoordinate_sparse 6 2 12 rawEntry_6_02_12 rawEntry_6_02_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_12)=_
  rw [rawEntry_6_02_12_coordinates]
  exact rawPlus_subst 2 12
theorem rawEntry_6_12_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 2=sparseCoefficient rawEntry_6_02_12 r := by decide +kernel
theorem rawEntry_6_12_02_physical : invariantSubst (rawCoordinate 6 12 2)=rawPlusPolynomial 12 2 := by
  have hh : rawCoordinate 6 12 2=rawCoordinate 6 2 12 := by
    rw [rawCoordinate_sparse 6 12 2 rawEntry_6_02_12 rawEntry_6_12_02_data,rawCoordinate_sparse 6 2 12 rawEntry_6_02_12 rawEntry_6_02_12_data]
  rw [hh,rawEntry_6_02_12_physical]
  exact rawPlusPolynomial_symm 2 12
def rawEntry_6_02_13 : SparseEntry := [(26,1)]
theorem rawEntry_6_02_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 13=sparseCoefficient rawEntry_6_02_13 r := by decide +kernel
theorem rawEntry_6_02_13_coordinates : sparsePolynomial 1 rawEntry_6_02_13=rawPlusCoordinates 2 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_13_physical : invariantSubst (rawCoordinate 6 2 13)=rawPlusPolynomial 2 13 := by
  rw [rawCoordinate_sparse 6 2 13 rawEntry_6_02_13 rawEntry_6_02_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_13)=_
  rw [rawEntry_6_02_13_coordinates]
  exact rawPlus_subst 2 13
theorem rawEntry_6_13_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 2=sparseCoefficient rawEntry_6_02_13 r := by decide +kernel
theorem rawEntry_6_13_02_physical : invariantSubst (rawCoordinate 6 13 2)=rawPlusPolynomial 13 2 := by
  have hh : rawCoordinate 6 13 2=rawCoordinate 6 2 13 := by
    rw [rawCoordinate_sparse 6 13 2 rawEntry_6_02_13 rawEntry_6_13_02_data,rawCoordinate_sparse 6 2 13 rawEntry_6_02_13 rawEntry_6_02_13_data]
  rw [hh,rawEntry_6_02_13_physical]
  exact rawPlusPolynomial_symm 2 13
def rawEntry_6_02_14 : SparseEntry := [(27,1)]
theorem rawEntry_6_02_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 14=sparseCoefficient rawEntry_6_02_14 r := by decide +kernel
theorem rawEntry_6_02_14_coordinates : sparsePolynomial 1 rawEntry_6_02_14=rawPlusCoordinates 2 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_14_physical : invariantSubst (rawCoordinate 6 2 14)=rawPlusPolynomial 2 14 := by
  rw [rawCoordinate_sparse 6 2 14 rawEntry_6_02_14 rawEntry_6_02_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_14)=_
  rw [rawEntry_6_02_14_coordinates]
  exact rawPlus_subst 2 14
theorem rawEntry_6_14_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 2=sparseCoefficient rawEntry_6_02_14 r := by decide +kernel
theorem rawEntry_6_14_02_physical : invariantSubst (rawCoordinate 6 14 2)=rawPlusPolynomial 14 2 := by
  have hh : rawCoordinate 6 14 2=rawCoordinate 6 2 14 := by
    rw [rawCoordinate_sparse 6 14 2 rawEntry_6_02_14 rawEntry_6_14_02_data,rawCoordinate_sparse 6 2 14 rawEntry_6_02_14 rawEntry_6_02_14_data]
  rw [hh,rawEntry_6_02_14_physical]
  exact rawPlusPolynomial_symm 2 14
def rawEntry_6_02_15 : SparseEntry := [(29,1)]
theorem rawEntry_6_02_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 2 15=sparseCoefficient rawEntry_6_02_15 r := by decide +kernel
theorem rawEntry_6_02_15_coordinates : sparsePolynomial 1 rawEntry_6_02_15=rawPlusCoordinates 2 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_02_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_02_15_physical : invariantSubst (rawCoordinate 6 2 15)=rawPlusPolynomial 2 15 := by
  rw [rawCoordinate_sparse 6 2 15 rawEntry_6_02_15 rawEntry_6_02_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_02_15)=_
  rw [rawEntry_6_02_15_coordinates]
  exact rawPlus_subst 2 15
theorem rawEntry_6_15_02_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 2=sparseCoefficient rawEntry_6_02_15 r := by decide +kernel
theorem rawEntry_6_15_02_physical : invariantSubst (rawCoordinate 6 15 2)=rawPlusPolynomial 15 2 := by
  have hh : rawCoordinate 6 15 2=rawCoordinate 6 2 15 := by
    rw [rawCoordinate_sparse 6 15 2 rawEntry_6_02_15 rawEntry_6_15_02_data,rawCoordinate_sparse 6 2 15 rawEntry_6_02_15 rawEntry_6_02_15_data]
  rw [hh,rawEntry_6_02_15_physical]
  exact rawPlusPolynomial_symm 2 15
def rawEntry_6_03_03 : SparseEntry := [(10,1)]
theorem rawEntry_6_03_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 3=sparseCoefficient rawEntry_6_03_03 r := by decide +kernel
theorem rawEntry_6_03_03_coordinates : sparsePolynomial 1 rawEntry_6_03_03=rawPlusCoordinates 3 3 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_03,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_03_physical : invariantSubst (rawCoordinate 6 3 3)=rawPlusPolynomial 3 3 := by
  rw [rawCoordinate_sparse 6 3 3 rawEntry_6_03_03 rawEntry_6_03_03_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_03)=_
  rw [rawEntry_6_03_03_coordinates]
  exact rawPlus_subst 3 3
def rawEntry_6_03_04 : SparseEntry := [(13,1)]
theorem rawEntry_6_03_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 4=sparseCoefficient rawEntry_6_03_04 r := by decide +kernel
theorem rawEntry_6_03_04_coordinates : sparsePolynomial 1 rawEntry_6_03_04=rawPlusCoordinates 3 4 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_04,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_04_physical : invariantSubst (rawCoordinate 6 3 4)=rawPlusPolynomial 3 4 := by
  rw [rawCoordinate_sparse 6 3 4 rawEntry_6_03_04 rawEntry_6_03_04_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_04)=_
  rw [rawEntry_6_03_04_coordinates]
  exact rawPlus_subst 3 4
theorem rawEntry_6_04_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 3=sparseCoefficient rawEntry_6_03_04 r := by decide +kernel
theorem rawEntry_6_04_03_physical : invariantSubst (rawCoordinate 6 4 3)=rawPlusPolynomial 4 3 := by
  have hh : rawCoordinate 6 4 3=rawCoordinate 6 3 4 := by
    rw [rawCoordinate_sparse 6 4 3 rawEntry_6_03_04 rawEntry_6_04_03_data,rawCoordinate_sparse 6 3 4 rawEntry_6_03_04 rawEntry_6_03_04_data]
  rw [hh,rawEntry_6_03_04_physical]
  exact rawPlusPolynomial_symm 3 4
def rawEntry_6_03_05 : SparseEntry := [(14,1)]
theorem rawEntry_6_03_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 5=sparseCoefficient rawEntry_6_03_05 r := by decide +kernel
theorem rawEntry_6_03_05_coordinates : sparsePolynomial 1 rawEntry_6_03_05=rawPlusCoordinates 3 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_05,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_05_physical : invariantSubst (rawCoordinate 6 3 5)=rawPlusPolynomial 3 5 := by
  rw [rawCoordinate_sparse 6 3 5 rawEntry_6_03_05 rawEntry_6_03_05_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_05)=_
  rw [rawEntry_6_03_05_coordinates]
  exact rawPlus_subst 3 5
theorem rawEntry_6_05_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 3=sparseCoefficient rawEntry_6_03_05 r := by decide +kernel
theorem rawEntry_6_05_03_physical : invariantSubst (rawCoordinate 6 5 3)=rawPlusPolynomial 5 3 := by
  have hh : rawCoordinate 6 5 3=rawCoordinate 6 3 5 := by
    rw [rawCoordinate_sparse 6 5 3 rawEntry_6_03_05 rawEntry_6_05_03_data,rawCoordinate_sparse 6 3 5 rawEntry_6_03_05 rawEntry_6_03_05_data]
  rw [hh,rawEntry_6_03_05_physical]
  exact rawPlusPolynomial_symm 3 5
def rawEntry_6_03_06 : SparseEntry := [(15,1)]
theorem rawEntry_6_03_06_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 6=sparseCoefficient rawEntry_6_03_06 r := by decide +kernel
theorem rawEntry_6_03_06_coordinates : sparsePolynomial 1 rawEntry_6_03_06=rawPlusCoordinates 3 6 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_06,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_06_physical : invariantSubst (rawCoordinate 6 3 6)=rawPlusPolynomial 3 6 := by
  rw [rawCoordinate_sparse 6 3 6 rawEntry_6_03_06 rawEntry_6_03_06_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_06)=_
  rw [rawEntry_6_03_06_coordinates]
  exact rawPlus_subst 3 6
theorem rawEntry_6_06_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 6 3=sparseCoefficient rawEntry_6_03_06 r := by decide +kernel
theorem rawEntry_6_06_03_physical : invariantSubst (rawCoordinate 6 6 3)=rawPlusPolynomial 6 3 := by
  have hh : rawCoordinate 6 6 3=rawCoordinate 6 3 6 := by
    rw [rawCoordinate_sparse 6 6 3 rawEntry_6_03_06 rawEntry_6_06_03_data,rawCoordinate_sparse 6 3 6 rawEntry_6_03_06 rawEntry_6_03_06_data]
  rw [hh,rawEntry_6_03_06_physical]
  exact rawPlusPolynomial_symm 3 6
def rawEntry_6_03_07 : SparseEntry := [(19,1)]
theorem rawEntry_6_03_07_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 7=sparseCoefficient rawEntry_6_03_07 r := by decide +kernel
theorem rawEntry_6_03_07_coordinates : sparsePolynomial 1 rawEntry_6_03_07=rawPlusCoordinates 3 7 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_07,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_07_physical : invariantSubst (rawCoordinate 6 3 7)=rawPlusPolynomial 3 7 := by
  rw [rawCoordinate_sparse 6 3 7 rawEntry_6_03_07 rawEntry_6_03_07_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_07)=_
  rw [rawEntry_6_03_07_coordinates]
  exact rawPlus_subst 3 7
theorem rawEntry_6_07_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 7 3=sparseCoefficient rawEntry_6_03_07 r := by decide +kernel
theorem rawEntry_6_07_03_physical : invariantSubst (rawCoordinate 6 7 3)=rawPlusPolynomial 7 3 := by
  have hh : rawCoordinate 6 7 3=rawCoordinate 6 3 7 := by
    rw [rawCoordinate_sparse 6 7 3 rawEntry_6_03_07 rawEntry_6_07_03_data,rawCoordinate_sparse 6 3 7 rawEntry_6_03_07 rawEntry_6_03_07_data]
  rw [hh,rawEntry_6_03_07_physical]
  exact rawPlusPolynomial_symm 3 7
def rawEntry_6_03_08 : SparseEntry := [(20,1)]
theorem rawEntry_6_03_08_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 8=sparseCoefficient rawEntry_6_03_08 r := by decide +kernel
theorem rawEntry_6_03_08_coordinates : sparsePolynomial 1 rawEntry_6_03_08=rawPlusCoordinates 3 8 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_08,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_08_physical : invariantSubst (rawCoordinate 6 3 8)=rawPlusPolynomial 3 8 := by
  rw [rawCoordinate_sparse 6 3 8 rawEntry_6_03_08 rawEntry_6_03_08_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_08)=_
  rw [rawEntry_6_03_08_coordinates]
  exact rawPlus_subst 3 8
theorem rawEntry_6_08_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 8 3=sparseCoefficient rawEntry_6_03_08 r := by decide +kernel
theorem rawEntry_6_08_03_physical : invariantSubst (rawCoordinate 6 8 3)=rawPlusPolynomial 8 3 := by
  have hh : rawCoordinate 6 8 3=rawCoordinate 6 3 8 := by
    rw [rawCoordinate_sparse 6 8 3 rawEntry_6_03_08 rawEntry_6_08_03_data,rawCoordinate_sparse 6 3 8 rawEntry_6_03_08 rawEntry_6_03_08_data]
  rw [hh,rawEntry_6_03_08_physical]
  exact rawPlusPolynomial_symm 3 8
def rawEntry_6_03_09 : SparseEntry := [(21,1)]
theorem rawEntry_6_03_09_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 9=sparseCoefficient rawEntry_6_03_09 r := by decide +kernel
theorem rawEntry_6_03_09_coordinates : sparsePolynomial 1 rawEntry_6_03_09=rawPlusCoordinates 3 9 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_09,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_09_physical : invariantSubst (rawCoordinate 6 3 9)=rawPlusPolynomial 3 9 := by
  rw [rawCoordinate_sparse 6 3 9 rawEntry_6_03_09 rawEntry_6_03_09_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_09)=_
  rw [rawEntry_6_03_09_coordinates]
  exact rawPlus_subst 3 9
theorem rawEntry_6_09_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 9 3=sparseCoefficient rawEntry_6_03_09 r := by decide +kernel
theorem rawEntry_6_09_03_physical : invariantSubst (rawCoordinate 6 9 3)=rawPlusPolynomial 9 3 := by
  have hh : rawCoordinate 6 9 3=rawCoordinate 6 3 9 := by
    rw [rawCoordinate_sparse 6 9 3 rawEntry_6_03_09 rawEntry_6_09_03_data,rawCoordinate_sparse 6 3 9 rawEntry_6_03_09 rawEntry_6_03_09_data]
  rw [hh,rawEntry_6_03_09_physical]
  exact rawPlusPolynomial_symm 3 9
def rawEntry_6_03_10 : SparseEntry := [(22,1)]
theorem rawEntry_6_03_10_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 10=sparseCoefficient rawEntry_6_03_10 r := by decide +kernel
theorem rawEntry_6_03_10_coordinates : sparsePolynomial 1 rawEntry_6_03_10=rawPlusCoordinates 3 10 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_10,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_10_physical : invariantSubst (rawCoordinate 6 3 10)=rawPlusPolynomial 3 10 := by
  rw [rawCoordinate_sparse 6 3 10 rawEntry_6_03_10 rawEntry_6_03_10_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_10)=_
  rw [rawEntry_6_03_10_coordinates]
  exact rawPlus_subst 3 10
theorem rawEntry_6_10_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 10 3=sparseCoefficient rawEntry_6_03_10 r := by decide +kernel
theorem rawEntry_6_10_03_physical : invariantSubst (rawCoordinate 6 10 3)=rawPlusPolynomial 10 3 := by
  have hh : rawCoordinate 6 10 3=rawCoordinate 6 3 10 := by
    rw [rawCoordinate_sparse 6 10 3 rawEntry_6_03_10 rawEntry_6_10_03_data,rawCoordinate_sparse 6 3 10 rawEntry_6_03_10 rawEntry_6_03_10_data]
  rw [hh,rawEntry_6_03_10_physical]
  exact rawPlusPolynomial_symm 3 10
def rawEntry_6_03_11 : SparseEntry := [(26,1)]
theorem rawEntry_6_03_11_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 11=sparseCoefficient rawEntry_6_03_11 r := by decide +kernel
theorem rawEntry_6_03_11_coordinates : sparsePolynomial 1 rawEntry_6_03_11=rawPlusCoordinates 3 11 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_11,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_11_physical : invariantSubst (rawCoordinate 6 3 11)=rawPlusPolynomial 3 11 := by
  rw [rawCoordinate_sparse 6 3 11 rawEntry_6_03_11 rawEntry_6_03_11_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_11)=_
  rw [rawEntry_6_03_11_coordinates]
  exact rawPlus_subst 3 11
theorem rawEntry_6_11_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 11 3=sparseCoefficient rawEntry_6_03_11 r := by decide +kernel
theorem rawEntry_6_11_03_physical : invariantSubst (rawCoordinate 6 11 3)=rawPlusPolynomial 11 3 := by
  have hh : rawCoordinate 6 11 3=rawCoordinate 6 3 11 := by
    rw [rawCoordinate_sparse 6 11 3 rawEntry_6_03_11 rawEntry_6_11_03_data,rawCoordinate_sparse 6 3 11 rawEntry_6_03_11 rawEntry_6_03_11_data]
  rw [hh,rawEntry_6_03_11_physical]
  exact rawPlusPolynomial_symm 3 11
def rawEntry_6_03_12 : SparseEntry := [(27,1)]
theorem rawEntry_6_03_12_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 12=sparseCoefficient rawEntry_6_03_12 r := by decide +kernel
theorem rawEntry_6_03_12_coordinates : sparsePolynomial 1 rawEntry_6_03_12=rawPlusCoordinates 3 12 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_12,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_12_physical : invariantSubst (rawCoordinate 6 3 12)=rawPlusPolynomial 3 12 := by
  rw [rawCoordinate_sparse 6 3 12 rawEntry_6_03_12 rawEntry_6_03_12_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_12)=_
  rw [rawEntry_6_03_12_coordinates]
  exact rawPlus_subst 3 12
theorem rawEntry_6_12_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 12 3=sparseCoefficient rawEntry_6_03_12 r := by decide +kernel
theorem rawEntry_6_12_03_physical : invariantSubst (rawCoordinate 6 12 3)=rawPlusPolynomial 12 3 := by
  have hh : rawCoordinate 6 12 3=rawCoordinate 6 3 12 := by
    rw [rawCoordinate_sparse 6 12 3 rawEntry_6_03_12 rawEntry_6_12_03_data,rawCoordinate_sparse 6 3 12 rawEntry_6_03_12 rawEntry_6_03_12_data]
  rw [hh,rawEntry_6_03_12_physical]
  exact rawPlusPolynomial_symm 3 12
def rawEntry_6_03_13 : SparseEntry := [(28,1)]
theorem rawEntry_6_03_13_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 13=sparseCoefficient rawEntry_6_03_13 r := by decide +kernel
theorem rawEntry_6_03_13_coordinates : sparsePolynomial 1 rawEntry_6_03_13=rawPlusCoordinates 3 13 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_13,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_13_physical : invariantSubst (rawCoordinate 6 3 13)=rawPlusPolynomial 3 13 := by
  rw [rawCoordinate_sparse 6 3 13 rawEntry_6_03_13 rawEntry_6_03_13_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_13)=_
  rw [rawEntry_6_03_13_coordinates]
  exact rawPlus_subst 3 13
theorem rawEntry_6_13_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 13 3=sparseCoefficient rawEntry_6_03_13 r := by decide +kernel
theorem rawEntry_6_13_03_physical : invariantSubst (rawCoordinate 6 13 3)=rawPlusPolynomial 13 3 := by
  have hh : rawCoordinate 6 13 3=rawCoordinate 6 3 13 := by
    rw [rawCoordinate_sparse 6 13 3 rawEntry_6_03_13 rawEntry_6_13_03_data,rawCoordinate_sparse 6 3 13 rawEntry_6_03_13 rawEntry_6_03_13_data]
  rw [hh,rawEntry_6_03_13_physical]
  exact rawPlusPolynomial_symm 3 13
def rawEntry_6_03_14 : SparseEntry := [(29,1)]
theorem rawEntry_6_03_14_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 14=sparseCoefficient rawEntry_6_03_14 r := by decide +kernel
theorem rawEntry_6_03_14_coordinates : sparsePolynomial 1 rawEntry_6_03_14=rawPlusCoordinates 3 14 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_14,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_14_physical : invariantSubst (rawCoordinate 6 3 14)=rawPlusPolynomial 3 14 := by
  rw [rawCoordinate_sparse 6 3 14 rawEntry_6_03_14 rawEntry_6_03_14_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_14)=_
  rw [rawEntry_6_03_14_coordinates]
  exact rawPlus_subst 3 14
theorem rawEntry_6_14_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 14 3=sparseCoefficient rawEntry_6_03_14 r := by decide +kernel
theorem rawEntry_6_14_03_physical : invariantSubst (rawCoordinate 6 14 3)=rawPlusPolynomial 14 3 := by
  have hh : rawCoordinate 6 14 3=rawCoordinate 6 3 14 := by
    rw [rawCoordinate_sparse 6 14 3 rawEntry_6_03_14 rawEntry_6_14_03_data,rawCoordinate_sparse 6 3 14 rawEntry_6_03_14 rawEntry_6_03_14_data]
  rw [hh,rawEntry_6_03_14_physical]
  exact rawPlusPolynomial_symm 3 14
def rawEntry_6_03_15 : SparseEntry := [(30,1)]
theorem rawEntry_6_03_15_data : ∀r : Fin 102, RawData.coefficient 6 r.val 3 15=sparseCoefficient rawEntry_6_03_15 r := by decide +kernel
theorem rawEntry_6_03_15_coordinates : sparsePolynomial 1 rawEntry_6_03_15=rawPlusCoordinates 3 15 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_03_15,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_03_15_physical : invariantSubst (rawCoordinate 6 3 15)=rawPlusPolynomial 3 15 := by
  rw [rawCoordinate_sparse 6 3 15 rawEntry_6_03_15 rawEntry_6_03_15_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_03_15)=_
  rw [rawEntry_6_03_15_coordinates]
  exact rawPlus_subst 3 15
theorem rawEntry_6_15_03_data : ∀r : Fin 102, RawData.coefficient 6 r.val 15 3=sparseCoefficient rawEntry_6_03_15 r := by decide +kernel
theorem rawEntry_6_15_03_physical : invariantSubst (rawCoordinate 6 15 3)=rawPlusPolynomial 15 3 := by
  have hh : rawCoordinate 6 15 3=rawCoordinate 6 3 15 := by
    rw [rawCoordinate_sparse 6 15 3 rawEntry_6_03_15 rawEntry_6_15_03_data,rawCoordinate_sparse 6 3 15 rawEntry_6_03_15 rawEntry_6_03_15_data]
  rw [hh,rawEntry_6_03_15_physical]
  exact rawPlusPolynomial_symm 3 15
def rawEntry_6_04_04 : SparseEntry := [(16,1)]
theorem rawEntry_6_04_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 4=sparseCoefficient rawEntry_6_04_04 r := by decide +kernel
theorem rawEntry_6_04_04_coordinates : sparsePolynomial 1 rawEntry_6_04_04=rawPlusCoordinates 4 4 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_04,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_04_physical : invariantSubst (rawCoordinate 6 4 4)=rawPlusPolynomial 4 4 := by
  rw [rawCoordinate_sparse 6 4 4 rawEntry_6_04_04 rawEntry_6_04_04_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_04)=_
  rw [rawEntry_6_04_04_coordinates]
  exact rawPlus_subst 4 4
def rawEntry_6_04_05 : SparseEntry := [(18,1)]
theorem rawEntry_6_04_05_data : ∀r : Fin 102, RawData.coefficient 6 r.val 4 5=sparseCoefficient rawEntry_6_04_05 r := by decide +kernel
theorem rawEntry_6_04_05_coordinates : sparsePolynomial 1 rawEntry_6_04_05=rawPlusCoordinates 4 5 := by
  apply MvPolynomial.funext
  intro x
  simp [sparsePolynomial,rawEntry_6_04_05,coordinateMonomial,rawPlusCoordinates,addTag,plusTag] <;> ring
theorem rawEntry_6_04_05_physical : invariantSubst (rawCoordinate 6 4 5)=rawPlusPolynomial 4 5 := by
  rw [rawCoordinate_sparse 6 4 5 rawEntry_6_04_05 rawEntry_6_04_05_data]
  change invariantSubst (sparsePolynomial 1 rawEntry_6_04_05)=_
  rw [rawEntry_6_04_05_coordinates]
  exact rawPlus_subst 4 5
theorem rawEntry_6_05_04_data : ∀r : Fin 102, RawData.coefficient 6 r.val 5 4=sparseCoefficient rawEntry_6_04_05 r := by decide +kernel
theorem rawEntry_6_05_04_physical : invariantSubst (rawCoordinate 6 5 4)=rawPlusPolynomial 5 4 := by
  have hh : rawCoordinate 6 5 4=rawCoordinate 6 4 5 := by
    rw [rawCoordinate_sparse 6 5 4 rawEntry_6_04_05 rawEntry_6_05_04_data,rawCoordinate_sparse 6 4 5 rawEntry_6_04_05 rawEntry_6_04_05_data]
  rw [hh,rawEntry_6_04_05_physical]
  exact rawPlusPolynomial_symm 4 5
end ThomsonNegative.Certificate.Bridges
end
end
