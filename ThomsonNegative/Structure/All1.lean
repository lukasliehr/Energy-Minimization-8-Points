import ThomsonNegative.Structure.All
import ThomsonNegative.Geometry.All1
import ThomsonNegative.Structure.Rational

/-! Amalgamation (`tools/pilot/merge.py`) of 3 modules, in this order:
  ThomsonNegative.Structure.Kernels
  ThomsonNegative.Structure.CanonicalBasis
  ThomsonNegative.Structure.Functionals
-/

-- ===================== ThomsonNegative.Structure.Kernels =====================
section


/-! Polynomial realizations of arbitrary moment mixtures and sums of squares. -/

noncomputable section
open scoped BigOperators

namespace ThomsonNegative.Structure

open MvPolynomial
open ThomsonNegative.Geometry.GenericMoments

def coordinatePerm : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![2,0,1], ![1,2,0], ![2,1,0]]

def reynoldsPolynomial (p : Poly3) : Poly3 :=
  (1 / 6 : ℝ) • ∑ r : Fin 6, MvPolynomial.rename (coordinatePerm r) p

def kernelQPolynomial : ℕ → Poly3
  | 0 => 1
  | 1 => MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1
  | k + 2 => C 2 * (MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1) * kernelQPolynomial (k+1) -
      (1-MvPolynomial.X 0^2) * (1-MvPolynomial.X 1^2) * kernelQPolynomial k

def kernelSPolynomial (k i j : ℕ) : Poly3 :=
  reynoldsPolynomial (MvPolynomial.X 0^i * MvPolynomial.X 1^j * kernelQPolynomial k)

def repeatPolynomial (r : Fin 3) : Poly3 →ₐ[ℝ] Poly3 :=
  MvPolynomial.aeval ![MvPolynomial.X r, MvPolynomial.X r, 1]

def kernelRPolynomial (k i j : ℕ) : Poly3 :=
  C 6 * kernelSPolynomial k i j + repeatPolynomial 0 (kernelSPolynomial k i j) +
    repeatPolynomial 1 (kernelSPolynomial k i j) +
    repeatPolynomial 2 (kernelSPolynomial k i j) + C ((if k=0 then 1 else 0)/7 : ℝ)

theorem kernelQPolynomial_eval (k : ℕ) (u : Fin 3 → ℝ) :
    MvPolynomial.eval u (kernelQPolynomial k) = kernelQ k (u 0) (u 1) (u 2) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kernelQPolynomial, kernelQ]
  | one => simp [kernelQPolynomial, kernelQ]
  | more k hk hk1 => simp [kernelQPolynomial, kernelQ, hk, hk1]

theorem reynoldsPolynomial_eval (p : Poly3) (u : Fin 3 → ℝ) :
    MvPolynomial.eval u (reynoldsPolynomial p) =
      symEval (fun x y z => MvPolynomial.eval ![x,y,z] p) (u 0) (u 1) (u 2) := by
  have hcomp (i j k : Fin 3) : (fun x => u (![i,j,k] x)) = ![u i,u j,u k] := by
    funext x
    fin_cases x <;> rfl
  simp [reynoldsPolynomial, MvPolynomial.eval_rename, Fin.sum_univ_succ,
    coordinatePerm, symEval, Function.comp_def, hcomp]
  ring

theorem kernelSPolynomial_eval (k i j : ℕ) (u : Fin 3 → ℝ) :
    MvPolynomial.eval u (kernelSPolynomial k i j) = Sfun k i j (u 0) (u 1) (u 2) := by
  rw [kernelSPolynomial, reynoldsPolynomial_eval]
  simp [Sfun, symEval, kernelQPolynomial_eval]

theorem eval_aeval_polynomial (x : Fin 3 → ℝ) (g : Fin 3 → Poly3) (p : Poly3) :
    MvPolynomial.eval x (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem repeatPolynomial_eval (r : Fin 3) (p : Poly3) (u : Fin 3 → ℝ) :
    MvPolynomial.eval u (repeatPolynomial r p) = MvPolynomial.eval ![u r,u r,1] p := by
  rw [repeatPolynomial, eval_aeval_polynomial]
  apply congrArg (fun v : Fin 3 → ℝ => MvPolynomial.eval v p)
  funext i
  fin_cases i <;> simp

theorem kernelRPolynomial_eval (k i j : ℕ) (u : Fin 3 → ℝ) :
    MvPolynomial.eval u (kernelRPolynomial k i j) = Rfun k i j (u 0) (u 1) (u 2) := by
  simp [kernelRPolynomial, Rfun, repeatPolynomial_eval, kernelSPolynomial_eval]

def momentPolynomial {n m : ℕ} (k : ℕ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) Poly3 := fun i j =>
  ∑ r, ∑ s, C (B r i * B s j) * kernelRPolynomial k r.val s.val

theorem momentPolynomial_eval {n m : ℕ} (k : ℕ) (B : Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin m) (u : Fin 3 → ℝ) :
    MvPolynomial.eval u (momentPolynomial k B i j) =
      ∑ r, ∑ s, B r i * Rfun k r.val s.val (u 0) (u 1) (u 2) * B s j := by
  simp only [momentPolynomial, map_sum, map_mul, MvPolynomial.eval_C, kernelRPolynomial_eval]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  ring

theorem momentPolynomial_realization {n m : ℕ} (k : ℕ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ThomsonNegative.Geometry.BlockRealization (momentPolynomial k B) :=
  .moment n k B (momentPolynomial_eval k B)

def squarePolynomial {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → ℝ) (f : ι → Fin m → Poly3) : Matrix (Fin m) (Fin m) Poly3 :=
  fun i j => ∑ r, C (w r) * f r i * f r j

theorem squarePolynomial_realization {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → ℝ) (f : ι → Fin m → Poly3) (hw : ∀ r, 0 ≤ w r) :
    ThomsonNegative.Geometry.BlockRealization (squarePolynomial w f) := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine .sos (Fintype.card ι) (w ∘ e)
    (fun r u i => MvPolynomial.eval u (f (e r) i)) (fun r => hw (e r)) ?_
  intro i j u
  simp only [squarePolynomial, map_sum, map_mul, MvPolynomial.eval_C, Function.comp_apply]
  exact (Equiv.sum_comp e (fun r => w r * MvPolynomial.eval u (f r i) *
    MvPolynomial.eval u (f r j))).symm

end ThomsonNegative.Structure
end
end

-- ===================== ThomsonNegative.Structure.CanonicalBasis =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Structure

structure CanonicalBasis where
  moment : (k : Fin 6) → Matrix (Fin (7-k.val)) (Fin (6-k.val)) ℝ
  plus : Matrix (Fin 16) (Fin 11) ℝ
  standard : Matrix (Fin 18) (Fin 11) ℝ

structure RFBasis where
  moment : (k : Fin 6) → RFMatrix (7-k.val) (6-k.val)
  plus : RFMatrix 16 11
  standard : RFMatrix 18 11

def RFBasis.eval (B : RFBasis) (a : ℝ) : CanonicalBasis where
  moment := fun k => (B.moment k).eval a
  plus := B.plus.eval a
  standard := B.standard.eval a

def plusTag : Fin 16 → Tag := ![(0,0,0), (1,0,0), (0,1,0), (2,0,0), (0,0,1), (1,1,0), (3,0,0), (0,2,0), (1,0,1), (2,1,0), (4,0,0), (0,1,1), (1,2,0), (2,0,1), (3,1,0), (5,0,0)]

def standardTag : Fin 18 → Bool × Tag := ![(false,(0,0,0)), (false,(1,0,0)), (false,(0,1,0)), (false,(2,0,0)), (false,(0,0,1)), (false,(1,1,0)), (false,(3,0,0)), (false,(0,2,0)), (false,(1,0,1)), (false,(2,1,0)), (false,(4,0,0)), (true,(0,0,0)), (true,(1,0,0)), (true,(0,1,0)), (true,(2,0,0)), (true,(0,0,1)), (true,(1,1,0)), (true,(3,0,0))]

def covariantP (i : Fin 3) : Poly3 := MvPolynomial.X i - MvPolynomial.C (1/3 : ℝ) * sigma

def covariantQ (i : Fin 3) : Poly3 := covariantP i ^ 2 -
  MvPolynomial.C (1/3 : ℝ) * ∑ r : Fin 3, covariantP r ^ 2

def standardRawA (r : Fin 18) : Poly3 :=
  (if (standardTag r).1 then covariantQ 0 else covariantP 0) *
    invariantMonomial (standardTag r).2

def standardRawB (r : Fin 18) : Poly3 :=
  (if (standardTag r).1 then covariantQ 1-covariantQ 2 else covariantP 1-covariantP 2) *
    invariantMonomial (standardTag r).2

def plusFeature (B : Matrix (Fin 16) (Fin 11) ℝ) (i : Fin 11) : Poly3 :=
  ∑ r, MvPolynomial.C (B r i) * invariantMonomial (plusTag r)

def standardFeature (B : Matrix (Fin 18) (Fin 11) ℝ) (c : Fin 2) (i : Fin 11) : Poly3 :=
  ∑ r, MvPolynomial.C (B r i) * (if c=0 then standardRawA r else standardRawB r)

def plusPolynomial (B : Matrix (Fin 16) (Fin 11) ℝ) :
    Matrix (Fin 11) (Fin 11) Poly3 :=
  squarePolynomial (fun _ : Fin 6 => (1/6 : ℝ))
    (fun r i => MvPolynomial.rename (coordinatePerm r) (plusFeature B i))

def standardPolynomial (B : Matrix (Fin 18) (Fin 11) ℝ) :
    Matrix (Fin 11) (Fin 11) Poly3 :=
  squarePolynomial (fun r : Fin 2 × Fin 6 => if r.1=0 then (1/6 : ℝ) else 1/18)
    (fun r i => MvPolynomial.rename (coordinatePerm r.2) (standardFeature B r.1 i))

theorem plusPolynomial_realization (B : Matrix (Fin 16) (Fin 11) ℝ) :
    ThomsonNegative.Geometry.BlockRealization (plusPolynomial B) := by
  apply squarePolynomial_realization
  intro r
  norm_num

theorem standardPolynomial_realization (B : Matrix (Fin 18) (Fin 11) ℝ) :
    ThomsonNegative.Geometry.BlockRealization (standardPolynomial B) := by
  apply squarePolynomial_realization
  intro r
  split_ifs <;> norm_num

def canonicalPolynomialFamily (B : CanonicalBasis) : PolynomialFamily :=
  Fin.cases (momentPolynomial 0 (B.moment 0))
    (Fin.cases (momentPolynomial 1 (B.moment 1))
      (Fin.cases (momentPolynomial 2 (B.moment 2))
        (Fin.cases (momentPolynomial 3 (B.moment 3))
          (Fin.cases (momentPolynomial 4 (B.moment 4))
            (Fin.cases (momentPolynomial 5 (B.moment 5))
              (Fin.cases (plusPolynomial B.plus)
                (Fin.cases (standardPolynomial B.standard) (fun i => Fin.elim0 i))))))))

theorem canonicalPolynomialFamily_realization (B : CanonicalBasis) (b : Block) :
    ThomsonNegative.Geometry.BlockRealization (canonicalPolynomialFamily B b) := by
  fin_cases b
  · exact momentPolynomial_realization 0 (B.moment 0)
  · exact momentPolynomial_realization 1 (B.moment 1)
  · exact momentPolynomial_realization 2 (B.moment 2)
  · exact momentPolynomial_realization 3 (B.moment 3)
  · exact momentPolynomial_realization 4 (B.moment 4)
  · exact momentPolynomial_realization 5 (B.moment 5)
  · exact plusPolynomial_realization B.plus
  · exact standardPolynomial_realization B.standard

end ThomsonNegative.Structure
end
end

-- ===================== ThomsonNegative.Structure.Functionals =====================
section


/-! The two exact candidate-family compatibility forms, with frozen polynomial coefficients. -/

noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Structure

def contactPolynomial : Fin 4 → Polynomial ℝ :=
  ![Polynomial.X, 2*Polynomial.X-1,
    -Polynomial.X+Polynomial.C (Real.sqrt 2/2)*(1-Polynomial.X),
    -Polynomial.X-Polynomial.C (Real.sqrt 2/2)*(1-Polynomial.X)]

def orbitLabels : Fin 5 → Fin 3 → Fin 4 :=
  ![![0,0,1],![0,2,2],![0,3,3],![0,2,3],![1,2,3]]

def orbitCount : Fin 5 → ℝ := ![8,8,8,16,16]

def orbitSubstitution (r : Fin 5) : Poly3 →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval (fun i => contactPolynomial (orbitLabels r i))

def familyPolynomial : Poly3 →ₗ[ℝ] Polynomial ℝ :=
  ∑ r : Fin 5, orbitCount r • (orbitSubstitution r).toLinearMap

def ell0 (a : ℝ) : Poly3 →ₗ[ℝ] ℝ where
  toFun p := (familyPolynomial p).eval a
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def ell1 (a : ℝ) : Poly3 →ₗ[ℝ] ℝ where
  toFun p := (familyPolynomial p).derivative.eval a
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def coefficientEll0 (a : ℝ) : FullSpace →ₗ[ℝ] ℝ := (ell0 a).comp physicalSynthesize
def coefficientEll1 (a : ℝ) : FullSpace →ₗ[ℝ] ℝ := (ell1 a).comp physicalSynthesize

theorem contactPolynomial_eval (a : ℝ) (i : Fin 4) :
    (contactPolynomial i).eval a = ThomsonNegative.Geometry.contacts a i := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hn : Real.sqrt (2:ℝ)≠0 := by positivity
  have hi : (Real.sqrt (2:ℝ))⁻¹=Real.sqrt 2/2 := by field_simp; nlinarith
  fin_cases i <;> simp [contactPolynomial, ThomsonNegative.Geometry.contacts,div_eq_mul_inv,hi] <;> ring

theorem familyPolynomial_apply (p : Poly3) :
    familyPolynomial p=∑ r : Fin 5, orbitCount r • orbitSubstitution r p := by
  simp only [familyPolynomial, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]

theorem familyPolynomial_one : familyPolynomial (1 : Poly3)=Polynomial.C 56 := by
  apply Polynomial.funext
  intro a
  norm_num [familyPolynomial_apply, orbitCount, orbitSubstitution, Fin.sum_univ_succ]

theorem familyPolynomial_sigma_square : familyPolynomial (sigma^2)=
    192*Polynomial.X^2-128*Polynomial.X+56 := by
  apply Polynomial.funext
  intro a
  simp [familyPolynomial_apply, orbitCount, orbitSubstitution, sigma, contactPolynomial,
    orbitLabels, Fin.sum_univ_succ]
  ring_nf
  norm_num [Real.sq_sqrt] <;> ring

theorem ell0_one (a : ℝ) : ell0 a (1 : Poly3)=56 := by
  simp [ell0,familyPolynomial_one]

theorem ell1_one (a : ℝ) : ell1 a (1 : Poly3)=0 := by
  simp [ell1,familyPolynomial_one]

theorem ell0_sigma_square (a : ℝ) : ell0 a (sigma^2)=192*a^2-128*a+56 := by
  simp [ell0,familyPolynomial_sigma_square]

theorem ell1_sigma_square (a : ℝ) : ell1 a (sigma^2)=128*(3*a-1) := by
  simp [ell1,familyPolynomial_sigma_square]
  ring

theorem physicalSynthesize_single (i : Fin 102) (c : ℝ) :
    physicalSynthesize (Pi.single i c)=c • invariantMonomial (fullTag i) := by
  classical
  change invariantSubst (synthesize (Pi.single i c))=_
  simp [synthesize, Pi.single_apply, invariantSubst_coordinateMonomial, MvPolynomial.smul_eq_C_mul]
  have hh (x : Fin 102) : MvPolynomial.C (if x=i then c else 0) * invariantMonomial (fullTag x) =
      if x=i then MvPolynomial.C c * invariantMonomial (fullTag i) else 0 := by
    by_cases hx : x=i <;> simp [hx]
  simp_rw [hh]
  simp

theorem physicalSynthesize_one : physicalSynthesize (Pi.single (0:Fin 102) (1:ℝ))=1 := by
  rw [physicalSynthesize_single]
  simp [fullTag,invariantMonomial]

theorem physicalSynthesize_square : physicalSynthesize (Pi.single (3:Fin 102) (1:ℝ))=sigma^2 := by
  rw [physicalSynthesize_single]
  simp [fullTag,invariantMonomial]

def coefficientCompatibility (a : ℝ) (ha : a<1/3) : CompatibilityData FullSpace where
  ell0 := coefficientEll0 a
  ell1 := coefficientEll1 a
  one := Pi.single (0:Fin 102) 1
  square := Pi.single (3:Fin 102) 1
  kappa := 192*a^2-128*a+56
  tau := 128*(3*a-1)
  tau_ne_zero := by nlinarith
  ell0_one := by simp [coefficientEll0,physicalSynthesize_one,ell0_one]
  ell1_one := by simp [coefficientEll1,physicalSynthesize_one,ell1_one]
  ell0_square := by simp [coefficientEll0,physicalSynthesize_square,ell0_sigma_square]
  ell1_square := by simp [coefficientEll1,physicalSynthesize_square,ell1_sigma_square]

end ThomsonNegative.Structure
end
end
