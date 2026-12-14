import Mathlib
import ThomsonNegative.Reduction.All

/-! Amalgamation (`tools/pilot/merge.py`) of 6 modules, in this order:
  ThomsonNegative.Structure.Basic
  ThomsonNegative.Structure.Compatibility
  ThomsonNegative.Structure.Coordinates
  ThomsonNegative.Structure.Recovery
  ThomsonNegative.Structure.DenominatorSupport
  ThomsonNegative.Structure.LowStage
-/

-- ===================== ThomsonNegative.Structure.Basic =====================
section


/-! The fixed eight-block interface shared by the structural and geometric lanes. -/

noncomputable section
open scoped BigOperators

namespace ThomsonNegative.Structure

abbrev Poly3 := MvPolynomial (Fin 3) ℝ
abbrev Tag := ℕ × ℕ × ℕ
abbrev Block := Fin 8

def blockSize : Block → ℕ := ![6, 5, 4, 3, 2, 1, 11, 11]

abbrev GramFamily := ∀ b : Block,
  Matrix (Fin (blockSize b)) (Fin (blockSize b)) ℝ

abbrev PolynomialFamily := ∀ b : Block,
  Matrix (Fin (blockSize b)) (Fin (blockSize b)) Poly3

def gramPolynomial (P : PolynomialFamily) (W : GramFamily) : Poly3 :=
  ∑ b, ∑ i, ∑ j, MvPolynomial.C (W b i j) * P b i j

def gramLinear (P : PolynomialFamily) : GramFamily →ₗ[ℝ] Poly3 where
  toFun := gramPolynomial P
  map_add' W V := by
    simp only [gramPolynomial, Pi.add_apply, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c W := by
    simp only [gramPolynomial, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    simp only [MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

@[simp] theorem gramLinear_apply (P : PolynomialFamily) (W : GramFamily) :
    gramLinear P W = gramPolynomial P W := rfl





def sigma : Poly3 := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
def e2 : Poly3 := MvPolynomial.X 0 * MvPolynomial.X 1 +
  MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2
def e3 : Poly3 := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

def invariantSubst : Poly3 →ₐ[ℝ] Poly3 :=
  MvPolynomial.aeval (fun i : Fin 3 => ![sigma, e2, e3] i)

def tagWeight (t : Tag) : ℕ := t.1 + 2 * t.2.1 + 3 * t.2.2

def tagExponent (t : Tag) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 t.1 + Finsupp.single 1 t.2.1 + Finsupp.single 2 t.2.2

def invariantMonomial (t : Tag) : Poly3 := sigma ^ t.1 * e2 ^ t.2.1 * e3 ^ t.2.2

def coordinateMonomial (t : Tag) : Poly3 :=
  MvPolynomial.X 0 ^ t.1 * MvPolynomial.X 1 ^ t.2.1 * MvPolynomial.X 2 ^ t.2.2

@[simp] theorem invariantSubst_coordinateMonomial (t : Tag) :
    invariantSubst (coordinateMonomial t) = invariantMonomial t := by
  simp [coordinateMonomial, invariantSubst, invariantMonomial]

def compatible (ell0 ell1 : Poly3 →ₗ[ℝ] ℝ) (f : Poly3) : Prop :=
  ell0 f = 0 ∧ ell1 f = 0






end ThomsonNegative.Structure
end
end

-- ===================== ThomsonNegative.Structure.Compatibility =====================
section


/-! Exact recovery of the constant and sigma-squared coordinates. -/

noncomputable section

namespace ThomsonNegative.Structure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure CompatibilityData (V : Type*) [AddCommGroup V] [Module ℝ V] where
  ell0 : V →ₗ[ℝ] ℝ
  ell1 : V →ₗ[ℝ] ℝ
  one : V
  square : V
  kappa : ℝ
  tau : ℝ
  tau_ne_zero : tau ≠ 0
  ell0_one : ell0 one = 56
  ell1_one : ell1 one = 0
  ell0_square : ell0 square = kappa
  ell1_square : ell1 square = tau

def CompatibilityData.sigmaCoefficient (D : CompatibilityData V) (v : V) : ℝ :=
  -D.ell1 v / D.tau

def CompatibilityData.constantCoefficient (D : CompatibilityData V) (v : V) : ℝ :=
  -(D.ell0 v + D.kappa * D.sigmaCoefficient v) / 56

def CompatibilityData.recover (D : CompatibilityData V) (v : V) : V :=
  v + D.sigmaCoefficient v • D.square + D.constantCoefficient v • D.one












theorem CompatibilityData.recover_unique (D : CompatibilityData V) (v f : V)
    (h0 : D.ell0 f = 0) (h1 : D.ell1 f = 0) (c0 c2 : ℝ)
    (hf : f = v + c2 • D.square + c0 • D.one) : D.recover v = f := by
  have he0 := congrArg D.ell0 hf
  have he1 := congrArg D.ell1 hf
  simp only [map_add, map_smul, smul_eq_mul, D.ell0_one, D.ell1_one,
    D.ell0_square, D.ell1_square, h0, h1, mul_zero, add_zero] at he0 he1
  have hc2 : D.sigmaCoefficient v = c2 := by
    apply (div_eq_iff D.tau_ne_zero).mpr
    linarith
  have hc0 : D.constantCoefficient v = c0 := by
    dsimp [CompatibilityData.constantCoefficient]
    rw [hc2]
    apply (div_eq_iff (by norm_num : (56 : ℝ) ≠ 0)).mpr
    linarith
  rw [CompatibilityData.recover, hc2, hc0]
  exact hf.symm

theorem CompatibilityData.equal_of_two_missing (D : CompatibilityData V) (f g : V)
    (hf0 : D.ell0 f = 0) (hf1 : D.ell1 f = 0)
    (hg0 : D.ell0 g = 0) (hg1 : D.ell1 g = 0)
    (c0 c2 : ℝ) (h : f - g = c2 • D.square + c0 • D.one) : f = g := by
  have hf : f = g + c2 • D.square + c0 • D.one := by
    have := (sub_eq_iff_eq_add).mp h
    rw [this]
    abel
  have hrecover := D.recover_unique g f hf0 hf1 c0 c2 hf
  have hg : D.recover g = g := by
    simp [CompatibilityData.recover, CompatibilityData.sigmaCoefficient,
      CompatibilityData.constantCoefficient, hg0, hg1]
  exact hrecover.symm.trans hg

end ThomsonNegative.Structure
end
end

-- ===================== ThomsonNegative.Structure.Coordinates =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Structure

abbrev FullSpace := Fin 102 → ℝ
abbrev ChartSpace := Fin 68 → ℝ

def fullTag : Fin 102 → Tag := ![(0,0,0), (1,0,0), (0,1,0), (2,0,0), (0,0,1), (1,1,0), (3,0,0), (0,2,0), (1,0,1), (2,1,0), (4,0,0), (0,1,1), (1,2,0), (2,0,1), (3,1,0), (5,0,0), (0,0,2), (0,3,0), (1,1,1), (2,2,0), (3,0,1), (4,1,0), (6,0,0), (0,2,1), (1,0,2), (1,3,0), (2,1,1), (3,2,0), (4,0,1), (5,1,0), (7,0,0), (0,1,2), (0,4,0), (1,2,1), (2,0,2), (2,3,0), (3,1,1), (4,2,0), (5,0,1), (6,1,0), (8,0,0), (0,0,3), (0,3,1), (1,1,2), (1,4,0), (2,2,1), (3,0,2), (3,3,0), (4,1,1), (5,2,0), (6,0,1), (7,1,0), (9,0,0), (0,2,2), (0,5,0), (1,0,3), (1,3,1), (2,1,2), (2,4,0), (3,2,1), (4,0,2), (4,3,0), (5,1,1), (6,2,0), (7,0,1), (8,1,0), (10,0,0), (0,1,3), (0,4,1), (1,2,2), (1,5,0), (2,0,3), (2,3,1), (3,1,2), (3,4,0), (4,2,1), (5,0,2), (5,3,0), (6,1,1), (7,2,0), (8,0,1), (9,1,0), (11,0,0), (0,0,4), (0,3,2), (0,6,0), (1,1,3), (1,4,1), (2,2,2), (2,5,0), (3,0,3), (3,3,1), (4,1,2), (4,4,0), (5,2,1), (6,0,2), (6,3,0), (7,1,1), (8,2,0), (9,0,1), (10,1,0), (12,0,0)]

def chartIndex : Fin 68 → Fin 102 := ![1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 82, 101, 68]

def chartTag (i : Fin 68) : Tag := fullTag (chartIndex i)

def highPivot : Fin 3 → Fin 35 := ![15, 34, 1]

def highReconstruction : Matrix (Fin 35) (Fin 3) ℚ := ![![-55, 0, 4],
  ![0, 0, 1],
  ![125, 0, -4],
  ![-8, 0, 0],
  ![-15, 0, 2],
  ![-125, 0, 0],
  ![-95, 0, 0],
  ![55, 0, 0],
  ![165, 0, 0],
  ![33, 0, 0],
  ![-77, 0, 0],
  ![-77, 0, 0],
  ![44, 0, 0],
  ![11, 0, 0],
  ![-11, 0, 0],
  ![1, 0, 0],
  ![0, 21, 0],
  ![0, 12, 0],
  ![0, 8, 0],
  ![0, -120, 0],
  ![0, 24, 0],
  ![0, 234, 0],
  ![0, -36, 0],
  ![0, 28, 0],
  ![0, -240, 0],
  ![0, -180, 0],
  ![0, 105, 0],
  ![0, 252, 0],
  ![0, 42, 0],
  ![0, -112, 0],
  ![0, -96, 0],
  ![0, 54, 0],
  ![0, 12, 0],
  ![0, -12, 0],
  ![0, 1, 0]]






def fullCoefficients (p : Poly3) : FullSpace :=
  fun i => MvPolynomial.coeff (tagExponent (fullTag i)) p

def chartCoefficients (p : Poly3) : ChartSpace :=
  fun i => MvPolynomial.coeff (tagExponent (chartTag i)) p

def retain (v : FullSpace) : ChartSpace := fun i => v (chartIndex i)

def retainLinear : FullSpace →ₗ[ℝ] ChartSpace where
  toFun := retain
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def synthesize (v : FullSpace) : Poly3 :=
  ∑ i, MvPolynomial.C (v i) * coordinateMonomial (fullTag i)

def synthesizeLinear : FullSpace →ₗ[ℝ] Poly3 where
  toFun := synthesize
  map_add' v w := by simp [synthesize, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [synthesize, Pi.smul_apply, smul_eq_mul, map_mul,
      MvPolynomial.smul_eq_C_mul, Finset.mul_sum, RingHom.id_apply, mul_assoc]

def physicalSynthesize : FullSpace →ₗ[ℝ] Poly3 :=
  invariantSubst.toLinearMap.comp synthesizeLinear

def highIndex (i : Fin 35) : Fin 102 := ⟨67+i.val, by omega⟩

def highRebuild (x : Fin 3 → ℝ) (i : Fin 35) : ℝ :=
  ∑ j, (highReconstruction i j : ℝ) * x j

def highCoordinates (v : FullSpace) (i : Fin 3) : ℝ := v (highIndex (highPivot i))

def HighCompatible (v : FullSpace) : Prop :=
  ∀ i : Fin 35, v (highIndex i) = highRebuild (highCoordinates v) i






























def chartHighIndex (i : Fin 3) : Fin 68 := ⟨65+i.val, by omega⟩

theorem chartHighIndex_eq : ∀ i : Fin 3,
    chartIndex (chartHighIndex i) = highIndex (highPivot i) := by decide +kernel

theorem chartIndex_ne_zero : ∀ i : Fin 68, chartIndex i ≠ 0 := by decide +kernel
theorem chartIndex_ne_square : ∀ i : Fin 68, chartIndex i ≠ 3 := by decide +kernel

theorem index_classification : ∀ i : Fin 102,
    i=0 ∨ i=3 ∨ (∃ j : Fin 68, chartIndex j=i) ∨
      (∃ j : Fin 35, highIndex j=i) := by decide +kernel

theorem highCoordinates_eq_of_retain_eq {v w : FullSpace} (h : retain v=retain w) :
    highCoordinates v=highCoordinates w := by
  funext i
  have he := congrFun h (chartHighIndex i)
  simpa only [retain, chartHighIndex_eq, highCoordinates] using he

theorem two_missing_of_retain_eq {v w : FullSpace}
    (hv : HighCompatible v) (hw : HighCompatible w) (h : retain v=retain w) :
    v-w = (v 3-w 3) • Pi.single (3 : Fin 102) (1 : ℝ) +
      (v 0-w 0) • Pi.single (0 : Fin 102) (1 : ℝ) := by
  classical
  have hh := highCoordinates_eq_of_retain_eq h
  funext i
  rcases index_classification i with rfl | rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simp
  · simp
  · have he := congrFun h j
    change v (chartIndex j)=w (chartIndex j) at he
    simp [Pi.single_apply, chartIndex_ne_zero, chartIndex_ne_square, he]
  · have hn0 : highIndex j ≠ 0 := by
      intro he
      have hv := congrArg Fin.val he
      change 67+j.val=0 at hv
      omega
    have hn3 : highIndex j ≠ 3 := by
      intro he
      have hv := congrArg Fin.val he
      change 67+j.val=3 at hv
      omega
    have he : v (highIndex j)=w (highIndex j) := by rw [hv j, hw j, hh]
    simp [Pi.single_apply, hn0, hn3, he]

/-- The 68 retained rows determine every compatible hybrid polynomial. -/
theorem coefficient_recovery (D : CompatibilityData FullSpace)
    (hone : D.one = Pi.single (0 : Fin 102) (1 : ℝ))
    (hsquare : D.square = Pi.single (3 : Fin 102) (1 : ℝ))
    {v w : FullSpace} (hv : HighCompatible v) (hw : HighCompatible w)
    (hv0 : D.ell0 v=0) (hv1 : D.ell1 v=0)
    (hw0 : D.ell0 w=0) (hw1 : D.ell1 w=0) (h : retain v=retain w) : v=w := by
  apply D.equal_of_two_missing v w hv0 hv1 hw0 hw1 (v 0-w 0) (v 3-w 3)
  rw [hone, hsquare]
  exact two_missing_of_retain_eq hv hw h










end ThomsonNegative.Structure
end
end

-- ===================== ThomsonNegative.Structure.Recovery =====================
section


/-! The fixed coefficient-map interface consumed by the finite cell assembly. -/

noncomputable section

namespace ThomsonNegative.Structure

structure HybridCoefficientSystem where
  family : PolynomialFamily
  coefficientMap : GramFamily →ₗ[ℝ] FullSpace
  coefficient_spec : ∀ W, physicalSynthesize (coefficientMap W) = gramPolynomial family W
  compatibility : CompatibilityData FullSpace
  compatibility_one : compatibility.one = Pi.single (0 : Fin 102) (1 : ℝ)
  compatibility_square : compatibility.square = Pi.single (3 : Fin 102) (1 : ℝ)
  high_image : ∀ W, HighCompatible (coefficientMap W)
  ell0_image : ∀ W, compatibility.ell0 (coefficientMap W) = 0
  ell1_image : ∀ W, compatibility.ell1 (coefficientMap W) = 0

structure HybridRightInverse (S : HybridCoefficientSystem) where
  correction : ChartSpace →ₗ[ℝ] GramFamily
  right_inverse : retainLinear.comp (S.coefficientMap.comp correction) = LinearMap.id

def HybridRightInverse.corrected (S : HybridCoefficientSystem) (D : HybridRightInverse S)
    (target : FullSpace) (initial : GramFamily) : GramFamily :=
  initial + D.correction (retain (target-S.coefficientMap initial))

theorem HybridRightInverse.retained_identity (S : HybridCoefficientSystem)
    (D : HybridRightInverse S) (target : FullSpace) (initial : GramFamily) :
    retain (S.coefficientMap (D.corrected S target initial)) = retain target := by
  have h := LinearMap.congr_fun D.right_inverse (retain (target-S.coefficientMap initial))
  change retain (S.coefficientMap (D.correction (retain (target-S.coefficientMap initial)))) =
    retain (target-S.coefficientMap initial) at h
  change retainLinear (S.coefficientMap (initial + D.correction _)) = _
  rw [map_add, map_add]
  change retain (S.coefficientMap initial) +
    retain (S.coefficientMap (D.correction _)) = _
  rw [h]
  change retainLinear (S.coefficientMap initial) + retainLinear (target-S.coefficientMap initial) = _
  rw [map_sub]
  abel

theorem HybridRightInverse.coefficient_identity (S : HybridCoefficientSystem)
    (D : HybridRightInverse S) (target : FullSpace) (initial : GramFamily)
    (hhigh : HighCompatible target) (h0 : S.compatibility.ell0 target=0)
    (h1 : S.compatibility.ell1 target=0) :
    S.coefficientMap (D.corrected S target initial) = target :=
  coefficient_recovery S.compatibility S.compatibility_one S.compatibility_square
    (S.high_image _) hhigh (S.ell0_image _) (S.ell1_image _) h0 h1
    (D.retained_identity S target initial)

/-- Four correction bounds may be applied to this exact polynomial identity. -/
theorem HybridRightInverse.corrected_gram_identity (S : HybridCoefficientSystem)
    (D : HybridRightInverse S) (target : FullSpace) (initial : GramFamily)
    (hhigh : HighCompatible target) (h0 : S.compatibility.ell0 target=0)
    (h1 : S.compatibility.ell1 target=0) :
    gramPolynomial S.family (D.corrected S target initial) = physicalSynthesize target := by
  rw [← S.coefficient_spec, D.coefficient_identity S target initial hhigh h0 h1]

end ThomsonNegative.Structure
end
end

-- ===================== ThomsonNegative.Structure.DenominatorSupport =====================
section


noncomputable section
namespace ThomsonNegative.Structure

/-- The additional degree-six pivot factor of the uncomposed scalar stage. -/
def lowExtraFactor (a : ℝ) : ℝ :=
  -1+18*a-91*a^2-532*a^3+6009*a^4-17310*a^5+16003*a^6

theorem lowExtraFactor_pos (a : ℝ) (ha : (5:ℝ)/16 ≤ a) (hb : a < 1/3) :
    0 < lowExtraFactor a := by
  have hx : 0 ≤ 16*a-5 := by linarith
  have hy : 0 < 1-3*a := by linarith
  have he : (1:ℝ)*lowExtraFactor a = 2103099*(16*a-5)^0*(1-3*a)^6 + 2335640*(16*a-5)^1*(1-3*a)^5 + 1064684*(16*a-5)^2*(1-3*a)^4 + 254496*(16*a-5)^3*(1-3*a)^3 + 33552*(16*a-5)^4*(1-3*a)^2 + 2304*(16*a-5)^5*(1-3*a)^1 + 64*(16*a-5)^6*(1-3*a)^0 := by unfold lowExtraFactor; ring
  have hp : 0 < 2103099*(16*a-5)^0*(1-3*a)^6 + 2335640*(16*a-5)^1*(1-3*a)^5 + 1064684*(16*a-5)^2*(1-3*a)^4 + 254496*(16*a-5)^3*(1-3*a)^3 + 33552*(16*a-5)^4*(1-3*a)^2 + 2304*(16*a-5)^5*(1-3*a)^1 + 64*(16*a-5)^6*(1-3*a)^0 := by positivity
  nlinarith

end ThomsonNegative.Structure
end
end

-- ===================== ThomsonNegative.Structure.LowStage =====================
section


/-! A factored low-degree solve. No expanded right-inverse table appears in the theorem. -/

noncomputable section

namespace ThomsonNegative.Structure

section LowStage

variable {V U W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

structure LowStageData (V U W : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W] where
  momentColumns : U →ₗ[ℝ] V
  scalarColumns : W →ₗ[ℝ] V
  jets : V →ₗ[ℝ] U
  scalarRows : V →ₗ[ℝ] W
  momentInverse : U →ₗ[ℝ] U
  scalarInverse : W →ₗ[ℝ] W
  moment_identity : (jets.comp momentColumns).comp momentInverse = LinearMap.id
  scalar_identity : (scalarRows.comp scalarColumns).comp scalarInverse = LinearMap.id
  scalar_jet_zero : jets.comp scalarColumns = 0
  coordinates_injective : ∀ v, jets v = 0 → scalarRows v = 0 → v = 0

def LowStageData.momentSolve (D : LowStageData V U W) : V →ₗ[ℝ] U :=
  D.momentInverse.comp D.jets

def LowStageData.scalarSolve (D : LowStageData V U W) : V →ₗ[ℝ] W :=
  D.scalarInverse.comp (D.scalarRows.comp
    (LinearMap.id - D.momentColumns.comp D.momentSolve))

theorem LowStageData.recovery (D : LowStageData V U W) (v : V) :
    D.momentColumns (D.momentSolve v) + D.scalarColumns (D.scalarSolve v) = v := by
  have hm (u : U) : D.jets (D.momentColumns (D.momentInverse u)) = u := by
    exact LinearMap.congr_fun D.moment_identity u
  have hs (w : W) : D.scalarRows (D.scalarColumns (D.scalarInverse w)) = w := by
    exact LinearMap.congr_fun D.scalar_identity w
  have hj (w : W) : D.jets (D.scalarColumns w) = 0 := by
    exact LinearMap.congr_fun D.scalar_jet_zero w
  let z := v - D.momentColumns (D.momentSolve v)
  have hz : D.jets z = 0 := by
    simp [z, LowStageData.momentSolve, hm]
  have hw : D.scalarSolve v = D.scalarInverse (D.scalarRows z) := rfl
  have hzero : z - D.scalarColumns (D.scalarSolve v) = 0 := by
    apply D.coordinates_injective
    · simp [map_sub, hz, hj]
    · simp [map_sub, hw, hs]
  have he := sub_eq_zero.mp hzero
  rw [← he]
  dsimp [z]
  abel













end LowStage

end ThomsonNegative.Structure
end
end
