import ThomsonNegative.All
import ThomsonNegative.Analytic.All
import ThomsonNegative.CertificateReduction.ContactCounts

/-! Amalgamation (`tools/pilot/merge.py`) of 9 modules, in this order:
  ThomsonNegative.Geometry.Base
  ThomsonNegative.Geometry.Contacts
  ThomsonNegative.Geometry.Newton
  ThomsonNegative.Geometry.Interpolation
  ThomsonNegative.Geometry.Confluent
  ThomsonNegative.Geometry.ConfluentCongr
  ThomsonNegative.Geometry.ContactData
  ThomsonNegative.Geometry.SquareTools
  ThomsonNegative.Geometry.Tensors
-/

-- ===================== ThomsonNegative.Geometry.Base =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace ThomsonNegative.Geometry

abbrev Configuration := Fin 8 → Point
abbrev Poly3 := MvPolynomial (Fin 3) ℝ

def aInf : ℝ := limitingHeight
def physical (a : ℝ) : Prop := aInf < a ∧ a < 1/3

def contacts (a : ℝ) : Fin 4 → ℝ :=
  ![a,2*a-1,-a+(1-a)/√2,-a-(1-a)/√2]

abbrev PairSum := ThomsonNegative.pairSum

def DistinctSum (f : Fin 8 → Fin 8 → Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
    if i ≠ j ∧ j ≠ k ∧ k ≠ i then f i j k else 0

lemma physical_mem_Ioo (a : ℝ) (ha : physical a) : a ∈ Set.Ioo (0:ℝ) 1 := by
  have h := limitingHeight_range
  change limitingHeight < a ∧ a < 1/3 at ha
  constructor <;> linarith [h.1,ha.1,ha.2]

lemma root_physical (q : ℝ) (hq : 0 < q) : physical (aStar (2*q-2)) := by
  exact aStar_analytic_range (2*q-2) (by linarith)

end ThomsonNegative.Geometry
end
end

-- ===================== ThomsonNegative.Geometry.Contacts =====================
section


noncomputable section


open Real
namespace ThomsonNegative.Geometry

/-- Exact packing endpoint facts from the quadratic equation for sqrt 2. -/
theorem packing_endpoint_bounds : 13/50 < aInf ∧ aInf < 1/3 ∧
    7*aInf^2+2*aInf-1=0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have hl : (141/100 : ℝ) < √2 := by nlinarith
  have hu : √(2 : ℝ) < 3/2 := by nlinarith
  dsimp [aInf,limitingHeight]
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

theorem contact_order_packing_bounds (a : ℝ) (hl : aInf < a) (hu : a < 1/3) :
    (13/50 < aInf ∧ aInf < a ∧ a < 1/3) ∧ 0 < 7*a^2+2*a-1 := by
  obtain ⟨hb, _, he⟩ := packing_endpoint_bounds
  refine ⟨⟨hb, hl, hu⟩, ?_⟩
  have hprod : 0 < (a-aInf)*(7*a+7*aInf+2) :=
    mul_pos (sub_pos.mpr hl) (by linarith)
  nlinarith

end ThomsonNegative.Geometry


open Real
namespace ThomsonNegative.Geometry

theorem contact_order_ordered_contacts (a : ℝ) (ha : physical a) :
    -1 < contacts a 3 ∧ contacts a 3 < contacts a 1 ∧ contacts a 1 < 0 ∧
    0 < contacts a 2 ∧ contacts a 2 < contacts a 0 ∧ contacts a 0 < 1 ∧
    contacts a 0 + contacts a 1 = 3*a-1 ∧ contacts a 0 + contacts a 1 < 0 := by
  obtain ⟨hl, hu⟩ := ha
  have hb := packing_endpoint_bounds.1
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have hrlo : (1 : ℝ) < √2 := by nlinarith
  have hrhi : √(2 : ℝ) < 2 := by nlinarith
  have hrne : √(2 : ℝ) ≠ 0 := by positivity
  have hinv : (√(2 : ℝ))⁻¹ = √2/2 := by
    field_simp [hrne]
    nlinarith
  have hD := mul_pos (show 0 < 1-a by linarith) (show 0 < 2-√(2 : ℝ) by linarith)
  have hBD := mul_pos (show 0 < a-(1/4 : ℝ) by linarith) (show 0 < 6-√(2 : ℝ) by linarith)
  have hC := mul_pos (show 0 < (1/3 : ℝ)-a by linarith) (show 0 < 2+√(2 : ℝ) by positivity)
  have hAC := mul_pos (sub_pos.mpr hl) (show 0 < 4+√(2 : ℝ) by positivity)
  dsimp [aInf,limitingHeight] at hAC
  change -1 < -a-(1-a)/√2 ∧ -a-(1-a)/√2 < 2*a-1 ∧ 2*a-1 < 0 ∧
    0 < -a+(1-a)/√2 ∧ -a+(1-a)/√2 < a ∧ a < 1 ∧
    a+(2*a-1)=3*a-1 ∧ a+(2*a-1)<0
  simp only [div_eq_mul_inv, hinv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end ThomsonNegative.Geometry


namespace ThomsonNegative.Geometry





















end ThomsonNegative.Geometry


namespace ThomsonNegative.Geometry

/-- AAB, ACC, ADD, ACD, BCD in the fixed A,B,C,D label order. -/
def contactRepresentative : Fin 5 → Fin 3 → Fin 4 :=
  ![![0,0,1], ![0,2,2], ![0,3,3], ![0,2,3], ![1,2,3]]

def contactLabelOrbit (r : Fin 5) : Finset (Fin 3 → Fin 4) :=
  Finset.univ.image (fun (σ : Equiv.Perm (Fin 3)) i => contactRepresentative r (σ i))

def contactOrbitSize : Fin 5 → ℕ := ![3,3,3,6,6]












def contactTripleEval (a : ℝ) (v : Fin 3 → Fin 4) : Fin 3 → ℝ := fun i => contacts a (v i)

def contactRealOrbit (a : ℝ) (r : Fin 5) : Finset (Fin 3 → ℝ) :=
  (contactLabelOrbit r).image (contactTripleEval a)

theorem contacts_injective (a : ℝ) (ha : physical a) : Function.Injective (contacts a) := by
  obtain ⟨hD,hDB,hB,hC,hCA,hA,hsum,hsumneg⟩ := contact_order_ordered_contacts a ha
  change -a-(1-a)/√2 < 2*a-1 at hDB
  change 2*a-1 < 0 at hB
  change 0 < -a+(1-a)/√2 at hC
  change -a+(1-a)/√2 < a at hCA
  intro i j hij
  by_contra hne
  fin_cases i <;> fin_cases j <;> norm_num [contacts] at hij hne <;> linarith






































end ThomsonNegative.Geometry
namespace ThomsonNegative.Geometry
alias contact_injective := contacts_injective
lemma contacts_bounds (a : ℝ) (ha : physical a) (i : Fin 4) :
    contacts a i ∈ Set.Ioo (-1:ℝ) 1 := by
  obtain ⟨hD,hDB,hB,hC,hCA,hA,_,_⟩ := contact_order_ordered_contacts a ha
  change -1 < -a-(1-a)/√2 at hD
  change -a-(1-a)/√2 < 2*a-1 at hDB
  change 2*a-1 < 0 at hB
  change 0 < -a+(1-a)/√2 at hC
  change -a+(1-a)/√2 < a at hCA
  change a < 1 at hA
  fin_cases i <;> constructor <;> norm_num [contacts] <;> linarith
#print axioms contacts_bounds
end ThomsonNegative.Geometry
end
end

-- ===================== ThomsonNegative.Geometry.Newton =====================
section


/-! Generic Newton interpolation, adapted from the three read-only source files
recorded in analysis/formalization_geometry/NEWTON_PROVENANCE.json. -/
noncomputable section


open scoped BigOperators
namespace ThomsonNegative.Geometry

theorem power_jet_zero (z : ℝ) (j k : ℕ) (Q : Polynomial ℝ) (hk : k < j) :
    ((Polynomial.derivative^[k]) ((Polynomial.X-Polynomial.C z)^j * Q)).eval z = 0 := by
  have hdiv : (Polynomial.X-Polynomial.C z)^(j-k) ∣
      (Polynomial.derivative^[k]) ((Polynomial.X-Polynomial.C z)^j * Q) :=
    Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k (dvd_mul_right _ _)
  have hx : Polynomial.X-Polynomial.C z ∣
      (Polynomial.derivative^[k]) ((Polynomial.X-Polynomial.C z)^j * Q) := by
    apply dvd_trans _ hdiv
    simpa only [pow_one] using
      (pow_dvd_pow (Polynomial.X-Polynomial.C z) (show 1 ≤ j-k by omega))
  exact Polynomial.dvd_iff_isRoot.mp hx

theorem power_jet_diagonal (z : ℝ) (j : ℕ) (Q : Polynomial ℝ) :
    ((Polynomial.derivative^[j]) ((Polynomial.X-Polynomial.C z)^j * Q)).eval z =
      (j.factorial : ℝ)*Q.eval z := by
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finset_sum]
  rw [Finset.sum_eq_single 0]
  · simp [Polynomial.iterate_derivative_X_sub_pow_self]
  · intro b hb hb0
    have hb' : b ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have hz : ((Polynomial.derivative^[j-b]) ((Polynomial.X-Polynomial.C z)^j)).eval z = 0 := by
      simpa only [mul_one] using power_jet_zero z j (j-b) 1 (by omega)
    simp [Polynomial.eval_smul, Polynomial.eval_mul, hz]
  · simp







end ThomsonNegative.Geometry


open scoped BigOperators
namespace ThomsonNegative.Geometry

def newtonBasis (z : ℕ → ℝ) (l : ℕ) : Polynomial ℝ :=
  ∏ k ∈ Finset.range l, (Polynomial.X-Polynomial.C (z k))

def priorMultiplicity (z : ℕ → ℝ) (l : ℕ) (x : ℝ) : ℕ := by
  classical
  exact ((Finset.range l).filter (fun k => z k = x)).card

def newtonRemainder (z : ℕ → ℝ) (l : ℕ) (x : ℝ) : Polynomial ℝ := by
  classical
  exact ∏ k ∈ (Finset.range l).filter (fun k => z k ≠ x), (Polynomial.X-Polynomial.C (z k))

theorem newtonBasis_factor (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    newtonBasis z l = (Polynomial.X-Polynomial.C x)^(priorMultiplicity z l x) *
      newtonRemainder z l x := by
  classical
  have hE : (∏ k ∈ (Finset.range l).filter (fun k => z k = x),
      (Polynomial.X-Polynomial.C (z k))) =
      (Polynomial.X-Polynomial.C x)^(priorMultiplicity z l x) := by
    calc
      _ = ∏ _k ∈ (Finset.range l).filter (fun k => z k = x),
          (Polynomial.X-Polynomial.C x) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [(Finset.mem_filter.mp hk).2]
      _ = _ := by simp [priorMultiplicity]
  calc
    newtonBasis z l =
        (∏ k ∈ (Finset.range l).filter (fun k => z k = x),
          (Polynomial.X-Polynomial.C (z k))) * newtonRemainder z l x :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.range l)
        (fun k => z k = x) (fun k => Polynomial.X-Polynomial.C (z k))).symm
    _ = _ := by rw [hE]

theorem newtonRemainder_eval (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    (newtonRemainder z l x).eval x =
      ∏ k ∈ (Finset.range l).filter (fun k => z k ≠ x), (x-z k) := by
  classical
  simp [newtonRemainder, Polynomial.eval_prod]

theorem newtonRemainder_eval_ne_zero (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    (newtonRemainder z l x).eval x ≠ 0 := by
  classical
  rw [newtonRemainder_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (Finset.mem_filter.mp hk).2.symm

theorem newtonBasis_degree (z : ℕ → ℝ) (l : ℕ) : (newtonBasis z l).degree = l := by
  rw [newtonBasis, Polynomial.degree_prod_of_monic]
  · simp
  · intro k hk
    exact Polynomial.monic_X_sub_C (z k)

theorem newtonBasis_jet_zero (z : ℕ → ℝ) (l : ℕ) (x : ℝ) (k : ℕ)
    (hk : k < priorMultiplicity z l x) :
    ((Polynomial.derivative^[k]) (newtonBasis z l)).eval x = 0 := by
  rw [newtonBasis_factor z l x]
  exact power_jet_zero x (priorMultiplicity z l x) k (newtonRemainder z l x) hk

theorem newtonBasis_jet_diagonal (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[priorMultiplicity z l x]) (newtonBasis z l)).eval x =
      ((priorMultiplicity z l x).factorial : ℝ)*(newtonRemainder z l x).eval x := by
  rw [newtonBasis_factor z l x]
  exact power_jet_diagonal x (priorMultiplicity z l x) (newtonRemainder z l x)

theorem newtonBasis_jet_diagonal_ne_zero (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[priorMultiplicity z l x]) (newtonBasis z l)).eval x ≠ 0 := by
  rw [newtonBasis_jet_diagonal]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (newtonRemainder_eval_ne_zero z l x)










end ThomsonNegative.Geometry


open scoped BigOperators
namespace ThomsonNegative.Geometry

def newtonHermite (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | l+1 =>
    let H := newtonHermite z J l
    let r := priorMultiplicity z l (z l)
    let c := (J r (z l)-((Polynomial.derivative^[r]) H).eval (z l)) /
      ((Polynomial.derivative^[r]) (newtonBasis z l)).eval (z l)
    H + Polynomial.C c * newtonBasis z l

@[simp] theorem priorMultiplicity_zero (z : ℕ → ℝ) (x : ℝ) :
    priorMultiplicity z 0 x = 0 := by simp [priorMultiplicity]

theorem priorMultiplicity_succ (z : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    priorMultiplicity z (l+1) x = priorMultiplicity z l x + if z l = x then 1 else 0 := by
  classical
  by_cases h : z l = x <;> simp [priorMultiplicity, Finset.range_add_one, Finset.filter_insert, h]

theorem newtonHermite_jet_update (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ)
    (l k : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[k]) (newtonHermite z J (l+1))).eval x =
    ((Polynomial.derivative^[k]) (newtonHermite z J l)).eval x +
    ((J (priorMultiplicity z l (z l)) (z l) -
      ((Polynomial.derivative^[priorMultiplicity z l (z l)]) (newtonHermite z J l)).eval (z l)) /
      ((Polynomial.derivative^[priorMultiplicity z l (z l)]) (newtonBasis z l)).eval (z l)) *
      ((Polynomial.derivative^[k]) (newtonBasis z l)).eval x := by
  simp only [newtonHermite, ← Module.End.pow_apply, map_add]
  simp only [Module.End.pow_apply, Polynomial.iterate_derivative_C_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

theorem newton_hermite_stage_invariant (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (l : ℕ) :
    (newtonHermite z J l).degree < l ∧
    ∀ (x : ℝ) (k : ℕ), k < priorMultiplicity z l x →
      ((Polynomial.derivative^[k]) (newtonHermite z J l)).eval x = J k x := by
  induction l with
  | zero => simp [newtonHermite]
  | succ l ih =>
    constructor
    · let c := (J (priorMultiplicity z l (z l)) (z l) -
        ((Polynomial.derivative^[priorMultiplicity z l (z l)]) (newtonHermite z J l)).eval (z l)) /
        ((Polynomial.derivative^[priorMultiplicity z l (z l)]) (newtonBasis z l)).eval (z l)
      change (newtonHermite z J l + Polynomial.C c * newtonBasis z l).degree < _
      have hc : (Polynomial.C c * newtonBasis z l).degree ≤ (l : WithBot ℕ) := by
        rw [← newtonBasis_degree z l]
        simpa only [Polynomial.smul_eq_C_mul] using Polynomial.degree_smul_le c (newtonBasis z l)
      have hl : (l : WithBot ℕ) < (l+1 : ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self l)
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (ih.1.trans hl) (hc.trans_lt hl))
    · intro x k hk
      rw [newtonHermite_jet_update]
      by_cases hold : k < priorMultiplicity z l x
      · rw [newtonBasis_jet_zero z l x k hold, mul_zero, add_zero]
        exact ih.2 x k hold
      · have hx : z l = x := by
          by_contra hn
          rw [priorMultiplicity_succ, if_neg hn, add_zero] at hk
          exact hold hk
        subst x
        have hk' : k = priorMultiplicity z l (z l) := by
          rw [priorMultiplicity_succ, if_pos rfl] at hk
          omega
        subst k
        rw [div_mul_cancel₀ _ (newtonBasis_jet_diagonal_ne_zero z l (z l))]
        ring

end ThomsonNegative.Geometry
#print axioms ThomsonNegative.Geometry.newton_hermite_stage_invariant
end
end

-- ===================== ThomsonNegative.Geometry.Interpolation =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Geometry

/-- Four contacts, each repeated twice, with total multiplicity eight. -/
def doubleNode (z : Fin 4 → ℝ) (n : ℕ) : ℝ := z ⟨(n/2)%4,Nat.mod_lt _ (by decide)⟩

lemma doubleNode_multiplicity (z : Fin 4 → ℝ) (hz : Function.Injective z) (i : Fin 4) :
    priorMultiplicity (doubleNode z) 8 (z i)=2 := by
  classical
  simp only [priorMultiplicity,doubleNode,hz.eq_iff]
  fin_cases i <;> decide

/-- A concrete degree-seven interpolation polynomial, not an existential
interpolation assumption. The finite Newton recursion uses only the eight jets. -/
def hermiteH7 (q : ℝ) (z : Fin 4 → ℝ) : Polynomial ℝ :=
  newtonHermite (doubleNode z) (Analytic.auxiliaryTJet q) 8

lemma hermiteH7_degree (q : ℝ) (z : Fin 4 → ℝ) : (hermiteH7 q z).degree < 8 :=
  (newton_hermite_stage_invariant (doubleNode z) (Analytic.auxiliaryTJet q) 8).1

lemma hermiteH7_jets (q : ℝ) (z : Fin 4 → ℝ) (hz : Function.Injective z)
    (i : Fin 4) (k : ℕ) (hk : k < 2) :
    Analytic.polynomialJet (hermiteH7 q z) k (z i)=Analytic.auxiliaryTJet q k (z i) := by
  apply (newton_hermite_stage_invariant (doubleNode z) (Analytic.auxiliaryTJet q) 8).2
  rwa [doubleNode_multiplicity z hz i]

lemma hermiteH7_value (q : ℝ) (z : Fin 4 → ℝ) (hz : Function.Injective z) (i : Fin 4) :
    (hermiteH7 q z).eval (z i)=Analytic.auxiliaryT q (z i) := by
  simpa [Analytic.polynomialJet,Analytic.auxiliaryTJet,Analytic.auxiliaryJet,Analytic.auxiliaryT]
    using hermiteH7_jets q z hz i 0 (by norm_num)

lemma hermiteH7_slope (q : ℝ) (z : Fin 4 → ℝ) (hz : Function.Injective z) (i : Fin 4) :
    (hermiteH7 q z).derivative.eval (z i)=auxSlope q ((1+z i)/2)/2 := by
  simpa [Analytic.polynomialJet,Analytic.auxiliaryTJet,Analytic.auxiliaryJet]
    using hermiteH7_jets q z hz i 1 (by norm_num)

/-- Complete H7 scalar soundness: degree, values and slopes are now discharged
by the concrete constructor. Only the geometric node domain remains. -/
theorem hermiteH7_minorant (q : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (z : Fin 4 → ℝ) (hz : Function.Injective z)
    (hzm : ∀ i, z i ∈ Set.Ico (-1:ℝ) 1) (t : ℝ) (ht : t ∈ Set.Ico (-1:ℝ) 1) :
    (hermiteH7 q z).eval t ≤ Analytic.auxiliaryT q t ∧
      (∏ i, (t-z i)^2)/14336 ≤ Analytic.auxiliaryT q t-(hermiteH7 q z).eval t ∧
      ((hermiteH7 q z).eval t=Analytic.auxiliaryT q t ↔ ∃ i, t=z i) :=
  Analytic.hermiteSeven_minorant q hq z hz hzm _ (hermiteH7_degree q z)
    (hermiteH7_value q z hz) (hermiteH7_slope q z hz) t ht

#print axioms hermiteH7_jets
#print axioms hermiteH7_minorant
end ThomsonNegative.Geometry
end
end

-- ===================== ThomsonNegative.Geometry.Confluent =====================
section


noncomputable section


/-! Root-authorized implementation repair: exact repeated monic deflation replaces
an auxiliary complete-homogeneous polynomial construction. The source confluent
recurrence and its repeated-node factorial branch remain the same. -/
open scoped BigOperators
namespace ThomsonNegative.Geometry

def polynomialDeflate (x : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P /ₘ (Polynomial.X-Polynomial.C x)

theorem polynomialDeflate_decomposition (x : ℝ) (P : Polynomial ℝ) :
    P = Polynomial.C (P.eval x)+(Polynomial.X-Polynomial.C x)*polynomialDeflate x P := by
  have h := (Polynomial.modByMonic_add_div P (Polynomial.X-Polynomial.C x)).symm
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  exact h

theorem polynomialDeflate_eval_relation (x y : ℝ) (P : Polynomial ℝ) :
    P.eval y = P.eval x+(y-x)*(polynomialDeflate x P).eval y := by
  have h := congrArg (Polynomial.eval y) (polynomialDeflate_decomposition x P)
  simpa only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X] using h

theorem polynomialDeflate_eval_swap (x y : ℝ) (P : Polynomial ℝ) :
    (polynomialDeflate x P).eval y = (polynomialDeflate y P).eval x := by
  by_cases hxy : x = y
  · subst y; rfl
  have h₁ := polynomialDeflate_eval_relation x y P
  have h₂ := polynomialDeflate_eval_relation y x P
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hxy))
  nlinarith [h₁, h₂]

theorem polynomialDeflate_commute (x y : ℝ) (P : Polynomial ℝ) :
    polynomialDeflate x (polynomialDeflate y P) = polynomialDeflate y (polynomialDeflate x P) := by
  have hX := polynomialDeflate_decomposition x P
  have hY := polynomialDeflate_decomposition y P
  have hXY := polynomialDeflate_decomposition y (polynomialDeflate x P)
  have hYX := polynomialDeflate_decomposition x (polynomialDeflate y P)
  rw [← polynomialDeflate_eval_swap x y P] at hYX
  have hC := congrArg (Polynomial.C : ℝ → Polynomial ℝ) (polynomialDeflate_eval_relation x y P)
  simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub] at hC
  apply mul_left_cancel₀
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero x) (Polynomial.X_sub_C_ne_zero y))
  linear_combination hX-hY+(Polynomial.X-Polynomial.C x)*hXY-
    (Polynomial.X-Polynomial.C y)*hYX-hC











theorem polynomialDeflate_taylor_coeff (x : ℝ) (P : Polynomial ℝ) (n : ℕ) :
    (Polynomial.taylor x (polynomialDeflate x P)).coeff n = (Polynomial.taylor x P).coeff (n+1) := by
  have h := congrArg (Polynomial.taylor x) (polynomialDeflate_decomposition x P)
  simp only [map_add, Polynomial.taylor_C, Polynomial.taylor_mul, map_sub,
    Polynomial.taylor_X, add_sub_cancel_right] at h
  have hc := congrArg (fun Q : Polynomial ℝ => Q.coeff (n+1)) h
  simpa only [Polynomial.coeff_add, Polynomial.coeff_C, Nat.add_one_ne_zero, ite_false,
    Polynomial.coeff_X_mul, zero_add] using hc.symm

theorem polynomialDeflate_iterate_taylor_coeff (x : ℝ) (P : Polynomial ℝ) (k n : ℕ) :
    (Polynomial.taylor x ((polynomialDeflate x)^[k] P)).coeff n =
      (Polynomial.taylor x P).coeff (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', polynomialDeflate_taylor_coeff, ih]
    congr 1
    omega

theorem polynomialDeflate_iterate_eval (x : ℝ) (P : Polynomial ℝ) (k : ℕ) :
    ((polynomialDeflate x)^[k] P).eval x =
      ((Polynomial.derivative^[k]) P).eval x / (k.factorial : ℝ) := by
  have h := polynomialDeflate_iterate_taylor_coeff x P k 0
  simp only [zero_add, Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero, LinearMap.id_apply] at h
  rw [h, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have hf := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := k)) P
  have hev := congrArg (Polynomial.eval x) hf
  change (k.factorial • Polynomial.hasseDeriv k P).eval x =
    ((Polynomial.derivative^[k]) P).eval x at hev
  simpa only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, mul_comm] using hev











end ThomsonNegative.Geometry


open scoped BigOperators
namespace ThomsonNegative.Geometry

def polynomialJets (P : Polynomial ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.derivative^[k]) P).eval x

def polynomialDeflateBlock (z : ℕ → ℝ) (start : ℕ) : ℕ → Polynomial ℝ → Polynomial ℝ
  | 0, P => P
  | k+1, P => polynomialDeflate (z (start+k)) (polynomialDeflateBlock z start k P)

def polynomialDD (z : ℕ → ℝ) (P : Polynomial ℝ) (k start : ℕ) : ℝ :=
  (polynomialDeflateBlock z start k P).eval (z (start+k))

def confluentTable (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ
  | 0, start => J 0 (z start)
  | k+1, start => if z (start+k+1) = z start then
      J (k+1) (z start) / ((k+1).factorial : ℝ)
    else (confluentTable z J k (start+1)-confluentTable z J k start) /
      (z (start+k+1)-z start)

def GroupedPrefix (z : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ start k, start+k < N → z (start+k) = z start →
    ∀ j ≤ k, z (start+j) = z start

theorem polynomialDeflateBlock_commute (z : ℕ → ℝ) (start k : ℕ) (x : ℝ) (P : Polynomial ℝ) :
    polynomialDeflateBlock z start k (polynomialDeflate x P) =
      polynomialDeflate x (polynomialDeflateBlock z start k P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [polynomialDeflateBlock, ih]
    exact polynomialDeflate_commute (z (start+k)) x _

theorem polynomialDeflateBlock_head (z : ℕ → ℝ) (start k : ℕ) (P : Polynomial ℝ) :
    polynomialDeflateBlock z start (k+1) P =
      polynomialDeflateBlock z (start+1) k (polynomialDeflate (z start) P) := by
  induction k with
  | zero => simp [polynomialDeflateBlock]
  | succ k ih =>
    change polynomialDeflate (z (start+(k+1))) (polynomialDeflateBlock z start (k+1) P) =
      polynomialDeflate (z ((start+1)+k))
        (polynomialDeflateBlock z (start+1) k (polynomialDeflate (z start) P))
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      congrArg (polynomialDeflate (z (start+(k+1)))) ih

theorem polynomialDD_rotate (z : ℕ → ℝ) (P : Polynomial ℝ) (k start : ℕ) :
    polynomialDD z P k start = (polynomialDeflateBlock z (start+1) k P).eval (z start) := by
  cases k with
  | zero => simp [polynomialDD, polynomialDeflateBlock]
  | succ k =>
    rw [polynomialDD, polynomialDeflateBlock_head, polynomialDeflateBlock_commute,
      polynomialDeflate_eval_swap]
    simp only [polynomialDeflateBlock, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem polynomialDD_secant (z : ℕ → ℝ) (P : Polynomial ℝ) (k start : ℕ)
    (hne : z (start+k+1) ≠ z start) :
    polynomialDD z P (k+1) start =
      (polynomialDD z P k (start+1)-polynomialDD z P k start)/(z (start+k+1)-z start) := by
  rw [polynomialDD_rotate z P k start]
  rw [polynomialDD, polynomialDeflateBlock_head, polynomialDeflateBlock_commute]
  have h := polynomialDeflate_eval_relation (z start) (z (start+k+1))
    (polynomialDeflateBlock z (start+1) k P)
  apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
  simp only [polynomialDD]
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (show (polynomialDeflate (z start) (polynomialDeflateBlock z (start+1) k P)).eval
      (z (start+k+1)) * (z (start+k+1)-z start) =
      (polynomialDeflateBlock z (start+1) k P).eval (z (start+k+1)) -
      (polynomialDeflateBlock z (start+1) k P).eval (z start) by nlinarith [h])

theorem polynomialDeflateBlock_constant (z : ℕ → ℝ) (start k : ℕ) (x : ℝ)
    (P : Polynomial ℝ) (hz : ∀ j < k, z (start+j) = x) :
    polynomialDeflateBlock z start k P = (polynomialDeflate x)^[k] P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polynomialDeflateBlock, hz k (by omega), ih (fun j hj => hz j (by omega)),
      Function.iterate_succ_apply']

theorem confluentTable_polynomialDD (z : ℕ → ℝ) (P : Polynomial ℝ) (N : ℕ)
    (hz : GroupedPrefix z N) (k start : ℕ) (hbound : start+k < N) :
    confluentTable z (polynomialJets P) k start = polynomialDD z P k start := by
  induction k generalizing start with
  | zero => simp [confluentTable, polynomialDD, polynomialDeflateBlock, polynomialJets]
  | succ k ih =>
    rw [confluentTable]
    split_ifs with he
    · have hall : ∀ j ≤ k+1, z (start+j) = z start :=
        hz start (k+1) hbound (by simpa only [Nat.add_assoc] using he)
      rw [polynomialDD, polynomialDeflateBlock_constant z start (k+1) (z start) P
        (fun j hj => hall j (by omega)), hall (k+1) le_rfl]
      exact (polynomialDeflate_iterate_eval (z start) P (k+1)).symm
    · rw [ih (start+1) (by omega), ih start (by omega)]
      exact (polynomialDD_secant z P k start he).symm

theorem newtonBasis_succ (z : ℕ → ℝ) (N : ℕ) :
    newtonBasis z (N+1) = newtonBasis z N*(Polynomial.X-Polynomial.C (z N)) := by
  exact Finset.prod_range_succ _ N

theorem polynomial_newton_remainder (z : ℕ → ℝ) (P : Polynomial ℝ) (N : ℕ) :
    P = (∑ i ∈ Finset.range N, Polynomial.C (polynomialDD z P i 0)*newtonBasis z i) +
      newtonBasis z N*polynomialDeflateBlock z 0 N P := by
  induction N with
  | zero => simp [newtonBasis, polynomialDeflateBlock]
  | succ N ih =>
    rw [Finset.sum_range_succ, newtonBasis_succ, polynomialDeflateBlock]
    have h := polynomialDeflate_decomposition (z N) (polynomialDeflateBlock z 0 N P)
    simp only [polynomialDD, zero_add] at ih ⊢
    linear_combination ih+newtonBasis z N*h

theorem polynomialDeflate_degree_lt (x : ℝ) (P : Polynomial ℝ) (n : ℕ)
    (h : P.degree < (n+1 : ℕ)) : (polynomialDeflate x P).degree < n := by
  by_cases hP : P = 0
  · simp [hP, polynomialDeflate]
  have hn : P.natDegree < n+1 := by
    rw [Polynomial.degree_eq_natDegree hP] at h
    exact_mod_cast h
  have hle : P.degree ≤ (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hP]
    exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ hn)
  exact (Polynomial.degree_divByMonic_lt P (Polynomial.X-Polynomial.C x) hP (by simp)).trans_le hle

theorem polynomialDeflateBlock_zero (z : ℕ → ℝ) (P : Polynomial ℝ) (N start : ℕ)
    (h : P.degree < N) : polynomialDeflateBlock z start N P = 0 := by
  induction N generalizing P start with
  | zero => exact Polynomial.degree_eq_bot.mp (WithBot.lt_coe_bot.mp h)
  | succ N ih =>
    rw [polynomialDeflateBlock_head]
    exact ih _ _ (polynomialDeflate_degree_lt (z start) P N h)

theorem newton_hermite_polynomial_newton (z : ℕ → ℝ) (P : Polynomial ℝ) (N : ℕ)
    (hz : GroupedPrefix z N) (hP : P.degree < N) :
    P = ∑ i ∈ Finset.range N, Polynomial.C (confluentTable z (polynomialJets P) i 0)*newtonBasis z i := by
  have h := polynomial_newton_remainder z P N
  rw [polynomialDeflateBlock_zero z P N 0 hP, mul_zero, add_zero] at h
  calc
    P = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [confluentTable_polynomialDD z P N hz i 0 (by simpa using Finset.mem_range.mp hi)]

end ThomsonNegative.Geometry


open scoped BigOperators
namespace ThomsonNegative.Geometry

def sourceNewtonPolynomial (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range N, Polynomial.C (confluentTable z J i 0)*newtonBasis z i

def sourceNewtonHorner (z : ℕ → ℝ) (c : ℕ → ℝ) : ℕ → ℕ → Polynomial ℝ
  | 0, _ => 0
  | N+1, start => Polynomial.C (c start)+(Polynomial.X-Polynomial.C (z start))*
      sourceNewtonHorner z c N (start+1)

theorem priorMultiplicity_of_window (z : ℕ → ℝ) (N start k : ℕ) (x : ℝ)
    (hbound : start+k < N) (hall : ∀ j ≤ k, z (start+j) = x) :
    k < priorMultiplicity z N x := by
  classical
  have hsub : Finset.Icc start (start+k) ⊆ (Finset.range N).filter (fun i => z i = x) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr (by omega)
    · have h := hall (i-start) (by omega)
      simpa only [Nat.add_sub_of_le hi'.1] using h
  have hcard := Finset.card_le_card hsub
  have hc : (Finset.Icc start (start+k)).card = k+1 := by simp only [Nat.card_Icc]; omega
  rw [hc] at hcard
  exact Nat.lt_of_succ_le hcard

theorem confluentTable_congr_jets (z : ℕ → ℝ) (J K : ℕ → ℝ → ℝ) (N : ℕ)
    (hz : GroupedPrefix z N)
    (hJK : ∀ x k, k < priorMultiplicity z N x → J k x = K k x)
    (k start : ℕ) (hbound : start+k < N) :
    confluentTable z J k start = confluentTable z K k start := by
  induction k generalizing start with
  | zero =>
    apply hJK
    exact priorMultiplicity_of_window z N start 0 (z start) hbound
      (by
        intro j hj
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        simp only [hj0, Nat.add_zero])
  | succ k ih =>
    simp only [confluentTable]
    split_ifs with he
    · rw [hJK (z start) (k+1)
        (priorMultiplicity_of_window z N start (k+1) (z start) hbound
          (hz start (k+1) hbound (by simpa only [Nat.add_assoc] using he)))]
    · rw [ih (start+1) (by omega), ih start (by omega)]

theorem sourceNewtonPolynomial_eq (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (N : ℕ)
    (hz : GroupedPrefix z N) : sourceNewtonPolynomial z J N = newtonHermite z J N := by
  symm
  have hstage := newton_hermite_stage_invariant z J N
  calc
    newtonHermite z J N = ∑ i ∈ Finset.range N,
        Polynomial.C (confluentTable z (polynomialJets (newtonHermite z J N)) i 0)*newtonBasis z i :=
      newton_hermite_polynomial_newton z _ N hz hstage.1
    _ = sourceNewtonPolynomial z J N := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [confluentTable_congr_jets z (polynomialJets (newtonHermite z J N)) J N hz
        hstage.2 i 0 (by simpa using Finset.mem_range.mp hi)]

@[simp] theorem newtonBasis_zero (z : ℕ → ℝ) : newtonBasis z 0 = 1 := by simp [newtonBasis]

theorem shifted_newtonBasis_succ (z : ℕ → ℝ) (start i : ℕ) :
    newtonBasis (fun k => z (start+k)) (i+1) =
      newtonBasis (fun k => z (start+1+k)) i*(Polynomial.X-Polynomial.C (z start)) := by
  simp only [newtonBasis, Finset.prod_range_succ', Nat.add_zero,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem sourceNewtonHorner_eq_sum (z : ℕ → ℝ) (c : ℕ → ℝ) (N start : ℕ) :
    sourceNewtonHorner z c N start = ∑ i ∈ Finset.range N,
      Polynomial.C (c (start+i))*newtonBasis (fun k => z (start+k)) i := by
  induction N generalizing start with
  | zero => simp [sourceNewtonHorner]
  | succ N ih =>
    rw [sourceNewtonHorner, ih, Finset.sum_range_succ']
    simp_rw [shifted_newtonBasis_succ]
    simp only [newtonBasis_zero, Nat.add_zero, mul_one, ← mul_assoc,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [← Finset.sum_mul]
    ring

theorem sourceNewtonHorner_eq (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (N : ℕ) :
    sourceNewtonHorner z (fun i => confluentTable z J i 0) N 0 = sourceNewtonPolynomial z J N := by
  simpa only [sourceNewtonPolynomial, Nat.zero_add] using
    sourceNewtonHorner_eq_sum z (fun i => confluentTable z J i 0) N 0

theorem newton_hermite_confluent_bridge (z : ℕ → ℝ) (J : ℕ → ℝ → ℝ) (N : ℕ)
    (hz : GroupedPrefix z N) :
    sourceNewtonPolynomial z J N = newtonHermite z J N ∧
    sourceNewtonHorner z (fun i => confluentTable z J i 0) N 0 = newtonHermite z J N :=
  ⟨sourceNewtonPolynomial_eq z J N hz,
    (sourceNewtonHorner_eq z J N).trans (sourceNewtonPolynomial_eq z J N hz)⟩

end ThomsonNegative.Geometry
namespace ThomsonNegative.Geometry
lemma doubleNode_grouped (z : Fin 4 → ℝ) (hz : Function.Injective z) :
    GroupedPrefix (doubleNode z) 8 := by
  intro start k hk he j hj
  unfold doubleNode at he ⊢
  have hv := congrArg Fin.val (hz he)
  have h0 : start/2 < 4 := by omega
  have h1 : (start+k)/2 < 4 := by omega
  have h2 : (start+j)/2 < 4 := by omega
  simp only [Fin.val_mk,Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] at hv
  congr 1
  apply Fin.ext
  simp only [Fin.val_mk,Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h2]
  omega

theorem sourceNewtonHorner_hermiteH7 (q : ℝ) (z : Fin 4 → ℝ) (hz : Function.Injective z) :
    sourceNewtonHorner (doubleNode z)
      (fun i => confluentTable (doubleNode z) (Analytic.auxiliaryTJet q) i 0) 8 0 = hermiteH7 q z :=
  (newton_hermite_confluent_bridge (doubleNode z) (Analytic.auxiliaryTJet q) 8 (doubleNode_grouped z hz)).2
#print axioms sourceNewtonHorner_hermiteH7
end ThomsonNegative.Geometry
end
end

-- ===================== ThomsonNegative.Geometry.ConfluentCongr =====================
section


noncomputable section
namespace ThomsonNegative.Geometry

lemma doubleNode_prior_contact (z : Fin 4 → ℝ) (hz : Function.Injective z)
    (x : ℝ) (k : ℕ) (hk : k < priorMultiplicity (doubleNode z) 8 x) :
    ∃ i : Fin 4,x=z i ∧ k < 2 := by
  classical
  have hn : 0 < ((Finset.range 8).filter (fun n => doubleNode z n=x)).card :=
    Nat.zero_lt_of_lt hk
  obtain ⟨n,hn⟩ := Finset.card_pos.mp hn
  let i : Fin 4 := ⟨(n/2)%4,Nat.mod_lt _ (by decide)⟩
  have hx : x=z i := (Finset.mem_filter.mp hn).2.symm
  refine ⟨i,hx,?_⟩
  rw [hx,doubleNode_multiplicity z hz i] at hk
  exact hk

/-- The source table depends only on the eight actual contact jets. This is
valid for arbitrary endpoint extensions of the surrounding jet functions. -/
theorem sourceNewtonHorner_double_congr (z : Fin 4 → ℝ) (hz : Function.Injective z)
    (J K : ℕ → ℝ → ℝ) (hJK : ∀ i k,k < 2 → J k (z i)=K k (z i)) :
    sourceNewtonHorner (doubleNode z) (fun i => confluentTable (doubleNode z) J i 0) 8 0 =
      sourceNewtonHorner (doubleNode z) (fun i => confluentTable (doubleNode z) K i 0) 8 0 := by
  rw [sourceNewtonHorner_eq,sourceNewtonHorner_eq]
  unfold sourceNewtonPolynomial
  apply Finset.sum_congr rfl
  intro i hi
  rw [confluentTable_congr_jets (doubleNode z) J K 8 (doubleNode_grouped z hz)
    (fun x k hk => by
      obtain ⟨j,rfl,hk'⟩ := doubleNode_prior_contact z hz x k hk
      exact hJK j k hk') i 0 (by simpa using Finset.mem_range.mp hi)]

#print axioms sourceNewtonHorner_double_congr
end ThomsonNegative.Geometry
end
end

-- ===================== ThomsonNegative.Geometry.ContactData =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace ThomsonNegative.Geometry

def baselineCounts : Fin 4 → ℕ := ![2,1,2,2]

theorem contact_counts_baseline (a : ℝ) :
    (∑ k, baselineCounts k)=7 ∧
    1+(∑ k, (baselineCounts k : ℝ)*contacts a k)=0 ∧
    1+(∑ k, (baselineCounts k : ℝ)*(contacts a k)^3)=0 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hn : √(2:ℝ) ≠ 0 := by positivity
  have hinv : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  simp only [baselineCounts,contacts,Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Matrix.head_cons,Fin.sum_univ_zero,add_zero,Nat.cast_ofNat]
  refine ⟨by norm_num,by ring,?_⟩
  rw [div_eq_mul_inv,hinv]
  linear_combination -3*a*(a-1)^2*hs

def contactNeighbors (a : ℝ) (Y : Fin 8 → Point) (i : Fin 8) (k : Fin 4) : Finset (Fin 8) :=
  Finset.univ.filter (fun j => j ≠ i ∧ inner ℝ (Y i) (Y j)=contacts a k)

def vertexContactCounts (a : ℝ) (Y : Fin 8 → Point) (i : Fin 8) (k : Fin 4) : ℕ :=
  (contactNeighbors a Y i k).card

theorem contact_count_partition (a : ℝ) (Y : Fin 8 → Point) (ha : physical a)
    (hc : ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) ∈ Set.range (contacts a))
    (i : Fin 8) (f : ℝ → ℝ) :
    (∑ k, (vertexContactCounts a Y i k:ℝ)*f (contacts a k))=
      ∑ j : Fin 8, if j=i then 0 else f (inner ℝ (Y i) (Y j)) := by
  have hn (k : Fin 4) : (vertexContactCounts a Y i k:ℝ)*f (contacts a k)=
      ∑ j : Fin 8, if j ≠ i ∧ inner ℝ (Y i) (Y j)=contacts a k then f (contacts a k) else 0 := by
    simp [vertexContactCounts,contactNeighbors,← Finset.sum_filter]
  simp_rw [hn]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=i
  · simp [hj]
  · obtain ⟨k,hk⟩ := hc i j (Ne.symm hj)
    rw [← hk]
    simp [hj,(contact_injective a ha).eq_iff]


def AllowedContacts (a : ℝ) (Y : Configuration) : Prop :=
  ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) ∈ Set.range (contacts a)

lemma vertex_moment_counts (a : ℝ) (Y : Configuration) (ha : physical a)
    (hY : IsConfiguration Y) (hc : AllowedContacts a Y) (i : Fin 8) (r : ℕ) :
    1+(∑ k,(vertexContactCounts a Y i k:ℝ)*(contacts a k)^r)=
      ∑ j,(inner ℝ (Y i) (Y j))^r := by
  rw [contact_count_partition a Y ha hc i (fun x => x^r)]
  have hii : inner ℝ (Y i) (Y i)=1 := by rw [real_inner_self_eq_norm_sq,hY.1]; norm_num
  have hdiag : (∑ j : Fin 8,if j=i then (1:ℝ) else 0)=1 := by simp
  rw [← hdiag,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=i
  · simp [hj,hY.1]
  · simp [hj]

theorem vertex_counts_from_first (a : ℝ) (ha : physical a) (hlo : (5/16:ℝ) ≤ a)
    (Y : Configuration) (hY : IsConfiguration Y) (hc : AllowedContacts a Y)
    (hfirst : ∀ i,(∑ j,inner ℝ (Y i) (Y j))=0) :
    ∀ i,vertexContactCounts a Y i=baselineCounts := by
  intro i
  have hsum : (∑ k,vertexContactCounts a Y i k)=7 := by
    have hp := contact_count_partition a Y ha hc i (fun _ => 1)
    simp only [mul_one] at hp
    have hi : (∑ j : Fin 8,if j=i then (0:ℝ) else 1)=7 := by
      rw [Finset.sum_ite]
      simp [Finset.filter_ne']
    rw [hi,← Nat.cast_sum] at hp
    exact_mod_cast hp
  have hm := (vertex_moment_counts a Y ha hY hc i 1).trans (by simpa using hfirst i)
  have hh := CertificateReduction.antiprism_contact_counts_from_first_moment a hlo ha.2
    (vertexContactCounts a Y i 0) (vertexContactCounts a Y i 1)
    (vertexContactCounts a Y i 2) (vertexContactCounts a Y i 3)
    (by simpa [Fin.sum_univ_succ,add_assoc] using hsum)
    (by simpa [contacts,Fin.sum_univ_succ,add_assoc,mul_comm] using hm)
  funext k
  fin_cases k
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2.1
  · exact hh.2.2.2

theorem third_moments_from_counts (a : ℝ) (ha : physical a)
    (Y : Configuration) (hY : IsConfiguration Y) (hc : AllowedContacts a Y)
    (hn : ∀ i,vertexContactCounts a Y i=baselineCounts) :
    ∀ i,(∑ j,(inner ℝ (Y i) (Y j))^3)=0 := by
  intro i
  have h := vertex_moment_counts a Y ha hY hc i 3
  rw [hn i,(contact_counts_baseline a).2.2] at h
  exact h.symm

#print axioms vertex_counts_from_first
#print axioms third_moments_from_counts
end ThomsonNegative.Geometry
end
end

-- ===================== ThomsonNegative.Geometry.SquareTools =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace ThomsonNegative.Geometry
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
lemma inner_coordinate_sum (x y : Point) : inner ℝ x y=∑ i,x i*y i := by
  simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]
def crossVec (x y : ℝ³) : ℝ³ :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

lemma crossVec_inner_left (x y : ℝ³) : inner ℝ (crossVec x y) x = 0 := by
  simp [crossVec, inner_coordinate_sum, Fin.sum_univ_succ]
  ring

lemma crossVec_inner_right (x y : ℝ³) : inner ℝ (crossVec x y) y = 0 := by
  simp [crossVec, inner_coordinate_sum, Fin.sum_univ_succ]
  ring

lemma crossVec_norm_sq (x y : ℝ³) :
    ‖crossVec x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - inner ℝ x y ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_coordinate_sum]
  simp [crossVec, Fin.sum_univ_succ]
  ring


namespace SquareTools
abbrev r (a : ℝ) : ℝ := √(1-a)
abbrev h (a : ℝ) : ℝ := √a
def rhombusGram (c x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1,c,x,c],![c,1,c,y],![x,c,1,c],![c,y,c,1]]
def frameLinearMap (e : Fin 3 → ℝ³) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun x := ∑ i, x i • e i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]

lemma frameLinearMap_inner (e : Fin 3 → ℝ³)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) (x y : ℝ³) :
    inner ℝ (frameLinearMap e x) (frameLinearMap e y) = inner ℝ x y := by
  change inner ℝ (∑ i, x i • e i) (∑ j, y j • e j) = _
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, he]
  simp [inner_coordinate_sum, mul_comm]

def frameLinearIsometry (e : Fin 3 → ℝ³)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) : ℝ³ →ₗᵢ[ℝ] ℝ³ where
  toLinearMap := frameLinearMap e
  norm_map' x := by
    have h := frameLinearMap_inner e he x x
    simp only [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (frameLinearMap e x), norm_nonneg x]

def frameEquiv (e : Fin 3 → ℝ³)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  LinearIsometryEquiv.ofSurjective (frameLinearIsometry e he)
    (LinearMap.surjective_of_injective (f := (frameLinearIsometry e he).toLinearMap)
      (frameLinearIsometry e he).injective)

lemma frameEquiv_apply (e : Fin 3 → ℝ³)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) (x : ℝ³) :
    frameEquiv e he x = ∑ i, x i • e i := rfl

lemma square_gram_of_diagonals (Y : Fin 4 → ℝ³) (c : ℝ)
    (hY : ∀ i, ‖Y i‖ = 1)
    (h01 : inner ℝ (Y 0) (Y 1) = c) (h12 : inner ℝ (Y 1) (Y 2) = c)
    (h23 : inner ℝ (Y 2) (Y 3) = c) (h30 : inner ℝ (Y 3) (Y 0) = c)
    (h02 : inner ℝ (Y 0) (Y 2) = 2 * c - 1) (h13 : inner ℝ (Y 1) (Y 3) = 2 * c - 1) :
    ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j := by
  have h10 := (real_inner_comm (Y 0) (Y 1)).trans h01
  have h21 := (real_inner_comm (Y 1) (Y 2)).trans h12
  have h32 := (real_inner_comm (Y 2) (Y 3)).trans h23
  have h03 := (real_inner_comm (Y 3) (Y 0)).trans h30
  have h20 := (real_inner_comm (Y 0) (Y 2)).trans h02
  have h31 := (real_inner_comm (Y 1) (Y 3)).trans h13
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rhombusGram, hY, h01, h12, h23, h30, h02, h13, h10, h21, h32, h03, h20, h31]

def squareRawFrame (Y : Fin 4 → ℝ³) : Fin 3 → ℝ³ :=
  ![Y 0 - Y 2, Y 1 - Y 3, Y 0 + Y 2]

lemma rhombusGram_regular_entry (c : ℝ) (i j : Fin 4) :
    rhombusGram c (2 * c - 1) (2 * c - 1) i j =
      if i = j then 1 else if i.val + j.val = 2 ∨ i.val + j.val = 4 then 2 * c - 1 else c := by
  fin_cases i <;> fin_cases j <;> rfl

lemma square_raw_frame_gram (Y : Fin 4 → ℝ³) (c : ℝ)
    (hgram : ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j) :
    ∀ i j, inner ℝ (squareRawFrame Y i) (squareRawFrame Y j) =
      if i = j then (if i = 2 then 4 * c else 4 * (1 - c)) else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    dsimp [squareRawFrame] <;>
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hgram,
      rhombusGram_regular_entry] <;> norm_num [Fin.ext_iff] <;> ring

lemma square_alternating_relation (Y : Fin 4 → ℝ³) (c : ℝ)
    (hgram : ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j) :
    Y 0 - Y 1 + Y 2 - Y 3 = 0 := by
  have hnorm : ‖Y 0 - Y 1 + Y 2 - Y 3‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hgram,
      rhombusGram_regular_entry]
    norm_num [Fin.ext_iff]
    ring
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Y 0 - Y 1 + Y 2 - Y 3)])

def squareFrame (Y : Fin 4 → ℝ³) (c : ℝ) : Fin 3 → ℝ³ :=
  fun i => (2 * Real.sqrt (if i = 2 then c else 1 - c))⁻¹ • squareRawFrame Y i

theorem square_frame_orthonormal (Y : Fin 4 → ℝ³) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hgram : ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j) :
    ∀ i j, inner ℝ (squareFrame Y c i) (squareFrame Y c j) = if i = j then 1 else 0 := by
  intro i j
  have hraw := square_raw_frame_gram Y c hgram i j
  simp only [squareFrame, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hraw]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    split_ifs with hi
    · have hs := Real.sq_sqrt hc.1.le
      have hn := (Real.sqrt_pos.mpr hc.1).ne'
      field_simp
      nlinarith
    · have hs := Real.sq_sqrt (by linarith [hc.2] : 0 ≤ 1 - c)
      have hn := (Real.sqrt_pos.mpr (by linarith [hc.2] : 0 < 1 - c)).ne'
      field_simp
      nlinarith
  · simp [hij]

theorem square_frame_representation (Y : Fin 4 → ℝ³) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hgram : ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j) :
    ∀ j : Fin 4, frameEquiv (squareFrame Y c) (square_frame_orthonormal Y c hc hgram)
      (X c (Fin.castAdd 4 j)) = Y j := by
  have hrpos : 0 < r c := Real.sqrt_pos.mpr (by linarith [hc.2])
  have hhpos : 0 < h c := Real.sqrt_pos.mpr hc.1
  have hrc : r c * (2 * r c)⁻¹ = (1 / 2 : ℝ) := by field_simp
  have hhc : h c * (2 * h c)⁻¹ = (1 / 2 : ℝ) := by field_simp
  have he0 : squareFrame Y c 0 = (2 * r c)⁻¹ • (Y 0 - Y 2) := rfl
  have he1 : squareFrame Y c 1 = (2 * r c)⁻¹ • (Y 1 - Y 3) := rfl
  have he2 : squareFrame Y c 2 = (2 * h c)⁻¹ • (Y 0 + Y 2) := rfl
  have halt := square_alternating_relation Y c hgram
  intro j
  rw [frameEquiv_apply]
  fin_cases j
  · change r c • squareFrame Y c 0 + (0 • squareFrame Y c 1 + (h c • squareFrame Y c 2 + 0)) = Y 0
    simp only [zero_smul, zero_add, add_zero, he0, he2, smul_smul, hrc, hhc]
    module
  · change 0 • squareFrame Y c 0 + (r c • squareFrame Y c 1 + (h c • squareFrame Y c 2 + 0)) = Y 1
    simp only [zero_smul, zero_add, add_zero, he1, he2, smul_smul, hrc, hhc]
    calc
      _ = Y 1 + (1 / 2 : ℝ) • (Y 0 - Y 1 + Y 2 - Y 3) := by module
      _ = Y 1 := by rw [halt]; simp
  · change (-r c) • squareFrame Y c 0 + (0 • squareFrame Y c 1 + (h c • squareFrame Y c 2 + 0)) = Y 2
    simp only [zero_smul, zero_add, add_zero, he0, he2, smul_smul, neg_mul, hrc, hhc]
    module
  · change 0 • squareFrame Y c 0 + ((-r c) • squareFrame Y c 1 + (h c • squareFrame Y c 2 + 0)) = Y 3
    simp only [zero_smul, zero_add, add_zero, he1, he2, smul_smul, neg_mul, hrc, hhc]
    calc
      _ = Y 3 + (1 / 2 : ℝ) • (Y 0 - Y 1 + Y 2 - Y 3) := by module
      _ = Y 3 := by rw [halt]; simp

theorem square_gram_congruent (Y : Fin 4 → ℝ³) (c : ℝ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hgram : ∀ i j, inner ℝ (Y i) (Y j) = rhombusGram c (2 * c - 1) (2 * c - 1) i j) :
    ∃ U : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ j : Fin 4, U (X c (Fin.castAdd 4 j)) = Y j :=
  ⟨frameEquiv (squareFrame Y c) (square_frame_orthonormal Y c hc hgram),
    square_frame_representation Y c hc hgram⟩


#print axioms square_gram_congruent
end SquareTools
end ThomsonNegative.Geometry
end
end

-- ===================== ThomsonNegative.Geometry.Tensors =====================
section


noncomputable section


open scoped BigOperators
namespace ThomsonNegative.Geometry

/-- Ordered coordinate tensor; every ordered coordinate tuple occurs once. -/
def oddMoment (r : ℕ) (Y : Fin 8 → Point) (α : Fin r → Fin 3) : ℝ :=
  ∑ i, ∏ j, (Y i) (α j)

theorem inner_pow_coordinates (r : ℕ) (x y : Point) :
    (inner ℝ x y)^r = ∑ α : Fin r → Fin 3, (∏ j, x (α j))*(∏ j, y (α j)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.prod_mul_distrib]
  ring

theorem oddMoment_contraction (r : ℕ) (Y : Fin 8 → Point) (x : Point) :
    ∑ i, (inner ℝ x (Y i))^r =
      ∑ α : Fin r → Fin 3, (∏ j, x (α j))*oddMoment r Y α := by
  simp_rw [inner_pow_coordinates]
  rw [Finset.sum_comm]
  simp [oddMoment, Finset.mul_sum]

theorem oddMoment_square_identity (r : ℕ) (Y : Fin 8 → Point) :
    ∑ i, ∑ j, (inner ℝ (Y i) (Y j))^r =
      ∑ α : Fin r → Fin 3, (oddMoment r Y α)^2 := by
  simp_rw [oddMoment_contraction]
  rw [Finset.sum_comm]
  simp [oddMoment, Finset.sum_mul, pow_two]

theorem oddMoment_multicontraction (r : ℕ) (Y : Fin 8 → Point) (x : Fin r → Point) :
    (∑ i, ∏ j, inner ℝ (x j) (Y i)) =
      ∑ α : Fin r → Fin 3, (∏ j, (x j) (α j))*oddMoment r Y α := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  simp_rw [Fintype.prod_sum,Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp [oddMoment,Finset.mul_sum,mul_comm]










end ThomsonNegative.Geometry


open scoped BigOperators
namespace ThomsonNegative.Geometry

theorem oddMoment_one_iff (Y : Fin 8 → Point) :
    oddMoment 1 Y = 0 ↔ ∑ i, Y i = 0 := by
  constructor
  · intro h
    ext k
    have hk := congrFun h (fun _ => k)
    simpa [oddMoment, Fin.prod_univ_succ] using hk
  · intro h
    funext α
    have hk := congrArg (fun x : Point => x (α 0)) h
    simpa [oddMoment, Fin.prod_univ_succ] using hk

theorem oddMoment_zero_of_vertex (r : ℕ) (Y : Fin 8 → Point)
    (h : ∀ i, ∑ j, (inner ℝ (Y i) (Y j))^r = 0) : oddMoment r Y = 0 := by
  have hs : ∑ α : Fin r → Fin 3, (oddMoment r Y α)^2 = 0 := by
    rw [← oddMoment_square_identity]
    simp [h]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun α _ => sq_nonneg (oddMoment r Y α))).mp hs
  funext α
  exact (sq_eq_zero_iff).mp (hz α (Finset.mem_univ _))

theorem oddMoment_zero_contraction (r : ℕ) (Y : Fin 8 → Point)
    (h : oddMoment r Y = 0) (x : Point) : ∑ i, (inner ℝ x (Y i))^r = 0 := by
  rw [oddMoment_contraction, h]
  simp

theorem oddMoment_zero_multicontraction (r : ℕ) (Y : Fin 8 → Point)
    (h : oddMoment r Y=0) (x : Fin r → Point) : (∑ i, ∏ j, inner ℝ (x j) (Y i))=0 := by
  rw [oddMoment_multicontraction,h]
  simp

theorem oddMoment_three_mixed (Y : Fin 8 → Point) (h : oddMoment 3 Y=0) (u v w : Point) :
    (∑ i, inner ℝ u (Y i)*inner ℝ v (Y i)*inner ℝ w (Y i))=0 := by
  simpa [Fin.prod_univ_succ,mul_assoc] using
    oddMoment_zero_multicontraction 3 Y h ![u,v,w]

theorem zero_tensors_equivalence (Y : Fin 8 → Point) :
    (∀ i, (∑ j, inner ℝ (Y i) (Y j))=0 ∧
      (∑ j, (inner ℝ (Y i) (Y j))^3)=0) ↔
    (∑ i, Y i)=0 ∧ oddMoment 3 Y=0 := by
  constructor
  · intro h
    refine ⟨(oddMoment_one_iff Y).mp ?_, oddMoment_zero_of_vertex 3 Y (fun i => (h i).2)⟩
    apply oddMoment_zero_of_vertex 1 Y
    intro i
    simpa using (h i).1
  · rintro ⟨h1,h3⟩ i
    constructor
    · simpa using oddMoment_zero_contraction 1 Y ((oddMoment_one_iff Y).mpr h1) (Y i)
    · exact oddMoment_zero_contraction 3 Y h3 (Y i)

theorem zero_tensors_arbitrary_moments (Y : Fin 8 → Point)
    (h1 : (∑ i, Y i)=0) (h3 : oddMoment 3 Y=0) (x : Point) :
    (∑ j, inner ℝ x (Y j))=0 ∧ (∑ j, (inner ℝ x (Y j))^3)=0 := by
  exact ⟨by simpa using oddMoment_zero_contraction 1 Y ((oddMoment_one_iff Y).mpr h1) x,
    oddMoment_zero_contraction 3 Y h3 x⟩

end ThomsonNegative.Geometry
#print axioms ThomsonNegative.Geometry.zero_tensors_equivalence
end
end
