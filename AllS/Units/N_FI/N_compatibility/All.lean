import AllS.Units.N_FI.N_generic_moments.All
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import AllS.Units.N_F.All
import AllS.Units.N_FI.N_gram_map.All
import AllS.Units.N_FI.N_moment_kernels.All

/-! Amalgamation (`tools/pilot/merge.py`) of 7 modules, in this order:
  AllS.Units.N_FI.N_compatibility.N_family_functionals
  AllS.Units.N_FI.N_compatibility.N_scalar_annihilation
  AllS.Units.N_FI.N_energy_lower.N_summed_certificate
  AllS.Units.N_FI.N_compatibility.N_target_annihilation
  AllS.Units.N_FI.N_compatibility.N_low_values
  AllS.Units.N_FI.N_energy_lower.N_energy_bound
  AllS.Units.N_FI.N_energy_lower.N_equality_zeros
-/

-- ===================== AllS.Units.N_FI.N_compatibility.N_family_functionals =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- The four exact affine contacts, as polynomials in the varying height. -/
def contactPolynomial : Fin 4 → Polynomial ℝ :=
  ![Polynomial.X,2*Polynomial.X-1,
    -Polynomial.X+Polynomial.C (1/Real.sqrt 2)*(1-Polynomial.X),
    -Polynomial.X-Polynomial.C (1/Real.sqrt 2)*(1-Polynomial.X)]

def candidateTripleSubst (i j k : Fin 8) : Poly3 →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![contactPolynomial (candidateContactLabel i j),
    contactPolynomial (candidateContactLabel i k),contactPolynomial (candidateContactLabel j k)]

/-- This linear map holds every coefficient of the input polynomial fixed. -/
def candidateFamilyMap : Poly3 →ₗ[ℝ] Polynomial ℝ :=
  ∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,
    if i≠j ∧ j≠k ∧ k≠i then (candidateTripleSubst i j k).toLinearMap else 0

def L0 (a : ℝ) : Poly3 →ₗ[ℝ] ℝ where
  toFun f := (candidateFamilyMap f).eval a
  map_add' f g := by simp
  map_smul' c f := by simp

def L1 (a : ℝ) : Poly3 →ₗ[ℝ] ℝ where
  toFun f := (candidateFamilyMap f).derivative.eval a
  map_add' f g := by simp
  map_smul' c f := by simp

def ell0 (a : ℝ) : Poly3 →ₗ[ℝ] ℝ := (1/6 : ℝ) • L0 a
def ell1 (a : ℝ) : Poly3 →ₗ[ℝ] ℝ := (1/6 : ℝ) • L1 a

theorem contactPolynomial_eval (a : ℝ) (i : Fin 4) :
    (contactPolynomial i).eval a=contacts a i := by
  fin_cases i <;> simp [contactPolynomial,contacts] <;> ring

theorem candidateTripleSubst_eval (a : ℝ) (i j k : Fin 8) (f : Poly3) :
    (candidateTripleSubst i j k f).eval a=
      MvPolynomial.eval ![contacts a (candidateContactLabel i j),
        contacts a (candidateContactLabel i k),contacts a (candidateContactLabel j k)] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [candidateTripleSubst]
  | add f g hf hg => simp only [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f r hf =>
    simp only [map_mul,Polynomial.eval_mul,hf]
    congr 1
    fin_cases r <;> simp [candidateTripleSubst,contactPolynomial_eval]

theorem candidateFamilyMap_apply (f : Poly3) :
    candidateFamilyMap f=∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,
      if i≠j ∧ j≠k ∧ k≠i then candidateTripleSubst i j k f else 0 := by
  simp only [candidateFamilyMap,LinearMap.sum_apply,LinearMap.zero_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> rfl

theorem L0_eq_distinctPolySum (a : ℝ) (ha : physical a) (f : Poly3) :
    L0 a f=distinctPolySum (X a) f := by
  change (candidateFamilyMap f).eval a=_
  rw [candidateFamilyMap_apply]
  simp only [Polynomial.eval_finsetSum,distinctPolySum,DistinctSum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : i≠j ∧ j≠k ∧ k≠i
  · rw [if_pos h,if_pos h,candidateTripleSubst_eval]
    simp only [polyOnTriples,candidate_gram_entry a ha,if_neg h.1,if_neg h.2.1,if_neg h.2.2.symm]
  · simp [h]

theorem physical_eventually (a : ℝ) (ha : physical a) :
    ∀ᶠ b in nhds a,physical b :=
  isOpen_Ioo.mem_nhds ha

def FamilyFunctionalsContract : Prop := ∀ a : ℝ,physical a → ∀ f : Poly3,
  L0 a f=distinctPolySum (X a) f ∧
    HasDerivAt (fun b => distinctPolySum (X b) f) (L1 a f) a

theorem compatibility_family_functionals : FamilyFunctionalsContract := by
  intro a ha f
  refine ⟨L0_eq_distinctPolySum a ha f,?_⟩
  have hd := (candidateFamilyMap f).hasDerivAt a
  apply hd.congr_of_eventuallyEq
  filter_upwards [physical_eventually a ha] with b hb
  exact (L0_eq_distinctPolySum b hb f).symm

#check compatibility_family_functionals
#print axioms compatibility_family_functionals
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_compatibility.N_scalar_annihilation =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- Vanishing on the actual 21 contact points, including every coordinate order. -/
def ContactVanishes (a : ℝ) (f : Poly3) : Prop :=
  ∀ r σ,MvPolynomial.eval (permutedContact a r σ) f=0

theorem candidateTriangleLabels_mem (i j k : Fin 8) (h : i≠j ∧ j≠k ∧ k≠i) :
    ∃ r,candidateTriangleLabels i j k∈contactLabelOrbit r := by
  have he : ∀ i j k : Fin 8,i≠j ∧ j≠k ∧ k≠i →
      ∃ r,candidateTriangleLabels i j k∈contactLabelOrbit r := by decide
  exact he i j k h

theorem contactVanishes_subst_eval (a : ℝ) (f : Poly3) (hf : ContactVanishes a f)
    (i j k : Fin 8) (h : i≠j ∧ j≠k ∧ k≠i) :
    (candidateTripleSubst i j k f).eval a=0 := by
  obtain ⟨r,hr⟩ := candidateTriangleLabels_mem i j k h
  obtain ⟨σ,hσ,he⟩ := Finset.mem_image.mp hr
  rw [candidateTripleSubst_eval]
  have hv : ![contacts a (candidateContactLabel i j),contacts a (candidateContactLabel i k),
      contacts a (candidateContactLabel j k)]=permutedContact a r σ := by
    funext q
    have hq := congrFun he q
    change contactRepresentative r (σ q)=candidateTriangleLabels i j k q at hq
    simp only [permutedContact,contactTripleEval,Function.comp_apply]
    rw [hq]
    fin_cases q <;> rfl
  rw [hv]
  exact hf r σ

theorem ContactVanishes.rename {a : ℝ} {f : Poly3} (hf : ContactVanishes a f)
    (τ : Equiv.Perm (Fin 3)) : ContactVanishes a (MvPolynomial.rename τ f) := by
  intro r σ
  rw [MvPolynomial.eval_rename]
  change MvPolynomial.eval (permutedContact a r (σ*τ)) f=0
  exact hf r (σ*τ)

theorem candidateFamilyMap_zero_jet (a : ℝ) (f : Poly3)
    (h : ∀ i j k,i≠j ∧ j≠k ∧ k≠i →
      (candidateTripleSubst i j k f).eval a=0 ∧
      (candidateTripleSubst i j k f).derivative.eval a=0) : L0 a f=0 ∧ L1 a f=0 := by
  have hv : (candidateFamilyMap f).eval a=0 := by
    rw [candidateFamilyMap_apply,Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro k hk
    split_ifs with hd
    · exact (h i j k hd).1
    · simp
  have hd : (candidateFamilyMap f).derivative.eval a=0 := by
    rw [candidateFamilyMap_apply]
    simp only [map_sum,Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro k hk
    split_ifs with ht
    · exact (h i j k ht).2
    · simp
  exact ⟨hv,hd⟩

theorem contact_product_zero_jet (a : ℝ) (w f g : Poly3)
    (hf : ContactVanishes a f) (hg : ContactVanishes a g) :
    L0 a (w*f*g)=0 ∧ L1 a (w*f*g)=0 := by
  apply candidateFamilyMap_zero_jet
  intro i j k h
  have hfv := contactVanishes_subst_eval a f hf i j k h
  have hgv := contactVanishes_subst_eval a g hg i j k h
  simp only [map_mul,Polynomial.eval_mul,Polynomial.derivative_mul,Polynomial.eval_add,hfv,hgv,
    mul_zero,zero_mul,add_zero,and_self]

def ScalarAnnihilationContract : Prop := ∀ a : ℝ,physical a →
  ∀ w f g : Poly3,ContactVanishes a f → ContactVanishes a g →
    L0 a (reynolds (w*f*g))=0 ∧ L1 a (reynolds (w*f*g))=0

theorem compatibility_scalar_annihilation : ScalarAnnihilationContract := by
  intro a ha w f g hf hg
  have h (σ : Equiv.Perm (Fin 3)) :
      L0 a (MvPolynomial.rename σ (w*f*g))=0 ∧ L1 a (MvPolynomial.rename σ (w*f*g))=0 := by
    simp only [map_mul]
    exact contact_product_zero_jet a _ _ _ (hf.rename σ) (hg.rename σ)
  constructor
  · simp only [reynolds,LinearMap.smul_apply,LinearMap.sum_apply,AlgHom.toLinearMap_apply,
      map_smul,map_sum]
    simp only [fun σ => (h σ).1,Finset.sum_const_zero,smul_zero]
  · simp only [reynolds,LinearMap.smul_apply,LinearMap.sum_apply,AlgHom.toLinearMap_apply,
      map_smul,map_sum]
    simp only [fun σ => (h σ).2,Finset.sum_const_zero,smul_zero]

#check compatibility_scalar_annihilation
#print axioms compatibility_scalar_annihilation
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_energy_lower.N_summed_certificate =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem centeredPolynomial_distinctSum (Y : Configuration) (H : Polynomial ℝ) (e : ℝ) :
    distinctPolySum Y (centeredPolynomial H e)=12*(polyPairEnergy H Y-e) := by
  unfold distinctPolySum polyOnTriples
  simp only [centeredPolynomial_eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact counting_pair_identity (fun t => H.eval t) e Y

theorem normalizedTarget_distinctSum (s a β : ℝ) (m : Fin 5 → ℕ) (Y : Configuration) :
    distinctPolySum Y (normalizedTarget s a β m)=
      12*β*(polyPairEnergy (hermitePolynomial s a m) Y-Ehat s (X a)) := by
  rw [normalizedTarget,distinctPolySum_C_mul,centeredPolynomial_distinctSum]
  ring

def SummedCertificateContract : Prop := ∀ s a D m,Certificate s a D m →
  ∀ Y : Configuration,IsConfiguration Y →
  ∃ p : MomentPivots (D/2),∃ β : ℝ,∃ W : GramFamily (D/2),
    ValidMomentPivots p ∧ 0<β ∧ (∀ b,(W.val b).PosDef) ∧
      gramPoly a (D/2) p W=normalizedTarget s a β m ∧
      0 ≤ 12*β*(polyPairEnergy (hermitePolynomial s a m) Y-Ehat s (X a))

theorem energy_lower_summed_certificate : SummedCertificateContract := by
  intro s a D m h Y hY
  obtain ⟨p,β,W,hp,hβ,hW,he⟩ := h.witness
  refine ⟨p,β,W,hp,hβ,hW,he,?_⟩
  have hn := moment_pos_nonnegative_pairing a (D/2) p W (fun b => (hW b).posSemidef) Y hY.1
  rwa [he,normalizedTarget_distinctSum] at hn

theorem certificate_hermite_energy_lower {s a : ℝ} {D : ℕ} {m : Fin 5 → ℕ}
    (h : Certificate s a D m) (Y : Configuration) (hY : IsConfiguration Y) :
    Ehat s (X a) ≤ polyPairEnergy (hermitePolynomial s a m) Y := by
  obtain ⟨p,β,W,hp,hβ,hW,he,hn⟩ := energy_lower_summed_certificate s a D m h Y hY
  have hscale : 0<12*β := by positivity
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hscale).mp hn)

#check energy_lower_summed_certificate
#print axioms energy_lower_summed_certificate
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_compatibility.N_target_annihilation =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem candidate_label_pair_sum (g : Fin 4 → ℝ) :
    PairSum (fun i j => g (candidateContactLabel i j))=8*g 0+4*g 1+8*g 2+8*g 3 := by
  classical
  let S : Finset (Fin 8 × Fin 8) := Finset.univ.filter (fun p => p.1<p.2)
  have he := Finset.sum_fiberwise' S (fun p : Fin 8 × Fin 8 => candidateContactLabel p.1 p.2) g
  have hc (r : Fin 4) : S.filter (fun p => candidateContactLabel p.1 p.2=r)=candidatePairLabels r := by
    ext p
    simp only [S,candidatePairLabels,Finset.mem_filter,Finset.mem_univ,true_and]
  have hleft : (∑ r : Fin 4,∑ p ∈ S with candidateContactLabel p.1 p.2=r,g r)=
      8*g 0+4*g 1+8*g 2+8*g 3 := by
    simp only [hc,Finset.sum_const,candidatePairLabels_card,nsmul_eq_mul]
    simp [candidatePairCount,Fin.sum_univ_succ]
    ring
  have hright : (∑ p ∈ S,g (candidateContactLabel p.1 p.2))=
      PairSum (fun i j => g (candidateContactLabel i j)) := by
    simp only [S,Finset.sum_filter,Fintype.sum_prod_type,PairSum]
  rw [hleft,hright] at he
  exact he.symm

theorem candidate_pair_sum (a : ℝ) (ha : physical a) (f : ℝ → ℝ) :
    PairSum (fun i j => f (inner ℝ (X a i) (X a j)))=
      8*f (contacts a 0)+4*f (contacts a 1)+8*f (contacts a 2)+8*f (contacts a 3) := by
  rw [← candidate_label_pair_sum (fun r => f (contacts a r))]
  unfold PairSum
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [candidate_gram_entry a ha,if_neg (ne_of_lt (Finset.mem_filter.mp hj).2)]

def contactSlope : Fin 4 → ℝ := ![1,2,-1-1/Real.sqrt 2,-1+1/Real.sqrt 2]

theorem hasDerivAt_contact (a : ℝ) (r : Fin 4) :
    HasDerivAt (fun b => contacts b r) (contactSlope r) a := by
  fin_cases r
  · exact hasDerivAt_id a
  · convert! ((hasDerivAt_id a).const_mul 2).sub_const 1 using 1 <;> norm_num [contacts,contactSlope]
  · change HasDerivAt (fun b : ℝ => -b+(1-b)/Real.sqrt 2) (-1-1/Real.sqrt 2) a
    convert! (hasDerivAt_id a).neg.add (((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a)).div_const (Real.sqrt 2)) using 1 <;> ring
  · change HasDerivAt (fun b : ℝ => -b-(1-b)/Real.sqrt 2) (-1+1/Real.sqrt 2) a
    convert! (hasDerivAt_id a).neg.sub (((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a)).div_const (Real.sqrt 2)) using 1 <;> ring

theorem hermite_contact_jets (s a : ℝ) (D : ℕ) (m : Fin 5 → ℕ)
    (hs : 0 ≤ s) (ha : physical a) (hm : Profile.Valid D m) (r : Fin 4) :
    (hermitePolynomial s a m).eval (contacts a r)=phi s (contacts a r) ∧
    HasDerivAt (fun t => (hermitePolynomial s a m).eval t) (potentialJet s 1 (contacts a r)) (contacts a r) := by
  have h := (hermite_minorant s a D m hs ha hm).2
  fin_cases r
  · exact h 4 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 1 (by decide)

theorem contact_jet_stationarity (s a : ℝ) :
    8*(potentialJet s 1 (contacts a 0)*contactSlope 0)+
      4*(potentialJet s 1 (contacts a 1)*contactSlope 1)+
      8*(potentialJet s 1 (contacts a 2)*contactSlope 2)+
      8*(potentialJet s 1 (contacts a 3)*contactSlope 3)=F s a/2 := by
  have hq : (Real.sqrt (2 : ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (2 : ℝ)≠0 := by positivity
  have hi : (Real.sqrt (2 : ℝ))⁻¹=Real.sqrt 2/2 := by
    field_simp
    nlinarith
  have hA : 2-2*contacts a 0=dA a := by change 2-2*a=2*(1-a);ring
  have hB : 2-2*contacts a 1=dB a := by change 2-2*(2*a-1)=4*(1-a);ring
  have hC : 2-2*contacts a 2=dC a := by
    change 2-2*(-a+(1-a)/Real.sqrt 2)=2-Real.sqrt 2+(2+Real.sqrt 2)*a
    rw [div_eq_mul_inv,hi]
    ring
  have hD : 2-2*contacts a 3=dD a := by
    change 2-2*(-a-(1-a)/Real.sqrt 2)=2+Real.sqrt 2+(2-Real.sqrt 2)*a
    rw [div_eq_mul_inv,hi]
    ring
  simp only [potentialJet_one,hA,hB,hC,hD]
  change 8*((dA a)^(-1-s/2)*1)+4*((dB a)^(-1-s/2)*2)+
    8*((dC a)^(-1-s/2)*(-1-1/Real.sqrt 2))+
    8*((dD a)^(-1-s/2)*(-1+1/Real.sqrt 2))=F s a/2
  rw [show -1-s/2= -(1+s/2) by ring]
  simp only [F,one_div,hi]
  ring

theorem hermite_candidate_pair_value (s a : ℝ) (D : ℕ) (m : Fin 5 → ℕ)
    (hs : 0 ≤ s) (ha : physical a) (hm : Profile.Valid D m) :
    polyPairEnergy (hermitePolynomial s a m) (X a)=Ehat s (X a) := by
  unfold polyPairEnergy Ehat
  rw [candidate_pair_sum a ha (fun t => (hermitePolynomial s a m).eval t),
    candidate_pair_sum a ha (phi s)]
  simp only [fun r => (hermite_contact_jets s a D m hs ha hm r).1]

theorem hermite_candidate_pair_derivative (s a : ℝ) (D : ℕ) (m : Fin 5 → ℕ)
    (hs : 0 ≤ s) (ha : physical a) (hm : Profile.Valid D m) :
    HasDerivAt (fun b => polyPairEnergy (hermitePolynomial s a m) (X b)) (F s a/2) a := by
  have h (r : Fin 4) := ((hermite_contact_jets s a D m hs ha hm r).2).comp a (hasDerivAt_contact a r)
  have hd := (((h 0).const_mul 8).add ((h 1).const_mul 4)).add ((h 2).const_mul 8) |>.add ((h 3).const_mul 8)
  rw [contact_jet_stationarity] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [physical_eventually a ha] with b hb
  exact candidate_pair_sum b hb (fun t => (hermitePolynomial s a m).eval t)

def TargetAnnihilationContract : Prop := ∀ s a D m,0 ≤ s → physical a → F s a=0 →
  Profile.Valid D m → ∀ β : ℝ,L0 a (normalizedTarget s a β m)=0 ∧ L1 a (normalizedTarget s a β m)=0

theorem compatibility_target_annihilation : TargetAnnihilationContract := by
  intro s a D m hs ha hF hm β
  have hv := hermite_candidate_pair_value s a D m hs ha hm
  have hd := hermite_candidate_pair_derivative s a D m hs ha hm
  constructor
  · rw [L0_eq_distinctPolySum a ha,normalizedTarget_distinctSum,hv,sub_self,mul_zero]
  · have ht : HasDerivAt (fun b => distinctPolySum (X b) (normalizedTarget s a β m))
        (12*β*(F s a/2)) a := by
      convert! (hd.sub_const (Ehat s (X a))).const_mul (12*β) using 1
      funext b
      exact normalizedTarget_distinctSum s a β m (X b)
    have he := (compatibility_family_functionals a ha (normalizedTarget s a β m)).2.unique ht
    rw [hF] at he
    simpa using he

#check compatibility_target_annihilation
#print axioms compatibility_target_annihilation
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_compatibility.N_low_values =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem finite_sum_fin8 {R : Type*} [AddCommMonoid R] (f : Fin 8 → R) :
    (∑ i,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

/-- The finite contact label enumeration, with arbitrary values for all four labels. -/
theorem candidate_labels_sigma_square {R : Type*} [CommRing R] (c : Fin 4 → R) :
    (∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,
      if i≠j ∧ j≠k ∧ k≠i then
        (c (candidateContactLabel i j)+c (candidateContactLabel i k)+c (candidateContactLabel j k))^2 else 0)=
      48*(2*c 0+c 1)^2+48*(c 0+2*c 2)^2+48*(c 0+2*c 3)^2+
        96*(c 0+c 2+c 3)^2+96*(c 1+c 2+c 3)^2 := by
  have hr (i : Fin 8) : (∑ j : Fin 8,∑ k : Fin 8,
      if i≠j ∧ j≠k ∧ k≠i then
        (c (candidateContactLabel i j)+c (candidateContactLabel i k)+c (candidateContactLabel j k))^2 else 0)=
      6*(2*c 0+c 1)^2+6*(c 0+2*c 2)^2+6*(c 0+2*c 3)^2+
        12*(c 0+c 2+c 3)^2+12*(c 1+c 2+c 3)^2 := by
    fin_cases i <;> simp only [(show (⟨0,by decide⟩ : Fin 8)=0 from rfl),
      (show (⟨1,by decide⟩ : Fin 8)=1 from rfl),
      (show (⟨2,by decide⟩ : Fin 8)=2 from rfl),
      (show (⟨3,by decide⟩ : Fin 8)=3 from rfl),
      (show (⟨4,by decide⟩ : Fin 8)=4 from rfl),
      (show (⟨5,by decide⟩ : Fin 8)=5 from rfl),
      (show (⟨6,by decide⟩ : Fin 8)=6 from rfl),
      (show (⟨7,by decide⟩ : Fin 8)=7 from rfl),
      finite_sum_fin8,
      (show candidateContactLabel 0 0=0 from by decide),
      (show candidateContactLabel 0 1=0 from by decide),
      (show (¬(0 : Fin 8)=1) from by decide),
      (show candidateContactLabel 0 2=1 from by decide),
      (show (¬(0 : Fin 8)=2) from by decide),
      (show candidateContactLabel 0 3=0 from by decide),
      (show (¬(0 : Fin 8)=3) from by decide),
      (show candidateContactLabel 0 4=2 from by decide),
      (show (¬(0 : Fin 8)=4) from by decide),
      (show candidateContactLabel 0 5=3 from by decide),
      (show (¬(0 : Fin 8)=5) from by decide),
      (show candidateContactLabel 0 6=3 from by decide),
      (show (¬(0 : Fin 8)=6) from by decide),
      (show candidateContactLabel 0 7=2 from by decide),
      (show (¬(0 : Fin 8)=7) from by decide),
      (show candidateContactLabel 1 0=0 from by decide),
      (show (¬(1 : Fin 8)=0) from by decide),
      (show candidateContactLabel 1 1=0 from by decide),
      (show candidateContactLabel 1 2=0 from by decide),
      (show (¬(1 : Fin 8)=2) from by decide),
      (show candidateContactLabel 1 3=1 from by decide),
      (show (¬(1 : Fin 8)=3) from by decide),
      (show candidateContactLabel 1 4=2 from by decide),
      (show (¬(1 : Fin 8)=4) from by decide),
      (show candidateContactLabel 1 5=2 from by decide),
      (show (¬(1 : Fin 8)=5) from by decide),
      (show candidateContactLabel 1 6=3 from by decide),
      (show (¬(1 : Fin 8)=6) from by decide),
      (show candidateContactLabel 1 7=3 from by decide),
      (show (¬(1 : Fin 8)=7) from by decide),
      (show candidateContactLabel 2 0=1 from by decide),
      (show (¬(2 : Fin 8)=0) from by decide),
      (show candidateContactLabel 2 1=0 from by decide),
      (show (¬(2 : Fin 8)=1) from by decide),
      (show candidateContactLabel 2 2=0 from by decide),
      (show candidateContactLabel 2 3=0 from by decide),
      (show (¬(2 : Fin 8)=3) from by decide),
      (show candidateContactLabel 2 4=3 from by decide),
      (show (¬(2 : Fin 8)=4) from by decide),
      (show candidateContactLabel 2 5=2 from by decide),
      (show (¬(2 : Fin 8)=5) from by decide),
      (show candidateContactLabel 2 6=2 from by decide),
      (show (¬(2 : Fin 8)=6) from by decide),
      (show candidateContactLabel 2 7=3 from by decide),
      (show (¬(2 : Fin 8)=7) from by decide),
      (show candidateContactLabel 3 0=0 from by decide),
      (show (¬(3 : Fin 8)=0) from by decide),
      (show candidateContactLabel 3 1=1 from by decide),
      (show (¬(3 : Fin 8)=1) from by decide),
      (show candidateContactLabel 3 2=0 from by decide),
      (show (¬(3 : Fin 8)=2) from by decide),
      (show candidateContactLabel 3 3=0 from by decide),
      (show candidateContactLabel 3 4=3 from by decide),
      (show (¬(3 : Fin 8)=4) from by decide),
      (show candidateContactLabel 3 5=3 from by decide),
      (show (¬(3 : Fin 8)=5) from by decide),
      (show candidateContactLabel 3 6=2 from by decide),
      (show (¬(3 : Fin 8)=6) from by decide),
      (show candidateContactLabel 3 7=2 from by decide),
      (show (¬(3 : Fin 8)=7) from by decide),
      (show candidateContactLabel 4 0=2 from by decide),
      (show (¬(4 : Fin 8)=0) from by decide),
      (show candidateContactLabel 4 1=2 from by decide),
      (show (¬(4 : Fin 8)=1) from by decide),
      (show candidateContactLabel 4 2=3 from by decide),
      (show (¬(4 : Fin 8)=2) from by decide),
      (show candidateContactLabel 4 3=3 from by decide),
      (show (¬(4 : Fin 8)=3) from by decide),
      (show candidateContactLabel 4 4=0 from by decide),
      (show candidateContactLabel 4 5=0 from by decide),
      (show (¬(4 : Fin 8)=5) from by decide),
      (show candidateContactLabel 4 6=1 from by decide),
      (show (¬(4 : Fin 8)=6) from by decide),
      (show candidateContactLabel 4 7=0 from by decide),
      (show (¬(4 : Fin 8)=7) from by decide),
      (show candidateContactLabel 5 0=3 from by decide),
      (show (¬(5 : Fin 8)=0) from by decide),
      (show candidateContactLabel 5 1=2 from by decide),
      (show (¬(5 : Fin 8)=1) from by decide),
      (show candidateContactLabel 5 2=2 from by decide),
      (show (¬(5 : Fin 8)=2) from by decide),
      (show candidateContactLabel 5 3=3 from by decide),
      (show (¬(5 : Fin 8)=3) from by decide),
      (show candidateContactLabel 5 4=0 from by decide),
      (show (¬(5 : Fin 8)=4) from by decide),
      (show candidateContactLabel 5 5=0 from by decide),
      (show candidateContactLabel 5 6=0 from by decide),
      (show (¬(5 : Fin 8)=6) from by decide),
      (show candidateContactLabel 5 7=1 from by decide),
      (show (¬(5 : Fin 8)=7) from by decide),
      (show candidateContactLabel 6 0=3 from by decide),
      (show (¬(6 : Fin 8)=0) from by decide),
      (show candidateContactLabel 6 1=3 from by decide),
      (show (¬(6 : Fin 8)=1) from by decide),
      (show candidateContactLabel 6 2=2 from by decide),
      (show (¬(6 : Fin 8)=2) from by decide),
      (show candidateContactLabel 6 3=2 from by decide),
      (show (¬(6 : Fin 8)=3) from by decide),
      (show candidateContactLabel 6 4=1 from by decide),
      (show (¬(6 : Fin 8)=4) from by decide),
      (show candidateContactLabel 6 5=0 from by decide),
      (show (¬(6 : Fin 8)=5) from by decide),
      (show candidateContactLabel 6 6=0 from by decide),
      (show candidateContactLabel 6 7=0 from by decide),
      (show (¬(6 : Fin 8)=7) from by decide),
      (show candidateContactLabel 7 0=2 from by decide),
      (show (¬(7 : Fin 8)=0) from by decide),
      (show candidateContactLabel 7 1=3 from by decide),
      (show (¬(7 : Fin 8)=1) from by decide),
      (show candidateContactLabel 7 2=3 from by decide),
      (show (¬(7 : Fin 8)=2) from by decide),
      (show candidateContactLabel 7 3=2 from by decide),
      (show (¬(7 : Fin 8)=3) from by decide),
      (show candidateContactLabel 7 4=0 from by decide),
      (show (¬(7 : Fin 8)=4) from by decide),
      (show candidateContactLabel 7 5=1 from by decide),
      (show (¬(7 : Fin 8)=5) from by decide),
      (show candidateContactLabel 7 6=0 from by decide),
      (show (¬(7 : Fin 8)=6) from by decide),
      (show candidateContactLabel 7 7=0 from by decide),
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,and_false,false_and,true_and,ite_true,ite_false,add_zero,zero_add] <;> ring
  simp_rw [hr]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The finite contact label enumeration, with arbitrary values for all four labels. -/
theorem candidate_labels_coordinate_sum {R : Type*} [CommRing R] (c : Fin 4 → R) :
    (∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,
      if i≠j ∧ j≠k ∧ k≠i then
        (c (candidateContactLabel i j)+c (candidateContactLabel i k)+c (candidateContactLabel j k)) else 0)=
      288*c 0+144*c 1+288*c 2+288*c 3 := by
  have hr (i : Fin 8) : (∑ j : Fin 8,∑ k : Fin 8,
      if i≠j ∧ j≠k ∧ k≠i then
        (c (candidateContactLabel i j)+c (candidateContactLabel i k)+c (candidateContactLabel j k)) else 0)=
      36*c 0+18*c 1+36*c 2+36*c 3 := by
    fin_cases i <;> simp only [(show (⟨0,by decide⟩ : Fin 8)=0 from rfl),
      (show (⟨1,by decide⟩ : Fin 8)=1 from rfl),
      (show (⟨2,by decide⟩ : Fin 8)=2 from rfl),
      (show (⟨3,by decide⟩ : Fin 8)=3 from rfl),
      (show (⟨4,by decide⟩ : Fin 8)=4 from rfl),
      (show (⟨5,by decide⟩ : Fin 8)=5 from rfl),
      (show (⟨6,by decide⟩ : Fin 8)=6 from rfl),
      (show (⟨7,by decide⟩ : Fin 8)=7 from rfl),
      finite_sum_fin8,
      (show candidateContactLabel 0 0=0 from by decide),
      (show candidateContactLabel 0 1=0 from by decide),
      (show (¬(0 : Fin 8)=1) from by decide),
      (show candidateContactLabel 0 2=1 from by decide),
      (show (¬(0 : Fin 8)=2) from by decide),
      (show candidateContactLabel 0 3=0 from by decide),
      (show (¬(0 : Fin 8)=3) from by decide),
      (show candidateContactLabel 0 4=2 from by decide),
      (show (¬(0 : Fin 8)=4) from by decide),
      (show candidateContactLabel 0 5=3 from by decide),
      (show (¬(0 : Fin 8)=5) from by decide),
      (show candidateContactLabel 0 6=3 from by decide),
      (show (¬(0 : Fin 8)=6) from by decide),
      (show candidateContactLabel 0 7=2 from by decide),
      (show (¬(0 : Fin 8)=7) from by decide),
      (show candidateContactLabel 1 0=0 from by decide),
      (show (¬(1 : Fin 8)=0) from by decide),
      (show candidateContactLabel 1 1=0 from by decide),
      (show candidateContactLabel 1 2=0 from by decide),
      (show (¬(1 : Fin 8)=2) from by decide),
      (show candidateContactLabel 1 3=1 from by decide),
      (show (¬(1 : Fin 8)=3) from by decide),
      (show candidateContactLabel 1 4=2 from by decide),
      (show (¬(1 : Fin 8)=4) from by decide),
      (show candidateContactLabel 1 5=2 from by decide),
      (show (¬(1 : Fin 8)=5) from by decide),
      (show candidateContactLabel 1 6=3 from by decide),
      (show (¬(1 : Fin 8)=6) from by decide),
      (show candidateContactLabel 1 7=3 from by decide),
      (show (¬(1 : Fin 8)=7) from by decide),
      (show candidateContactLabel 2 0=1 from by decide),
      (show (¬(2 : Fin 8)=0) from by decide),
      (show candidateContactLabel 2 1=0 from by decide),
      (show (¬(2 : Fin 8)=1) from by decide),
      (show candidateContactLabel 2 2=0 from by decide),
      (show candidateContactLabel 2 3=0 from by decide),
      (show (¬(2 : Fin 8)=3) from by decide),
      (show candidateContactLabel 2 4=3 from by decide),
      (show (¬(2 : Fin 8)=4) from by decide),
      (show candidateContactLabel 2 5=2 from by decide),
      (show (¬(2 : Fin 8)=5) from by decide),
      (show candidateContactLabel 2 6=2 from by decide),
      (show (¬(2 : Fin 8)=6) from by decide),
      (show candidateContactLabel 2 7=3 from by decide),
      (show (¬(2 : Fin 8)=7) from by decide),
      (show candidateContactLabel 3 0=0 from by decide),
      (show (¬(3 : Fin 8)=0) from by decide),
      (show candidateContactLabel 3 1=1 from by decide),
      (show (¬(3 : Fin 8)=1) from by decide),
      (show candidateContactLabel 3 2=0 from by decide),
      (show (¬(3 : Fin 8)=2) from by decide),
      (show candidateContactLabel 3 3=0 from by decide),
      (show candidateContactLabel 3 4=3 from by decide),
      (show (¬(3 : Fin 8)=4) from by decide),
      (show candidateContactLabel 3 5=3 from by decide),
      (show (¬(3 : Fin 8)=5) from by decide),
      (show candidateContactLabel 3 6=2 from by decide),
      (show (¬(3 : Fin 8)=6) from by decide),
      (show candidateContactLabel 3 7=2 from by decide),
      (show (¬(3 : Fin 8)=7) from by decide),
      (show candidateContactLabel 4 0=2 from by decide),
      (show (¬(4 : Fin 8)=0) from by decide),
      (show candidateContactLabel 4 1=2 from by decide),
      (show (¬(4 : Fin 8)=1) from by decide),
      (show candidateContactLabel 4 2=3 from by decide),
      (show (¬(4 : Fin 8)=2) from by decide),
      (show candidateContactLabel 4 3=3 from by decide),
      (show (¬(4 : Fin 8)=3) from by decide),
      (show candidateContactLabel 4 4=0 from by decide),
      (show candidateContactLabel 4 5=0 from by decide),
      (show (¬(4 : Fin 8)=5) from by decide),
      (show candidateContactLabel 4 6=1 from by decide),
      (show (¬(4 : Fin 8)=6) from by decide),
      (show candidateContactLabel 4 7=0 from by decide),
      (show (¬(4 : Fin 8)=7) from by decide),
      (show candidateContactLabel 5 0=3 from by decide),
      (show (¬(5 : Fin 8)=0) from by decide),
      (show candidateContactLabel 5 1=2 from by decide),
      (show (¬(5 : Fin 8)=1) from by decide),
      (show candidateContactLabel 5 2=2 from by decide),
      (show (¬(5 : Fin 8)=2) from by decide),
      (show candidateContactLabel 5 3=3 from by decide),
      (show (¬(5 : Fin 8)=3) from by decide),
      (show candidateContactLabel 5 4=0 from by decide),
      (show (¬(5 : Fin 8)=4) from by decide),
      (show candidateContactLabel 5 5=0 from by decide),
      (show candidateContactLabel 5 6=0 from by decide),
      (show (¬(5 : Fin 8)=6) from by decide),
      (show candidateContactLabel 5 7=1 from by decide),
      (show (¬(5 : Fin 8)=7) from by decide),
      (show candidateContactLabel 6 0=3 from by decide),
      (show (¬(6 : Fin 8)=0) from by decide),
      (show candidateContactLabel 6 1=3 from by decide),
      (show (¬(6 : Fin 8)=1) from by decide),
      (show candidateContactLabel 6 2=2 from by decide),
      (show (¬(6 : Fin 8)=2) from by decide),
      (show candidateContactLabel 6 3=2 from by decide),
      (show (¬(6 : Fin 8)=3) from by decide),
      (show candidateContactLabel 6 4=1 from by decide),
      (show (¬(6 : Fin 8)=4) from by decide),
      (show candidateContactLabel 6 5=0 from by decide),
      (show (¬(6 : Fin 8)=5) from by decide),
      (show candidateContactLabel 6 6=0 from by decide),
      (show candidateContactLabel 6 7=0 from by decide),
      (show (¬(6 : Fin 8)=7) from by decide),
      (show candidateContactLabel 7 0=2 from by decide),
      (show (¬(7 : Fin 8)=0) from by decide),
      (show candidateContactLabel 7 1=3 from by decide),
      (show (¬(7 : Fin 8)=1) from by decide),
      (show candidateContactLabel 7 2=3 from by decide),
      (show (¬(7 : Fin 8)=2) from by decide),
      (show candidateContactLabel 7 3=2 from by decide),
      (show (¬(7 : Fin 8)=3) from by decide),
      (show candidateContactLabel 7 4=0 from by decide),
      (show (¬(7 : Fin 8)=4) from by decide),
      (show candidateContactLabel 7 5=1 from by decide),
      (show (¬(7 : Fin 8)=5) from by decide),
      (show candidateContactLabel 7 6=0 from by decide),
      (show (¬(7 : Fin 8)=6) from by decide),
      (show candidateContactLabel 7 7=0 from by decide),
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,and_false,false_and,true_and,ite_true,ite_false,add_zero,zero_add] <;> ring
  simp_rw [hr]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem candidateFamilyMap_one : candidateFamilyMap (1 : Poly3)=336 := by
  rw [candidateFamilyMap_apply]
  simp only [map_one]
  have h : (∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,
      if i≠j ∧ j≠k ∧ k≠i then (1 : ℕ) else 0)=336 := by decide
  exact_mod_cast h

theorem candidateFamilyMap_sigma_square :
    candidateFamilyMap (sigma^2)=1152*Polynomial.X^2-768*Polynomial.X+336 := by
  rw [candidateFamilyMap_apply]
  have ht (i j k : Fin 8) : candidateTripleSubst i j k (sigma^2)=
      (contactPolynomial (candidateContactLabel i j)+contactPolynomial (candidateContactLabel i k)+
        contactPolynomial (candidateContactLabel j k))^2 := by simp [candidateTripleSubst,sigma]
  simp_rw [ht]
  rw [candidate_labels_sigma_square]
  simp only [contactPolynomial,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_neg,Polynomial.eval_one]
  have hq : (1/Real.sqrt 2)^2=(1/2 : ℝ) := by norm_num [div_pow,Real.sq_sqrt]
  linear_combination (384*x^2-768*x+384)*hq

def coordinateSquareSum : Poly3 :=
  (MvPolynomial.X 0)^2+(MvPolynomial.X 1)^2+(MvPolynomial.X 2)^2

theorem candidateFamilyMap_coordinate_square :
    candidateFamilyMap coordinateSquareSum=1728*Polynomial.X^2-1152*Polynomial.X+432 := by
  rw [candidateFamilyMap_apply]
  have ht (i j k : Fin 8) : candidateTripleSubst i j k coordinateSquareSum=
      (contactPolynomial (candidateContactLabel i j))^2+(contactPolynomial (candidateContactLabel i k))^2+
        (contactPolynomial (candidateContactLabel j k))^2 := by
    simp [candidateTripleSubst,coordinateSquareSum]
  simp_rw [ht]
  rw [candidate_labels_coordinate_sum (fun r => (contactPolynomial r)^2)]
  apply Polynomial.funext
  intro x
  simp only [contactPolynomial,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_neg,Polynomial.eval_one]
  have hq : (1/Real.sqrt 2)^2=(1/2 : ℝ) := by norm_num [div_pow,Real.sq_sqrt]
  linear_combination (576*(1-x)^2)*hq

def LowValuesContract : Prop := ∀ a : ℝ,physical a →
  ell0 a 1=56 ∧ ell1 a 1=0 ∧
  ell0 a (sigma^2)=192*a^2-128*a+56 ∧ ell1 a (sigma^2)=128*(3*a-1) ∧
  ell1 a (sigma^2)≠0 ∧
  L1 a ((MvPolynomial.X 0)^2+(MvPolynomial.X 1)^2+(MvPolynomial.X 2)^2)=1152*(3*a-1)

theorem low_L0_one (a : ℝ) : L0 a 1=336 := by simp [L0,candidateFamilyMap_one]
theorem low_L1_one (a : ℝ) : L1 a 1=0 := by simp [L1,candidateFamilyMap_one]
theorem low_L0_sigma_square (a : ℝ) : L0 a (sigma^2)=1152*a^2-768*a+336 := by
  simp [L0,candidateFamilyMap_sigma_square]
theorem low_L1_sigma_square (a : ℝ) : L1 a (sigma^2)=768*(3*a-1) := by
  simp [L1,candidateFamilyMap_sigma_square]
  ring
theorem low_L1_coordinate_square (a : ℝ) : L1 a coordinateSquareSum=1152*(3*a-1) := by
  simp [L1,candidateFamilyMap_coordinate_square]
  ring

theorem compatibility_low_values : LowValuesContract := by
  intro a ha
  have hne : 128*(3*a-1)≠0 := by nlinarith [ha.2]
  have he0 : ell0 a 1=56 := by simp [ell0,low_L0_one];norm_num
  have he1 : ell1 a 1=0 := by simp [ell1,low_L1_one]
  have hes0 : ell0 a (sigma^2)=192*a^2-128*a+56 := by
    simp only [ell0,LinearMap.smul_apply,smul_eq_mul,low_L0_sigma_square]
    ring
  have hes1 : ell1 a (sigma^2)=128*(3*a-1) := by
    simp only [ell1,LinearMap.smul_apply,smul_eq_mul,low_L1_sigma_square]
    ring
  exact ⟨he0,he1,hes0,hes1,hes1 ▸ hne,low_L1_coordinate_square a⟩

#check compatibility_low_values
#print axioms compatibility_low_values
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_energy_lower.N_energy_bound =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def EnergyLowerContract : Prop := ∀ s a D m,Certificate s a D m →
  ∀ Y : Configuration,IsConfiguration Y → E s (X a) ≤ E s Y

theorem hermite_pair_energy_le {s a : ℝ} {D : ℕ} {m : Fin 5 → ℕ}
    (h : Certificate s a D m) (Y : Configuration) (hY : IsConfiguration Y) :
    polyPairEnergy (hermitePolynomial s a m) Y ≤ Ehat s Y := by
  unfold polyPairEnergy Ehat PairSum
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have hij : i≠j := ne_of_lt (Finset.mem_filter.mp hj).2
  have hne : Y i≠Y j := fun he => hij (hY.2 he)
  have hd := (geometry_distance_domain (Y i) (Y j) (hY.1 i) (hY.1 j) hne).1
  exact (hermite_minorant s a D m h.s_nonneg h.physical_a h.profile_valid).1 _ hd.1 hd.2 |>.1

theorem energy_eq_iff_normalized (s : ℝ) (hs : 0 ≤ s) (Y Z : Configuration)
    (hY : IsConfiguration Y) (hZ : IsConfiguration Z) :
    E s Y=E s Z ↔ Ehat s Y=Ehat s Z := by
  by_cases hs0 : s=0
  · rw [(geometry_energy_normalization s hs Y hY).1 hs0,
      (geometry_energy_normalization s hs Z hZ).1 hs0]
  · have hsp : 0<s := lt_of_le_of_ne hs (Ne.symm hs0)
    rw [(geometry_energy_normalization s hs Y hY).2 hsp,
      (geometry_energy_normalization s hs Z hZ).2 hsp]
    constructor <;> intro he <;> nlinarith

theorem energy_lower_energy_bound : EnergyLowerContract := by
  intro s a D m h Y hY
  have hX := candidate_is_configuration a (physical_mem_Ioo a h.physical_a)
  have hn := le_trans (certificate_hermite_energy_lower h Y hY) (hermite_pair_energy_le h Y hY)
  by_cases hs0 : s=0
  · rwa [(geometry_energy_normalization s h.s_nonneg (X a) hX).1 hs0,
      (geometry_energy_normalization s h.s_nonneg Y hY).1 hs0]
  · have hsp : 0<s := lt_of_le_of_ne h.s_nonneg (Ne.symm hs0)
    rw [(geometry_energy_normalization s h.s_nonneg (X a) hX).2 hsp,
      (geometry_energy_normalization s h.s_nonneg Y hY).2 hsp]
    nlinarith

#check energy_lower_energy_bound
#print axioms energy_lower_energy_bound
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_energy_lower.N_equality_zeros =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def hermiteGap (s a : ℝ) (m : Fin 5 → ℕ) (Y : Configuration) (i j : Fin 8) : ℝ :=
  phi s (inner ℝ (Y i) (Y j))-(hermitePolynomial s a m).eval (inner ℝ (Y i) (Y j))

theorem hermiteGap_nonneg {s a : ℝ} {D : ℕ} {m : Fin 5 → ℕ}
    (h : Certificate s a D m) (Y : Configuration) (hY : IsConfiguration Y)
    (i j : Fin 8) (hij : i≠j) : 0 ≤ hermiteGap s a m Y i j := by
  have hne : Y i≠Y j := fun he => hij (hY.2 he)
  have hd := (geometry_distance_domain (Y i) (Y j) (hY.1 i) (hY.1 j) hne).1
  exact sub_nonneg.mpr ((hermite_minorant s a D m h.s_nonneg h.physical_a h.profile_valid).1 _ hd.1 hd.2).1

theorem hermiteGap_sum (s a : ℝ) (m : Fin 5 → ℕ) (Y : Configuration) :
    PairSum (hermiteGap s a m Y)=Ehat s Y-polyPairEnergy (hermitePolynomial s a m) Y := by
  simp [PairSum,hermiteGap,Ehat,polyPairEnergy,Finset.sum_sub_distrib]

theorem equality_hermite_energy {s a : ℝ} {D : ℕ} {m : Fin 5 → ℕ}
    (h : Certificate s a D m) (Y : Configuration) (hY : IsConfiguration Y)
    (he : E s Y=E s (X a)) :
    Ehat s Y=Ehat s (X a) ∧ polyPairEnergy (hermitePolynomial s a m) Y=Ehat s (X a) := by
  have hX := candidate_is_configuration a (physical_mem_Ioo a h.physical_a)
  have hn := (energy_eq_iff_normalized s h.s_nonneg Y (X a) hY hX).mp he
  exact ⟨hn,le_antisymm ((hermite_pair_energy_le h Y hY).trans hn.le)
    (certificate_hermite_energy_lower h Y hY)⟩

theorem equality_pair_gaps_zero {s a : ℝ} {D : ℕ} {m : Fin 5 → ℕ}
    (h : Certificate s a D m) (Y : Configuration) (hY : IsConfiguration Y)
    (he : E s Y=E s (X a)) : ∀ i j,i≠j → hermiteGap s a m Y i j=0 := by
  obtain ⟨hn,hH⟩ := equality_hermite_energy h Y hY he
  have hsum : PairSum (hermiteGap s a m Y)=0 := by rw [hermiteGap_sum,hn,hH,sub_self]
  have hinner (i : Fin 8) : 0 ≤ ∑ j : Fin 8 with i<j,hermiteGap s a m Y i j := by
    apply Finset.sum_nonneg
    intro j hj
    exact hermiteGap_nonneg h Y hY i j (ne_of_lt (Finset.mem_filter.mp hj).2)
  have hpos (i j : Fin 8) (hij : i<j) : hermiteGap s a m Y i j=0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hinner i)).mp hsum i (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
      hermiteGap_nonneg h Y hY i j (ne_of_lt (Finset.mem_filter.mp hj).2))).mp hi j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hpos i j hlt
  · simpa only [hermiteGap,real_inner_comm (Y j) (Y i)] using hpos j i hgt

theorem equality_block_pairing_zero {s a : ℝ} {D : ℕ} {m : Fin 5 → ℕ}
    (h : Certificate s a D m) (Y : Configuration) (hY : IsConfiguration Y)
    (he : E s Y=E s (X a)) (p : MomentPivots (D/2)) (β : ℝ) (W : GramFamily (D/2))
    (hW : ∀ b,(W.val b).PosDef) (hpoly : gramPoly a (D/2) p W=normalizedTarget s a β m)
    (b : GramBlock (D/2)) : gramMatrixPairing (W.val b) (gramBlockMoment Y a (D/2) p b)=0 := by
  have hH := (equality_hermite_energy h Y hY he).2
  have hz : distinctPolySum Y (gramPoly a (D/2) p W)=0 := by
    rw [hpoly,normalizedTarget_distinctSum,hH,sub_self,mul_zero]
  rw [distinct_gramPoly_pairing] at hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun b hb =>
    gramMatrixPairing_nonneg _ _ (hW b).posSemidef
      (moment_pos_weighted_outer_products Y hY.1 a (D/2) p b))).mp hz b (Finset.mem_univ _)












def EqualityZerosContract : Prop := ∀ s a D m,∀ h : Certificate s a D m,
  ∀ Y : Configuration,IsConfiguration Y → E s Y=E s (X a) →
  (∀ i j,i≠j → hermiteGap s a m Y i j=0) ∧
  (∀ p : MomentPivots (D/2),∀ β : ℝ,∀ W : GramFamily (D/2),
    (∀ b,(W.val b).PosDef) → gramPoly a (D/2) p W=normalizedTarget s a β m →
    ∀ b,gramMatrixPairing (W.val b) (gramBlockMoment Y a (D/2) p b)=0 ∧
      ∀ N (w : Fin N → ℝ) (v : Fin N → Fin (gramBlockDimension (D/2) b) → ℝ),
        (∀ t,0 ≤ w t) → gramBlockMoment Y a (D/2) p b=∑ t,w t • Matrix.vecMulVec (v t) (v t) →
        ∀ t,w t*dotProduct (v t) ((W.val b).mulVec (v t))=0)










end Blueprint.Thomson.Finite
end
end
