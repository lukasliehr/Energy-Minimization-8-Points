import AllS.Units.N_GI.N_cube_k4_noE.All

/-! Amalgamation (`tools/pilot/merge.py`) of 3 modules, in this order:
  AllS.Units.N_FI.N_hermite.N_omega_sign
  AllS.Units.N_FI.N_hermite.N_remainder
  AllS.Units.N_FI.N_hermite.N_minorant_equality
-/

-- ===================== AllS.Units.N_FI.N_hermite.N_omega_sign =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def hermiteOmega (a : ℝ) (m : Fin 5 → ℕ) : Polynomial ℝ :=
  ∏ i, (Polynomial.X-Polynomial.C (canonicalNodes a i))^(m i)

theorem hermiteOmega_monic (a : ℝ) (m : Fin 5 → ℕ) : (hermiteOmega a m).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro i hi
  exact (Polynomial.monic_X_sub_C _).pow _

theorem hermiteOmega_degree (a : ℝ) (m : Fin 5 → ℕ) :
    (hermiteOmega a m).degree = (∑ i, m i : ℕ) := by
  rw [hermiteOmega, Polynomial.degree_prod_of_monic]
  · simp [Polynomial.degree_pow]
  · intro i hi
    exact (Polynomial.monic_X_sub_C _).pow _

theorem monic_top_polynomial_jet (P : Polynomial ℝ) (N : ℕ)
    (hP : P.Monic) (hN : P.degree=N) (x : ℝ) : polynomialJets P N x = N.factorial := by
  have hn : P.natDegree=N := Polynomial.natDegree_eq_of_degree_eq_some hN
  have he : (Polynomial.derivative^[N]) P = Polynomial.C (N.factorial : ℝ) := by
    ext k
    rw [Polynomial.coeff_iterate_derivative]
    by_cases hk : k=0
    · subst k
      have hc : P.coeff N=1 := hn ▸ hP.coeff_natDegree
      simp [hc, Nat.descFactorial_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [hk]
  simp [polynomialJets,he]

theorem hermiteOmega_jet_top (a : ℝ) (m : Fin 5 → ℕ) (t : ℝ) :
    polynomialJets (hermiteOmega a m) (∑ i, m i) t = (∑ i, m i).factorial :=
  monic_top_polynomial_jet _ _ (hermiteOmega_monic a m) (hermiteOmega_degree a m) t

theorem hermiteOmega_jets_zero (a : ℝ) (m : Fin 5 → ℕ) (i : Fin 5) (k : ℕ)
    (hk : k < m i) : polynomialJets (hermiteOmega a m) k (canonicalNodes a i)=0 := by
  classical
  have hd : (Polynomial.X-Polynomial.C (canonicalNodes a i))^(m i) ∣ hermiteOmega a m :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨Q,hQ⟩ := hd
  rw [hQ]
  exact power_jet_zero _ _ _ _ hk

theorem hermite_omega_sign (a t : ℝ) (D : ℕ) (m : Fin 5 → ℕ)
    (ha : physical a) (hm : Profile.Valid D m) (ht : -1 ≤ t ∧ t < 1)
    (hne : ∀ i, 0 < m i → t ≠ canonicalNodes a i) :
    0 < (hermiteOmega a m).eval t ∧
    (hermiteOmega a m).degree = (∑ i, m i : ℕ) ∧
    polynomialJets (hermiteOmega a m) (∑ i, m i) t = (∑ i, m i).factorial := by
  refine ⟨?_,hermiteOmega_degree a m,hermiteOmega_jet_top a m t⟩
  simp only [hermiteOmega,Polynomial.eval_prod,Polynomial.eval_pow,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  apply Finset.prod_pos
  intro i hi
  by_cases hi0 : i=0
  · subst i
    by_cases hm0 : m 0=0
    · simp [hm0]
    · apply pow_pos
      have hh := hne 0 (Nat.pos_of_ne_zero hm0)
      change t ≠ -1 at hh
      change 0 < t-(-1)
      exact sub_pos.mpr (lt_of_le_of_ne ht.1 hh.symm)
  · exact (hm.2 i hi0).2.pow_pos (sub_ne_zero.mpr (hne i (hm.2 i hi0).1))

#check hermite_omega_sign
#print axioms hermite_omega_sign
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_hermite.N_remainder =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def hermiteNodeMultiset (a : ℝ) (m : Fin 5 → ℕ) : Multiset ℝ :=
  ∑ i, Multiset.replicate (m i) (canonicalNodes a i)

theorem hermiteNodeMultiset_card (a : ℝ) (m : Fin 5 → ℕ) :
    (hermiteNodeMultiset a m).card = ∑ i, m i := by
  simp [hermiteNodeMultiset,Multiset.card_sum]

theorem hermiteNodeMultiset_mem (a x : ℝ) (m : Fin 5 → ℕ) :
    x ∈ hermiteNodeMultiset a m ↔ ∃ i, 0 < m i ∧ x=canonicalNodes a i := by
  simp [hermiteNodeMultiset,Multiset.mem_sum,Multiset.mem_replicate,Nat.pos_iff_ne_zero]

theorem hermiteNodeMultiset_count (a x : ℝ) (m : Fin 5 → ℕ) :
    (hermiteNodeMultiset a m).count x = ∑ i, if canonicalNodes a i=x then m i else 0 := by
  classical
  change Multiset.count x ((Finset.univ.val.map
    (fun i => Multiset.replicate (m i) (canonicalNodes a i))).sum) = _
  rw [Multiset.count_sum]
  simp only [Multiset.count_replicate]
  rfl

theorem hermiteNodeMultiset_count_node (a : ℝ) (m : Fin 5 → ℕ) (ha : physical a)
    (i : Fin 5) : (hermiteNodeMultiset a m).count (canonicalNodes a i)=m i := by
  classical
  rw [hermiteNodeMultiset_count]
  simp only [(canonicalNodes_strictMono a ha).injective.eq_iff]
  simp

theorem polynomialJets_hasDerivAt (P : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (polynomialJets P k) (polynomialJets P (k+1) x) x := by
  convert! ((Polynomial.derivative^[k]) P).hasDerivAt x using 1 <;>
    simp [polynomialJets,Function.iterate_succ_apply']

theorem hermite_remainder (s a t : ℝ) (D : ℕ) (m : Fin 5 → ℕ)
    (hs : 0 ≤ s) (ha : physical a) (hm : Profile.Valid D m)
    (ht : -1 ≤ t ∧ t < 1) (hne : ∀ i, 0 < m i → t ≠ canonicalNodes a i) :
    ∃ ξ, -1 ≤ ξ ∧ ξ < 1 ∧
      phi s t-(hermitePolynomial s a m).eval t =
        potentialJet s (∑ i,m i) ξ * (hermiteOmega a m).eval t / (∑ i,m i).factorial := by
  classical
  let N := ∑ i,m i
  let H := hermitePolynomial s a m
  let O := hermiteOmega a m
  let K := (phi s t-H.eval t)/O.eval t
  let f : ℕ → ℝ → ℝ := fun k x =>
    potentialJet s k x-polynomialJets H k x-K*polynomialJets O k x
  let u := max t (canonicalNodes a 4)
  have hu : u < 1 := max_lt ht.2 (canonicalNodes_bounds a ha 4).2
  have hnode (i : Fin 5) : canonicalNodes a i ∈ Set.Icc (-1) u := by
    refine ⟨(canonicalNodes_bounds a ha i).1,?_⟩
    exact ((canonicalNodes_strictMono a ha).monotone (Fin.le_last i)).trans (le_max_right _ _)
  have htmem : t ∈ Set.Icc (-1) u := ⟨ht.1,le_max_left _ _⟩
  have hder (k : ℕ) (x : ℝ) (hx : x < 1) : HasDerivAt (f k) (f (k+1) x) x :=
    ((potential_jets_tower s x k hs hx).1.sub (polynomialJets_hasDerivAt H k x)).sub
      ((polynomialJets_hasDerivAt O k x).const_mul K)
  have htower : DerivativeTowerOn f N (-1) u := by
    constructor
    · intro k hk x hx
      exact (hder k x (lt_of_le_of_lt hx.2 hu)).continuousAt.continuousWithinAt
    · intro k hk x hx
      exact hder k x (hx.2.trans hu)
  have hO : O.eval t ≠ 0 := (hermite_omega_sign a t D m ha hm ht hne).1.ne'
  have hft : f 0 t=0 := by
    change phi s t-H.eval t-K*O.eval t=0
    rw [show K*O.eval t=phi s t-H.eval t from div_mul_cancel₀ _ hO]
    ring
  have hfn (i : Fin 5) (k : ℕ) (hk : k < m i) : f k (canonicalNodes a i)=0 := by
    dsimp [f,H,O]
    rw [hermitePolynomial_jets s a m ha i k hk,hermiteOmega_jets_zero a m i k hk]
    ring
  let Z := t ::ₘ hermiteNodeMultiset a m
  have hcard : Z.card=N+1 := by simp [Z,N,hermiteNodeMultiset_card]
  have hmem : ∀ x ∈ Z, x ∈ Set.Icc (-1) u := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact htmem
    · obtain ⟨i,hi,rfl⟩ := (hermiteNodeMultiset_mem a x m).mp hx
      exact hnode i
  have hjet : ∀ x ∈ Z, ∀ k < Z.count x, f k x=0 := by
    intro x hx k hk
    by_cases hxt : x=t
    · subst x
      have hn : t ∉ hermiteNodeMultiset a m := by
        intro hn
        obtain ⟨i,hi,he⟩ := (hermiteNodeMultiset_mem a t m).mp hn
        exact hne i hi he
      have hk0 : k=0 := by simpa [Z,Multiset.count_eq_zero.mpr hn] using hk
      simpa [hk0] using hft
    · have hn : x ∈ hermiteNodeMultiset a m := (Multiset.mem_cons.mp hx).resolve_left hxt
      obtain ⟨i,hi,rfl⟩ := (hermiteNodeMultiset_mem a x m).mp hn
      have hki : k < m i := by
        simpa [Z,Multiset.count_cons,hxt,hermiteNodeMultiset_count_node a m ha i] using hk
      exact hfn i k hki
  obtain ⟨ξ,hξ,hf⟩ := rolle_multiset N f (-1) u htower Z hcard hmem hjet
  refine ⟨ξ,hξ.1,hξ.2.trans_lt hu,?_⟩
  have hH : polynomialJets H N ξ=0 := by
    change polynomialJets (hermitePolynomial s a m) (∑ i,m i) ξ=0
    simp only [polynomialJets,Polynomial.iterate_derivative_eq_zero_of_degree_lt
      (hermitePolynomial_degree s a m),Polynomial.eval_zero]
  have hON : polynomialJets O N ξ=N.factorial := hermiteOmega_jet_top a m ξ
  change potentialJet s N ξ-polynomialJets H N ξ-K*polynomialJets O N ξ=0 at hf
  rw [hH,hON] at hf
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hK : K=potentialJet s N ξ/N.factorial := by apply (eq_div_iff hfac).mpr; linarith
  change phi s t-H.eval t=potentialJet s N ξ*O.eval t/N.factorial
  calc
    _ = K*O.eval t := (div_mul_cancel₀ _ hO).symm
    _ = _ := by rw [hK]; ring

#check hermite_remainder
#print axioms hermite_remainder
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_hermite.N_minorant_equality =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

theorem hermite_minorant_equality (s a t : ℝ) (D : ℕ) (m : Fin 5 → ℕ)
    (hs : 0 ≤ s) (ha : physical a) (hm : Profile.Valid D m) (ht : -1 ≤ t ∧ t < 1) :
    (hermitePolynomial s a m).eval t ≤ phi s t ∧
    ((hermitePolynomial s a m).eval t=phi s t ↔
      ∃ i, 0 < m i ∧ t=canonicalNodes a i) ∧
    (∀ i, i ≠ 0 →
      (hermitePolynomial s a m).eval (canonicalNodes a i)=phi s (canonicalNodes a i) ∧
      HasDerivAt (fun x => (hermitePolynomial s a m).eval x)
        (potentialJet s 1 (canonicalNodes a i)) (canonicalNodes a i)) := by
  have hvalue (i : Fin 5) (hi : 0 < m i) :
      (hermitePolynomial s a m).eval (canonicalNodes a i)=phi s (canonicalNodes a i) :=
    hermitePolynomial_jets s a m ha i 0 hi
  have hinterior (i : Fin 5) (hi : i ≠ 0) :
      (hermitePolynomial s a m).eval (canonicalNodes a i)=phi s (canonicalNodes a i) ∧
      HasDerivAt (fun x => (hermitePolynomial s a m).eval x)
        (potentialJet s 1 (canonicalNodes a i)) (canonicalNodes a i) := by
    refine ⟨hvalue i (hm.2 i hi).1,?_⟩
    have h := polynomialJets_hasDerivAt (hermitePolynomial s a m) 0 (canonicalNodes a i)
    rw [hermitePolynomial_jets s a m ha i 1 (profile_interior_ge_two hm i hi)] at h
    exact h
  by_cases hnode : ∃ i, 0 < m i ∧ t=canonicalNodes a i
  · obtain ⟨i,hi,rfl⟩ := hnode
    exact ⟨(hvalue i hi).le,⟨fun _ => ⟨i,hi,rfl⟩,fun _ => hvalue i hi⟩,hinterior⟩
  · have hne : ∀ i, 0 < m i → t ≠ canonicalNodes a i := by
      intro i hi he
      exact hnode ⟨i,hi,he⟩
    obtain ⟨ξ,hξlo,hξhi,hrem⟩ := hermite_remainder s a t D m hs ha hm ht hne
    have hN : 0 < ∑ i,m i := by rw [hm.1]; omega
    have hpos : 0 < phi s t-(hermitePolynomial s a m).eval t := by
      rw [hrem]
      exact div_pos (mul_pos ((potential_jets_tower s ξ (∑ i,m i) hs hξhi).2.2 hN)
        (hermite_omega_sign a t D m ha hm ht hne).1) (by positivity)
    exact ⟨le_of_lt (sub_pos.mp hpos),⟨fun he => (ne_of_lt (sub_pos.mp hpos) he).elim,
      fun he => (hnode he).elim⟩,hinterior⟩

#check hermite_minorant_equality
#print axioms hermite_minorant_equality
end Blueprint.Thomson.Finite
end
end
