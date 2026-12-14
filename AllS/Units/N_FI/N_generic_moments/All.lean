import AllS.Units.N_FI.N_newton_hermite.All
import Blueprint.All
import AllS.Units.N_GI.N_contact_taylor.All
import AllS.Units.N_GI.N_matching_delete.All

/-! Amalgamation (`tools/pilot/merge.py`) of 27 modules, in this order:
  AllS.Units.N_FI.N_contact_interpolation.N_kernel_projector
  AllS.Units.N_FI.N_generic_moments.N_real_power_recurrence
  AllS.Units.N_FI.N_generic_moments.N_kernelQ_complex
  AllS.Units.N_FI.N_generic_moments.N_sum_swaps
  AllS.Units.N_FI.N_generic_moments.N_sum_linearity
  AllS.Units.N_FI.N_generic_moments.N_index_symmetry
  AllS.Units.N_FI.N_generic_moments.N_onTriples_symmetry
  AllS.Units.N_FI.N_generic_moments.N_kernel_diagonal
  AllS.Units.N_FI.N_generic_moments.N_moment_entry
  AllS.Units.N_FI.N_generic_moments.N_pair_count
  AllS.Units.N_FI.N_generic_moments.N_triple_decomposition
  AllS.Units.N_FI.N_generic_moments.N_symmetry_counting
  AllS.Units.N_FI.N_generic_moments.N_S_R_bridge
  AllS.Units.N_FI.N_generic_moments.N_complex_power_gram
  AllS.Units.N_FI.N_generic_moments.N_inner_frame
  AllS.Units.N_FI.N_generic_moments.N_tangent_re
  AllS.Units.N_FI.N_generic_moments.N_tangent_normSq
  AllS.Units.N_FI.N_generic_moments.N_frame_features
  AllS.Units.N_FI.N_generic_moments.N_unit_frame
  AllS.Units.N_FI.N_generic_moments.N_outer_product_identity
  AllS.Units.N_FI.N_upstream_evaluation.N_Q_eval
  AllS.Units.N_FI.N_upstream_evaluation.N_S_R_eval
  AllS.Units.N_FI.N_upstream_evaluation.N_moment_sums
  AllS.Units.N_FI.N_geometry.N_gram_entries
  AllS.Units.N_FI.N_geometry.N_distance_domain
  AllS.Units.N_FI.N_geometry.N_contact_cardinalities
  AllS.Units.N_FI.N_geometry.N_energy_normalization
-/

-- ===================== AllS.Units.N_FI.N_contact_interpolation.N_kernel_projector =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def orbitData (a : ℝ) (p : Poly3) : Fin 5 → ℝ :=
  fun r => MvPolynomial.eval (standardContactPoint a r) p

def invariantProjector (a : ℝ) (p : Poly3) : Poly3 := invariantInterpolant a (orbitData a p)
def alternatingProjector (a : ℝ) (p : Poly3) : Poly3 :=
  alternatingInterpolant a (fun r => orbitData a p (regularOrbit r))
def standardComponent (F G : Poly3) (i : Fin 3) : Poly3 := standardPPoly i*F+standardQPoly i*G

def standardProjector (a : ℝ) (F G : Poly3) (i : Fin 3) : Poly3 :=
  standardComponent
    (polyLift (standardFStar a (orbitData a F) (orbitData a G)) sigma)
    (polyLift (standardGStar a (orbitData a F) (orbitData a G)) sigma) i

def KernelProjectorContract : Prop := ∀ a : ℝ, physical a →
  (∀ p : Poly3, p.IsSymmetric → ∀ r σ,
    MvPolynomial.eval (permutedContact a r σ) (invariantProjector a p) =
      MvPolynomial.eval (permutedContact a r σ) p) ∧
  (∀ p : Poly3, p.IsSymmetric → ∀ r σ,
    MvPolynomial.eval (permutedContact a r σ) (alternatingProjector a p) =
      MvPolynomial.eval (permutedContact a r σ) (deltaPoly*p)) ∧
  (∀ F G : Poly3, F.IsSymmetric → G.IsSymmetric → ∀ i r σ,
    MvPolynomial.eval (permutedContact a r σ) (standardProjector a F G i) =
      MvPolynomial.eval (permutedContact a r σ) (standardComponent F G i)) ∧
  (∀ p : Polynomial ℝ, p.degree < 5 →
    invariantProjector a (polyLift p sigma) = polyLift p sigma) ∧
  (∀ p : Polynomial ℝ, p.degree < 2 →
    alternatingProjector a (polyLift p sigma) = deltaPoly*polyLift p sigma) ∧
  (∀ f g : Polynomial ℝ, f.natDegree ≤ 3 → g.natDegree ≤ 2 →
    standardFStar a (fun r => f.eval (contactSigma a r)) (fun r => g.eval (contactSigma a r)) = f ∧
    standardGStar a (fun r => f.eval (contactSigma a r)) (fun r => g.eval (contactSigma a r)) = g) ∧
  (∀ F G : Poly3, F.IsSymmetric → G.IsSymmetric → ∀ (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) i,
    MvPolynomial.eval (x ∘ σ) (standardComponent F G i) =
      MvPolynomial.eval x (standardComponent F G (σ i)))

theorem eval_symmetric_permute (p : Poly3) (hp : p.IsSymmetric)
    (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (x ∘ σ) p = MvPolynomial.eval x p := by
  rw [← MvPolynomial.eval_rename, hp σ]

theorem eval_symmetric_contact (a : ℝ) (p : Poly3) (hp : p.IsSymmetric)
    (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) p = orbitData a p r :=
  eval_symmetric_permute p hp _ σ

theorem standardPPoly_eval (x : Fin 3 → ℝ) (i : Fin 3) :
    MvPolynomial.eval x (standardPPoly i) = standardP x i := by
  simp [standardPPoly,standardP,sigma_eval]
  ring

theorem standardQPoly_eval (x : Fin 3 → ℝ) (i : Fin 3) :
    MvPolynomial.eval x (standardQPoly i) = standardQ x i := by
  simp [standardQPoly,standardQ,standardPPoly_eval]
  ring

theorem standardP_permute (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    standardP (x ∘ σ) i = standardP x (σ i) := by
  unfold standardP
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ]

theorem standardQ_permute (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    standardQ (x ∘ σ) i = standardQ x (σ i) := by
  unfold standardQ
  simp only [standardP_permute]
  rw [Equiv.sum_comp σ (fun j => standardP x j^2)]

theorem invariantProjector_eval (a : ℝ) (ha : physical a) (p : Poly3) (hp : p.IsSymmetric)
    (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (invariantProjector a p) =
      MvPolynomial.eval (permutedContact a r σ) p := by
  rw [invariantProjector,invariantInterpolant_eval a ha,eval_symmetric_contact a p hp]

theorem alternatingProjector_eval (a : ℝ) (ha : physical a) (p : Poly3) (hp : p.IsSymmetric)
    (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (alternatingProjector a p) =
      MvPolynomial.eval (permutedContact a r σ) (deltaPoly*p) := by
  rw [alternatingProjector,alternatingInterpolant_eval a ha,map_mul,eval_symmetric_contact a p hp]
  fin_cases r
  · have h := deltaPoly_repeated a 0 σ
    change MvPolynomial.eval (permutedContact a 0 σ) deltaPoly = 0 at h
    simp [h]
  · have h := deltaPoly_repeated a 1 σ
    change MvPolynomial.eval (permutedContact a 1 σ) deltaPoly = 0 at h
    simp [h]
  · have h := deltaPoly_repeated a 2 σ
    change MvPolynomial.eval (permutedContact a 2 σ) deltaPoly = 0 at h
    simp [h]
  · rfl
  · rfl

theorem standardComponent_eval (F G : Poly3) (x : Fin 3 → ℝ) (i : Fin 3) :
    MvPolynomial.eval x (standardComponent F G i) =
      standardP x i*MvPolynomial.eval x F+standardQ x i*MvPolynomial.eval x G := by
  simp only [standardComponent,map_add,map_mul,standardPPoly_eval,standardQPoly_eval]

theorem standardProjector_eval (a : ℝ) (ha : physical a) (F G : Poly3)
    (hF : F.IsSymmetric) (hG : G.IsSymmetric) (i : Fin 3) (r : Fin 5)
    (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (standardProjector a F G i) =
      MvPolynomial.eval (permutedContact a r σ) (standardComponent F G i) := by
  rw [standardProjector,standardComponent_eval,standardComponent_eval,
    polyLift_eval,polyLift_eval,sigma_eval_permutedContact,
    eval_symmetric_contact a F hF,eval_symmetric_contact a G hG]
  have hp : standardP (permutedContact a r σ) i = standardP (standardContactPoint a r) (σ i) :=
    standardP_permute _ σ i
  have hq : standardQ (permutedContact a r σ) i = standardQ (standardContactPoint a r) (σ i) :=
    standardQ_permute _ σ i
  rw [hp,hq]
  have hr (j : Fin 3) : ∀ h : r = Fin.castAdd 2 j, standardP (standardContactPoint a r) (σ i)*
      (standardFStar a (orbitData a F) (orbitData a G)).eval (contactSigma a r)+
      standardQ (standardContactPoint a r) (σ i)*
      (standardGStar a (orbitData a F) (orbitData a G)).eval (contactSigma a r) =
      standardP (standardContactPoint a r) (σ i)*orbitData a F r+
      standardQ (standardContactPoint a r) (σ i)*orbitData a G r := by
    intro he
    subst r
    rw [standard_repeated_lambda a j]
    simp only [Pi.smul_apply,smul_eq_mul]
    have hi := standard_interpolant_repeated a ha (orbitData a F) (orbitData a G) j
    nlinarith [congrArg (fun z : ℝ => standardP (standardContactPoint a (Fin.castAdd 2 j)) (σ i)*z) hi]
  have hs (j : Fin 2) : ∀ h : r = regularOrbit j, standardP (standardContactPoint a r) (σ i)*
      (standardFStar a (orbitData a F) (orbitData a G)).eval (contactSigma a r)+
      standardQ (standardContactPoint a r) (σ i)*
      (standardGStar a (orbitData a F) (orbitData a G)).eval (contactSigma a r) =
      standardP (standardContactPoint a r) (σ i)*orbitData a F r+
      standardQ (standardContactPoint a r) (σ i)*orbitData a G r := by
    intro he
    subst r
    obtain ⟨hf,hg⟩ := standard_interpolant_regular a ha (orbitData a F) (orbitData a G) j
    rw [hf,hg]
  fin_cases r
  · exact hr 0 rfl
  · exact hr 1 rfl
  · exact hr 2 rfl
  · exact hs 0 rfl
  · exact hs 1 rfl





































































































































































#check KernelProjectorContract
#print axioms KernelProjectorContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_real_power_recurrence =====================
section


/-! Clean proof port from Energy-Minimization-8-Points,
commit 50d14bc06bd41f61573eb6a36eedb8d00759af8f,
Logarithmic/Thomson8/Kernels.lean:21-24. Target Point is the supplied EuclideanSpace.
No legacy Data, certificate, or fixed-exponent target is imported. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Blueprint.Thomson.GenericMoments

theorem real_power_recurrence (w : ℂ) (k : ℕ) : (w ^ (k + 2)).re = 2 * w.re * (w ^ (k + 1)).re - Complex.normSq w * (w ^ k).re := by
  simp only [pow_succ, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite




end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_kernelQ_complex =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: Kernels.kernelQ, KernelPositivity.sphericalKernel, Kernels.kernelQ_complex.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

noncomputable def kernelQ : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _,_,_ => 1
  | 1, u,v,t => t-u*v
  | k+2, u,v,t => 2*(t-u*v)*kernelQ (k+1) u v t -
      (1-u^2)*(1-v^2)*kernelQ k u v t

noncomputable def sphericalKernel {ι : Type*} (x : Point) (y : ι → Point) (k : ℕ) :
    Matrix ι ι ℝ := fun i j => kernelQ k ⟪x,y i⟫_ℝ ⟪x,y j⟫_ℝ ⟪y i,y j⟫_ℝ

theorem kernelQ_complex (k : ℕ) (u v t : ℝ) (w : ℂ)
    (hr : w.re=t-u*v) (hn : Complex.normSq w=(1-u^2)*(1-v^2)) :
    kernelQ k u v t = (w^k).re := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kernelQ]
  | one => simpa [kernelQ] using hr.symm
  | more k hk hk1 =>
    rw [kernelQ, hk, hk1, real_power_recurrence, hr, hn]

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments






end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_sum_swaps =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: TripleSums.Index, TripleSums.tripleSum, TripleSums.offSum, TripleSymmetry.onTriples, TripleSums.tripleSum_swap12, TripleSums.tripleSum_swap23, TripleSums.distinctSum_swap12, TripleSums.distinctSum_swap23.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

abbrev Index := Fin 8

noncomputable abbrev distinctSum (f : Fin 8 → Fin 8 → Fin 8 → ℝ) : ℝ := Finite.DistinctSum f

noncomputable def tripleSum (f : Index → Index → Index → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, f i j k

noncomputable def offSum (f : Index → Index → ℝ) : ℝ := ∑ i, ∑ j, if i≠j then f i j else 0

noncomputable def onTriples (x : Configuration) (f : ℝ → ℝ → ℝ → ℝ)
    (i j k : Index) : ℝ := f ⟪x i,x j⟫_ℝ ⟪x i,x k⟫_ℝ ⟪x j,x k⟫_ℝ

theorem tripleSum_swap12 (f : Index → Index → Index → ℝ) :
    tripleSum (fun i j k => f j i k) = tripleSum f := by
  unfold tripleSum
  rw [Finset.sum_comm]

theorem tripleSum_swap23 (f : Index → Index → Index → ℝ) :
    tripleSum (fun i j k => f i k j) = tripleSum f := by
  unfold tripleSum
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem distinctSum_swap12 (f : Index → Index → Index → ℝ) :
    distinctSum (fun i j k => f j i k) = distinctSum f := by
  unfold distinctSum Finite.DistinctSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [ne_comm,and_comm,and_left_comm,and_assoc]

theorem distinctSum_swap23 (f : Index → Index → Index → ℝ) :
    distinctSum (fun i j k => f i k j) = distinctSum f := by
  unfold distinctSum Finite.DistinctSum
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [ne_comm,and_comm,and_left_comm,and_assoc]

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments








end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_sum_linearity =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: SumLinearity.distinctSum_add, SumLinearity.distinctSum_mul, SumLinearity.offSum_add, SumLinearity.offSum_mul.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

theorem distinctSum_add (f g : Index → Index → Index → ℝ) :
    distinctSum (fun i j k => f i j k+g i j k)=distinctSum f+distinctSum g := by
  simp only [distinctSum, Finite.DistinctSum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> ring

theorem distinctSum_mul (c : ℝ) (f : Index → Index → Index → ℝ) :
    distinctSum (fun i j k => c*f i j k)=c*distinctSum f := by
  simp [distinctSum, Finite.DistinctSum,Finset.mul_sum,mul_ite]










theorem offSum_mul (c : ℝ) (f : Index → Index → ℝ) :
    offSum (fun i j => c*f i j)=c*offSum f := by
  simp [offSum,Finset.mul_sum,mul_ite]

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments








end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_index_symmetry =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: TripleSymmetry.indexSym, TripleSymmetry.tripleSum_indexSym, TripleSymmetry.distinctSum_indexSym.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

noncomputable def indexSym (f : Index → Index → Index → ℝ) (i j k : Index) : ℝ :=
  (f i j k+f i k j+f j i k+f k i j+f j k i+f k j i)/6

theorem tripleSum_indexSym (f : Index → Index → Index → ℝ) :
    tripleSum (indexSym f)=tripleSum f := by
  have h312 : tripleSum (fun i j k => f k i j)=tripleSum f :=
    (tripleSum_swap23 (fun i j k => f j i k)).trans (tripleSum_swap12 f)
  have h231 : tripleSum (fun i j k => f j k i)=tripleSum f :=
    (tripleSum_swap12 (fun i j k => f i k j)).trans (tripleSum_swap23 f)
  have h321 : tripleSum (fun i j k => f k j i)=tripleSum f :=
    (tripleSum_swap12 (fun i j k => f k i j)).trans h312
  have hsplit : tripleSum (indexSym f) =
      (tripleSum f+tripleSum (fun i j k => f i k j)+tripleSum (fun i j k => f j i k)+
        tripleSum (fun i j k => f k i j)+tripleSum (fun i j k => f j k i)+
        tripleSum (fun i j k => f k j i))/6 := by
    simp only [tripleSum,indexSym]
    simp_rw [← Finset.sum_div,Finset.sum_add_distrib]
  rw [hsplit,tripleSum_swap12 f,tripleSum_swap23 f,h312,h231,h321]
  ring























end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments





end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_onTriples_symmetry =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: TripleSymmetry.onTriples_sym, TripleSymmetry.tripleSum_sym, TripleSymmetry.distinctSum_sym.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

noncomputable def symEval (f : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) : ℝ :=
  (f u v t + f u t v + f v u t + f t u v + f v t u + f t v u) / 6

theorem onTriples_sym (x : Configuration) (f : ℝ → ℝ → ℝ → ℝ) :
    onTriples x (symEval f) = indexSym (onTriples x f) := by
  funext i j k
  simp only [onTriples,symEval,indexSym,real_inner_comm (x k) (x i),
    real_inner_comm (x j) (x i),real_inner_comm (x k) (x j)]
  ring

theorem tripleSum_sym (x : Configuration) (f : ℝ → ℝ → ℝ → ℝ) :
    tripleSum (onTriples x (symEval f)) = tripleSum (onTriples x f) := by
  rw [onTriples_sym,tripleSum_indexSym]





end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments







end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_kernel_diagonal =====================
section


/-! Generic all-parameter proof. S/R identities adapt upstream RCounting
(commit50d14bc06bd41f61573eb6a36eedb8d00759af8f); outer products expand
the explicit proved tangent features. No fixed-exponent certificate. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
namespace Blueprint.Thomson.GenericMoments
noncomputable def Sfun (k a b : ℕ) : ℝ → ℝ → ℝ → ℝ :=
  symEval (fun u v t => u^a * v^b * kernelQ k u v t)

theorem kernelQ_diagonal (k : ℕ) : kernelQ k 1 1 1 = if k=0 then 1 else 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kernelQ]
  | one => simp [kernelQ]
  | more k hk hk1 => simp [kernelQ]

theorem Sfun_diagonal (k a b : ℕ) : Sfun k a b 1 1 1 = if k=0 then 1 else 0 := by
  simp only [Sfun, symEval, one_pow, one_mul, kernelQ_diagonal]
  split_ifs <;> norm_num

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments





end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_moment_entry =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: MomentMatrices.powerFeatures, MomentMatrices.momentMatrix, MomentMatrices.momentMatrix_entry.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

noncomputable def powerFeatures (m : ℕ) (x : Point) (y : Configuration) :
    Matrix (Fin m) Index ℝ := fun a j => ⟪x,y j⟫_ℝ^a.val

noncomputable def momentMatrix (m k : ℕ) (y : Configuration) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ i : Index, powerFeatures m (y i) y * sphericalKernel (y i) y k *
    (powerFeatures m (y i) y).transpose

theorem momentMatrix_entry (m k : ℕ) (y : Configuration) (a b : Fin m) :
    momentMatrix m k y a b = tripleSum (onTriples y (fun u v t => u^a.val*v^b.val*kernelQ k u v t)) := by
  simp only [momentMatrix,Matrix.sum_apply,Matrix.mul_apply,Matrix.transpose_apply,
    powerFeatures,sphericalKernel,tripleSum,onTriples,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments





end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_pair_count =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: TripleSums.distinctSum_pair, TripleSums.distinctSum_const, SumLinearity.distinctSum_pair13, SumLinearity.distinctSum_pair23.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

theorem distinctSum_pair (f : Index → Index → ℝ) :
    distinctSum (fun i j _ => f i j) = 6*offSum f := by
  have h (i j : Index) :
      (∑ k : Index, if i≠j ∧ j≠k ∧ k≠i then f i j else 0) =
        6*(if i≠j then f i j else 0) := by
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> ring
  simp only [distinctSum, Finite.DistinctSum,h,offSum,Finset.mul_sum]

theorem distinctSum_const (c : ℝ) : distinctSum (fun _ _ _ => c) = 336*c := by
  rw [distinctSum_pair]
  simp [offSum,Fin.sum_univ_succ]
  ring

theorem distinctSum_pair13 (f : Index → Index → ℝ) :
    distinctSum (fun i _ k => f i k)=6*offSum f :=
  (distinctSum_swap23 (fun i j _ => f i j)).trans (distinctSum_pair f)

theorem distinctSum_pair23 (f : Index → Index → ℝ) :
    distinctSum (fun _ j k => f j k)=6*offSum f :=
  (distinctSum_swap12 (fun i _ k => f i k)).trans (distinctSum_pair13 f)

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments








end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_triple_decomposition =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: TripleSums.tripleSum_decomposition.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

theorem tripleSum_decomposition (f : Index → Index → Index → ℝ) :
    tripleSum f = distinctSum f +
      offSum (fun i j => f i i j+f i j i+f j i i) + ∑ i, f i i i := by
  simp only [tripleSum,distinctSum,Finite.DistinctSum,offSum,Fin.sum_univ_succ]
  norm_num [Fin.succ]
  ring

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments






end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_symmetry_counting =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: RCounting.repeated_triple_count.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

theorem repeated_triple_count (s : ℝ → ℝ → ℝ → ℝ) (c : ℝ)
    (hs12 : ∀ u v t, s u v t=s v u t) (hs23 : ∀ u v t, s u v t=s u t v)
    (hdiag : s 1 1 1=c) (y : Configuration) (hy : ∀ i, ‖y i‖=1) :
    distinctSum (onTriples y (fun u v t => 6*s u v t+s u u 1+s v v 1+s t t 1+c/7)) =
      6*tripleSum (onTriples y s) := by
  let p : Index → Index → ℝ := fun i j => s ⟪y i,y j⟫_ℝ ⟪y i,y j⟫_ℝ 1
  have hrepeated : (fun i j : Index => onTriples y s i i j +
      onTriples y s i j i+onTriples y s j i i) = fun i j => 3*p i j := by
    funext i j
    simp only [onTriples,real_inner_self_eq_norm_sq,hy,one_pow,real_inner_comm (y j) (y i)]
    rw [hs12 1,hs23 _ 1]
    dsimp [p]
    simp only [real_inner_comm]
    ring
  have hdiagonal : (∑ i : Index, onTriples y s i i i)=8*c := by
    simp [onTriples,real_inner_self_eq_norm_sq,hy,hdiag]
  have hdecomp := tripleSum_decomposition (onTriples y s)
  rw [hrepeated,offSum_mul,hdiagonal] at hdecomp
  have hsplit : onTriples y (fun u v t => 6*s u v t+s u u 1+s v v 1+s t t 1+c/7) =
      fun i j k => 6*onTriples y s i j k+p i j+p i k+p j k+c/7 := rfl
  rw [hsplit,distinctSum_add,distinctSum_add,distinctSum_add,distinctSum_add,
    distinctSum_mul,distinctSum_pair,distinctSum_pair13,distinctSum_pair23,distinctSum_const]
  linarith

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments








end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_S_R_bridge =====================
section


/-! Generic all-parameter proof. S/R identities adapt upstream RCounting
(commit50d14bc06bd41f61573eb6a36eedb8d00759af8f); outer products expand
the explicit proved tangent features. No fixed-exponent certificate. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
namespace Blueprint.Thomson.GenericMoments
noncomputable def Rfun (k a b : ℕ) (u v t : ℝ) : ℝ :=
  6 * Sfun k a b u v t + Sfun k a b u u 1 + Sfun k a b v v 1 +
    Sfun k a b t t 1 + (if k=0 then 1 else 0)/7

theorem symEval_swap12 (f : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) :
    symEval f u v t = symEval f v u t := by unfold symEval; ring

theorem symEval_swap23 (f : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) :
    symEval f u v t = symEval f u t v := by unfold symEval; ring

theorem momentMatrix_eq_sum_Sfun (m k : ℕ) (y : Configuration) (a b : Fin m) :
    momentMatrix m k y a b = tripleSum (onTriples y (Sfun k a.val b.val)) := by
  rw [momentMatrix_entry]
  exact (tripleSum_sym y (fun u v t => u^a.val * v^b.val * kernelQ k u v t)).symm

theorem sum_Rfun_eq_moment (m k : ℕ) (y : Configuration) (hy : ∀ i, ‖y i‖=1)
    (a b : Fin m) :
    distinctSum (onTriples y (Rfun k a.val b.val)) = 6 * momentMatrix m k y a b := by
  rw [momentMatrix_eq_sum_Sfun]
  unfold Rfun
  apply repeated_triple_count
  · intro u v t
    exact symEval_swap12 _ u v t
  · intro u v t
    exact symEval_swap23 _ u v t
  · exact Sfun_diagonal k a.val b.val
  · exact hy

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments






end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_complex_power_gram =====================
section


/-! Clean proof port from Energy-Minimization-8-Points,
commit 50d14bc06bd41f61573eb6a36eedb8d00759af8f,
Logarithmic/Thomson8/Kernels.lean:35-40. Target Point is the supplied EuclideanSpace.
No legacy Data, certificate, or fixed-exponent target is imported. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Blueprint.Thomson.GenericMoments

theorem complex_power_gram (z w : ℂ) (k : ℕ) : ((z * star w) ^ k).re = (z ^ k).re * (w ^ k).re + (z ^ k).im * (w ^ k).im := by
  change ((z * (starRingEnd ℂ) w) ^ k).re = _
  rw [mul_pow, ← map_pow]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite




end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_inner_frame =====================
section


/-! Clean proof port from Energy-Minimization-8-Points,
commit 50d14bc06bd41f61573eb6a36eedb8d00759af8f,
Logarithmic/Thomson8/SphereFrame.lean:24-28. Target Point is the supplied EuclideanSpace.
No legacy Data, certificate, or fixed-exponent target is imported. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Blueprint.Thomson.GenericMoments

theorem inner_frame (b : OrthonormalBasis (Fin 3) ℝ Point) (y z : Point) : inner ℝ y z = inner ℝ (b 0) y * inner ℝ (b 0) z + inner ℝ (b 1) y * inner ℝ (b 1) z + inner ℝ (b 2) y * inner ℝ (b 2) z := by
  have h := b.sum_inner_mul_inner y z
  simpa [Fin.sum_univ_succ, real_inner_comm, add_assoc] using h.symm

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite




end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_tangent_re =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: SphereFrame.tangentComplex, SphereFrame.tangent_re.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

noncomputable def tangentComplex (b : OrthonormalBasis (Fin 3) ℝ Point) (y : Point) : ℂ :=
  ⟨⟪b 1,y⟫_ℝ,⟪b 2,y⟫_ℝ⟩

theorem tangent_re (b : OrthonormalBasis (Fin 3) ℝ Point) (y z : Point) :
    (tangentComplex b y * star (tangentComplex b z)).re =
      ⟪y,z⟫_ℝ - ⟪b 0,y⟫_ℝ * ⟪b 0,z⟫_ℝ := by
  rw [inner_frame b y z]
  simp [tangentComplex,Complex.mul_re,Complex.star_def]
  ring

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments






end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_tangent_normSq =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: SphereFrame.tangent_normSq.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

theorem tangent_normSq (b : OrthonormalBasis (Fin 3) ℝ Point) (y : Point) (hy : ‖y‖=1) :
    Complex.normSq (tangentComplex b y) = 1-⟪b 0,y⟫_ℝ^2 := by
  have h := inner_frame b y y
  rw [real_inner_self_eq_norm_sq,hy] at h
  simp [tangentComplex,Complex.normSq_apply]
  nlinarith

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments





end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_frame_features =====================
section


/-! Clean generic proof port from upstream commit
50d14bc06bd41f61573eb6a36eedb8d00759af8f, Logarithmic/Thomson8.
Source declarations: SphereFrame.spherical_kernel_features.
Only target type aliases and explicit real symEval replace legacy interfaces. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blueprint.Thomson.GenericMoments

theorem spherical_kernel_features (b : OrthonormalBasis (Fin 3) ℝ Point)
    (y z : Point) (hy : ‖y‖=1) (hz : ‖z‖=1) (k : ℕ) :
    kernelQ k ⟪b 0,y⟫_ℝ ⟪b 0,z⟫_ℝ ⟪y,z⟫_ℝ =
      ((tangentComplex b y)^k).re*((tangentComplex b z)^k).re +
      ((tangentComplex b y)^k).im*((tangentComplex b z)^k).im := by
  rw [kernelQ_complex k _ _ _ (tangentComplex b y * star (tangentComplex b z))
    (tangent_re b y z)]
  · exact complex_power_gram _ _ _
  · simp [Complex.normSq_mul,Complex.star_def,Complex.normSq_conj,tangent_normSq b y hy,
      tangent_normSq b z hz]

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments








end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_unit_frame =====================
section


/-! Clean proof port from Energy-Minimization-8-Points,
commit 50d14bc06bd41f61573eb6a36eedb8d00759af8f,
Logarithmic/Thomson8/SphereFrame.lean:8-19. Target Point is the supplied EuclideanSpace.
No legacy Data, certificate, or fixed-exponent target is imported. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Blueprint.Thomson.GenericMoments

theorem unit_frame (x : Point) (hx : ‖x‖ = 1) : ∃ b : OrthonormalBasis (Fin 3) ℝ Point, b 0 = x := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => x)) := by
    constructor
    · intro i; exact hx
    · intro i j hij
      exfalso
      apply hij
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp i.property).trans
        (Set.mem_singleton_iff.mp j.property).symm
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [Point])
  exact ⟨b, hb 0 (by simp)⟩

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite




end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_generic_moments.N_outer_product_identity =====================
section


/-! Generic all-parameter proof. S/R identities adapt upstream RCounting
(commit50d14bc06bd41f61573eb6a36eedb8d00759af8f); outer products expand
the explicit proved tangent features. No fixed-exponent certificate. -/
noncomputable section
open scoped BigOperators InnerProductSpace
open Blueprint.Thomson.Finite (Configuration)
namespace Blueprint.Thomson.GenericMoments
noncomputable def realFeature (m k : ℕ) (y : Configuration)
    (b : Index → OrthonormalBasis (Fin 3) ℝ Point) (i : Index) (a : Fin m) : ℝ :=
  ∑ j : Index, (inner ℝ (y i) (y j)) ^ a.val * ((tangentComplex (b i) (y j)) ^ k).re

noncomputable def imagFeature (m k : ℕ) (y : Configuration)
    (b : Index → OrthonormalBasis (Fin 3) ℝ Point) (i : Index) (a : Fin m) : ℝ :=
  ∑ j : Index, (inner ℝ (y i) (y j)) ^ a.val * ((tangentComplex (b i) (y j)) ^ k).im

theorem momentMatrix_outer_products (m k : ℕ) (y : Configuration)
    (hy : ∀ i, ‖y i‖=1) (b : Index → OrthonormalBasis (Fin 3) ℝ Point)
    (hb : ∀ i, b i 0 = y i) :
    momentMatrix m k y = ∑ i : Index, (fun a c =>
      realFeature m k y b i a * realFeature m k y b i c +
      imagFeature m k y b i a * imagFeature m k y b i c) := by
  ext a c
  rw [momentMatrix_entry]
  simp only [tripleSum, onTriples, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hf (j l : Index) :
      kernelQ k (inner ℝ (y i) (y j)) (inner ℝ (y i) (y l)) (inner ℝ (y j) (y l)) =
      ((tangentComplex (b i) (y j))^k).re * ((tangentComplex (b i) (y l))^k).re +
      ((tangentComplex (b i) (y j))^k).im * ((tangentComplex (b i) (y l))^k).im := by
    simpa only [hb i] using spherical_kernel_features (b i) (y j) (y l) (hy j) (hy l) k
  simp_rw [hf]
  simp only [realFeature, imagFeature, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    apply Finset.sum_congr rfl <;> intro l _ <;> ring

theorem momentMatrix_exists_outer_products (m k : ℕ) (y : Configuration)
    (hy : ∀ i, ‖y i‖=1) :
    ∃ v w : Index → Fin m → ℝ,
      momentMatrix m k y = ∑ i : Index, (fun a c => v i a * v i c + w i a * w i c) := by
  classical
  let b : Index → OrthonormalBasis (Fin 3) ℝ Point :=
    fun i => Classical.choose (unit_frame (y i) (hy i))
  have hb (i : Index) : b i 0 = y i := Classical.choose_spec (unit_frame (y i) (hy i))
  exact ⟨realFeature m k y b, imagFeature m k y b,
    momentMatrix_outer_products m k y hy b hb⟩

end Blueprint.Thomson.GenericMoments
namespace Blueprint.Thomson.Finite
open GenericMoments

theorem generic_moments_outer_product_identity (m k : ℕ) (y : Configuration)
    (hy : ∀ i, ‖y i‖=1) :
    ∃ v w : Fin 8 → Fin m → ℝ,
      momentMatrix m k y = ∑ i : Fin 8, (fun a c => v i a * v i c + w i a * w i c) :=
  momentMatrix_exists_outer_products m k y hy
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_upstream_evaluation.N_Q_eval =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

def KernelQEvaluationContract : Prop := ∀ k : ℕ, ∀ u v t : ℝ,
  MvPolynomial.eval ![u,v,t] (kernelQPoly k) = GenericMoments.kernelQ k u v t
theorem upstream_evaluation_Q_eval (k : ℕ) (u v t : ℝ) :
    MvPolynomial.eval ![u,v,t] (kernelQPoly k) = GenericMoments.kernelQ k u v t := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kernelQPoly, GenericMoments.kernelQ]
  | one => simp [kernelQPoly, GenericMoments.kernelQ]
  | more k hk hk1 => simp [kernelQPoly, GenericMoments.kernelQ, hk, hk1]

#check upstream_evaluation_Q_eval
#print axioms upstream_evaluation_Q_eval
#check KernelQEvaluationContract
#print axioms KernelQEvaluationContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_upstream_evaluation.N_S_R_eval =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def KernelSREvaluationContract : Prop := ∀ k i j : ℕ, ∀ u v t : ℝ,
  MvPolynomial.eval ![u,v,t] (kernelSPoly k i j) = GenericMoments.Sfun k i j u v t ∧
  MvPolynomial.eval ![u,v,t] (kernelRPoly k i j) = GenericMoments.Rfun k i j u v t
def coordinatePermEnum : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

theorem coordinatePermEnum_bijective : Function.Bijective coordinatePermEnum := by decide

def coordinatePermEquiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective coordinatePermEnum coordinatePermEnum_bijective

theorem coordinatePermEnum_values (x : Fin 3 → ℝ) : ∀ i : Fin 6,
    x ∘ coordinatePermEnum i =
      ![![x 0,x 1,x 2], ![x 1,x 0,x 2], ![x 2,x 1,x 0], ![x 0,x 2,x 1],
        ![x 2,x 0,x 1], ![x 1,x 2,x 0]] i := by
  intro i
  funext j
  fin_cases i <;> fin_cases j <;> simp [coordinatePermEnum,Function.comp_def,Equiv.swap_apply_def]

theorem coordinatePerm_sum (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 3), f (x ∘ σ)) =
      f ![x 0,x 1,x 2]+f ![x 1,x 0,x 2]+f ![x 2,x 1,x 0]+
      f ![x 0,x 2,x 1]+f ![x 2,x 0,x 1]+f ![x 1,x 2,x 0] := by
  rw [← Equiv.sum_comp coordinatePermEquiv (fun σ => f (x ∘ σ))]
  change (∑ i : Fin 6, f (x ∘ coordinatePermEnum i)) = _
  simp_rw [coordinatePermEnum_values]
  simp [Fin.sum_univ_succ, add_assoc]

theorem eval_reynolds (p : Poly3) (u v t : ℝ) :
    MvPolynomial.eval ![u,v,t] (reynolds p) =
      GenericMoments.symEval (fun x y z => MvPolynomial.eval ![x,y,z] p) u v t := by
  simp only [reynolds,LinearMap.smul_apply,LinearMap.sum_apply,AlgHom.toLinearMap_apply,
    MvPolynomial.smul_eval,map_sum,MvPolynomial.eval_rename,smul_eq_mul]
  rw [coordinatePerm_sum (fun x => MvPolynomial.eval x p) ![u,v,t]]
  simp [GenericMoments.symEval]
  ring

theorem kernelSPoly_eval (k i j : ℕ) (u v t : ℝ) :
    MvPolynomial.eval ![u,v,t] (kernelSPoly k i j) = GenericMoments.Sfun k i j u v t := by
  rw [kernelSPoly,eval_reynolds]
  simp [GenericMoments.Sfun, GenericMoments.symEval, upstream_evaluation_Q_eval]

theorem eval_aeval_poly (x : Fin 3 → ℝ) (g : Fin 3 → Poly3) (p : Poly3) :
    MvPolynomial.eval x (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X,hp]

theorem repeatSubst_eval (x : Fin 3) (p : Poly3) (u v t : ℝ) :
    MvPolynomial.eval ![u,v,t] (repeatSubst x p) =
      MvPolynomial.eval ![![u,v,t] x,![u,v,t] x,1] p := by
  rw [repeatSubst,eval_aeval_poly]
  apply congrArg (fun z : Fin 3 → ℝ => MvPolynomial.eval z p)
  funext i
  fin_cases i <;> simp

theorem kernelRPoly_eval (k i j : ℕ) (u v t : ℝ) :
    MvPolynomial.eval ![u,v,t] (kernelRPoly k i j) = GenericMoments.Rfun k i j u v t := by
  simp [kernelRPoly,GenericMoments.Rfun,repeatSubst_eval,kernelSPoly_eval]
  split_ifs <;> norm_num







#check KernelSREvaluationContract
#print axioms KernelSREvaluationContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_upstream_evaluation.N_moment_sums =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def polyOnTriples (Y : Configuration) (p : Poly3) (i j k : Fin 8) : ℝ :=
  MvPolynomial.eval ![inner ℝ (Y i) (Y j),inner ℝ (Y i) (Y k),inner ℝ (Y j) (Y k)] p

def allPolySum (Y : Configuration) (p : Poly3) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, polyOnTriples Y p i j k

def distinctPolySum (Y : Configuration) (p : Poly3) : ℝ :=
  DistinctSum (polyOnTriples Y p)

def canonicalMoment (m k : ℕ) (Y : Configuration) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => allPolySum Y (kernelSPoly k i.val j.val)

def MomentEvaluationContract : Prop :=
  (∀ m k : ℕ, ∀ Y : Configuration, canonicalMoment m k Y = GenericMoments.momentMatrix m k Y) ∧
  (∀ Y : Configuration, ∀ p : Poly3,
    allPolySum Y p = GenericMoments.tripleSum
      (GenericMoments.onTriples Y (fun u v t => MvPolynomial.eval ![u,v,t] p)) ∧
    distinctPolySum Y p = GenericMoments.distinctSum
      (GenericMoments.onTriples Y (fun u v t => MvPolynomial.eval ![u,v,t] p)))

theorem canonicalMoment_eq_generic (m k : ℕ) (Y : Configuration) :
    canonicalMoment m k Y = GenericMoments.momentMatrix m k Y := by
  ext i j
  rw [GenericMoments.momentMatrix_eq_sum_Sfun]
  simp [canonicalMoment,allPolySum,polyOnTriples,GenericMoments.tripleSum,
    GenericMoments.onTriples,kernelSPoly_eval]








#check MomentEvaluationContract
#print axioms MomentEvaluationContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_geometry.N_gram_entries =====================
section


noncomputable section
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 0
namespace Blueprint.Thomson.Finite

/-- Off-diagonal A,B,C,D labels; diagonal entries are ignored. -/
def candidateContactLabel : Fin 8 → Fin 8 → Fin 4 :=
  ![![0,0,1,0,2,3,3,2], ![0,0,0,1,2,2,3,3],
    ![1,0,0,0,3,2,2,3], ![0,1,0,0,3,3,2,2],
    ![2,2,3,3,0,0,1,0], ![3,2,2,3,0,0,0,1],
    ![3,3,2,2,1,0,0,0], ![2,3,3,2,0,1,0,0]]

def CandidateGramContract : Prop := ∀ a : ℝ, physical a →
  (∀ i, ‖X a i‖ = 1) ∧
  ∀ i j, inner ℝ (X a i) (X a j) =
    if i = j then 1 else contacts a (candidateContactLabel i j)

theorem physical_mem_Ioo (a : ℝ) (ha : physical a) : a ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hl,hu⟩ := ha
  have hb := packing_endpoint_bounds.1
  constructor <;> linarith

theorem candidate_gram_entry (a : ℝ) (ha : physical a) (i j : Fin 8) :
    inner ℝ (X a i) (X a j) =
      if i = j then 1 else contacts a (candidateContactLabel i j) := by
  by_cases hij : i = j
  · subst j
    simp [inner_self_eq_norm_sq_to_K, (candidate_is_configuration a (physical_mem_Ioo a ha)).1 i]
  obtain ⟨ha0,ha1⟩ := physical_mem_Ioo a ha
  have hr : (Real.sqrt (1-a))^2 = 1-a := Real.sq_sqrt (by linarith)
  have hh : (Real.sqrt a)^2 = a := Real.sq_sqrt ha0.le
  have hq : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hqn : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    norm_num [X, candidateContactLabel, contacts, PiLp.inner_apply, Fin.sum_univ_succ] at *
  all_goals try dsimp
  all_goals field_simp
  all_goals ring_nf
  all_goals try simp only [hr, hh, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  all_goals ring








#check CandidateGramContract
#print axioms CandidateGramContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_geometry.N_distance_domain =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

def DistanceDomainContract : Prop := ∀ x y : Point, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y →
  (-1 ≤ inner ℝ x y ∧ inner ℝ x y < 1) ∧
  0 < ‖x-y‖ ∧ ‖x-y‖^2 = 2-2*inner ℝ x y
theorem geometry_distance_domain : DistanceDomainContract := by
  intro x y hx hy hne
  have hb := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at hb
  have hsq := norm_sub_sq_real x y
  rw [hx, hy] at hsq
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨⟨(abs_le.mp hb).1, ?_⟩, hp, ?_⟩
  · nlinarith [sq_pos_of_pos hp]
  · nlinarith

#check geometry_distance_domain
#print axioms geometry_distance_domain
#check DistanceDomainContract
#print axioms DistanceDomainContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_geometry.N_contact_cardinalities =====================
section


noncomputable section
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Blueprint.Thomson.Finite

def candidateNeighborLabels (i : Fin 8) (r : Fin 4) : Finset (Fin 8) :=
  Finset.univ.filter (fun j => i ≠ j ∧ candidateContactLabel i j = r)

def candidatePairLabels (r : Fin 4) : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ candidateContactLabel p.1 p.2 = r)

def candidateTriangleLabels (i j k : Fin 8) : Fin 3 → Fin 4 :=
  ![candidateContactLabel i j, candidateContactLabel i k, candidateContactLabel j k]

def candidateTriangleOrbit (r : Fin 5) : Finset (Fin 8 × Fin 8 × Fin 8) :=
  Finset.univ.filter (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    candidateTriangleLabels p.1 p.2.1 p.2.2 ∈ contactLabelOrbit r)

def candidateNeighborCount : Fin 4 → ℕ := ![2,1,2,2]
def candidatePairCount : Fin 4 → ℕ := ![8,4,8,8]
def candidateTriangleCount : Fin 5 → ℕ := ![8,8,8,16,16]

def candidateNeighbors (a : ℝ) (i : Fin 8) (r : Fin 4) : Finset (Fin 8) :=
  Finset.univ.filter (fun j => i ≠ j ∧ inner ℝ (X a i) (X a j) = contacts a r)

def candidatePairs (a : ℝ) (r : Fin 4) : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ inner ℝ (X a p.1) (X a p.2) = contacts a r)

def candidateRealTriangle (a : ℝ) (i j k : Fin 8) : Fin 3 → ℝ :=
  ![inner ℝ (X a i) (X a j), inner ℝ (X a i) (X a k), inner ℝ (X a j) (X a k)]

def candidateTriangles (a : ℝ) (r : Fin 5) : Finset (Fin 8 × Fin 8 × Fin 8) :=
  Finset.univ.filter (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    candidateRealTriangle a p.1 p.2.1 p.2.2 ∈ contactRealOrbit a r)

def ContactCardinalityContract : Prop := ∀ a : ℝ, physical a →
  Function.Injective (X a) ∧
  (∀ i r, (candidateNeighbors a i r).card = candidateNeighborCount r) ∧
  (∀ r, (candidatePairs a r).card = candidatePairCount r) ∧
  (∀ r, (candidateTriangles a r).card = candidateTriangleCount r)





theorem candidatePairLabels_card : ∀ r,
    (candidatePairLabels r).card = candidatePairCount r := by decide

























































#check ContactCardinalityContract
#print axioms ContactCardinalityContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_geometry.N_energy_normalization =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def EnergyNormalizationContract : Prop := ∀ s : ℝ, 0 ≤ s →
  ∀ Y : Configuration, IsConfiguration Y →
    (s = 0 → E s Y = Ehat s Y) ∧ (0 < s → E s Y = s*Ehat s Y+28)
theorem pair_energy_log (x y : Point) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    -Real.log ‖x-y‖ = phi 0 (inner ℝ x y) := by
  have h := norm_sub_sq_real x y
  rw [hx,hy] at h
  have he : 2-2*inner ℝ x y = ‖x-y‖^2 := by nlinarith
  rw [phi_zero, he, Real.log_pow]
  ring

theorem pair_energy_riesz (s : ℝ) (hs : s ≠ 0) (x y : Point)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x-y‖^(-s) = s*phi s (inner ℝ x y)+1 := by
  have h := norm_sub_sq_real x y
  rw [hx,hy] at h
  have he : 2-2*inner ℝ x y = ‖x-y‖^2 := by nlinarith
  have hp : (‖x-y‖^2)^(-s/2) = ‖x-y‖^(-s) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg (x-y)) 2]
    congr 1
    ring
  rw [phi_of_ne_zero s _ hs, he, hp]
  field_simp
  <;> ring

theorem PairSum_one : PairSum (fun _ _ => 1) = 28 := by
  have h : (∑ i : Fin 8, ∑ j : Fin 8 with i < j, (1 : ℕ)) = 28 := by decide
  change (∑ i : Fin 8, ∑ j : Fin 8 with i < j, (1 : ℝ)) = 28
  simpa only [Nat.cast_sum, Nat.cast_one, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ℝ)) h

theorem PairSum_add (f g : Fin 8 → Fin 8 → ℝ) :
    PairSum (fun i j => f i j+g i j) = PairSum f+PairSum g := by
  simp [PairSum, Finset.sum_add_distrib]

theorem PairSum_mul (s : ℝ) (f : Fin 8 → Fin 8 → ℝ) :
    PairSum (fun i j => s*f i j) = s*PairSum f := by
  simp [PairSum, Finset.mul_sum]

theorem geometry_energy_normalization : EnergyNormalizationContract := by
  intro s hs Y hY
  constructor
  · intro hs0
    subst s
    simp only [E, Ehat, PairSum, if_pos rfl]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact pair_energy_log (Y i) (Y j) (hY.1 i) (hY.1 j)
  · intro hs0
    have hsne : s ≠ 0 := ne_of_gt hs0
    have he : E s Y = PairSum (fun i j => s*phi s (inner ℝ (Y i) (Y j))+1) := by
      unfold E PairSum
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [if_neg hsne]
      exact pair_energy_riesz s hsne (Y i) (Y j) (hY.1 i) (hY.1 j)
    rw [he, PairSum_add, PairSum_mul, PairSum_one]
    rfl

#check geometry_energy_normalization
#print axioms geometry_energy_normalization
#check EnergyNormalizationContract
#print axioms EnergyNormalizationContract
end Blueprint.Thomson.Finite
end
end
