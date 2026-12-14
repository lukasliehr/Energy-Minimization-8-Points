import AllS.Units.N_F.All
import AllS.Units.N_GI.N_cube_k4_noE.All
import AllS.Units.N_FI.N_moment_kernels.All
import Mathlib.Order.Fin.Tuple
import Mathlib.LinearAlgebra.Matrix.Symmetric
import AllS.Units.N_FI.N_generic_moments.All
import Blueprint.All
import AllS.Units.N_GI.N_matching_delete.All
import AllS.Units.N_FI.N_newton_hermite.All

/-! Amalgamation (`tools/pilot/merge.py`) of 9 modules, in this order:
  AllS.Units.N_FI.N_gram_map.N_family_and_map
  AllS.Units.N_FI.N_gram_map.N_linear_degree
  AllS.Units.N_FI.N_gram_map.N_physical_entries
  AllS.Units.N_FI.N_counting.N_moment_identity
  AllS.Units.N_FI.N_counting.N_pair_identity
  AllS.Units.N_FI.N_moment_pos.N_weighted_outer_products
  AllS.Units.N_FI.N_certificate.N_typed_contract
  AllS.Units.N_FI.N_certificate.N_balanced_target
  AllS.Units.N_FI.N_moment_pos.N_nonnegative_pairing
-/

-- ===================== AllS.Units.N_FI.N_gram_map.N_family_and_map =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- Scalar blocks are ordered exactly as the mathematical kernel declaration. -/
instance : Fintype ScalarBlockName where
  elems := {.m0Plus,.m0Sign,.m0Standard,.m1Even,.m1Odd,.mdetPlus,.mdetSign,.mdetStandard}
  complete := by intro b;cases b <;> simp

def scalarBlockDimension (b : ScalarBlockName) (d : ℕ) : ℕ :=
  match b with
  | .m0Plus => (freeRows (invariantTagList d).length (invariantPivots d)).length
  | .m0Sign => (freeRows (invariantTagList (d-3)).length (signPivots d)).length
  | .m0Standard => (freeRows (standardTagList d).length (standardPivots d)).length
  | .m1Even => (freeRows (parityTagList (d-1)).length (parityPivots false (d-1))).length
  | .m1Odd => (freeRows (parityTagList (d-1-1)).length (parityPivots true (d-1))).length
  | .mdetPlus => (freeRows (invariantTagList (d-2)).length (invariantPivots (d-2))).length
  | .mdetSign => (freeRows (invariantTagList (d-2-3)).length (signPivots (d-2))).length
  | .mdetStandard => (freeRows (standardTagList (d-2)).length (standardPivots (d-2))).length

def scalarBlockStandard : ScalarBlockName → Bool
  | .m0Standard | .mdetStandard => true
  | _ => false

def scalarWeightPoly : ScalarBlockName → Poly3
  | .m0Plus | .m0Sign | .m0Standard => 1
  | .m1Even | .m1Odd => edgeWeightPoly
  | .mdetPlus | .mdetSign | .mdetStandard => determinantWeightPoly

def scalarFeature (b : ScalarBlockName) (a : ℝ) (d : ℕ) (component : Fin 2)
    (i : Fin (scalarBlockDimension b d)) : Poly3 :=
  (((scalarBlockFeatures b a d)[component.val]?.getD [])[i.val]?).getD 0

def scalarBilinearKernel (b : ScalarBlockName) (a : ℝ) (d : ℕ)
    (i j : Fin (scalarBlockDimension b d)) : Poly3 :=
  reynolds (scalarWeightPoly b*(scalarFeature b a d 0 i*scalarFeature b a d 0 j+
    MvPolynomial.C (if scalarBlockStandard b then (1/3 : ℝ) else 0)*
      (scalarFeature b a d 1 i*scalarFeature b a d 1 j)))

abbrev GramBlock (d : ℕ) := Sum (Fin d) ScalarBlockName

def gramBlockDimension (d : ℕ) : GramBlock d → ℕ
  | .inl k => d-k.val
  | .inr b => scalarBlockDimension b d

abbrev MomentPivots (d : ℕ) := ∀ k : Fin d,Fin (d-k.val+1)

/-- Free rows are ascending, via the order preserving successor-above map. -/
def momentKernelMatrix (a : ℝ) (d : ℕ) (p : MomentPivots d) (k : Fin d) :
    Matrix (Fin (d-k.val+1)) (Fin (d-k.val)) ℝ := fun r i =>
  momentNullspaceColumn (fun r => momentP k.val r.val a) (p k) r (finSuccAboveEquiv (p k) i)

def momentBilinearKernel (a : ℝ) (d : ℕ) (p : MomentPivots d) (k : Fin d)
    (i j : Fin (d-k.val)) : Poly3 :=
  ∑ r : Fin (d-k.val+1),∑ c : Fin (d-k.val+1),
    MvPolynomial.C (momentKernelMatrix a d p k r i*momentKernelMatrix a d p k c j)*
      kernelRPoly k.val r.val c.val

def gramKernel (a : ℝ) (d : ℕ) (p : MomentPivots d) (b : GramBlock d) :
    Matrix (Fin (gramBlockDimension d b)) (Fin (gramBlockDimension d b)) Poly3 :=
  match b with
  | .inl k => momentBilinearKernel a d p k
  | .inr b => scalarBilinearKernel b a d

abbrev GramMatrices (d : ℕ) :=
  ∀ b : GramBlock d,Matrix (Fin (gramBlockDimension d b)) (Fin (gramBlockDimension d b)) ℝ

def gramSymmetricSubmodule (d : ℕ) : Submodule ℝ (GramMatrices d) where
  carrier := {W | ∀ b,(W b).IsSymm}
  zero_mem' := by intro b;exact Matrix.isSymm_zero
  add_mem' := by intro W V hW hV b;exact (hW b).add (hV b)
  smul_mem' := by intro c W hW b;exact (hW b).smul c

/-- A finite product of symmetric physical matrices. There is no square-root-two
normalization in this representation. Zero dimensional blocks are harmless. -/
abbrev GramFamily (d : ℕ) := gramSymmetricSubmodule d

def gramPoly (a : ℝ) (d : ℕ) (p : MomentPivots d) (W : GramFamily d) : Poly3 :=
  ∑ b : GramBlock d,∑ i,∑ j,MvPolynomial.C (W.val b i j)*gramKernel a d p b i j

def GramFamilyMapContract : Prop :=
  (∀ d,∀ W : GramFamily d,∀ b,(W.val b).IsSymm) ∧
  (∀ a d p W,gramPoly a d p W=
    ∑ b : GramBlock d,∑ i,∑ j,MvPolynomial.C (W.val b i j)*gramKernel a d p b i j) ∧
  (∀ a d p k r i,momentKernelMatrix a d p k r i=
    (if r=(p k).succAbove i then 1 else 0)-
      (momentP k.val ((p k).succAbove i).val a/momentP k.val (p k).val a)*
        (if r=p k then 1 else 0))








end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_gram_map.N_linear_degree =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
open MvPolynomial

set_option maxHeartbeats 0

def GramLinearDegreeContract : Prop :=
  (∀ a d p,∀ V W : GramFamily d,∀ c : ℝ,
    gramPoly a d p (V+c • W)=gramPoly a d p V+c • gramPoly a d p W) ∧
  (∀ a d p,∀ W : GramFamily d,(gramPoly a d p W).IsSymmetric) ∧
  (∀ a,physical a → ∀ d,6≤d → ∀ p,∀ W : GramFamily d,(gramPoly a d p W).totalDegree ≤ 2*d)

theorem reynolds_rename (p : Poly3) (σ : Equiv.Perm (Fin 3)) :
    reynolds (rename σ p)=reynolds p := by
  change (6 : ℝ)⁻¹ • (∑ τ : Equiv.Perm (Fin 3),rename τ (rename σ p))=_
  have hs : (∑ τ : Equiv.Perm (Fin 3),rename τ (rename σ p))=
      ∑ τ : Equiv.Perm (Fin 3),rename τ p := by
    simp only [rename_rename]
    change (∑ τ : Equiv.Perm (Fin 3),rename (τ*σ) p)=_
    exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ : Equiv.Perm (Fin 3) => rename τ p)
  rw [hs]
  rfl

theorem reynolds_isSymmetric (p : Poly3) : (reynolds p).IsSymmetric := by
  intro σ
  change rename σ ((6 : ℝ)⁻¹ • ∑ τ : Equiv.Perm (Fin 3),rename τ p)=_
  rw [map_smul,map_sum]
  have hs : (∑ τ : Equiv.Perm (Fin 3),rename σ (rename τ p))=
      ∑ τ : Equiv.Perm (Fin 3),rename τ p := by
    simp only [rename_rename]
    change (∑ τ : Equiv.Perm (Fin 3),rename (σ*τ) p)=_
    exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin 3) => rename τ p)
  rw [hs]
  rfl

theorem symmetric_sum {ι : Type*} (s : Finset ι) (f : ι → Poly3)
    (hf : ∀ i∈s,(f i).IsSymmetric) : (∑ i∈s,f i).IsSymmetric := by
  intro σ
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i hi => hf i hi σ)

theorem rename_repeatSubst (p : Poly3) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    rename σ (repeatSubst i p)=repeatSubst (σ i) p := by
  have h : (rename σ).comp (repeatSubst i)=repeatSubst (σ i) := by
    ext j
    fin_cases j <;> simp [repeatSubst]
  exact congrArg (fun f : Poly3 →ₐ[ℝ] Poly3 => f p) h

theorem repeatSum_isSymmetric (p : Poly3) :
    (repeatSubst 0 p+repeatSubst 1 p+repeatSubst 2 p).IsSymmetric := by
  have he : repeatSubst 0 p+repeatSubst 1 p+repeatSubst 2 p=
      ∑ i : Fin 3,repeatSubst i p := by simp [Fin.sum_univ_succ];ring
  rw [he]
  intro σ
  simp only [map_sum,rename_repeatSubst]
  exact Equiv.sum_comp σ (fun i => repeatSubst i p)

theorem kernelRPoly_isSymmetric (k i j : ℕ) : (kernelRPoly k i j).IsSymmetric := by
  have he : kernelRPoly k i j=C 6*kernelSPoly k i j+
      (repeatSubst 0 (kernelSPoly k i j)+repeatSubst 1 (kernelSPoly k i j)+repeatSubst 2 (kernelSPoly k i j))+
      C (if k=0 then (1/7 : ℝ) else 0) := by simp only [kernelRPoly];ring
  rw [he]
  exact (((MvPolynomial.IsSymmetric.C 6).mul (reynolds_isSymmetric _)).add
    (repeatSum_isSymmetric _)).add (MvPolynomial.IsSymmetric.C _)

theorem gramKernel_isSymmetric (a : ℝ) (d : ℕ) (p : MomentPivots d) (b : GramBlock d)
    (i j : Fin (gramBlockDimension d b)) : (gramKernel a d p b i j).IsSymmetric := by
  cases b with
  | inl k =>
    change (momentBilinearKernel a d p k i j).IsSymmetric
    apply symmetric_sum
    intro r hr
    apply symmetric_sum
    intro c hc
    exact (MvPolynomial.IsSymmetric.C _).mul (kernelRPoly_isSymmetric _ _ _)
  | inr b => exact reynolds_isSymmetric _

theorem gramPoly_isSymmetric (a : ℝ) (d : ℕ) (p : MomentPivots d) (W : GramFamily d) :
    (gramPoly a d p W).IsSymmetric := by
  apply symmetric_sum
  intro b hb
  apply symmetric_sum
  intro i hi
  apply symmetric_sum
  intro j hj
  exact (MvPolynomial.IsSymmetric.C _).mul (gramKernel_isSymmetric a d p b i j)









theorem scalarFeature_degree (a : ℝ) (ha : physical a) (d : ℕ) (hd : 6≤d)
    (b : ScalarBlockName) (c : Fin 2) (i : Fin (scalarBlockDimension b d)) :
    (scalarFeature b a d c i).totalDegree ≤ scalarBlockAllowance b d := by
  unfold scalarFeature
  cases hg : (scalarBlockFeatures b a d)[c.val]? with
  | none => simp [hg]
  | some g =>
    simp only [hg,Option.getD_some]
    cases hf : g[i.val]? with
    | none => simp [hf]
    | some f =>
      simp only [hf,Option.getD_some]
      exact (scalarBlockFeatures_spec a ha d hd b g (List.mem_of_getElem? hg) f
        (List.mem_of_getElem? hf)).1

def scalarWeightDegree : ScalarBlockName → ℕ
  | .m0Plus | .m0Sign | .m0Standard => 0
  | .m1Even | .m1Odd => 2
  | .mdetPlus | .mdetSign | .mdetStandard => 3

theorem scalarWeightPoly_degree (b : ScalarBlockName) :
    (scalarWeightPoly b).totalDegree ≤ scalarWeightDegree b := by
  have he : edgeWeightPoly.totalDegree ≤ 2 := by
    apply polyDegree_sub_le <;> simp
  have hdet : determinantWeightPoly.totalDegree ≤ 3 := by
    have heq : determinantWeightPoly=1+C 2*(MvPolynomial.X 0*MvPolynomial.X 1*MvPolynomial.X 2)-
        (MvPolynomial.X 0^2+MvPolynomial.X 1^2+MvPolynomial.X 2^2) := by
      simp only [determinantWeightPoly,map_ofNat];ring
    rw [heq]
    apply polyDegree_sub_le
    · apply polyDegree_add_le
      · simp
      · have h := polyDegree_mul_le (MvPolynomial.X 0*MvPolynomial.X 1 : Poly3)
            (MvPolynomial.X 2) 2 1 (by simpa using totalDegree_mul (MvPolynomial.X 0 : Poly3) (MvPolynomial.X 1)) (by simp)
        exact (polyDegree_C_mul_le 2 _).trans h
    · apply polyDegree_add_le
      · apply polyDegree_add_le <;> simp
      · simp
  cases b <;> first | exact he | exact hdet | simp [scalarWeightPoly,scalarWeightDegree]

theorem scalarBilinearKernel_degree (a : ℝ) (ha : physical a) (d : ℕ) (hd : 6≤d)
    (b : ScalarBlockName) (i j : Fin (scalarBlockDimension b d)) :
    (scalarBilinearKernel b a d i j).totalDegree ≤ 2*d := by
  apply (reynolds_degree _).trans
  have hplus := polyDegree_mul_le _ _ _ _ (scalarFeature_degree a ha d hd b 0 i)
    (scalarFeature_degree a ha d hd b 0 j)
  have hminus := polyDegree_mul_le _ _ _ _ (scalarFeature_degree a ha d hd b 1 i)
    (scalarFeature_degree a ha d hd b 1 j)
  have hsum := polyDegree_add_le _ _ _ hplus ((polyDegree_C_mul_le (if scalarBlockStandard b then (1/3 : ℝ) else 0) _).trans hminus)
  have h := polyDegree_mul_le _ _ _ _ (scalarWeightPoly_degree b) hsum
  apply h.trans
  cases b <;> simp only [scalarWeightDegree,scalarBlockAllowance] <;> omega

theorem gramKernel_degree (a : ℝ) (ha : physical a) (d : ℕ) (hd : 6≤d)
    (p : MomentPivots d) (b : GramBlock d) (i j : Fin (gramBlockDimension d b)) :
    (gramKernel a d p b i j).totalDegree ≤ 2*d := by
  cases b with
  | inl k =>
    apply totalDegree_finsetSum_le
    intro r hr
    apply totalDegree_finsetSum_le
    intro c hc
    apply (polyDegree_C_mul_le _ _).trans
    exact (kernelRPoly_degree k.val r.val c.val).trans (by have hr:=r.isLt;have hc:=c.isLt;omega)
  | inr b => exact scalarBilinearKernel_degree a ha d hd b i j

theorem gramPoly_degree (a : ℝ) (ha : physical a) (d : ℕ) (hd : 6≤d)
    (p : MomentPivots d) (W : GramFamily d) : (gramPoly a d p W).totalDegree ≤ 2*d := by
  apply totalDegree_finsetSum_le
  intro b hb
  apply totalDegree_finsetSum_le
  intro i hi
  apply totalDegree_finsetSum_le
  intro j hj
  exact (polyDegree_C_mul_le _ _).trans (gramKernel_degree a ha d hd p b i j)








end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_gram_map.N_physical_entries =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
open MvPolynomial

set_option maxHeartbeats 0

def physicalSymmetricEntry {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun r c => (if r=i ∧ c=j then 1 else 0)+(if r=j ∧ c=i then 1 else 0)

def gramBlockPoly (a : ℝ) (d : ℕ) (p : MomentPivots d) (b : GramBlock d)
    (W : Matrix (Fin (gramBlockDimension d b)) (Fin (gramBlockDimension d b)) ℝ) : Poly3 :=
  ∑ i,∑ j,C (W i j)*gramKernel a d p b i j

def GramPhysicalEntryContract : Prop := ∀ a d p b,
  ∀ i j : Fin (gramBlockDimension d b),i<j →
    (physicalSymmetricEntry i j).IsSymm ∧
      gramBlockPoly a d p b (physicalSymmetricEntry i j)=C 2*gramKernel a d p b i j

theorem kernelQPoly_swap (k : ℕ) :
    rename (Equiv.swap (0 : Fin 3) 1) (kernelQPoly k)=kernelQPoly k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kernelQPoly]
  | one => simp only [kernelQPoly,map_sub,map_mul,rename_X,Equiv.swap_apply_left,Equiv.swap_apply_right,show Equiv.swap (0 : Fin 3) 1 2=2 by decide];ring
  | more k hk hk1 =>
    simp only [kernelQPoly,map_sub,map_mul,map_pow,rename_X,rename_C,map_one,hk,hk1]
    simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,show Equiv.swap (0 : Fin 3) 1 2=2 by decide]
    ring

theorem kernelSPoly_transpose (k i j : ℕ) : kernelSPoly k i j=kernelSPoly k j i := by
  have h := reynolds_rename (MvPolynomial.X 0^i*MvPolynomial.X 1^j*kernelQPoly k)
    (Equiv.swap (0 : Fin 3) 1)
  have he : rename (Equiv.swap (0 : Fin 3) 1)
      (MvPolynomial.X 0^i*MvPolynomial.X 1^j*kernelQPoly k)=
      MvPolynomial.X 0^j*MvPolynomial.X 1^i*kernelQPoly k := by
    simp only [map_mul,map_pow,rename_X,kernelQPoly_swap]
    simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,show Equiv.swap (0 : Fin 3) 1 2=2 by decide]
    ring
  rw [he] at h
  exact h.symm

theorem kernelRPoly_transpose (k i j : ℕ) : kernelRPoly k i j=kernelRPoly k j i := by
  simp only [kernelRPoly,kernelSPoly_transpose k i j]

theorem gramKernel_transpose (a : ℝ) (d : ℕ) (p : MomentPivots d) (b : GramBlock d)
    (i j : Fin (gramBlockDimension d b)) : gramKernel a d p b i j=gramKernel a d p b j i := by
  cases b with
  | inl k =>
    change momentBilinearKernel a d p k i j=momentBilinearKernel a d p k j i
    unfold momentBilinearKernel
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro c hc
    rw [kernelRPoly_transpose k.val c.val r.val]
    congr 1
    congr 1
    ring
  | inr b =>
    change scalarBilinearKernel b a d i j=scalarBilinearKernel b a d j i
    unfold scalarBilinearKernel
    congr 1
    ring


































end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_counting.N_moment_identity =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

def MomentCountingContract : Prop := ∀ m k : ℕ, ∀ Y : Configuration,
  (∀ i, ‖Y i‖=1) → ∀ i j : Fin m,
    distinctPolySum Y (kernelRPoly k i.val j.val) = 6*canonicalMoment m k Y i j
theorem counting_moment_identity (m k : ℕ) (Y : Configuration) (hY : ∀ i, ‖Y i‖=1)
    (i j : Fin m) : distinctPolySum Y (kernelRPoly k i.val j.val) =
      6*canonicalMoment m k Y i j := by
  rw [canonicalMoment_eq_generic]
  convert! GenericMoments.sum_Rfun_eq_moment m k Y hY i j using 1
  apply congrArg DistinctSum
  funext r s t
  simp [polyOnTriples,GenericMoments.onTriples,kernelRPoly_eval]

#check counting_moment_identity
#print axioms counting_moment_identity
#check MomentCountingContract
#print axioms MomentCountingContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_counting.N_pair_identity =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def PairCountingContract : Prop := ∀ f : ℝ → ℝ, ∀ e : ℝ, ∀ Y : Configuration,
  DistinctSum (fun i j k => (f (inner ℝ (Y i) (Y j))+f (inner ℝ (Y i) (Y k))+
    f (inner ℝ (Y j) (Y k)))/3-e/28) =
      12*(PairSum (fun i j => f (inner ℝ (Y i) (Y j)))-e)
theorem offSum_eq_pairSum_add_transpose (f : Fin 8 → Fin 8 → ℝ) :
    GenericMoments.offSum f = PairSum f+PairSum (fun i j => f j i) := by
  have h (i j : Fin 8) : (if i ≠ j then f i j else 0) =
      (if i < j then f i j else 0)+(if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij,ne_of_lt hij,not_lt.mpr hij.le]
    · simp [hij]
    · simp [hij,ne_of_gt hij,not_lt.mpr hij.le]
  unfold GenericMoments.offSum PairSum
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_filter]
  congr 1
  rw [Finset.sum_comm]

theorem offSum_eq_twoPairSum (f : Fin 8 → Fin 8 → ℝ) (hf : ∀ i j, f i j=f j i) :
    GenericMoments.offSum f = 2*PairSum f := by
  rw [offSum_eq_pairSum_add_transpose]
  have he : (fun i j => f j i) = f := by funext i j; exact hf j i
  rw [he]
  ring

theorem counting_pair_identity : PairCountingContract := by
  intro f e Y
  let g : Fin 8 → Fin 8 → ℝ := fun i j => f (inner ℝ (Y i) (Y j))
  have hg : ∀ i j, g i j=g j i := by intro i j; simp [g,real_inner_comm]
  have he : (fun i j k => (g i j+g i k+g j k)/3-e/28) =
      (fun i j k => (1/3 : ℝ)*(g i j+g i k+g j k)+(-e/28)) := by
    funext i j k
    ring
  change GenericMoments.distinctSum (fun i j k => (g i j+g i k+g j k)/3-e/28) = _
  rw [he,GenericMoments.distinctSum_add,GenericMoments.distinctSum_mul,
    GenericMoments.distinctSum_add,GenericMoments.distinctSum_add,
    GenericMoments.distinctSum_pair,GenericMoments.distinctSum_pair13,
    GenericMoments.distinctSum_pair23,GenericMoments.distinctSum_const,
    offSum_eq_twoPairSum g hg]
  change (1/3 : ℝ)*(6*(2*PairSum g)+6*(2*PairSum g)+6*(2*PairSum g))+
    336*(-e/28)=12*(PairSum g-e)
  ring

#check counting_pair_identity
#print axioms counting_pair_identity
#check PairCountingContract
#print axioms PairCountingContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_moment_pos.N_weighted_outer_products =====================
section


noncomputable section
open scoped BigOperators InnerProductSpace
namespace Blueprint.Thomson.Finite
open MvPolynomial

set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Explicit finite positive weighted outer-product representation. -/
def WeightedOuterRep {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ N : ℕ,∃ w : Fin N → ℝ,∃ v : Fin N → Fin n → ℝ,
    (∀ t,0 ≤ w t) ∧ M=∑ t,w t • Matrix.vecMulVec (v t) (v t)

def gramBlockMoment (Y : Configuration) (a : ℝ) (d : ℕ) (p : MomentPivots d) (b : GramBlock d) :
    Matrix (Fin (gramBlockDimension d b)) (Fin (gramBlockDimension d b)) ℝ :=
  fun i j => distinctPolySum Y (gramKernel a d p b i j)

def WeightedOuterProductsContract : Prop := ∀ Y : Configuration,(∀ i,‖Y i‖=1) →
  ∀ a d p b,WeightedOuterRep (gramBlockMoment Y a d p b)

theorem weightedOuterRep_of_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → Fin n → ℝ) (hw : ∀ t,0 ≤ w t) :
    WeightedOuterRep (∑ t,w t • Matrix.vecMulVec (v t) (v t)) := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,w ∘ e,v ∘ e,fun t => hw (e t),?_⟩
  exact (Equiv.sum_comp e (fun t => w t • Matrix.vecMulVec (v t) (v t))).symm

theorem weightedOuterRep_posSemidef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : WeightedOuterRep M) : M.PosSemidef := by
  obtain ⟨N,w,v,hw,rfl⟩ := h
  apply Matrix.posSemidef_sum
  intro t ht
  have hv : (Matrix.vecMulVec (v t) (v t)).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (v t)
  exact hv.smul (hw t)

theorem weightedOuterRep_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : WeightedOuterRep M) (c : ℝ) (hc : 0 ≤ c) : WeightedOuterRep (c • M) := by
  obtain ⟨N,w,v,hw,rfl⟩ := h
  refine ⟨N,fun t => c*w t,v,fun t => mul_nonneg hc (hw t),?_⟩
  simp only [Finset.smul_sum,smul_smul]

theorem weightedOuterRep_congruence {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (h : WeightedOuterRep M) (B : Matrix (Fin n) (Fin m) ℝ) :
    WeightedOuterRep (B*M*B.transpose) := by
  obtain ⟨N,w,v,hw,rfl⟩ := h
  refine ⟨N,w,fun t => B.mulVec (v t),hw,?_⟩
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  congr 2
  ext i
  simp [Matrix.vecMul,Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm]

theorem canonicalMoment_outer (m k : ℕ) (Y : Configuration) (hY : ∀ i,‖Y i‖=1) :
    WeightedOuterRep (canonicalMoment m k Y) := by
  rw [canonicalMoment_eq_generic]
  obtain ⟨v,w,h⟩ := generic_moments_outer_product_identity m k Y hY
  have he : GenericMoments.momentMatrix m k Y=
      ∑ t : Fin 8 × Fin 2,(1 : ℝ) • Matrix.vecMulVec
        (if t.2=0 then v t.1 else w t.1) (if t.2=0 then v t.1 else w t.1) := by
    rw [h]
    ext r c
    simp [Fintype.sum_prod_type,Fin.sum_univ_succ,Matrix.vecMulVec,Matrix.sum_apply]
  rw [he]
  exact weightedOuterRep_of_sum _ _ (by intro t;norm_num)

theorem distinctPolySum_add (Y : Configuration) (f g : Poly3) :
    distinctPolySum Y (f+g)=distinctPolySum Y f+distinctPolySum Y g := by
  unfold distinctPolySum polyOnTriples
  simp only [map_add]
  exact GenericMoments.distinctSum_add _ _

theorem distinctPolySum_C_mul (Y : Configuration) (c : ℝ) (f : Poly3) :
    distinctPolySum Y (C c*f)=c*distinctPolySum Y f := by
  simp [distinctPolySum,polyOnTriples,DistinctSum,mul_ite,Finset.mul_sum]

theorem distinctPolySum_sum {ι : Type*} (Y : Configuration) (s : Finset ι) (f : ι → Poly3) :
    distinctPolySum Y (∑ i∈s,f i)=∑ i∈s,distinctPolySum Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [distinctPolySum,polyOnTriples,DistinctSum]
  | @insert i s hi h => simp only [Finset.sum_insert hi,distinctPolySum_add,h]

theorem gramBlockMoment_moment (Y : Configuration) (hY : ∀ i,‖Y i‖=1)
    (a : ℝ) (d : ℕ) (p : MomentPivots d) (k : Fin d) :
    gramBlockMoment Y a d p (.inl k)=(6 : ℝ) •
      ((momentKernelMatrix a d p k).transpose*canonicalMoment (d-k.val+1) k.val Y*
        momentKernelMatrix a d p k) := by
  ext i j
  change Fin (d-k.val) at i j
  change distinctPolySum Y (momentBilinearKernel a d p k i j)=
    (6 : ℝ)*((momentKernelMatrix a d p k).transpose*canonicalMoment (d-k.val+1) k.val Y*
      momentKernelMatrix a d p k) i j
  simp only [momentBilinearKernel,distinctPolySum_sum,distinctPolySum_C_mul,
    counting_moment_identity _ _ Y hY,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem determinantWeightPoly_isSymmetric : determinantWeightPoly.IsSymmetric := by
  have he : determinantWeightPoly=invariantSubst
      (1+C 2*MvPolynomial.X 2-MvPolynomial.X 0^2+C 2*MvPolynomial.X 1) := by
    simp [determinantWeightPoly,invariantSubst,sigma,e2,e3]
    norm_num only [map_ofNat]
    ring
  rw [he]
  exact invariantSubst_symmetric _

def sphericalTriple (x y z : Point) : Fin 3 → ℝ :=
  ![inner ℝ x y,inner ℝ x z,inner ℝ y z]

theorem scalarWeight_eval_nonneg (b : ScalarBlockName) (x y z : Point)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) (σ : Equiv.Perm (Fin 3)) :
    0 ≤ MvPolynomial.eval (sphericalTriple x y z ∘ σ) (scalarWeightPoly b) := by
  have hedge : 0 ≤ MvPolynomial.eval (sphericalTriple x y z ∘ σ) edgeWeightPoly := by
    simp only [edgeWeightPoly,map_sub,map_one,map_pow,eval_X,Function.comp_apply]
    generalize he : σ 0=q
    fin_cases q
    · exact sub_nonneg.mpr (unit_inner_square_le_one x y hx hy)
    · exact sub_nonneg.mpr (unit_inner_square_le_one x z hx hz)
    · exact sub_nonneg.mpr (unit_inner_square_le_one y z hy hz)
  have hdet : 0 ≤ MvPolynomial.eval (sphericalTriple x y z ∘ σ) determinantWeightPoly := by
    rw [← MvPolynomial.eval_rename,determinantWeightPoly_isSymmetric σ]
    simpa only [sphericalTriple,determinantWeightPoly_eval] using gramDetScalar_nonneg x y z hx hy hz
  cases b <;> first | exact hedge | exact hdet | simp [scalarWeightPoly]

def scalarComponentWeight (b : ScalarBlockName) (c : Fin 2) : ℝ :=
  if c=0 then 1 else if scalarBlockStandard b then 1/3 else 0

theorem scalarComponentWeight_nonneg (b : ScalarBlockName) (c : Fin 2) :
    0 ≤ scalarComponentWeight b c := by
  unfold scalarComponentWeight
  split_ifs <;> norm_num

theorem eval_reynolds_sum (x : Fin 3 → ℝ) (f : Poly3) :
    MvPolynomial.eval x (reynolds f)=(1/6 : ℝ)*
      ∑ σ : Equiv.Perm (Fin 3),MvPolynomial.eval (x ∘ σ) f := by
  simp only [reynolds,LinearMap.smul_apply,LinearMap.sum_apply,AlgHom.toLinearMap_apply,
    MvPolynomial.smul_eval,map_sum,MvPolynomial.eval_rename,smul_eq_mul,one_div]

theorem scalarBilinearKernel_eval (x : Fin 3 → ℝ) (b : ScalarBlockName) (a : ℝ) (d : ℕ)
    (i j : Fin (scalarBlockDimension b d)) :
    MvPolynomial.eval x (scalarBilinearKernel b a d i j)=
      ∑ σ : Equiv.Perm (Fin 3),∑ c : Fin 2,
        (1/6 : ℝ)*MvPolynomial.eval (x ∘ σ) (scalarWeightPoly b)*scalarComponentWeight b c*
          MvPolynomial.eval (x ∘ σ) (scalarFeature b a d c i)*
          MvPolynomial.eval (x ∘ σ) (scalarFeature b a d c j) := by
  rw [scalarBilinearKernel,eval_reynolds_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Fin.sum_univ_two]
  simp only [scalarComponentWeight,eq_self_iff_true,if_true,if_neg (show (1 : Fin 2)≠0 by decide),
    map_mul,map_add,eval_C]
  ring

abbrev ScalarOuterIndex := (Fin 8 × Fin 8 × Fin 8) × Equiv.Perm (Fin 3) × Fin 2

def scalarOuterWeight (Y : Configuration) (b : ScalarBlockName) (t : ScalarOuterIndex) : ℝ :=
  if t.1.1≠t.1.2.1 ∧ t.1.2.1≠t.1.2.2 ∧ t.1.2.2≠t.1.1 then
    (1/6)*MvPolynomial.eval
      (sphericalTriple (Y t.1.1) (Y t.1.2.1) (Y t.1.2.2) ∘ t.2.1) (scalarWeightPoly b)*
      scalarComponentWeight b t.2.2 else 0

def scalarOuterVector (Y : Configuration) (b : ScalarBlockName) (a : ℝ) (d : ℕ)
    (t : ScalarOuterIndex) (i : Fin (scalarBlockDimension b d)) : ℝ :=
  MvPolynomial.eval (sphericalTriple (Y t.1.1) (Y t.1.2.1) (Y t.1.2.2) ∘ t.2.1)
    (scalarFeature b a d t.2.2 i)

theorem scalarOuterWeight_nonneg (Y : Configuration) (hY : ∀ i,‖Y i‖=1)
    (b : ScalarBlockName) (t : ScalarOuterIndex) : 0 ≤ scalarOuterWeight Y b t := by
  unfold scalarOuterWeight
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) (scalarWeight_eval_nonneg b _ _ _
      (hY _) (hY _) (hY _) _)) (scalarComponentWeight_nonneg b _)
  · exact le_rfl

set_option backward.isDefEq.respectTransparency false in
theorem gramBlockMoment_scalar (Y : Configuration) (a : ℝ) (d : ℕ) (p : MomentPivots d)
    (b : ScalarBlockName) : gramBlockMoment Y a d p (.inr b)=
      ∑ t : ScalarOuterIndex,scalarOuterWeight Y b t • Matrix.vecMulVec
        (scalarOuterVector Y b a d t) (scalarOuterVector Y b a d t) := by
  ext i j
  change Fin (scalarBlockDimension b d) at i j
  change distinctPolySum Y (scalarBilinearKernel b a d i j)=
    (∑ t : ScalarOuterIndex,scalarOuterWeight Y b t • Matrix.vecMulVec
      (scalarOuterVector Y b a d t) (scalarOuterVector Y b a d t)) i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec,Matrix.of_apply]
  simp only [distinctPolySum,DistinctSum,polyOnTriples,scalarBilinearKernel_eval,
    Fintype.sum_prod_type,Matrix.sum_apply,Finset.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec,
    scalarOuterWeight,scalarOuterVector,sphericalTriple]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : x≠y ∧ y≠z ∧ z≠x
  · rw [if_pos h]
    simp_rw [if_pos h]
    apply Finset.sum_congr rfl
    intro σ hσ
    apply Finset.sum_congr rfl
    intro c hc
    ring
  · rw [if_neg h]
    simp_rw [if_neg h]
    simp

theorem moment_pos_weighted_outer_products : WeightedOuterProductsContract := by
  intro Y hY a d p b
  cases b with
  | inl k =>
    rw [gramBlockMoment_moment Y hY]
    have h := weightedOuterRep_congruence _ (canonicalMoment_outer (d-k.val+1) k.val Y hY)
      (momentKernelMatrix a d p k).transpose
    simp only [Matrix.transpose_transpose] at h
    exact weightedOuterRep_smul _ h 6 (by norm_num)
  | inr b =>
    rw [gramBlockMoment_scalar]
    exact weightedOuterRep_of_sum _ _ (scalarOuterWeight_nonneg Y hY b)

#check moment_pos_weighted_outer_products
#print axioms moment_pos_weighted_outer_products
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_certificate.N_typed_contract =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- The finite checker has exactly these four polynomial degrees. -/
def ActiveDegree (D : ℕ) : Prop := D=12 ∨ D=14 ∨ D=16 ∨ D=18

def ValidMomentPivots {d : ℕ} (p : MomentPivots d) : Prop :=
  ∀ k : Fin d,∃ j : Fin 11,momentPivotKey j=(k.val,(p k).val)

def univariateLift (i : Fin 3) (H : Polynomial ℝ) : Poly3 :=
  Polynomial.aeval (MvPolynomial.X i) H

def averagedPolynomial (H : Polynomial ℝ) : Poly3 :=
  MvPolynomial.C (1/3 : ℝ)*(univariateLift 0 H+univariateLift 1 H+univariateLift 2 H)

def centeredPolynomial (H : Polynomial ℝ) (energy : ℝ) : Poly3 :=
  averagedPolynomial H-MvPolynomial.C (energy/28)

def normalizedTarget (s a β : ℝ) (m : Fin 5 → ℕ) : Poly3 :=
  MvPolynomial.C β*centeredPolynomial (hermitePolynomial s a m) (Ehat s (X a))

/-- Mathematical certificate only: the source models and arithmetic receipts
are used to construct this proposition, never stored as trusted flags. -/
structure Certificate (s a : ℝ) (D : ℕ) (m : Fin 5 → ℕ) : Prop where
  s_nonneg : 0 ≤ s
  physical_a : physical a
  root : F s a=0
  degree_active : ActiveDegree D
  profile_valid : Profile.Valid D m
  witness : ∃ p : MomentPivots (D/2),∃ β : ℝ,∃ W : GramFamily (D/2),
    ValidMomentPivots p ∧ 0<β ∧ (∀ b,(W.val b).PosDef) ∧
      gramPoly a (D/2) p W=normalizedTarget s a β m

def CertificateTypedContract : Prop :=
  (∀ D,ActiveDegree D → 6≤D/2 ∧ D/2≤9 ∧ 2*(D/2)=D) ∧
  (∀ M : Matrix (Fin 0) (Fin 0) ℝ,M.PosDef) ∧
  (∀ s a D m,Certificate s a D m → 0 ≤ s ∧ physical a ∧ F s a=0 ∧
    Profile.Valid D m ∧ ∃ p : MomentPivots (D/2),∃ β : ℝ,∃ W : GramFamily (D/2),
      ValidMomentPivots p ∧ 0<β ∧ (∀ b,(W.val b).PosDef) ∧
      gramPoly a (D/2) p W=normalizedTarget s a β m)

theorem activeDegree_half {D : ℕ} (h : ActiveDegree D) : 6≤D/2 ∧ D/2≤9 ∧ 2*(D/2)=D := by
  rcases h with rfl | rfl | rfl | rfl <;> norm_num















end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_certificate.N_balanced_target =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

def polyPairEnergy (H : Polynomial ℝ) (Y : Configuration) : ℝ :=
  PairSum (fun i j => H.eval (inner ℝ (Y i) (Y j)))

theorem univariateLift_eval (x : Fin 3 → ℝ) (i : Fin 3) (H : Polynomial ℝ) :
    MvPolynomial.eval x (univariateLift i H)=H.eval (x i) := by
  unfold univariateLift
  induction H using Polynomial.induction_on' with
  | add H K hH hK => simp only [map_add,hH,hK,Polynomial.eval_add]
  | monomial n c => simp [univariateLift,Polynomial.aeval_monomial]

theorem averagedPolynomial_eval (x : Fin 3 → ℝ) (H : Polynomial ℝ) :
    MvPolynomial.eval x (averagedPolynomial H)=(H.eval (x 0)+H.eval (x 1)+H.eval (x 2))/3 := by
  simp [averagedPolynomial,univariateLift_eval]
  ring

theorem centeredPolynomial_eval (x : Fin 3 → ℝ) (H : Polynomial ℝ) (e : ℝ) :
    MvPolynomial.eval x (centeredPolynomial H e)=
      (H.eval (x 0)+H.eval (x 1)+H.eval (x 2))/3-e/28 := by
  simp [centeredPolynomial,averagedPolynomial_eval]



















def BalancedTargetContract : Prop := ∀ H Halt : Polynomial ℝ,∀ β c : ℝ,
  Halt=Polynomial.C β*H+Polynomial.C c → ∀ Y : Configuration,
    polyPairEnergy Halt Y=β*polyPairEnergy H Y+28*c ∧
    centeredPolynomial Halt (polyPairEnergy Halt Y)=
      MvPolynomial.C β*centeredPolynomial H (polyPairEnergy H Y)








end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_moment_pos.N_nonnegative_pairing =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def gramMatrixPairing {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i,∑ j,W i j*M i j

def GramPairingNonnegativeContract : Prop := ∀ a d p,∀ W : GramFamily d,
  (∀ b,(W.val b).PosSemidef) → ∀ Y : Configuration,(∀ i,‖Y i‖=1) →
    0 ≤ distinctPolySum Y (gramPoly a d p W)

theorem gramMatrixPairing_sum {n : ℕ} {ι : Type*}
    (W : Matrix (Fin n) (Fin n) ℝ) (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℝ) :
    gramMatrixPairing W (∑ t∈s,f t)=∑ t∈s,gramMatrixPairing W (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gramMatrixPairing]
  | @insert t s ht h =>
    simp only [Finset.sum_insert ht]
    rw [show gramMatrixPairing W (f t+∑ x∈s,f x)=
        gramMatrixPairing W (f t)+gramMatrixPairing W (∑ x∈s,f x) by
      simp [gramMatrixPairing,mul_add,Finset.sum_add_distrib]]
    rw [h]

theorem gramMatrixPairing_smul {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    gramMatrixPairing W (c • M)=c*gramMatrixPairing W M := by
  simp only [gramMatrixPairing,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem gramMatrixPairing_outer {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    gramMatrixPairing W (Matrix.vecMulVec v v)=dotProduct v (W.mulVec v) := by
  simp only [gramMatrixPairing,Matrix.vecMulVec,Matrix.of_apply,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem gramMatrixPairing_nonneg {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.PosSemidef) (hM : WeightedOuterRep M) : 0 ≤ gramMatrixPairing W M := by
  obtain ⟨N,w,v,hw,rfl⟩ := hM
  rw [gramMatrixPairing_sum]
  apply Finset.sum_nonneg
  intro t ht
  rw [gramMatrixPairing_smul,gramMatrixPairing_outer]
  exact mul_nonneg (hw t) (by simpa only [star_trivial] using hW.dotProduct_mulVec_nonneg (v t))

theorem distinct_gramPoly_pairing (Y : Configuration) (a : ℝ) (d : ℕ)
    (p : MomentPivots d) (W : GramFamily d) :
    distinctPolySum Y (gramPoly a d p W)=
      ∑ b : GramBlock d,gramMatrixPairing (W.val b) (gramBlockMoment Y a d p b) := by
  simp only [gramPoly,distinctPolySum_sum,distinctPolySum_C_mul,gramMatrixPairing,gramBlockMoment]

theorem moment_pos_nonnegative_pairing : GramPairingNonnegativeContract := by
  intro a d p W hW Y hY
  rw [distinct_gramPoly_pairing]
  apply Finset.sum_nonneg
  intro b hb
  exact gramMatrixPairing_nonneg _ _ (hW b) (moment_pos_weighted_outer_products Y hY a d p b)

#check moment_pos_nonnegative_pairing
#print axioms moment_pos_nonnegative_pairing
end Blueprint.Thomson.Finite
end
end
