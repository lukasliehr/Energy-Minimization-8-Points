import ThomsonNegative.Geometry.Moments
import ThomsonNegative.Structure.All
import ThomsonNegative.Geometry.Candidate
import ThomsonNegative.Geometry.All
import ThomsonNegative.Geometry.Reconstruction

/-! Amalgamation (`tools/pilot/merge.py`) of 4 modules, in this order:
  ThomsonNegative.Geometry.GramSound
  ThomsonNegative.Geometry.ScalarGeometry
  ThomsonNegative.Geometry.Target
  ThomsonNegative.Geometry.Assembly
-/

-- ===================== ThomsonNegative.Geometry.GramSound =====================
section


noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace ThomsonNegative.Geometry
open GenericMoments

def WeightedOuterRep {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ N : ℕ,∃ w : Fin N → ℝ,∃ v : Fin N → Fin n → ℝ,
    (∀ t,0 ≤ w t) ∧ M=∑ t,w t • Matrix.vecMulVec (v t) (v t)


theorem weightedOuterRep_of_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → Fin n → ℝ) (hw : ∀ t,0 ≤ w t) :
    WeightedOuterRep (∑ t,w t • Matrix.vecMulVec (v t) (v t)) := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,w ∘ e,v ∘ e,fun t => hw (e t),?_⟩
  exact (Equiv.sum_comp e (fun t => w t • Matrix.vecMulVec (v t) (v t))).symm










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


def gramMatrixPairing {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i,∑ j,W i j*M i j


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


def sphericalTriple (Y : Configuration) (i j k : Fin 8) : Fin 3 → ℝ :=
  ![inner ℝ (Y i) (Y j),inner ℝ (Y i) (Y k),inner ℝ (Y j) (Y k)]

def polyOnTriples (Y : Configuration) (p : Poly3) (i j k : Fin 8) : ℝ :=
  MvPolynomial.eval (sphericalTriple Y i j k) p

def distinctPolySum (Y : Configuration) (p : Poly3) : ℝ := DistinctSum (polyOnTriples Y p)

def distinctMatrixSum {n : ℕ} (Y : Configuration)
    (P : Matrix (Fin n) (Fin n) Poly3) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => distinctPolySum Y (P i j)

/-- Exact algebraic meanings of the two retained block families. A realization
contains only scalar evaluation identities, never a positivity or energy claim. -/
inductive BlockRealization {m : ℕ} (P : Matrix (Fin m) (Fin m) Poly3) : Prop
  | moment (n k : ℕ) (B : Matrix (Fin n) (Fin m) ℝ)
      (evaluation : ∀ (i j : Fin m) (u : Fin 3 → ℝ), MvPolynomial.eval u (P i j)=
        ∑ r : Fin n, ∑ s : Fin n, B r i*Rfun k r.val s.val (u 0) (u 1) (u 2)*B s j) :
      BlockRealization P
  | sos (n : ℕ) (w : Fin n → ℝ) (v : Fin n → (Fin 3 → ℝ) → Fin m → ℝ)
      (weights : ∀ r, 0 ≤ w r)
      (evaluation : ∀ (i j : Fin m) (u : Fin 3 → ℝ), MvPolynomial.eval u (P i j)=
        ∑ r, w r*v r u i*v r u j) : BlockRealization P

lemma distinctSum_sum {ι : Type*} [Fintype ι] (f : ι → Fin 8 → Fin 8 → Fin 8 → ℝ) :
    DistinctSum (fun i j k => ∑ t, f t i j k)=∑ t,DistinctSum (f t) := by
  let L : (Fin 8 → Fin 8 → Fin 8 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := DistinctSum
      map_add' := distinctSum_add
      map_smul' := fun c f => by
        change DistinctSum (fun i j k => c*f i j k)=c*DistinctSum f
        exact distinctSum_mul c f }
  have hh := map_sum L f Finset.univ
  change DistinctSum (∑ t,f t)=∑ t,DistinctSum (f t) at hh
  convert hh using 1
  congr 1
  funext i j k
  simp only [Finset.sum_apply]







lemma distinctPolySum_C_mul (Y : Configuration) (c : ℝ) (p : Poly3) :
    distinctPolySum Y (MvPolynomial.C c*p)=c*distinctPolySum Y p := by
  unfold distinctPolySum polyOnTriples
  simp only [map_mul,MvPolynomial.eval_C]
  exact distinctSum_mul _ _

lemma distinctPolySum_sum {ι : Type*} [Fintype ι] (Y : Configuration) (p : ι → Poly3) :
    distinctPolySum Y (∑ i,p i)=∑ i,distinctPolySum Y (p i) := by
  unfold distinctPolySum polyOnTriples
  simp only [map_sum]
  exact distinctSum_sum _

lemma genericMoment_outer (m k : ℕ) (Y : Configuration) (hY : ∀ i,‖Y i‖=1) :
    WeightedOuterRep (momentMatrix m k Y) := by
  obtain ⟨v,w,h⟩ := momentMatrix_exists_outer_products m k Y hY
  have he : momentMatrix m k Y=∑ t : Fin 8 × Fin 2,(1:ℝ) • Matrix.vecMulVec
      (if t.2=0 then v t.1 else w t.1) (if t.2=0 then v t.1 else w t.1) := by
    rw [h]
    ext r c
    simp [Fintype.sum_prod_type,Fin.sum_univ_succ,Matrix.vecMulVec,Matrix.sum_apply]
  rw [he]
  exact weightedOuterRep_of_sum _ _ (by intro t;norm_num)

lemma moment_block_sum {m n : ℕ} (P : Matrix (Fin m) (Fin m) Poly3) (k : ℕ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (heval : ∀ (i j : Fin m) (u : Fin 3 → ℝ), MvPolynomial.eval u (P i j)=
      ∑ r : Fin n,∑ s : Fin n,B r i*Rfun k r.val s.val (u 0) (u 1) (u 2)*B s j)
    (Y : Configuration) (hY : ∀ i,‖Y i‖=1) :
    distinctMatrixSum Y P=(6:ℝ) • (B.transpose*momentMatrix n k Y*B) := by
  ext i j
  unfold distinctMatrixSum distinctPolySum polyOnTriples
  simp only [heval]
  rw [distinctSum_sum]
  simp_rw [distinctSum_sum]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  have he : (fun x y z => B r i*Rfun k r.val s.val
      ((sphericalTriple Y x y z) 0) ((sphericalTriple Y x y z) 1) ((sphericalTriple Y x y z) 2)*B s j)=
      (fun x y z => (B r i*B s j)*onTriples Y (Rfun k r.val s.val) x y z) := by
    funext x y z
    dsimp [sphericalTriple,onTriples]
    ring
  rw [he]
  calc
    _ = (B r i*B s j)*distinctSum (onTriples Y (Rfun k r.val s.val)) :=
      distinctSum_mul _ _
    _ = _ := by rw [sum_Rfun_eq_moment n k Y hY r s]; ring

lemma sos_block_outer {m n : ℕ} (P : Matrix (Fin m) (Fin m) Poly3)
    (w : Fin n → ℝ) (v : Fin n → (Fin 3 → ℝ) → Fin m → ℝ) (hw : ∀ r,0 ≤ w r)
    (heval : ∀ (i j : Fin m) (u : Fin 3 → ℝ), MvPolynomial.eval u (P i j)=∑ r,w r*v r u i*v r u j)
    (Y : Configuration) : WeightedOuterRep (distinctMatrixSum Y P) := by
  let wt : Fin 8 × Fin 8 × Fin 8 × Fin n → ℝ := fun t =>
    if t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 ≠ t.1 then w t.2.2.2 else 0
  let vt : Fin 8 × Fin 8 × Fin 8 × Fin n → Fin m → ℝ := fun t =>
    v t.2.2.2 (sphericalTriple Y t.1 t.2.1 t.2.2.1)
  have hwt (t) : 0 ≤ wt t := by dsimp [wt]; split_ifs; exact hw _; norm_num
  have he : distinctMatrixSum Y P=∑ t,wt t • Matrix.vecMulVec (vt t) (vt t) := by
    ext i j
    simp only [distinctMatrixSum,distinctPolySum,polyOnTriples,heval,DistinctSum,
      Fintype.sum_prod_type,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec,Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro z hz
    dsimp [wt,vt]
    split_ifs <;> simp [Finset.mul_sum,mul_assoc]
  rw [he]
  exact weightedOuterRep_of_sum wt vt hwt

lemma block_outer {m : ℕ} (P : Matrix (Fin m) (Fin m) Poly3) (hP : BlockRealization P)
    (Y : Configuration) (hY : ∀ i,‖Y i‖=1) : WeightedOuterRep (distinctMatrixSum Y P) := by
  cases hP with
  | moment n k B heval =>
    rw [moment_block_sum P k B heval Y hY]
    apply weightedOuterRep_smul _ _ 6 (by norm_num)
    simpa using weightedOuterRep_congruence _ (genericMoment_outer n k Y hY) B.transpose
  | sos n w v hw heval => exact sos_block_outer P w v hw heval Y

lemma distinct_gramPolynomial (Y : Configuration) (P : Structure.PolynomialFamily)
    (W : Structure.GramFamily) :
    distinctPolySum Y (Structure.gramPolynomial P W)=
      ∑ b,gramMatrixPairing (W b) (distinctMatrixSum Y (P b)) := by
  simp only [Structure.gramPolynomial,distinctPolySum_sum,distinctPolySum_C_mul,
    gramMatrixPairing,distinctMatrixSum]

/-- All retained moment and SOS blocks are nonnegative on spherical
configurations. No cell-specific geometric positivity hypothesis is needed. -/
theorem gramPolynomial_nonneg (P : Structure.PolynomialFamily)
    (hP : ∀ b,BlockRealization (P b)) (W : Structure.GramFamily)
    (hW : ∀ b,(W b).PosSemidef) (Y : Configuration) (hY : ∀ i,‖Y i‖=1) :
    0 ≤ distinctPolySum Y (Structure.gramPolynomial P W) := by
  rw [distinct_gramPolynomial]
  exact Finset.sum_nonneg (fun b _ => gramMatrixPairing_nonneg _ _ (hW b) (block_outer _ (hP b) Y hY))

#print axioms gramPolynomial_nonneg
end ThomsonNegative.Geometry
end
end

-- ===================== ThomsonNegative.Geometry.ScalarGeometry =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Geometry

def sourceContactOrder : Equiv.Perm (Fin 4) := Equiv.swap 1 2

def sourceContacts (a : ℝ) : Fin 4 → ℝ := contacts a ∘ sourceContactOrder

lemma sourceContacts_injective (a : ℝ) (ha : physical a) : Function.Injective (sourceContacts a) :=
  (contacts_injective a ha).comp sourceContactOrder.injective

/-- The exact H7 polynomial used by the scalar checker, in A,C,B,D source order. -/
def concreteH (q a : ℝ) : Polynomial ℝ := hermiteH7 q (sourceContacts a)

lemma concreteH_degree (q a : ℝ) : (concreteH q a).degree < 8 := hermiteH7_degree _ _

lemma concreteH_value (q a : ℝ) (ha : physical a) (i : Fin 4) :
    (concreteH q a).eval (contacts a i)=Analytic.auxiliaryT q (contacts a i) := by
  have h := hermiteH7_value q (sourceContacts a) (sourceContacts_injective a ha) (sourceContactOrder.symm i)
  simpa only [concreteH,sourceContacts,Function.comp_apply,Equiv.apply_symm_apply] using h

lemma concreteH_slope (q a : ℝ) (ha : physical a) (i : Fin 4) :
    (concreteH q a).derivative.eval (contacts a i)=auxSlope q ((1+contacts a i)/2)/2 := by
  have h := hermiteH7_slope q (sourceContacts a) (sourceContacts_injective a ha) (sourceContactOrder.symm i)
  simpa only [concreteH,sourceContacts,Function.comp_apply,Equiv.apply_symm_apply] using h

lemma concreteH_minorant (q a t : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1) (ha : physical a)
    (ht : t ∈ Set.Ico (-1:ℝ) 1) :
    (concreteH q a).eval t ≤ Analytic.auxiliaryT q t ∧
      ((concreteH q a).eval t=Analytic.auxiliaryT q t ↔ t ∈ Set.range (contacts a)) := by
  have hh := hermiteH7_minorant q hq (sourceContacts a) (sourceContacts_injective a ha)
    (fun i => ⟨(contacts_bounds a ha _).1.le,(contacts_bounds a ha _).2⟩) t ht
  refine ⟨hh.1,?_⟩
  unfold concreteH
  rw [hh.2.2]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨sourceContactOrder i,hi.symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨sourceContactOrder.symm i,by simpa [sourceContacts] using hi.symm⟩

lemma pair_inner_domain (y z : Point) (hy : ‖y‖=1) (hz : ‖z‖=1) (hne : y ≠ z) :
    inner ℝ y z ∈ Set.Ico (-1:ℝ) 1 := by
  have hab := abs_real_inner_le_norm y z
  rw [hy,hz,mul_one] at hab
  have hp : 0 < ‖y-z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real,hy,hz] at hp
  exact ⟨(abs_le.mp hab).1,by nlinarith⟩

def polyPairEnergy (H : Polynomial ℝ) (Y : Configuration) : ℝ :=
  PairSum (fun i j => H.eval (inner ℝ (Y i) (Y j)))

lemma concreteH_pair_le (q a : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1) (ha : physical a)
    (Y : Configuration) (hY : IsConfiguration Y) : polyPairEnergy (concreteH q a) Y ≤ auxEnergy q Y := by
  unfold polyPairEnergy PairSum auxEnergy pairSum
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
  exact (concreteH_minorant q a _ hq ha
    (pair_inner_domain (Y i) (Y j) (hY.1 i) (hY.1 j) (hY.2.ne hij))).1

lemma concreteH_candidate_pair (q a : ℝ) (ha : physical a) :
    polyPairEnergy (concreteH q a) (X a)=auxEnergy q (X a) := by
  unfold polyPairEnergy PairSum auxEnergy pairSum
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
  obtain ⟨k,hk⟩ := candidate_pair_contact a ha i j hij
  dsimp only
  rw [← hk]
  exact concreteH_value q a ha k







/-- Equality of the original energy supplies the centroid condition; no strict
Gram floor is needed for equality reconstruction in the negative range. -/
theorem energy_equality_centroid_aux (q a : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : physical a) (Y : Configuration) (hY : IsConfiguration Y)
    (haux : auxEnergy q (X a) ≤ auxEnergy q Y)
    (he : E (2*q-2) Y=E (2*q-2) (X a)) :
    (∑ i,Y i)=0 ∧ auxEnergy q Y=auxEnergy q (X a) := by
  rw [energy_decomposition q hq Y hY.1,
    energy_decomposition q hq (X a) (candidate_is_configuration a ha).1,
    antiprism_centroid] at he
  simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero] at he
  have hc : 0 < (4:ℝ)^(-q) := Real.rpow_pos_of_pos (by norm_num) _
  have hd : 0 < 2*q*(4:ℝ)^(-q) := by positivity [hq.1]
  have hp := mul_nonneg hd.le (sub_nonneg.mpr haux)
  have hn := sq_nonneg ‖∑ i,Y i‖
  have hprod : (4:ℝ)^(-q)*‖∑ i,Y i‖^2=0 := by
    apply le_antisymm
    · nlinarith
    · exact mul_nonneg hc.le hn
  have hzero : ‖∑ i,Y i‖=0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left hc.ne')
  refine ⟨norm_eq_zero.mp hzero,?_⟩
  rw [hzero] at he
  have hx : (2*q*(4:ℝ)^(-q))*(auxEnergy q Y-auxEnergy q (X a))=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd.ne')

lemma centroid_first_moment (Y : Configuration) (hc : ∑ i,Y i=0) (i : Fin 8) :
    (∑ j,inner ℝ (Y i) (Y j))=0 := by rw [← inner_sum,hc]; simp

#print axioms concreteH_minorant
#print axioms concreteH_candidate_pair
#print axioms energy_equality_centroid_aux
end ThomsonNegative.Geometry
end
end

-- ===================== ThomsonNegative.Geometry.Target =====================
section


noncomputable section
open scoped BigOperators

open scoped BigOperators
namespace ThomsonNegative.Geometry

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
  unfold GenericMoments.offSum PairSum pairSum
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

end ThomsonNegative.Geometry
namespace ThomsonNegative.Geometry

def univariateLift (i : Fin 3) (H : Polynomial ℝ) : Poly3 :=
  Polynomial.aeval (MvPolynomial.X i) H

def averagedPolynomial (H : Polynomial ℝ) : Poly3 :=
  MvPolynomial.C (1/3:ℝ)*(univariateLift 0 H+univariateLift 1 H+univariateLift 2 H)

def centeredPolynomial (H : Polynomial ℝ) (e : ℝ) : Poly3 :=
  averagedPolynomial H-MvPolynomial.C (e/28)

lemma univariateLift_eval (x : Fin 3 → ℝ) (i : Fin 3) (H : Polynomial ℝ) :
    MvPolynomial.eval x (univariateLift i H)=H.eval (x i) := by
  unfold univariateLift
  induction H using Polynomial.induction_on' with
  | add H K hH hK => simp only [map_add,hH,hK,Polynomial.eval_add]
  | monomial n c => simp [univariateLift,Polynomial.aeval_monomial]

lemma centeredPolynomial_eval (x : Fin 3 → ℝ) (H : Polynomial ℝ) (e : ℝ) :
    MvPolynomial.eval x (centeredPolynomial H e)=
      (H.eval (x 0)+H.eval (x 1)+H.eval (x 2))/3-e/28 := by
  simp [centeredPolynomial,averagedPolynomial,univariateLift_eval]
  ring

lemma centeredPolynomial_distinctSum (Y : Configuration) (H : Polynomial ℝ) (e : ℝ) :
    distinctPolySum Y (centeredPolynomial H e)=12*(polyPairEnergy H Y-e) := by
  unfold distinctPolySum polyOnTriples
  simp only [centeredPolynomial_eval,sphericalTriple,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  exact counting_pair_identity (fun t => H.eval t) e Y

lemma half_contacts (a : ℝ) (i : Fin 4) :
    (1+contacts a i)/2= ![(1+a)/2,a,(1-a)*(2+Real.sqrt 2)/4,(1-a)*(2-Real.sqrt 2)/4] i := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn : Real.sqrt (2:ℝ) ≠ 0 := by positivity
  have hinv : (Real.sqrt (2:ℝ))⁻¹=Real.sqrt 2/2 := by field_simp; nlinarith
  fin_cases i <;> simp [contacts,div_eq_mul_inv,hinv] <;> ring

def candidateSlope (H : Polynomial ℝ) (a : ℝ) : ℝ :=
  8*H.derivative.eval (contacts a 0)+8*H.derivative.eval (contacts a 1)-
    8*(1+1/Real.sqrt 2)*H.derivative.eval (contacts a 2)-
    8*(1-1/Real.sqrt 2)*H.derivative.eval (contacts a 3)

/-- Frozen-height stationarity of the exact H7 target. -/
lemma concreteH_candidateSlope (q a : ℝ) (ha : physical a) :
    candidateSlope (concreteH q a) a=seriesRoot q a/4 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn : Real.sqrt (2:ℝ) ≠ 0 := by positivity
  have hinv : (Real.sqrt (2:ℝ))⁻¹=Real.sqrt 2/2 := by field_simp; nlinarith
  simp only [candidateSlope,concreteH_slope q a ha,half_contacts]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three]
  simp only [Matrix.head_cons,Matrix.tail_cons]
  unfold seriesRoot
  simp only [one_div,hinv]
  ring

lemma root_concreteH_candidateSlope (q : ℝ) (hq : 0 < q) :
    candidateSlope (concreteH q (aStar (2*q-2))) (aStar (2*q-2))=0 := by
  have hs : -2 < 2*q-2 := by linarith
  have ha := aStar_spec (2*q-2) hs
  rw [concreteH_candidateSlope q _ (root_physical q hq),
    (stationarity_series_iff q _ hq ha.1).mp ((ha.2 _ ha.1).mpr rfl)]
  norm_num

#print axioms centeredPolynomial_distinctSum
#print axioms concreteH_candidateSlope
end ThomsonNegative.Geometry
end
end

-- ===================== ThomsonNegative.Geometry.Assembly =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Geometry

/-- The remaining pointwise numerical certificate: eight PSD matrices and one
explicit polynomial identity. It contains no energy or congruence premise. -/
def Certificate (q a : ℝ) (P : Structure.PolynomialFamily) : Prop :=
  ∃ W : Structure.GramFamily, (∀ b,(W b).PosSemidef) ∧
    Structure.gramPolynomial P W=centeredPolynomial (concreteH q a) (auxEnergy q (X a))

lemma certificate_polynomial_lower (q a : ℝ) (P : Structure.PolynomialFamily)
    (hP : ∀ b,BlockRealization (P b)) (hc : Certificate q a P)
    (Y : Configuration) (hY : IsConfiguration Y) :
    auxEnergy q (X a) ≤ polyPairEnergy (concreteH q a) Y := by
  obtain ⟨W,hW,he⟩ := hc
  have hn := gramPolynomial_nonneg P hP W hW Y hY.1
  rw [he,centeredPolynomial_distinctSum] at hn
  linarith

lemma equality_pair_contacts (q a : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : physical a) (Y : Configuration) (hY : IsConfiguration Y)
    (he : polyPairEnergy (concreteH q a) Y=auxEnergy q Y) : AllowedContacts a Y := by
  let gap : Fin 8 → Fin 8 → ℝ := fun i j =>
    Analytic.auxiliaryT q (inner ℝ (Y i) (Y j))-(concreteH q a).eval (inner ℝ (Y i) (Y j))
  have hn (i j : Fin 8) (hij : i < j) : 0 ≤ gap i j := by
    exact sub_nonneg.mpr (concreteH_minorant q a _ hq ha
      (pair_inner_domain _ _ (hY.1 i) (hY.1 j) (hY.2.ne (ne_of_lt hij)))).1
  have hz : pairSum gap=0 := by
    unfold gap pairSum
    simp only [Finset.sum_sub_distrib]
    change auxEnergy q Y-polyPairEnergy (concreteH q a) Y=0
    rw [he,sub_self]
  have hrow (i : Fin 8) : (∑ j : Fin 8 with i<j,gap i j)=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      (fun j hj => hn i j (Finset.mem_filter.mp hj).2))).mp hz i (Finset.mem_univ _)
  have ho (i j : Fin 8) (hij : i < j) : inner ℝ (Y i) (Y j) ∈ Set.range (contacts a) := by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => hn i j (Finset.mem_filter.mp hj).2)).mp (hrow i) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
    have hd := pair_inner_domain _ _ (hY.1 i) (hY.1 j) (hY.2.ne (ne_of_lt hij))
    exact (concreteH_minorant q a _ hq ha hd).2.mp (sub_eq_zero.mp hj).symm
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ho i j h
  · rw [real_inner_comm]
    exact ho j i h

def pairEnergyTerm (s : ℝ) (Y : Configuration) (i j : Fin 8) : ℝ :=
  if s=0 then -Real.log ‖Y i-Y j‖ else ‖Y i-Y j‖^(-s)/s

lemma offSum_permutation (f : Fin 8 → Fin 8 → ℝ) (σ : Equiv.Perm (Fin 8)) :
    GenericMoments.offSum (fun i j => f (σ i) (σ j))=GenericMoments.offSum f := by
  unfold GenericMoments.offSum
  have he (i j : Fin 8) : (if i≠j then f (σ i) (σ j) else 0)=
      if σ i≠σ j then f (σ i) (σ j) else 0 := by simp only [σ.injective.ne_iff]
  simp_rw [he]
  trans ∑ i : Fin 8,∑ j : Fin 8,if σ i≠j then f (σ i) j else 0
  · apply Finset.sum_congr rfl
    intro i hi
    exact Equiv.sum_comp σ (fun j => if σ i≠j then f (σ i) j else 0)
  · exact Equiv.sum_comp σ (fun i => ∑ j : Fin 8,if i≠j then f i j else 0)

lemma congruence_energy (s : ℝ) (Y Z : Configuration) (h : Congruent Y Z) : E s Y=E s Z := by
  obtain ⟨U,σ,h⟩ := h
  have hp (i j : Fin 8) : pairEnergyTerm s Y i j=pairEnergyTerm s Z (σ i) (σ j) := by
    have hn : ‖Y i-Y j‖=‖Z (σ i)-Z (σ j)‖ := by rw [h i,h j,← U.map_sub,U.norm_map]
    simp only [pairEnergyTerm,hn]
  have ho : GenericMoments.offSum (pairEnergyTerm s Y)=GenericMoments.offSum (pairEnergyTerm s Z) := by
    simp_rw [show pairEnergyTerm s Y=(fun i j => pairEnergyTerm s Z (σ i) (σ j)) from funext fun i => funext (hp i)]
    exact offSum_permutation _ σ
  have hsym (V : Configuration) (i j : Fin 8) : pairEnergyTerm s V i j=pairEnergyTerm s V j i := by
    simp only [pairEnergyTerm,norm_sub_rev]
  rw [offSum_eq_twoPairSum _ (hsym Y),offSum_eq_twoPairSum _ (hsym Z)] at ho
  change PairSum (pairEnergyTerm s Y)=PairSum (pairEnergyTerm s Z)
  linarith

/-- Complete geometric soundness: the numerical matrix certificate is the only
remaining hypothesis beyond exact block evaluation identities. PSD suffices. -/
theorem certificate_global (q a : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ha : physical a) (hlo : (5/16:ℝ) ≤ a) (P : Structure.PolynomialFamily)
    (hP : ∀ b,BlockRealization (P b)) (hc : Certificate q a P) :
    IsUniqueMinimizer (2*q-2) (X a) := by
  refine ⟨candidate_is_configuration a ha,?_⟩
  intro Y hY
  have hpoly := certificate_polynomial_lower q a P hP hc Y hY
  have hminor := concreteH_pair_le q a hq ha Y hY
  have haux : auxEnergy q (X a) ≤ auxEnergy q Y := hpoly.trans hminor
  refine ⟨energy_le_of_auxEnergy_le q hq Y (X a) hY.1 (candidate_is_configuration a ha).1
    (antiprism_centroid a) haux,?_⟩
  constructor
  · intro he
    obtain ⟨hcent,hauxeq⟩ := energy_equality_centroid_aux q a hq ha Y hY haux he
    have hpolyeq : polyPairEnergy (concreteH q a) Y=auxEnergy q Y := by linarith
    have hcontacts := equality_pair_contacts q a hq ha Y hY hpolyeq
    exact first_moment_congruence a Y ha hlo hY hcontacts (centroid_first_moment Y hcent)
  · intro hcong
    exact congruence_energy (2*q-2) Y (X a) hcong

/-- Closed cell coverage is checked independently; geometric soundness is
consumed only for the requested open interval. -/
def CellSpec (lo hi : ℝ) (P : ℝ → Structure.PolynomialFamily) : Prop :=
  ∀ q ∈ Set.Icc lo hi, q ∈ Set.Ioo (0:ℝ) 1 → Certificate q (aStar (2*q-2)) (P q)

def cellLower (i : Fin 5) : ℝ := (i:ℝ)/5

def cellUpper (i : Fin 5) : ℝ := ((i:ℝ)+1)/5

lemma five_cell_cover (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : Fin 5,q ∈ Set.Icc (cellLower i) (cellUpper i) := by
  by_cases h1 : q ≤ 1/5
  · exact ⟨0,by norm_num [cellLower,cellUpper]; exact ⟨hq.1,h1⟩⟩
  by_cases h2 : q ≤ 2/5
  · exact ⟨1,by norm_num [cellLower,cellUpper]; exact ⟨by linarith,h2⟩⟩
  by_cases h3 : q ≤ 3/5
  · exact ⟨2,by norm_num [cellLower,cellUpper]; exact ⟨by linarith,h3⟩⟩
  by_cases h4 : q ≤ 4/5
  · exact ⟨3,by norm_num [cellLower,cellUpper]; exact ⟨by linarith,h4⟩⟩
  exact ⟨4,by norm_num [cellLower,cellUpper]; exact ⟨by linarith,hq.2⟩⟩

theorem global_of_five_cells (P : ℝ → Structure.PolynomialFamily)
    (hP : ∀ q ∈ Set.Ioo (0:ℝ) 1,∀ b,BlockRealization (P q b))
    (hc : ∀ i : Fin 5,CellSpec (cellLower i) (cellUpper i) P)
    (q : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1) : IsUniqueMinimizer (2*q-2) (X (aStar (2*q-2))) := by
  obtain ⟨i,hi⟩ := five_cell_cover q ⟨hq.1.le,hq.2.le⟩
  exact certificate_global q _ hq (root_physical q hq.1)
    (aStar_negative_range q ⟨hq.1,hq.2.le⟩).1.le (P q) (hP q hq) (hc i q hi hq)

/-- The exact requested negative-s global theorem, conditional only on the
explicit five-cell matrix certificates and their fixed algebraic block meanings. -/
theorem negative_thomson_of_five_cells (P : ℝ → Structure.PolynomialFamily)
    (hP : ∀ q ∈ Set.Ioo (0:ℝ) 1,∀ b,BlockRealization (P q b))
    (hc : ∀ i : Fin 5,CellSpec (cellLower i) (cellUpper i) P)
    (s : ℝ) (hs : s ∈ Set.Ioo (-2:ℝ) 0) : IsUniqueMinimizer s (X (aStar s)) := by
  let q : ℝ := (s+2)/2
  have hq : q ∈ Set.Ioo (0:ℝ) 1 := by dsimp [q]; constructor <;> linarith [hs.1,hs.2]
  have he : 2*q-2=s := by dsimp [q]; ring
  simpa only [he] using global_of_five_cells P hP hc q hq

#print axioms certificate_global
#print axioms negative_thomson_of_five_cells
end ThomsonNegative.Geometry
end
end
