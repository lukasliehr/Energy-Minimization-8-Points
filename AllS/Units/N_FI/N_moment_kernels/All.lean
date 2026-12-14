import AllS.Units.N_FI.N_moment_kernels.N_candidate_factor
import AllS.Units.N_FI.N_generic_moments.All
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Blueprint.All

/-! Amalgamation (`tools/pilot/merge.py`) of 5 modules, in this order:
  AllS.Units.N_FI.N_moment_kernels.N_pivot_nonzero
  AllS.Units.N_FI.N_moment_kernels.N_nullspace_columns
  AllS.Units.N_FI.N_moment_pos.N_scalar_weights
  AllS.Units.N_FI.N_rolle_multiset.N_derivative_zeros
  AllS.Units.N_FI.N_rolle_multiset.N_induction
-/

-- ===================== AllS.Units.N_FI.N_moment_kernels.N_pivot_nonzero =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- Exact eleven (harmonic degree,pivot row) pairs used by the active registry. -/
def momentPivotKey : Fin 11 → ℕ × ℕ :=
  ![(0,0),(1,3),(2,2),(3,1),(4,0),(5,0),(1,1),(2,0),(6,0),(7,0),(8,0)]

def momentPivotPolynomial (a : ℝ) : Fin 11 → ℝ :=
  ![8,35*a^3-45*a^2+21*a-3,35*a^3-35*a^2+9*a-1,
    35*a^2-30*a+3,35*a^2-30*a+3,5*(a^2+6*a+1),4*(3*a-1),4*(3*a-1),
    (231*a^3-315*a^2+105*a-5)/2,7*(13*a-3)*(a^2+6*a+1)/2,
    (1609*a^4-2996*a^3+1750*a^2-308*a+9)/4]

def MomentPivotContract : Prop := ∀ a : ℝ,physical a → ∀ j : Fin 11,
  momentP (momentPivotKey j).1 (momentPivotKey j).2 a=momentPivotPolynomial a j ∧
    momentP (momentPivotKey j).1 (momentPivotKey j).2 a≠0

theorem momentPivotPolynomial_nonzero (a : ℝ) (ha : physical a) (j : Fin 11) :
    momentPivotPolynomial a j≠0 := by
  have hl : (13/50 : ℝ)<a := lt_trans packing_endpoint_bounds.1 ha.1
  have hu : a<(1/3 : ℝ) := ha.2
  have ha0 : 0<a := by linarith
  let t : ℝ := 12*a-3
  have ht : 0<t := by dsimp [t];linarith
  have ht1 : 0<1-t := by dsimp [t];linarith
  let q : ℝ := (150*a-39)/11
  have hq : 0<q := by dsimp [q];linarith
  have hq1 : 0<1-q := by dsimp [q];linarith
  have h13 : 0<35*a^3-45*a^2+21*a-3 := by
    have he : 35*a^3-45*a^2+21*a-3=
        (829/25000 : ℝ)*(1-q)^3+3*(37/250 : ℝ)*q*(1-q)^2+
          3*(52/225 : ℝ)*q^2*(1-q)+(8/27 : ℝ)*q^3 := by dsimp [q];ring
    rw [he]
    positivity
  have h22 : 35*a^3-35*a^2+9*a-1<0 := by
    have he : -(35*a^3-35*a^2+9*a-1)=
        (25/64 : ℝ)*(1-t)^3+3*(4/9 : ℝ)*t*(1-t)^2+
          3*(14/27 : ℝ)*t^2*(1-t)+(16/27 : ℝ)*t^3 := by dsimp [t];ring
    have hp : 0 < -(35*a^3-35*a^2+9*a-1) := by rw [he];positivity
    linarith
  have h40 : 35*a^2-30*a+3<0 := by
    have he : -(35*a^2-30*a+3)=
        (37/16 : ℝ)*(1-t)^2+2*(17/6 : ℝ)*t*(1-t)+(28/9 : ℝ)*t^2 := by dsimp [t];ring
    have hp : 0 < -(35*a^2-30*a+3) := by rw [he];positivity
    linarith
  have h50 : 0<5*(a^2+6*a+1) := by positivity
  have h20 : 4*(3*a-1)<0 := by linarith
  have h60 : 0<(231*a^3-315*a^2+105*a-5)/2 := by
    have he : (231*a^3-315*a^2+105*a-5)/2=
        (331/128 : ℝ)*(1-t)^3+3*(59/24 : ℝ)*t*(1-t)^2+
          3*(13/6 : ℝ)*t^2*(1-t)+(16/9 : ℝ)*t^3 := by dsimp [t];ring
    rw [he]
    positivity
  have h70 : 0<7*(13*a-3)*(a^2+6*a+1)/2 := by
    have hf : 0<13*a-3 := by linarith
    positivity
  have h80 : 0<(1609*a^4-2996*a^3+1750*a^2-308*a+9)/4 := by
    have he : (1609*a^4-2996*a^3+1750*a^2-308*a+9)/4=
        (217/1024 : ℝ)*(1-t)^4+4*(293/384 : ℝ)*t*(1-t)^3+
          6*(581/432 : ℝ)*t^2*(1-t)^2+4*(103/54 : ℝ)*t^3*(1-t)+
          (196/81 : ℝ)*t^4 := by dsimp [t];ring
    rw [he]
    positivity
  fin_cases j <;> simp only [momentPivotPolynomial,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · norm_num
  · exact ne_of_gt h13
  · exact ne_of_lt h22
  · exact ne_of_lt h40
  · exact ne_of_lt h40
  · exact ne_of_gt h50
  · exact ne_of_lt h20
  · exact ne_of_lt h20
  · exact ne_of_gt h60
  · exact ne_of_gt h70
  · exact ne_of_gt h80

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem momentPivotPolynomial_eq (a : ℝ) (j : Fin 11) :
    momentP (momentPivotKey j).1 (momentPivotKey j).2 a=momentPivotPolynomial a j := by
  have hq : (Real.sqrt (2 : ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hqn : Real.sqrt (2 : ℝ)≠0 := by positivity
  have h3 := power_even_odd 2 (Real.sqrt 2) hq 3
  have h4 := power_even_odd 2 (Real.sqrt 2) hq 4
  have h5 := power_even_odd 2 (Real.sqrt 2) hq 5
  have h6 := power_even_odd 2 (Real.sqrt 2) hq 6
  have h7 := power_even_odd 2 (Real.sqrt 2) hq 7
  have h8 := power_even_odd 2 (Real.sqrt 2) hq 8
  have h9 := power_even_odd 2 (Real.sqrt 2) hq 9
  have h10 := power_even_odd 2 (Real.sqrt 2) hq 10
  have h11 := power_even_odd 2 (Real.sqrt 2) hq 11
  have h12 := power_even_odd 2 (Real.sqrt 2) hq 12
  have h13 := power_even_odd 2 (Real.sqrt 2) hq 13
  have h14 := power_even_odd 2 (Real.sqrt 2) hq 14
  have h15 := power_even_odd 2 (Real.sqrt 2) hq 15
  have h16 := power_even_odd 2 (Real.sqrt 2) hq 16
  have h17 := power_even_odd 2 (Real.sqrt 2) hq 17
  have h18 := power_even_odd 2 (Real.sqrt 2) hq 18
  have h19 := power_even_odd 2 (Real.sqrt 2) hq 19
  have h20 := power_even_odd 2 (Real.sqrt 2) hq 20
  have h21 := power_even_odd 2 (Real.sqrt 2) hq 21
  have h22 := power_even_odd 2 (Real.sqrt 2) hq 22
  have h23 := power_even_odd 2 (Real.sqrt 2) hq 23
  have h24 := power_even_odd 2 (Real.sqrt 2) hq 24
  have h25 := power_even_odd 2 (Real.sqrt 2) hq 25
  have h26 := power_even_odd 2 (Real.sqrt 2) hq 26
  have h27 := power_even_odd 2 (Real.sqrt 2) hq 27
  have h28 := power_even_odd 2 (Real.sqrt 2) hq 28
  have h29 := power_even_odd 2 (Real.sqrt 2) hq 29
  have h30 := power_even_odd 2 (Real.sqrt 2) hq 30
  have h31 := power_even_odd 2 (Real.sqrt 2) hq 31
  have h32 := power_even_odd 2 (Real.sqrt 2) hq 32
  norm_num at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32
  fin_cases j <;> norm_num [momentPivotKey,momentPivotPolynomial,momentP,momentR,
    Finset.sum_filter,Finset.sum_range_succ,Nat.choose,contacts,Matrix.cons_val_two,Matrix.cons_val_three]
  all_goals field_simp
  all_goals ring_nf
  all_goals try simp only [hq,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32]
  all_goals ring

theorem moment_kernels_pivot_nonzero : MomentPivotContract := by
  intro a ha j
  exact ⟨momentPivotPolynomial_eq a j, by rw [momentPivotPolynomial_eq];exact momentPivotPolynomial_nonzero a ha j⟩

#check moment_kernels_pivot_nonzero
#print axioms moment_kernels_pivot_nonzero
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_moment_kernels.N_nullspace_columns =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

abbrev MomentFreeIndex {m : ℕ} (p : Fin m) := {i : Fin m // i≠p}

def momentNullspaceColumn {m : ℕ} (P : Fin m → ℝ) (p : Fin m) :
    Matrix (Fin m) (MomentFreeIndex p) ℝ := fun i f =>
  (if i=f.val then 1 else 0)-(P f.val/P p)*(if i=p then 1 else 0)

def momentRankOne {m : ℕ} (P : Fin m → ℝ) (c : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => c*P i*P j

def MomentNullspaceContract : Prop := ∀ (m : ℕ) (P : Fin m → ℝ) (p : Fin m) (c : ℝ),
  P p≠0 → 0<c → ∀ M : Matrix (Fin m) (Fin m) ℝ,
  M=(momentRankOne P c) →
    (∀ (f g : MomentFreeIndex p),momentNullspaceColumn P p f.val g=(if f=g then 1 else 0)) ∧
    M*momentNullspaceColumn P p=0 ∧
    (∀ v : Fin m → ℝ,M.mulVec v=0 ↔ ∃ w : MomentFreeIndex p → ℝ,
      (momentNullspaceColumn P p).mulVec w=v) ∧
    Function.Injective (fun w : MomentFreeIndex p → ℝ => (momentNullspaceColumn P p).mulVec w)

theorem momentNullspaceColumn_free {m : ℕ} (P : Fin m → ℝ) (p : Fin m)
    (f g : MomentFreeIndex p) : momentNullspaceColumn P p f.val g=(if f=g then 1 else 0) := by
  simp [momentNullspaceColumn,f.property,Subtype.val_inj]

theorem momentNullspaceColumn_dot {m : ℕ} (P : Fin m → ℝ) (p : Fin m) (hP : P p≠0)
    (f : MomentFreeIndex p) : ∑ i : Fin m,P i*momentNullspaceColumn P p i f=0 := by
  simp only [momentNullspaceColumn,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  field_simp
  ring

theorem rankOne_mulVec {m : ℕ} (P v : Fin m → ℝ) (c : ℝ) (i : Fin m) :
    (Matrix.mulVec (momentRankOne P c) v) i=c*P i*(∑ j,P j*v j) := by
  simp only [Matrix.mulVec,dotProduct,momentRankOne,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem rankOne_kernel_iff {m : ℕ} (P : Fin m → ℝ) (p : Fin m) (hP : P p≠0)
    (c : ℝ) (hc : 0<c) (v : Fin m → ℝ) :
    Matrix.mulVec (momentRankOne P c) v=0 ↔ ∑ j,P j*v j=0 := by
  constructor
  · intro h
    have hp := congrFun h p
    rw [rankOne_mulVec] at hp
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (ne_of_gt hc) hP)
  · intro h
    funext i
    rw [rankOne_mulVec,h,mul_zero]
    rfl

theorem momentNullspaceColumn_matrix_zero {m : ℕ} (P : Fin m → ℝ) (p : Fin m)
    (hP : P p≠0) (c : ℝ) : (momentRankOne P c)*momentNullspaceColumn P p=0 := by
  ext i f
  change (∑ j,c*P i*P j*momentNullspaceColumn P p j f)=0
  rw [show (∑ j,c*P i*P j*momentNullspaceColumn P p j f)=
      c*P i*(∑ j,P j*momentNullspaceColumn P p j f) by
    simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring]
  rw [momentNullspaceColumn_dot P p hP,mul_zero]

theorem momentNullspaceColumn_mulVec_free {m : ℕ} (P : Fin m → ℝ) (p : Fin m)
    (w : MomentFreeIndex p → ℝ) (f : MomentFreeIndex p) :
    (momentNullspaceColumn P p).mulVec w f.val=w f := by
  simp only [Matrix.mulVec,dotProduct,momentNullspaceColumn_free,ite_mul,one_mul,zero_mul]
  simp

theorem momentNullspaceColumn_injective {m : ℕ} (P : Fin m → ℝ) (p : Fin m) :
    Function.Injective (fun w : MomentFreeIndex p → ℝ => (momentNullspaceColumn P p).mulVec w) := by
  intro w v h
  funext f
  have hf := congrFun h f.val
  simpa only [momentNullspaceColumn_mulVec_free] using hf

theorem vector_eq_of_free_and_dot {m : ℕ} (P : Fin m → ℝ) (p : Fin m) (hP : P p≠0)
    (v w : Fin m → ℝ) (hfree : ∀ i,i≠p → v i=w i)
    (hdot : ∑ i,P i*v i=∑ i,P i*w i) : v=w := by
  have hz : ∑ i,P i*(v i-w i)=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,hdot,sub_self]
  have hp : P p*(v p-w p)=0 := by
    rw [Finset.sum_eq_single p] at hz
    · exact hz
    · intro b hb hbp
      simp [hfree b hbp]
    · simp
  have he : v p=w p := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hP)
  funext i
  by_cases hi : i=p
  · simpa [hi] using he
  · exact hfree i hi

theorem momentNullspaceColumn_range {m : ℕ} (P : Fin m → ℝ) (p : Fin m)
    (hP : P p≠0) (c : ℝ) (hc : 0<c) (v : Fin m → ℝ) :
    Matrix.mulVec (momentRankOne P c) v=0 ↔
      ∃ w : MomentFreeIndex p → ℝ,(momentNullspaceColumn P p).mulVec w=v := by
  have hzero (w : MomentFreeIndex p → ℝ) :
      Matrix.mulVec (momentRankOne P c) ((momentNullspaceColumn P p).mulVec w)=0 := by
    rw [Matrix.mulVec_mulVec,momentNullspaceColumn_matrix_zero P p hP,Matrix.zero_mulVec]
  constructor
  · intro hv
    let w : MomentFreeIndex p → ℝ := fun f => v f.val
    refine ⟨w,vector_eq_of_free_and_dot P p hP _ v ?_ ?_⟩
    · intro i hi
      exact momentNullspaceColumn_mulVec_free P p w ⟨i,hi⟩
    · rw [(rankOne_kernel_iff P p hP c hc _).mp (hzero w),
        (rankOne_kernel_iff P p hP c hc _).mp hv]
  · rintro ⟨w,rfl⟩
    exact hzero w

theorem moment_kernels_nullspace_columns : MomentNullspaceContract := by
  intro m P p c hP hc M hM
  subst M
  exact ⟨momentNullspaceColumn_free P p,momentNullspaceColumn_matrix_zero P p hP c,
    momentNullspaceColumn_range P p hP c hc,momentNullspaceColumn_injective P p⟩

#check moment_kernels_nullspace_columns
#print axioms moment_kernels_nullspace_columns
#check MomentNullspaceContract
#print axioms MomentNullspaceContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_moment_pos.N_scalar_weights =====================
section


noncomputable section
open scoped BigOperators InnerProductSpace
namespace Blueprint.Thomson.Finite

def edgeWeightPoly : Poly3 := 1-MvPolynomial.X 0^2
def determinantWeightPoly : Poly3 :=
  1+2*MvPolynomial.X 0*MvPolynomial.X 1*MvPolynomial.X 2-
    (MvPolynomial.X 0^2+MvPolynomial.X 1^2+MvPolynomial.X 2^2)
def gramDetScalar (u v t : ℝ) : ℝ := 1+2*u*v*t-u^2-v^2-t^2

def ScalarWeightsContract : Prop := ∀ x y z : Point,‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
  0≤1-(inner ℝ x y)^2 ∧
    0≤gramDetScalar (inner ℝ x y) (inner ℝ x z) (inner ℝ y z)

theorem unit_inner_square_le_one (x y : Point) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    (inner ℝ x y)^2≤1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx,hy,one_mul] at h
  have hl := (abs_le.mp h).1
  have hu := (abs_le.mp h).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0≤1+inner ℝ x y by linarith)]

theorem gramDetScalar_nonneg (x y z : Point) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    0≤gramDetScalar (inner ℝ x y) (inner ℝ x z) (inner ℝ y z) := by
  have h := (Matrix.posSemidef_gram ℝ ![x,y,z]).det_nonneg
  have he : (Matrix.gram ℝ ![x,y,z]).det=
      gramDetScalar (inner ℝ x y) (inner ℝ x z) (inner ℝ y z) := by
    simp [Matrix.det_fin_three,Matrix.gram_apply,Matrix.cons_val_two,
      inner_self_eq_norm_sq_to_K,hx,hy,hz,gramDetScalar,real_inner_comm]
    ring
  rwa [he] at h




theorem determinantWeightPoly_eval (u v t : ℝ) :
    MvPolynomial.eval ![u,v,t] determinantWeightPoly=gramDetScalar u v t := by
  simp [determinantWeightPoly,gramDetScalar]
  ring







#check ScalarWeightsContract
#print axioms ScalarWeightsContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_rolle_multiset.N_derivative_zeros =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

/-- A continuous derivative tower on a compact interval; differentiation is
required in its interior only, so repeated endpoint zeros are allowed. -/
structure DerivativeTowerOn (f : ℕ → ℝ → ℝ) (N : ℕ) (l u : ℝ) : Prop where
  continuous : ∀ k, k ≤ N → ContinuousOn (f k) (Set.Icc l u)
  derivative : ∀ k, k < N → ∀ x ∈ Set.Ioo l u, HasDerivAt (f k) (f (k+1) x) x

/-- A sorted expanded zero multiset. Equal indices at the ends of a block
assert the zero jet of order equal to their index difference. -/
def JetZeroList (f : ℕ → ℝ → ℝ) {n : ℕ} (z : Fin n → ℝ) : Prop :=
  ∀ i j, i ≤ j → z i=z j → f (j.val-i.val) (z i)=0

theorem JetZeroList.value {f : ℕ → ℝ → ℝ} {n : ℕ} {z : Fin n → ℝ}
    (hz : JetZeroList f z) (i : Fin n) : f 0 (z i)=0 := by
  simpa using hz i i le_rfl rfl

/-- Ordinary zero jets at the counted multiplicity imply the expanded-list
condition used by repeated Rolle. -/
theorem JetZeroList.of_fiber_jets {f : ℕ → ℝ → ℝ} {n : ℕ} (z : Fin n → ℝ)
    (hmono : Monotone z)
    (hjet : ∀ i k, k < (Finset.univ.filter (fun j => z j=z i)).card → f k (z i)=0) :
    JetZeroList f z := by
  intro i j hij he
  apply hjet i (j.val-i.val)
  have hsub : Finset.Icc i j ⊆ Finset.univ.filter (fun k => z k=z i) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact le_antisymm ((hmono hk'.2).trans he.symm.le) (hmono hk'.1)
  have hc := Finset.card_le_card hsub
  have hcount : (Finset.Icc i j).card=j.val+1-i.val := by simp
  rw [hcount] at hc
  have hi : i.val ≤ j.val := hij
  omega

/-- One derivative removes exactly one zero from the expanded multiset. -/
theorem rolle_multiset_derivative_zeros (N : ℕ) (f : ℕ → ℝ → ℝ) (l u : ℝ)
    (hcont : ContinuousOn (f 0) (Set.Icc l u))
    (hder : ∀ x ∈ Set.Ioo l u, HasDerivAt (f 0) (f 1 x) x)
    (z : Fin (N+2) → ℝ) (hmono : Monotone z)
    (hmem : ∀ i, z i ∈ Set.Icc l u) (hzero : JetZeroList f z) :
    ∃ w : Fin (N+1) → ℝ, Monotone w ∧ (∀ i, w i ∈ Set.Icc l u) ∧
      JetZeroList (fun k => f (k+1)) w := by
  have hgap (i : Fin (N+1)) : ∃ x : ℝ,
      z i.castSucc ≤ x ∧ x ≤ z i.succ ∧ f 1 x=0 ∧
      (z i.castSucc < z i.succ → z i.castSucc < x ∧ x < z i.succ) := by
    have hle : i.castSucc ≤ i.succ := by
      change i.val ≤ i.val+1
      omega
    have hzle := hmono hle
    by_cases he : z i.castSucc=z i.succ
    · refine ⟨z i.castSucc,le_rfl,he.le,?_,?_⟩
      · have hh := hzero i.castSucc i.succ hle he
        have hdiff : i.succ.val-i.castSucc.val=1 := by simp
        simpa only [hdiff] using hh
      · intro hlt
        exact (hlt.ne he).elim
    · have hlt : z i.castSucc < z i.succ := lt_of_le_of_ne hzle he
      obtain ⟨x,hx,hfx⟩ := exists_hasDerivAt_eq_zero hlt
        (hcont.mono (by
          intro x hx
          exact ⟨(hmem i.castSucc).1.trans hx.1,hx.2.trans (hmem i.succ).2⟩))
        ((hzero.value i.castSucc).trans (hzero.value i.succ).symm)
        (by
          intro x hx
          exact hder x ⟨lt_of_le_of_lt (hmem i.castSucc).1 hx.1,
            lt_of_lt_of_le hx.2 (hmem i.succ).2⟩)
      exact ⟨x,hx.1.le,hx.2.le,hfx,fun _ => hx⟩
  choose w hwL hwR hw0 hwStrict using hgap
  have hbetween {i j : Fin (N+1)} (hij : i<j) : z i.succ ≤ z j.castSucc :=
    hmono (by simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at *; omega)
  have hmonoW : Monotone w := by
    intro i j hij
    rcases eq_or_lt_of_le hij with he|hlt
    · simpa [he]
    · exact (hwR i).trans ((hbetween hlt).trans (hwL j))
  have hleft (i : Fin (N+1)) (he : w i=z i.castSucc) : z i.castSucc=z i.succ := by
    by_contra hne
    have hh := (hwStrict i (lt_of_le_of_ne (hmono (by simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at *; omega)) hne)).1
    linarith
  have hright (i : Fin (N+1)) (he : w i=z i.succ) : z i.castSucc=z i.succ := by
    by_contra hne
    have hh := (hwStrict i (lt_of_le_of_ne (hmono (by simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at *; omega)) hne)).2
    linarith
  refine ⟨w,hmonoW,?_,?_⟩
  · intro i
    exact ⟨(hmem i.castSucc).1.trans (hwL i),(hwR i).trans (hmem i.succ).2⟩
  · intro i j hij he
    rcases eq_or_lt_of_le hij with heij|hlt
    · subst j
      simpa using hw0 i
    · have hchain := hbetween hlt
      have heRi : w i=z i.succ := by linarith [hwR i,hwL j]
      have heLj : w j=z j.castSucc := by linarith [hwR i,hwL j]
      have hzi := hright i heRi
      have hzj := hleft j heLj
      have hzEq : z i.castSucc=z j.succ := by linarith
      have hh := hzero i.castSucc j.succ (by simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at *; omega) hzEq
      have hdiff : j.succ.val-i.castSucc.val=(j.val-i.val)+1 := by
        simp only [Fin.val_succ,Fin.val_castSucc]
        omega
      rw [hdiff, hzi, ← heRi] at hh
      exact hh

#check rolle_multiset_derivative_zeros
#print axioms rolle_multiset_derivative_zeros
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_rolle_multiset.N_induction =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem rolle_multiset_induction (N : ℕ) (f : ℕ → ℝ → ℝ) (l u : ℝ)
    (htower : DerivativeTowerOn f N l u) (z : Fin (N+1) → ℝ)
    (hmono : Monotone z) (hmem : ∀ i, z i ∈ Set.Icc l u) (hzero : JetZeroList f z) :
    ∃ ξ ∈ Set.Icc l u, f N ξ=0 := by
  induction N generalizing f with
  | zero => exact ⟨z 0,hmem 0,hzero.value 0⟩
  | succ N ih =>
    obtain ⟨w,hwmono,hwmem,hwzero⟩ := rolle_multiset_derivative_zeros N f l u
      (htower.continuous 0 (by omega)) (htower.derivative 0 (by omega)) z hmono hmem hzero
    have htower' : DerivativeTowerOn (fun k => f (k+1)) N l u := by
      constructor
      · intro k hk
        exact htower.continuous (k+1) (by omega)
      · intro k hk x hx
        exact htower.derivative (k+1) (by omega) x hx
    exact ih (fun k => f (k+1)) htower' w hwmono hwmem hwzero

#check rolle_multiset_induction
#print axioms rolle_multiset_induction
end Blueprint.Thomson.Finite
end
end
