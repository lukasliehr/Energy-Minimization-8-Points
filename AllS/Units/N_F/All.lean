import AllS.Units.N_GI.N_cube_k4_noE.All
import AllS.Units.N_GI.N_contact_taylor.All
import AllS.Units.N_GI.N_matching_delete.All
import Blueprint.All
import AllS.Units.N_FI.N_newton_hermite.All
import AllS.Units.N_FI.N_generic_moments.All
import Mathlib.Algebra.MvPolynomial.Funext
import AllS.Generated.FiniteRawCatalogue
import AllS.Units.N_FI.N_hermite.All

/-! Amalgamation (`tools/pilot/merge.py`) of 12 modules, in this order:
  AllS.Units.N_FI.N_bpair_balance.N_contingency
  AllS.Units.N_FI.N_bpair_balance.N_symmetry
  AllS.Units.N_FI.N_bpair_balance.N_integer_domain
  AllS.Units.N_F.N_bpair_balance
  AllS.Units.N_FI.N_bpair_cases.N_eta_interval
  AllS.Units.N_FI.N_bpair_cases.N_cubic_equation
  AllS.Units.N_FI.N_bpair_cases.N_enumeration
  AllS.Units.N_FI.N_kernels.N_s3_vanishing
  AllS.Units.N_FI.N_kernels.N_parity_interpolation
  AllS.Units.N_FI.N_kernels.N_finite_layout_linkage
  AllS.Units.N_F.N_kernels
  AllS.Units.N_F.N_hermite
-/

-- ===================== AllS.Units.N_FI.N_bpair_balance.N_contingency =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

/-- Exact geometric hypotheses for the contact classification, with actual counted neighbors. -/
structure ContactCountData (a : ℝ) (Y : Fin 8 → Point) : Prop where
  physical : physical a
  configuration : IsConfiguration Y
  counts : ∀ i, vertexContactCounts a Y i=baselineCounts

def bContactIndex : Fin 3 → Fin 4 := ![0,2,3]
def bContacts (a : ℝ) (u : Fin 3) : ℝ := contacts a (bContactIndex u)
def bpairCell (a : ℝ) (Y : Fin 8 → Point) (r t : Fin 8) (u v : Fin 3) : Finset (Fin 8) :=
  Finset.univ.filter (fun l => l ≠ r ∧ l ≠ t ∧
    inner ℝ (Y r) (Y l)=bContacts a u ∧ inner ℝ (Y t) (Y l)=bContacts a v)
def bpairCounts (a : ℝ) (Y : Fin 8 → Point) (r t : Fin 8) (u v : Fin 3) : ℕ :=
  (bpairCell a Y r t u v).card

theorem ContactCountData.allowed_contact {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (i j : Fin 8) (hij : i ≠ j) : inner ℝ (Y i) (Y j) ∈ Set.range (contacts a) := by
  classical
  let S := Finset.univ.biUnion (contactNeighbors a Y i)
  have hsub : S ⊆ Finset.univ.erase i := by
    intro l hl
    obtain ⟨k,_,hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hl).2.1,Finset.mem_univ _⟩
  have hdis : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (contactNeighbors a Y i) := by
    intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro l hlu hlv
    have hu := (Finset.mem_filter.mp hlu).2.2
    have hv := (Finset.mem_filter.mp hlv).2.2
    exact huv (contact_injective a h.physical (hu.symm.trans hv))
  have hcard : S.card=7 := by
    rw [Finset.card_biUnion hdis]
    change (∑ k, vertexContactCounts a Y i k)=7
    rw [h.counts i]
    exact (contact_counts_baseline a).1
  have heq : S=Finset.univ.erase i := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  have hj : j ∈ S := by rw [heq]; simp [Ne.symm hij]
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hj
  exact ⟨k,(Finset.mem_filter.mp hk).2.2.symm⟩

theorem ContactCountData.unique_B {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (i j k : Fin 8) (hij : i ≠ j) (hik : i ≠ k)
    (hj : inner ℝ (Y i) (Y j)=contacts a 1)
    (hk : inner ℝ (Y i) (Y k)=contacts a 1) : j=k := by
  have hcard : (contactNeighbors a Y i 1).card ≤ 1 := by
    have hc := congrFun (h.counts i) 1
    change (contactNeighbors a Y i 1).card=(1:ℕ) at hc
    omega
  apply (Finset.card_le_one.mp hcard) j _ k _
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hij,hj⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hik,hk⟩

theorem bContacts_injective (a : ℝ) (ha : physical a) : Function.Injective (bContacts a) :=
  (contact_injective a ha).comp (by decide : Function.Injective bContactIndex)

theorem bContactIndex_ne_one (u : Fin 3) : bContactIndex u ≠ 1 := by
  have h : ∀ u : Fin 3, bContactIndex u ≠ 1 := by decide
  exact h u

theorem bpair_remaining_types {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (r t : Fin 8) (hrt : r ≠ t) (hB : inner ℝ (Y r) (Y t)=contacts a 1)
    (l : Fin 8) (hlr : l ≠ r) (hlt : l ≠ t) :
    inner ℝ (Y r) (Y l) ∈ Set.range (bContacts a) ∧
    inner ℝ (Y t) (Y l) ∈ Set.range (bContacts a) := by
  have one_side (r t : Fin 8) (hrt : r ≠ t) (hB : inner ℝ (Y r) (Y t)=contacts a 1)
      (hlr : l ≠ r) (hlt : l ≠ t) : inner ℝ (Y r) (Y l) ∈ Set.range (bContacts a) := by
    obtain ⟨k,hk⟩ := h.allowed_contact r l (Ne.symm hlr)
    have hk1 : k ≠ 1 := by
      intro he
      rw [he] at hk
      exact hlt (h.unique_B r l t (Ne.symm hlr) hrt hk.symm hB)
    have hcover : ∀ k : Fin 4, k ≠ 1 → ∃ u, bContactIndex u=k := by decide
    obtain ⟨u,hu⟩ := hcover k hk1
    exact ⟨u,by simpa only [bContacts,hu] using hk⟩
  exact ⟨one_side r t hrt hB hlr hlt,
    one_side t r (Ne.symm hrt) (by rw [real_inner_comm]; exact hB) hlt hlr⟩

theorem finite_fiber_count (S : Finset (Fin 8)) (g : Fin 8 → ℝ) (c : Fin 3 → ℝ)
    (hc : Function.Injective c) (hg : ∀ l ∈ S, g l ∈ Set.range c) :
    (∑ u, (S.filter (fun l => g l=c u)).card)=S.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ.image c) g
  rw [Finset.sum_image (by intro u _ v _ huv; exact hc huv)] at h
  have heq : S.filter (fun l => g l ∈ Finset.univ.image c)=S := by
    apply Finset.filter_eq_self.mpr
    intro l hl
    obtain ⟨u,hu⟩ := hg l hl
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩
  rw [heq] at h
  exact h

theorem bpairCounts_row {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (r t : Fin 8) (hrt : r ≠ t) (hB : inner ℝ (Y r) (Y t)=contacts a 1)
    (u : Fin 3) : (∑ v, bpairCounts a Y r t u v)=2 := by
  let S := contactNeighbors a Y r (bContactIndex u)
  have hmem (l : Fin 8) (hl : l ∈ S) : l ≠ r ∧ l ≠ t := by
    obtain ⟨hlr,hprod⟩ := (Finset.mem_filter.mp hl).2
    refine ⟨hlr,?_⟩
    intro hlt
    rw [hlt,hB] at hprod
    exact bContactIndex_ne_one u ((contact_injective a h.physical hprod).symm)
  have hcell (v : Fin 3) : bpairCell a Y r t u v=
      S.filter (fun l => inner ℝ (Y t) (Y l)=bContacts a v) := by
    ext l
    constructor
    · intro hl
      obtain ⟨hlr,hlt,hu,hv⟩ := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlr,hu⟩,hv⟩
    · intro hl
      obtain ⟨hlS,hv⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hmem l hlS).1,(hmem l hlS).2,
        (Finset.mem_filter.mp hlS).2.2,hv⟩
  have hg : ∀ l ∈ S, inner ℝ (Y t) (Y l) ∈ Set.range (bContacts a) := by
    intro l hl
    exact (bpair_remaining_types h r t hrt hB l (hmem l hl).1 (hmem l hl).2).2
  simp_rw [bpairCounts,hcell]
  rw [finite_fiber_count S _ _ (bContacts_injective a h.physical) hg]
  have hc := congrFun (h.counts r) (bContactIndex u)
  change S.card=baselineCounts (bContactIndex u) at hc
  rw [hc]
  fin_cases u <;> rfl

theorem bpairCounts_swap (a : ℝ) (Y : Fin 8 → Point) (r t : Fin 8) (u v : Fin 3) :
    bpairCounts a Y r t u v=bpairCounts a Y t r v u := by
  unfold bpairCounts
  congr 1
  ext l
  simp [bpairCell,and_comm,and_left_comm,and_assoc]

theorem bpair_balance_contingency {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (r t : Fin 8) (hrt : r ≠ t) (hB : inner ℝ (Y r) (Y t)=contacts a 1) :
    (∀ l, l ≠ r → l ≠ t → inner ℝ (Y r) (Y l) ∈ Set.range (bContacts a) ∧
      inner ℝ (Y t) (Y l) ∈ Set.range (bContacts a)) ∧
    (∀ u, (∑ v, bpairCounts a Y r t u v)=2) ∧
    (∀ v, (∑ u, bpairCounts a Y r t u v)=2) := by
  refine ⟨bpair_remaining_types h r t hrt hB,bpairCounts_row h r t hrt hB,?_⟩
  intro v
  simp_rw [bpairCounts_swap a Y r t]
  exact bpairCounts_row h t r (Ne.symm hrt) (by rw [real_inner_comm]; exact hB) v

theorem bpair_cell_weight_sum {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (r t : Fin 8) (hrt : r ≠ t) (hB : inner ℝ (Y r) (Y t)=contacts a 1)
    (f : ℝ → ℝ → ℝ) :
    (∑ u, ∑ v, (bpairCounts a Y r t u v:ℝ)*f (bContacts a u) (bContacts a v))=
      ∑ l : Fin 8, if l ≠ r ∧ l ≠ t then f (inner ℝ (Y r) (Y l)) (inner ℝ (Y t) (Y l)) else 0 := by
  have hn (u v : Fin 3) : (bpairCounts a Y r t u v:ℝ)*f (bContacts a u) (bContacts a v)=
      ∑ l : Fin 8, if l ≠ r ∧ l ≠ t ∧ inner ℝ (Y r) (Y l)=bContacts a u ∧
        inner ℝ (Y t) (Y l)=bContacts a v then f (bContacts a u) (bContacts a v) else 0 := by
    simp [bpairCounts,bpairCell,← Finset.sum_filter]
  simp_rw [hn]
  conv_lhs =>
    arg 2
    ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l ≠ r ∧ l ≠ t
  · obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := bpair_remaining_types h r t hrt hB l hl.1 hl.2
    rw [← hu,← hv]
    simp [hl.1,hl.2,(bContacts_injective a h.physical).eq_iff,ite_and]
  · simp [← and_assoc,hl]

#check bpair_balance_contingency
#print axioms bpair_balance_contingency
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_bpair_balance.N_symmetry =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem two_indices_sum (g : Fin 8 → ℝ) (r t : Fin 8) (hrt : r ≠ t) :
    (∑ l, g l)=g r+g t+(∑ l, if l ≠ r ∧ l ≠ t then g l else 0) := by
  have he (l : Fin 8) : g l=(if l=r then g r else 0)+(if l=t then g t else 0)+
      (if l ≠ r ∧ l ≠ t then g l else 0) := by
    by_cases hlr : l=r
    · subst l
      simp [hrt]
    · by_cases hlt : l=t
      · subst l
        simp [Ne.symm hrt]
      · simp [hlr,hlt]
  calc
    _ = ∑ l, ((if l=r then g r else 0)+(if l=t then g t else 0)+
        (if l ≠ r ∧ l ≠ t then g l else 0)) := Finset.sum_congr rfl (fun l _ => he l)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib]; simp

theorem bpair_full_sum {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (r t : Fin 8) (hrt : r ≠ t) (hB : inner ℝ (Y r) (Y t)=contacts a 1)
    (f : ℝ → ℝ → ℝ) :
    (∑ l, f (inner ℝ (Y r) (Y l)) (inner ℝ (Y t) (Y l)))=
      f 1 (contacts a 1)+f (contacts a 1) 1+
        ∑ u, ∑ v, (bpairCounts a Y r t u v:ℝ)*f (bContacts a u) (bContacts a v) := by
  rw [two_indices_sum _ r t hrt,← bpair_cell_weight_sum h r t hrt hB f]
  have hr : inner ℝ (Y r) (Y r)=1 := by rw [real_inner_self_eq_norm_sq,h.configuration.1]; norm_num
  have ht : inner ℝ (Y t) (Y t)=1 := by rw [real_inner_self_eq_norm_sq,h.configuration.1]; norm_num
  rw [hr,ht,hB,real_inner_comm (Y r) (Y t),hB]

theorem bpair_balance_symmetry {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h3 : oddMoment 3 Y=0) (r t : Fin 8) (hrt : r ≠ t)
    (hB : inner ℝ (Y r) (Y t)=contacts a 1) :
    ∀ u v, bpairCounts a Y r t u v=bpairCounts a Y r t v u := by
  let n : Fin 3 → Fin 3 → ℝ := fun u v => (bpairCounts a Y r t u v:ℝ)
  obtain ⟨_,hrow,hcol⟩ := bpair_balance_contingency h r t hrt hB
  have row (u : Fin 3) : (∑ v, n u v)=2 := by dsimp [n]; exact_mod_cast hrow u
  have col (v : Fin 3) : (∑ u, n u v)=2 := by dsimp [n]; exact_mod_cast hcol v
  have hc0 : (∑ l, (inner ℝ (Y r) (Y l)-inner ℝ (Y t) (Y l))^3)=0 := by
    simpa only [inner_sub_left] using oddMoment_zero_contraction 3 Y h3 (Y r-Y t)
  have hs := bpair_full_sum h r t hrt hB (fun x y => (x-y)^3)
  have hcancel : (1-contacts a 1)^3+(contacts a 1-1)^3=0 := by ring
  have hc : (∑ u, ∑ v, n u v*(bContacts a u-bContacts a v)^3)=0 := by
    change _ = (1-contacts a 1)^3+(contacts a 1-1)^3+_ at hs
    rw [hc0,hcancel,zero_add] at hs
    exact hs.symm
  let d := n 0 1-n 1 0
  have h20 : n 2 0=n 0 2+d := by
    have hr := row 0
    have hc := col 0
    rw [Fin.sum_univ_three] at hr hc
    dsimp [d]
    linarith
  have h12 : n 1 2=n 2 1+d := by
    have hr := row 1
    have hc := col 1
    rw [Fin.sum_univ_three] at hr hc
    dsimp [d]
    linarith
  have h01 : n 0 1=n 1 0+d := by dsimp [d]; ring
  have c0 : bContacts a 0=contacts a 0 := rfl
  have c1 : bContacts a 1=contacts a 2 := rfl
  have c2 : bContacts a 2=contacts a 3 := rfl
  simp only [Fin.sum_univ_three,c0,c1,c2] at hc
  rw [h20,h12,h01] at hc
  have hdprod : d*(3*(contacts a 0-contacts a 2)*(contacts a 2-contacts a 3)*(contacts a 3-contacts a 0))=0 := by
    linear_combination hc
  obtain ⟨_,hDB,hB0,hC,hCA,_,_,_⟩ := contact_order_ordered_contacts a h.physical
  have hne : 3*(contacts a 0-contacts a 2)*(contacts a 2-contacts a 3)*(contacts a 3-contacts a 0) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact mul_ne_zero (by norm_num) (by linarith)
      · linarith
    · linarith
  have hd : d=0 := (mul_eq_zero.mp hdprod).resolve_right hne
  rw [hd,add_zero] at h20 h12 h01
  intro u v
  have hn : n u v=n v u := by
    fin_cases u <;> fin_cases v
    all_goals first | rfl | exact h01 | exact h01.symm | exact h20 | exact h20.symm | exact h12 | exact h12.symm
  dsimp [n] at hn
  exact_mod_cast hn

#check bpair_balance_symmetry
#print axioms bpair_balance_symmetry
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_bpair_balance.N_integer_domain =====================
section


namespace Blueprint.Thomson.Finite

theorem bpair_balance_integer_domain (n : Fin 3 → Fin 3 → ℕ)
    (hsym : ∀ u v, n u v=n v u) (hrow : ∀ u, (∑ v, n u v)=2) :
    n 0 0=2-n 0 1-n 0 2 ∧ n 1 1=2-n 0 1-n 1 2 ∧ n 2 2=2-n 0 2-n 1 2 ∧
    n 0 1+n 0 2 ≤ 2 ∧ n 0 1+n 1 2 ≤ 2 ∧ n 0 2+n 1 2 ≤ 2 := by
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  rw [Fin.sum_univ_three] at h0 h1 h2
  rw [hsym 1 0] at h1
  rw [hsym 2 0,hsym 2 1] at h2
  omega

#check bpair_balance_integer_domain
#print axioms bpair_balance_integer_domain
end Blueprint.Thomson.Finite

end

-- ===================== AllS.Units.N_F.N_bpair_balance =====================
section


namespace Blueprint.Thomson.Finite

theorem bpair_contact_matrix_symmetric {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h3 : oddMoment 3 Y=0) (r t : Fin 8) (hrt : r ≠ t)
    (hB : inner ℝ (Y r) (Y t)=contacts a 1) :
    let n := bpairCounts a Y r t
    (∀ u, (∑ v, n u v)=2) ∧ (∀ v, (∑ u, n u v)=2) ∧ (∀ u v, n u v=n v u) ∧
    n 0 0=2-n 0 1-n 0 2 ∧ n 1 1=2-n 0 1-n 1 2 ∧ n 2 2=2-n 0 2-n 1 2 ∧
    n 0 1+n 0 2 ≤ 2 ∧ n 0 1+n 1 2 ≤ 2 ∧ n 0 2+n 1 2 ≤ 2 := by
  obtain ⟨_,hr,hc⟩ := bpair_balance_contingency h r t hrt hB
  have hs := bpair_balance_symmetry h h3 r t hrt hB
  exact ⟨hr,hc,hs,bpair_balance_integer_domain _ hs hr⟩

#check bpair_contact_matrix_symmetric
#print axioms bpair_contact_matrix_symmetric
end Blueprint.Thomson.Finite

end

-- ===================== AllS.Units.N_FI.N_bpair_cases.N_eta_interval =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

def bpairU (a : ℝ) : ℝ := -3*(contacts a 0+contacts a 2)*(contacts a 0-contacts a 2)^2
def bpairV (a : ℝ) : ℝ := -3*(contacts a 0+contacts a 3)*(contacts a 0-contacts a 3)^2
def bpairW (a : ℝ) : ℝ := 12*a*(1-a)^2
def bpairEta (a : ℝ) : ℝ := -bpairU a/bpairW a

theorem bpair_UVW_identities (a : ℝ) :
    bpairU a+bpairV a=bpairW a ∧
    bpairW a= -3*(contacts a 2+contacts a 3)*(contacts a 2-contacts a 3)^2 ∧
    bpairW a=6*a*(contacts a 2-contacts a 3)^2 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hn : √(2:ℝ) ≠ 0 := by positivity
  have hinv : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
  dsimp [bpairU,bpairV,bpairW,contacts]
  simp only [div_eq_mul_inv,hinv]
  refine ⟨?_,?_,?_⟩
  · linear_combination 6*a*(a-1)^2*hs
  · linear_combination -6*a*(a-1)^2*hs
  · linear_combination -6*a*(a-1)^2*hs

theorem bpair_UW_signs (a : ℝ) (ha : physical a) : bpairU a < 0 ∧ 0 < bpairW a := by
  obtain ⟨_,_,_,hC,hCA,_,_,_⟩ := contact_order_ordered_contacts a ha
  have ha0 : 0 < a := by have hb := packing_endpoint_bounds.1; linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  constructor
  · unfold bpairU
    have hp : 0 < contacts a 0+contacts a 2 := by linarith
    have hd : 0 < (contacts a 0-contacts a 2)^2 := sq_pos_of_pos (sub_pos.mpr hCA)
    nlinarith [mul_pos hp hd]
  · unfold bpairW
    positivity

theorem bpair_cases_eta_interval (a : ℝ) (ha : physical a) :
    bpairEta a=(contacts a 0+contacts a 2)/(2*a)*
      ((contacts a 0-contacts a 2)/(contacts a 2-contacts a 3))^2 ∧
    0 < bpairEta a ∧ bpairEta a < 1 := by
  obtain ⟨_,hDB,hB,hC,hCA,_,_,_⟩ := contact_order_ordered_contacts a ha
  have ha0 : 0 < a := by have hb := packing_endpoint_bounds.1; linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  have hCD : 0 < contacts a 2-contacts a 3 := by linarith
  have heq : bpairEta a=(contacts a 0+contacts a 2)/(2*a)*
      ((contacts a 0-contacts a 2)/(contacts a 2-contacts a 3))^2 := by
    rw [bpairEta,(bpair_UVW_identities a).2.2]
    dsimp [bpairU]
    field_simp
    ring
  have hfirst0 : 0 < (contacts a 0+contacts a 2)/(2*a) := div_pos (by linarith) (by positivity)
  have hfirst1 : (contacts a 0+contacts a 2)/(2*a) < 1 := by
    apply (div_lt_one (by positivity : 0 < 2*a)).mpr
    change a+contacts a 2 < 2*a
    change contacts a 2 < a at hCA
    linarith
  have hratio0 : 0 < (contacts a 0-contacts a 2)/(contacts a 2-contacts a 3) :=
    div_pos (sub_pos.mpr hCA) hCD
  have hCDlo : 1-a < contacts a 2-contacts a 3 := by
    have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
    have hn : √(2:ℝ) ≠ 0 := by positivity
    have hinv : (√(2:ℝ))⁻¹=√2/2 := by field_simp; nlinarith
    have hslo : 1 < √(2:ℝ) := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
    have hp := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hslo)
    change 1-a < (-a+(1-a)/√2)-(-a-(1-a)/√2)
    simp only [div_eq_mul_inv,hinv]
    nlinarith
  have hratio1 : (contacts a 0-contacts a 2)/(contacts a 2-contacts a 3) < 1 := by
    apply (div_lt_one hCD).mpr
    change a-contacts a 2 < contacts a 2-contacts a 3
    linarith [ha.2]
  have hsquare : ((contacts a 0-contacts a 2)/(contacts a 2-contacts a 3))^2 < 1 := by nlinarith
  refine ⟨heq,?_,?_⟩
  · rw [heq]
    exact mul_pos hfirst0 (sq_pos_of_pos hratio0)
  · rw [heq]
    nlinarith [mul_pos (sub_pos.mpr hfirst1) (sq_pos_of_pos hratio0)]

#check bpair_cases_eta_interval
#print axioms bpair_cases_eta_interval
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_bpair_cases.N_cubic_equation =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem bpair_constant_identity (a : ℝ) :
    2*(1+contacts a 1)^3+16*((contacts a 0)^3+(contacts a 2)^3+(contacts a 3)^3)= -4*bpairW a := by
  have hb := (contact_counts_baseline a).2.2
  norm_num [baselineCounts,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three] at hb
  dsimp [bpairW,contacts] at *
  linear_combination 8*hb

theorem bpair_symmetric_cubic_sum (a : ℝ) (n : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ u v, n u v=n v u) (hrow : ∀ u, (∑ v, n u v)=2) :
    (∑ u, ∑ v, n u v*(bContacts a u+bContacts a v)^3)=
      16*((contacts a 0)^3+(contacts a 2)^3+(contacts a 3)^3)+
        2*(n 0 1*bpairU a+n 0 2*bpairV a+n 1 2*bpairW a) := by
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  rw [Fin.sum_univ_three] at h0 h1 h2
  rw [hsym 1 0] at h1
  rw [hsym 2 0,hsym 2 1] at h2
  have hd0 : n 0 0=2-n 0 1-n 0 2 := by linarith
  have hd1 : n 1 1=2-n 0 1-n 1 2 := by linarith
  have hd2 : n 2 2=2-n 0 2-n 1 2 := by linarith
  have c0 : bContacts a 0=contacts a 0 := rfl
  have c1 : bContacts a 1=contacts a 2 := rfl
  have c2 : bContacts a 2=contacts a 3 := rfl
  simp only [Fin.sum_univ_three,c0,c1,c2]
  rw [hsym 1 0,hsym 2 0,hsym 2 1,hd0,hd1,hd2,(bpair_UVW_identities a).2.1]
  dsimp [bpairU,bpairV]
  ring

theorem bpair_cases_cubic_equation {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h3 : oddMoment 3 Y=0) (r t : Fin 8) (hrt : r ≠ t)
    (hB : inner ℝ (Y r) (Y t)=contacts a 1) :
    bpairU a < 0 ∧ 0 < bpairW a ∧ bpairU a+bpairV a=bpairW a ∧
    (bpairCounts a Y r t 0 1:ℝ)*bpairU a+(bpairCounts a Y r t 0 2:ℝ)*bpairV a+
      (bpairCounts a Y r t 1 2:ℝ)*bpairW a=2*bpairW a := by
  let n : Fin 3 → Fin 3 → ℝ := fun u v => (bpairCounts a Y r t u v:ℝ)
  have hs := bpair_balance_symmetry h h3 r t hrt hB
  have hn : ∀ u v, n u v=n v u := by intro u v; dsimp [n]; exact_mod_cast hs u v
  have hr : ∀ u, (∑ v, n u v)=2 := by
    intro u
    dsimp [n]
    exact_mod_cast bpairCounts_row h r t hrt hB u
  have hc := bpair_symmetric_cubic_sum a n hn hr
  have hm := bpair_full_sum h r t hrt hB (fun x y => (x+y)^3)
  have hz : (∑ l, (inner ℝ (Y r) (Y l)+inner ℝ (Y t) (Y l))^3)=0 := by
    simpa only [inner_add_left] using oddMoment_zero_contraction 3 Y h3 (Y r+Y t)
  change _ = _+_+(∑ u, ∑ v, n u v*(bContacts a u+bContacts a v)^3) at hm
  rw [hz,hc] at hm
  have hconst := bpair_constant_identity a
  have hswap : (contacts a 1+1)^3=(1+contacts a 1)^3 := by ring
  rw [hswap] at hm
  refine ⟨(bpair_UW_signs a h.physical).1,(bpair_UW_signs a h.physical).2,
    (bpair_UVW_identities a).1,?_⟩
  change n 0 1*bpairU a+n 0 2*bpairV a+n 1 2*bpairW a=2*bpairW a
  linarith

#check bpair_cases_cubic_equation
#print axioms bpair_cases_cubic_equation
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_bpair_cases.N_enumeration =====================
section


namespace Blueprint.Thomson.Finite

theorem bpair_cases_enumeration (i j k : ℕ) (eta : ℝ)
    (hij : i+j ≤ 2) (hik : i+k ≤ 2) (hjk : j+k ≤ 2)
    (he0 : 0 < eta) (he1 : eta < 1)
    (heq : (j:ℝ)+(k:ℝ)-2=eta*((i:ℝ)-(j:ℝ))) :
    (i=0 ∧ j=0 ∧ k=2) ∨ (i=1 ∧ j=1 ∧ k=1) := by
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  have hk : k ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at * <;> linarith

#check bpair_cases_enumeration
#print axioms bpair_cases_enumeration
end Blueprint.Thomson.Finite

end

-- ===================== AllS.Units.N_FI.N_kernels.N_s3_vanishing =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

def invariantKernelFeature (a : ℝ) (t : Tag) : Poly3 :=
  invariantMonomial t-invariantProjector a (invariantMonomial t)
def signKernelFeature (a : ℝ) (t : Tag) : Poly3 :=
  deltaPoly*invariantMonomial t-alternatingProjector a (invariantMonomial t)
def standardInputF (t : StandardTag) : Poly3 := if t.1 then 0 else invariantMonomial t.2
def standardInputG (t : StandardTag) : Poly3 := if t.1 then invariantMonomial t.2 else 0

def standardKernelComponent (a : ℝ) (t : StandardTag) (i : Fin 3) : Poly3 :=
  standardComponent (standardInputF t) (standardInputG t) i-
    standardProjector a (standardInputF t) (standardInputG t) i
def standardKernelFeature (minus : Bool) (a : ℝ) (t : StandardTag) : Poly3 :=
  if minus then standardKernelComponent a t 1-standardKernelComponent a t 2
  else standardKernelComponent a t 0

def invariantKernelCoefficients (a : ℝ) (t : Tag) : Fin 5 → ℝ :=
  fun i => (scalarLagrange (contactSigma a) (orbitData a (invariantMonomial t))).coeff i.val
def signKernelCoefficients (a : ℝ) (t : Tag) : Fin 2 → ℝ :=
  fun i => (scalarLagrange (signSigmaNodes a)
    (fun r => orbitData a (invariantMonomial t) (regularOrbit r))).coeff i.val
def standardKernelFCoefficients (a : ℝ) (t : StandardTag) : Fin 4 → ℝ :=
  fun i => (standardFStar a (orbitData a (standardInputF t))
    (orbitData a (standardInputG t))).coeff i.val
def standardKernelGCoefficients (a : ℝ) (t : StandardTag) : Fin 3 → ℝ :=
  fun i => (standardGStar a (orbitData a (standardInputF t))
    (orbitData a (standardInputG t))).coeff i.val

def standardPivotP (minus : Bool) (i : ℕ) : Poly3 :=
  (if minus then standardPPoly 1-standardPPoly 2 else standardPPoly 0)*sigma^i
def standardPivotQ (minus : Bool) (i : ℕ) : Poly3 :=
  (if minus then standardQPoly 1-standardQPoly 2 else standardQPoly 0)*sigma^i

def S3VanishingContract : Prop := ∀ a : ℝ, physical a →
  (∀ t r σ, MvPolynomial.eval (permutedContact a r σ) (invariantKernelFeature a t)=0) ∧
  (∀ t r σ, MvPolynomial.eval (permutedContact a r σ) (signKernelFeature a t)=0) ∧
  (∀ b t r σ, MvPolynomial.eval (permutedContact a r σ) (standardKernelFeature b a t)=0) ∧
  (∀ t, invariantKernelFeature a t = invariantMonomial t-
    ∑ i : Fin 5, MvPolynomial.C (invariantKernelCoefficients a t i)*sigma^i.val) ∧
  (∀ t, signKernelFeature a t = deltaPoly*invariantMonomial t-
    ∑ i : Fin 2, MvPolynomial.C (signKernelCoefficients a t i)*(deltaPoly*sigma^i.val)) ∧
  (∀ b t, standardKernelFeature b a t = standardRawFeature b t-
    (∑ i : Fin 4, MvPolynomial.C (standardKernelFCoefficients a t i)*standardPivotP b i.val)-
    (∑ i : Fin 3, MvPolynomial.C (standardKernelGCoefficients a t i)*standardPivotQ b i.val))

theorem invariantMonomial_symmetric (t : Tag) : (invariantMonomial t).IsSymmetric := by
  have h := invariantSubst_symmetric (MvPolynomial.monomial (tagExponent t) (1 : ℝ))
  simpa [invariantSubst_monomial,tagExponent,invariantMonomial] using h

theorem standardInputF_symmetric (t : StandardTag) : (standardInputF t).IsSymmetric := by
  cases ht : t.1 <;> simp only [standardInputF,ht,Bool.false_eq_true,if_false,if_true]
  · exact invariantMonomial_symmetric _
  · intro σ; simp

theorem standardInputG_symmetric (t : StandardTag) : (standardInputG t).IsSymmetric := by
  cases ht : t.1 <;> simp only [standardInputG,ht,Bool.false_eq_true,if_false,if_true]
  · intro σ; simp
  · exact invariantMonomial_symmetric _

theorem invariantKernelFeature_vanish (a : ℝ) (ha : physical a) (t : Tag)
    (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (invariantKernelFeature a t)=0 := by
  rw [invariantKernelFeature,map_sub,invariantProjector_eval a ha _ (invariantMonomial_symmetric t),sub_self]

theorem signKernelFeature_vanish (a : ℝ) (ha : physical a) (t : Tag)
    (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (signKernelFeature a t)=0 := by
  rw [signKernelFeature,map_sub,alternatingProjector_eval a ha _ (invariantMonomial_symmetric t),sub_self]

theorem standardKernelComponent_vanish (a : ℝ) (ha : physical a) (t : StandardTag)
    (i : Fin 3) (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (standardKernelComponent a t i)=0 := by
  rw [standardKernelComponent,map_sub,standardProjector_eval a ha _ _
    (standardInputF_symmetric t) (standardInputG_symmetric t),sub_self]

theorem standardKernelFeature_vanish (b : Bool) (a : ℝ) (ha : physical a) (t : StandardTag)
    (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (standardKernelFeature b a t)=0 := by
  cases b <;> simp [standardKernelFeature,standardKernelComponent_vanish a ha]

theorem polyLift_sigma_expansion (p : Polynomial ℝ) (n : ℕ) (hp : p.natDegree < n) :
    polyLift p sigma = ∑ i : Fin n, MvPolynomial.C (p.coeff i.val)*sigma^i.val := by
  unfold polyLift
  rw [Polynomial.eval₂_eq_sum_range' MvPolynomial.C hp sigma]
  exact (Fin.sum_univ_eq_sum_range _ n).symm

theorem invariantKernelFeature_expansion (a : ℝ) (ha : physical a) (t : Tag) :
    invariantKernelFeature a t = invariantMonomial t-
      ∑ i : Fin 5, MvPolynomial.C (invariantKernelCoefficients a t i)*sigma^i.val := by
  unfold invariantKernelFeature invariantProjector invariantInterpolant invariantKernelCoefficients
  rw [polyLift_sigma_expansion _ 5 (by
    have h := scalarLagrange_natDegree _ (orbitData a (invariantMonomial t)) (contactSigma_injective a ha)
    omega)]

theorem signKernelFeature_expansion (a : ℝ) (ha : physical a) (t : Tag) :
    signKernelFeature a t = deltaPoly*invariantMonomial t-
      ∑ i : Fin 2, MvPolynomial.C (signKernelCoefficients a t i)*(deltaPoly*sigma^i.val) := by
  unfold signKernelFeature alternatingProjector alternatingInterpolant signKernelCoefficients
  rw [polyLift_sigma_expansion _ 2 (by
    have h := scalarLagrange_natDegree _ (fun r => orbitData a (invariantMonomial t) (regularOrbit r))
      (signSigmaNodes_injective a ha)
    omega),Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem standardRawFeature_component (b : Bool) (t : StandardTag) :
    standardRawFeature b t = if b then
      standardComponent (standardInputF t) (standardInputG t) 1-
      standardComponent (standardInputF t) (standardInputG t) 2
    else standardComponent (standardInputF t) (standardInputG t) 0 := by
  cases ht : t.1 <;> cases b <;>
    simp [standardRawFeature,standardComponent,standardInputF,standardInputG,ht]
  all_goals ring

theorem standardProjector_component_expansion (a : ℝ) (ha : physical a) (t : StandardTag) (j : Fin 3) :
    standardProjector a (standardInputF t) (standardInputG t) j =
      (∑ i : Fin 4, MvPolynomial.C (standardKernelFCoefficients a t i)*(standardPPoly j*sigma^i.val))+
      (∑ i : Fin 3, MvPolynomial.C (standardKernelGCoefficients a t i)*(standardQPoly j*sigma^i.val)) := by
  unfold standardProjector standardComponent standardKernelFCoefficients standardKernelGCoefficients
  have hF := standardFStar_degree a ha (orbitData a (standardInputF t)) (orbitData a (standardInputG t))
  have hG := standardGStar_degree a ha (orbitData a (standardInputF t)) (orbitData a (standardInputG t))
  rw [polyLift_sigma_expansion _ 4 (by omega),polyLift_sigma_expansion _ 3 (by omega)]
  simp only [Finset.mul_sum]
  congr 1
  all_goals apply Finset.sum_congr rfl
  all_goals intro i hi; ring

theorem standardKernelFeature_expansion (b : Bool) (a : ℝ) (ha : physical a) (t : StandardTag) :
    standardKernelFeature b a t = standardRawFeature b t-
      (∑ i : Fin 4, MvPolynomial.C (standardKernelFCoefficients a t i)*standardPivotP b i.val)-
      (∑ i : Fin 3, MvPolynomial.C (standardKernelGCoefficients a t i)*standardPivotQ b i.val) := by
  rw [standardRawFeature_component]
  cases b
  · simp only [standardKernelFeature,standardKernelComponent,standardProjector_component_expansion a ha,
      Bool.false_eq_true,if_false,standardPivotP,standardPivotQ]
    ring
  · simp only [standardKernelFeature,standardKernelComponent,standardProjector_component_expansion a ha,
      if_true,standardPivotP,standardPivotQ,sub_mul,mul_sub,Finset.sum_sub_distrib]
    ring










#check S3VanishingContract
#print axioms S3VanishingContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_kernels.N_parity_interpolation =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

abbrev ParityData (odd : Bool) := (i : Fin 4) → Fin (parityFiberSize odd i) → ℝ
abbrev ParityIndex (odd : Bool) := (i : Fin 4) × Fin (parityFiberSize odd i)

def parityFiberPair (odd : Bool) (i : Fin 4) (j : Fin (parityFiberSize odd i)) : Fin 4 × Fin 4 :=
  (parityFiberPairs odd i).get ⟨j.val,by rw [parityFiberPairs_length]; exact j.isLt⟩
def parityIndexLabel (odd : Bool) (r : ParityIndex odd) : Fin 3 → Fin 4 :=
  ![parityFiberLabel odd r.1,(parityFiberPair odd r.1 r.2).1,(parityFiberPair odd r.1 r.2).2]
def parityFiberZ (a : ℝ) (odd : Bool) (i : Fin 4) (j : Fin (parityFiberSize odd i)) : ℝ :=
  contacts a (parityFiberPair odd i j).1+contacts a (parityFiberPair odd i j).2

def parityUExt (a : ℝ) (odd : Bool) (n : ℕ) : ℝ :=
  if hn : n<4 then parityFiberU a odd ⟨n,hn⟩ else 0

def parityNewton (a : ℝ) (odd : Bool) (n : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range n, (Polynomial.X-Polynomial.C (parityUExt a odd j))
def parityBiEval (p : Poly3) (u z : ℝ) : ℝ := MvPolynomial.eval ![u,z,0] p

def parityCorrection (a : ℝ) (odd : Bool) (V : ParityData odd) (i : Fin 4) (p : Poly3) : Polynomial ℝ :=
  scalarLagrange (parityFiberZ a odd i) (fun j =>
    (V i j-parityBiEval p (parityFiberU a odd i) (parityFiberZ a odd i j))/
      (parityNewton a odd i.val).eval (parityFiberU a odd i))

def parityBiStep (a : ℝ) (odd : Bool) (V : ParityData odd) (i : Fin 4) (p : Poly3) : Poly3 :=
  p+polyLift (parityNewton a odd i.val) (MvPolynomial.X 0)*
    polyLift (parityCorrection a odd V i p) (MvPolynomial.X 1)
def parityBiInterpolant (a : ℝ) (odd : Bool) (V : ParityData odd) : Poly3 :=
  parityBiStep a odd V 3 (parityBiStep a odd V 2 (parityBiStep a odd V 1 (parityBiStep a odd V 0 0)))

def parityEmbed : Poly3 →ₐ[ℝ] Poly3 := MvPolynomial.aeval ![MvPolynomial.X 0,parityZ,0]
def parityInterpolant (a : ℝ) (odd : Bool) (V : ParityData odd) : Poly3 :=
  parityEmbed (parityBiInterpolant a odd V)
def paritySourceData (a : ℝ) (odd : Bool) (t : Tag) : ParityData odd := fun i j =>
  MvPolynomial.eval (contactTripleEval a (parityIndexLabel odd ⟨i,j⟩)) (parityMonomial t)
def parityKernelFeature (odd : Bool) (a : ℝ) (t : Tag) : Poly3 :=
  (if odd then parityOdd else 1)*
    (parityMonomial t-parityInterpolant a odd (paritySourceData a odd t))

def parityBiPivot (t : Tag) : Poly3 := MvPolynomial.X 0^t.1*MvPolynomial.X 1^t.2.1

def ParityInterpolationContract : Prop := ∀ a : ℝ, physical a → ∀ odd,
  (∀ V : ParityData odd, ∀ i j,
    parityBiEval (parityBiInterpolant a odd V) (parityFiberU a odd i) (parityFiberZ a odd i j)=V i j) ∧
  (∀ V : ParityData odd, (parityBiInterpolant a odd V).totalDegree ≤ (if odd then 3 else 4)) ∧
  (∀ V : ParityData odd, ∃ c : Tag → ℝ,
    parityBiInterpolant a odd V =
      ∑ t ∈ (parityPivotTags odd).toFinset, MvPolynomial.C (c t)*parityBiPivot t) ∧
  (∀ t r σ, MvPolynomial.eval (permutedContact a r σ) (parityKernelFeature odd a t)=0)

theorem parityFiberZ_get (a : ℝ) (odd : Bool) (i : Fin 4) (j : Fin (parityFiberSize odd i)) :
    parityFiberZ a odd i j = (parityFiberZList a odd i).get
      ⟨j.val,by simp only [parityFiberZList,List.length_map,parityFiberPairs_length]; exact j.isLt⟩ := by
  simp [parityFiberZ,parityFiberZList,parityFiberPair]

theorem parityFiberZ_injective (a : ℝ) (ha : physical a) (odd : Bool) (i : Fin 4) :
    Function.Injective (parityFiberZ a odd i) := by
  intro j k hjk
  simp only [parityFiberZ_get] at hjk
  have h := (parityFiberZList_nodup a ha odd i).injective_get hjk
  exact Fin.ext (congrArg (fun k : Fin (parityFiberZList a odd i).length => k.val) h)

theorem parityUExt_val (a : ℝ) (odd : Bool) (i : Fin 4) :
    parityUExt a odd i.val=parityFiberU a odd i := by
  simp only [parityUExt,dif_pos i.isLt]

theorem parityNewton_eval (a : ℝ) (odd : Bool) (n : ℕ) (x : ℝ) :
    (parityNewton a odd n).eval x=∏ j ∈ Finset.range n, (x-parityUExt a odd j) := by
  simp [parityNewton,Polynomial.eval_prod]

theorem parityNewton_eval_ne (a : ℝ) (ha : physical a) (odd : Bool) (i : Fin 4) :
    (parityNewton a odd i.val).eval (parityFiberU a odd i) ≠ 0 := by
  rw [parityNewton_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hjlt : j<4 := lt_trans (Finset.mem_range.mp hj) i.isLt
  rw [show parityUExt a odd j=parityFiberU a odd ⟨j,hjlt⟩ from parityUExt_val a odd ⟨j,hjlt⟩]
  exact sub_ne_zero.mpr ((parityFiberU_injective a ha odd).ne (by
    intro he
    have hv := congrArg Fin.val he
    have hh := Finset.mem_range.mp hj
    dsimp at hv
    omega))

theorem parityNewton_eval_zero (a : ℝ) (odd : Bool) (i j : Fin 4) (hij : i<j) :
    (parityNewton a odd j.val).eval (parityFiberU a odd i)=0 := by
  rw [parityNewton_eval]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hij)
  rw [parityUExt_val,sub_self]

theorem parityBiStep_eval (a : ℝ) (odd : Bool) (V : ParityData odd) (i : Fin 4)
    (p : Poly3) (u z : ℝ) :
    parityBiEval (parityBiStep a odd V i p) u z = parityBiEval p u z+
      (parityNewton a odd i.val).eval u*(parityCorrection a odd V i p).eval z := by
  simp only [parityBiEval,parityBiStep,map_add,map_mul,polyLift_eval,MvPolynomial.eval_X]
  rfl

theorem parityBiStep_current (a : ℝ) (ha : physical a) (odd : Bool) (V : ParityData odd)
    (i : Fin 4) (p : Poly3) (j : Fin (parityFiberSize odd i)) :
    parityBiEval (parityBiStep a odd V i p) (parityFiberU a odd i) (parityFiberZ a odd i j)=V i j := by
  rw [parityBiStep_eval,parityCorrection,
    scalarLagrange_eval _ _ (parityFiberZ_injective a ha odd i)]
  have hn := parityNewton_eval_ne a ha odd i
  field_simp
  ring

theorem parityBiStep_previous (a : ℝ) (odd : Bool) (V : ParityData odd)
    (i k : Fin 4) (hik : i<k) (p : Poly3) (z : ℝ) :
    parityBiEval (parityBiStep a odd V k p) (parityFiberU a odd i) z =
      parityBiEval p (parityFiberU a odd i) z := by
  rw [parityBiStep_eval,parityNewton_eval_zero a odd i k hik,zero_mul,add_zero]

theorem parityBiInterpolant_eval (a : ℝ) (ha : physical a) (odd : Bool) (V : ParityData odd)
    (i : Fin 4) (j : Fin (parityFiberSize odd i)) :
    parityBiEval (parityBiInterpolant a odd V) (parityFiberU a odd i) (parityFiberZ a odd i j)=V i j := by
  unfold parityBiInterpolant
  fin_cases i
  · change parityBiEval (parityBiStep a odd V 3 (parityBiStep a odd V 2
      (parityBiStep a odd V 1 (parityBiStep a odd V 0 0))))
      (parityFiberU a odd 0) (parityFiberZ a odd 0 j)=V 0 j
    rw [parityBiStep_previous a odd V 0 3 (by decide),
      parityBiStep_previous a odd V 0 2 (by decide),
      parityBiStep_previous a odd V 0 1 (by decide),
      parityBiStep_current a ha]
  · change parityBiEval (parityBiStep a odd V 3 (parityBiStep a odd V 2
      (parityBiStep a odd V 1 (parityBiStep a odd V 0 0))))
      (parityFiberU a odd 1) (parityFiberZ a odd 1 j)=V 1 j
    rw [parityBiStep_previous a odd V 1 3 (by decide),
      parityBiStep_previous a odd V 1 2 (by decide),
      parityBiStep_current a ha]
  · change parityBiEval (parityBiStep a odd V 3 (parityBiStep a odd V 2
      (parityBiStep a odd V 1 (parityBiStep a odd V 0 0))))
      (parityFiberU a odd 2) (parityFiberZ a odd 2 j)=V 2 j
    rw [parityBiStep_previous a odd V 2 3 (by decide),
      parityBiStep_current a ha]
  · change parityBiEval (parityBiStep a odd V 3 (parityBiStep a odd V 2
      (parityBiStep a odd V 1 (parityBiStep a odd V 0 0))))
      (parityFiberU a odd 3) (parityFiberZ a odd 3 j)=V 3 j
    rw [parityBiStep_current a ha]

/-- The source pivot synthesis map, with no arbitrary-basis choice. -/
def parityBiSynthesis (odd : Bool) : (Tag → ℝ) →ₗ[ℝ] Poly3 where
  toFun c := ∑ t ∈ (parityPivotTags odd).toFinset, c t • parityBiPivot t
  map_add' c d := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c d := by simp [Pi.smul_apply,Finset.smul_sum,smul_smul]

def parityBiRange (odd : Bool) : Submodule ℝ Poly3 := (parityBiSynthesis odd).range

theorem parityBiRange_pivot (odd : Bool) (t : Tag) (ht : t ∈ (parityPivotTags odd).toFinset) :
    parityBiPivot t ∈ parityBiRange odd := by
  classical
  refine ⟨fun u => if u=t then 1 else 0,?_⟩
  change (∑ u ∈ (parityPivotTags odd).toFinset,(if u=t then (1:ℝ) else 0) • parityBiPivot u)=_
  simp [Finset.sum_ite_eq',ht]

set_option maxRecDepth 100000 in
theorem parity_pivot_lower : ∀ odd (i : Fin 4) (r : Fin (i.val+1))
    (j : Fin (parityFiberSize odd i)), ((r.val,j.val,0) : Tag) ∈ (parityPivotTags odd).toFinset := by decide

set_option maxRecDepth 100000 in
theorem parity_pivot_degree_bound : ∀ odd, ∀ t ∈ (parityPivotTags odd).toFinset,
    t.1+t.2.1 ≤ (if odd then 3 else 4) := by decide

theorem parityNewton_natDegree (a : ℝ) (odd : Bool) (n : ℕ) :
    (parityNewton a odd n).natDegree ≤ n := by
  unfold parityNewton
  have h := Polynomial.natDegree_prod_le (Finset.range n)
    (fun j => Polynomial.X-Polynomial.C (parityUExt a odd j))
  simpa using h

theorem polyLift_X_expansion (p : Polynomial ℝ) (i : Fin 3) (n : ℕ) (hp : p.natDegree<n) :
    polyLift p (MvPolynomial.X i)=∑ j ∈ Finset.range n, MvPolynomial.C (p.coeff j)*MvPolynomial.X i^j := by
  exact Polynomial.eval₂_eq_sum_range' MvPolynomial.C hp _

theorem parityBiStep_mem (a : ℝ) (ha : physical a) (odd : Bool) (V : ParityData odd)
    (i : Fin 4) (p : Poly3) (hp : p ∈ parityBiRange odd) : parityBiStep a odd V i p ∈ parityBiRange odd := by
  apply (parityBiRange odd).add_mem hp
  have hN := parityNewton_natDegree a odd i.val
  have hsize : 0<parityFiberSize odd i := by cases odd <;> fin_cases i <;> decide
  have hL : (parityCorrection a odd V i p).natDegree<parityFiberSize odd i := by
    have h := scalarLagrange_natDegree (parityFiberZ a odd i)
      (fun j => (V i j-parityBiEval p (parityFiberU a odd i) (parityFiberZ a odd i j))/
        (parityNewton a odd i.val).eval (parityFiberU a odd i)) (parityFiberZ_injective a ha odd i)
    change (parityCorrection a odd V i p).natDegree ≤ parityFiberSize odd i-1 at h
    omega
  rw [polyLift_X_expansion _ 0 (i.val+1) (by omega),polyLift_X_expansion _ 1 (parityFiberSize odd i) hL,
    Finset.sum_mul]
  apply Submodule.sum_mem
  intro r hr
  rw [Finset.mul_sum]
  apply Submodule.sum_mem
  intro j hj
  have he : (MvPolynomial.C ((parityNewton a odd i.val).coeff r)*MvPolynomial.X 0^r)*
      (MvPolynomial.C ((parityCorrection a odd V i p).coeff j)*MvPolynomial.X 1^j) =
      ((parityNewton a odd i.val).coeff r*(parityCorrection a odd V i p).coeff j) •
        parityBiPivot (r,j,0) := by
    simp only [parityBiPivot,MvPolynomial.C_mul',map_mul]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm ((parityCorrection a odd V i p).coeff j)]
  rw [he]
  apply (parityBiRange odd).smul_mem
  exact parityBiRange_pivot odd _ (parity_pivot_lower odd i
    ⟨r,Finset.mem_range.mp hr⟩ ⟨j,Finset.mem_range.mp hj⟩)

theorem parityBiInterpolant_mem (a : ℝ) (ha : physical a) (odd : Bool) (V : ParityData odd) :
    parityBiInterpolant a odd V ∈ parityBiRange odd := by
  exact parityBiStep_mem a ha odd V 3 _ (parityBiStep_mem a ha odd V 2 _
    (parityBiStep_mem a ha odd V 1 _ (parityBiStep_mem a ha odd V 0 _ (Submodule.zero_mem _))))

theorem parityBiInterpolant_expansion (a : ℝ) (ha : physical a) (odd : Bool) (V : ParityData odd) :
    ∃ c : Tag → ℝ, parityBiInterpolant a odd V =
      ∑ t ∈ (parityPivotTags odd).toFinset,MvPolynomial.C (c t)*parityBiPivot t := by
  obtain ⟨c,hc⟩ := parityBiInterpolant_mem a ha odd V
  refine ⟨c,?_⟩
  simpa only [parityBiSynthesis,LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.C_mul'] using hc.symm

theorem parityBiInterpolant_degree (a : ℝ) (ha : physical a) (odd : Bool) (V : ParityData odd) :
    (parityBiInterpolant a odd V).totalDegree ≤ (if odd then 3 else 4) := by
  obtain ⟨c,hc⟩ := parityBiInterpolant_expansion a ha odd V
  rw [hc]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro t ht
  apply (polyDegree_C_mul_le _ _).trans
  have hd : (parityBiPivot t).totalDegree ≤ t.1+t.2.1 := by
    exact polyDegree_mul_le _ _ _ _ (by simp) (by simp)
  exact hd.trans (parity_pivot_degree_bound odd t ht)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem parityIndexLabel_image : ∀ odd,
    Finset.univ.image (parityIndexLabel odd)=parityLabelPoints odd := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem parityLabel_canonical_or_swap : ∀ odd (p : Fin 3 → Fin 4),
    p ∈ Finset.univ.biUnion contactLabelOrbit → (odd=true → p 1≠p 2) →
    p ∈ parityLabelPoints odd ∨ (p ∘ Equiv.swap 1 2) ∈ parityLabelPoints odd := by decide

theorem parityEmbed_eval (x : Fin 3 → ℝ) (p : Poly3) :
    MvPolynomial.eval x (parityEmbed p)=parityBiEval p (x 0) (x 1+x 2) := by
  rw [parityEmbed,eval_aeval_poly]
  apply congrArg (fun z : Fin 3 → ℝ => MvPolynomial.eval z p)
  funext i
  fin_cases i <;> simp [parityZ]

theorem parityInterpolant_eval_index (a : ℝ) (ha : physical a) (odd : Bool) (V : ParityData odd)
    (r : ParityIndex odd) :
    MvPolynomial.eval (contactTripleEval a (parityIndexLabel odd r)) (parityInterpolant a odd V)=V r.1 r.2 := by
  rw [parityInterpolant,parityEmbed_eval]
  exact parityBiInterpolant_eval a ha odd V r.1 r.2

theorem parityMonomial_eval_swap (x : Fin 3 → ℝ) (t : Tag) :
    MvPolynomial.eval (x ∘ Equiv.swap 1 2) (parityMonomial t)=MvPolynomial.eval x (parityMonomial t) := by
  simp [parityMonomial,parityZ,parityW,Function.comp_apply,Equiv.swap_apply_def]
  ring

theorem parityInterpolant_eval_swap (a : ℝ) (odd : Bool) (V : ParityData odd) (x : Fin 3 → ℝ) :
    MvPolynomial.eval (x ∘ Equiv.swap 1 2) (parityInterpolant a odd V)=
      MvPolynomial.eval x (parityInterpolant a odd V) := by
  simp only [parityInterpolant,parityEmbed_eval]
  simp [Function.comp_apply,Equiv.swap_apply_def,add_comm]

theorem parityKernel_canonical_residual (a : ℝ) (ha : physical a) (odd : Bool) (t : Tag)
    (p : Fin 3 → Fin 4) (hp : p ∈ parityLabelPoints odd) :
    MvPolynomial.eval (contactTripleEval a p)
      (parityMonomial t-parityInterpolant a odd (paritySourceData a odd t))=0 := by
  rw [← parityIndexLabel_image odd] at hp
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
  rw [map_sub,parityInterpolant_eval_index a ha]
  simp [paritySourceData]

theorem parityKernelFeature_vanish_label (a : ℝ) (ha : physical a) (odd : Bool) (t : Tag)
    (p : Fin 3 → Fin 4) (hp : p ∈ Finset.univ.biUnion contactLabelOrbit) :
    MvPolynomial.eval (contactTripleEval a p) (parityKernelFeature odd a t)=0 := by
  by_cases hbad : odd=true ∧ p 1=p 2
  · obtain ⟨rfl,he⟩ := hbad
    simp [parityKernelFeature,parityOdd,contactTripleEval,he]
  have hvalid : odd=true → p 1≠p 2 := by tauto
  rw [parityKernelFeature,map_mul]
  have hz : MvPolynomial.eval (contactTripleEval a p)
      (parityMonomial t-parityInterpolant a odd (paritySourceData a odd t))=0 := by
    rcases parityLabel_canonical_or_swap odd p hp hvalid with hc | hc
    · exact parityKernel_canonical_residual a ha odd t p hc
    · have h := parityKernel_canonical_residual a ha odd t (p ∘ Equiv.swap 1 2) hc
      change MvPolynomial.eval (contactTripleEval a p ∘ Equiv.swap 1 2)
        (parityMonomial t-parityInterpolant a odd (paritySourceData a odd t))=0 at h
      simpa only [map_sub,parityMonomial_eval_swap,parityInterpolant_eval_swap] using h
  rw [hz,mul_zero]

theorem parityKernelFeature_vanish (a : ℝ) (ha : physical a) (odd : Bool) (t : Tag)
    (r : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (permutedContact a r σ) (parityKernelFeature odd a t)=0 := by
  apply parityKernelFeature_vanish_label a ha odd t (contactRepresentative r ∘ σ)
  apply Finset.mem_biUnion.mpr
  refine ⟨r,Finset.mem_univ _,?_⟩
  exact Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩

theorem parityEmbed_degree (p : Poly3) : (parityEmbed p).totalDegree ≤ p.totalDegree := by
  apply affine_subst_degree
  intro i
  fin_cases i <;> simp
  exact parityZ_degree

theorem parityInterpolant_degree (a : ℝ) (ha : physical a) (odd : Bool) (V : ParityData odd) :
    (parityInterpolant a odd V).totalDegree ≤ (if odd then 3 else 4) :=
  (parityEmbed_degree _).trans (parityBiInterpolant_degree a ha odd V)









#check ParityInterpolationContract
#print axioms ParityInterpolationContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_kernels.N_finite_layout_linkage =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite
namespace RawCatalogue

abbrev RatPoly3 := MvPolynomial (Fin 3) ℚ

def ratSigma : RatPoly3 := MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2
def ratE2 : RatPoly3 := MvPolynomial.X 0*MvPolynomial.X 1+MvPolynomial.X 0*MvPolynomial.X 2+
  MvPolynomial.X 1*MvPolynomial.X 2
def ratE3 : RatPoly3 := MvPolynomial.X 0*MvPolynomial.X 1*MvPolynomial.X 2
def ratInvariant (t : Tag) : RatPoly3 := ratSigma^t.1*ratE2^t.2.1*ratE3^t.2.2
def ratDelta : RatPoly3 := (MvPolynomial.X 0-MvPolynomial.X 1)*(MvPolynomial.X 0-MvPolynomial.X 2)*
  (MvPolynomial.X 1-MvPolynomial.X 2)
def ratP (i : Fin 3) : RatPoly3 := MvPolynomial.X i-MvPolynomial.C (1/3)*ratSigma
def ratQ (i : Fin 3) : RatPoly3 := ratP i^2-MvPolynomial.C (1/3)*(∑ j : Fin 3,ratP j^2)
def ratParity (t : Tag) : RatPoly3 := MvPolynomial.X 0^t.1*(MvPolynomial.X 1+MvPolynomial.X 2)^t.2.1*
  (MvPolynomial.X 1*MvPolynomial.X 2)^t.2.2
def ratOdd : RatPoly3 := MvPolynomial.X 1-MvPolynomial.X 2

def ratStandard (minus : Bool) (t : StandardTag) : RatPoly3 :=
  (if t.1 then (if minus then ratQ 1-ratQ 2 else ratQ 0)
   else (if minus then ratP 1-ratP 2 else ratP 0))*ratInvariant t.2

def sparsePolynomial (p : SparsePoly) : RatPoly3 :=
  (p.map (fun e => MvPolynomial.C e.2*MvPolynomial.X 0^e.1.1*
    MvPolynomial.X 1^e.1.2.1*MvPolynomial.X 2^e.1.2.2)).sum

def expectedGroups (s2 : Bool) (d : ℕ) : List (List RatPoly3) :=
  if s2 then [(parityTagList d).map ratParity,
    (parityTagList (d-1)).map (fun t => ratOdd*ratParity t)]
  else [(invariantTagList d).map ratInvariant,
    (invariantTagList (d-3)).map (fun t => ratDelta*ratInvariant t),
    (standardTagList d).map (ratStandard false),(standardTagList d).map (ratStandard true)]

def encodeTag (t : Tag) : List ℕ := [t.1,t.2.1,t.2.2]
def encodeStandardTag (t : StandardTag) : List ℕ := (if t.1 then 1 else 0)::encodeTag t.2

def expectedTags (s2 : Bool) (d : ℕ) : List (List (List ℕ)) :=
  if s2 then [(parityTagList d).map encodeTag,(parityTagList (d-1)).map encodeTag]
  else [(invariantTagList d).map encodeTag,(invariantTagList (d-3)).map encodeTag,
    (standardTagList d).map encodeStandardTag,(standardTagList d).map encodeStandardTag]

def expectedPivots (s2 : Bool) (d : ℕ) : List (List ℕ) :=
  if s2 then [parityPivots false d,parityPivots true d]
  else [invariantPivots d,signPivots d,standardPivots d,standardPivots d]
def expectedFrees (s2 : Bool) (d : ℕ) : List (List ℕ) :=
  List.zipWith (fun tags pivots => freeRows tags.length pivots) (expectedTags s2 d) (expectedPivots s2 d)

def EntryAgrees (e : Entry) : Prop :=
  e.tags=expectedTags e.s2 e.degree ∧ e.pivots=expectedPivots e.s2 e.degree ∧
  e.frees=expectedFrees e.s2 e.degree ∧
  e.groups.map (List.map sparsePolynomial)=expectedGroups e.s2 e.degree

end RawCatalogue

def FiniteLayoutLinkageContract : Prop :=
  (∀ i : Fin 12, RawCatalogue.EntryAgrees (RawCatalogue.entries i)) ∧
  (∀ s2 d, (RawCatalogue.expectedGroups s2 d).map (List.map (MvPolynomial.map (Rat.castHom ℝ)))=
    if s2 then [s2EvenRaw d,s2OddRaw d] else [s3PlusRaw d,s3SignRaw d,s3StandardRaw false d,s3StandardRaw true d])

namespace RawCatalogue

def ratToReal : RatPoly3 →+* Poly3 := MvPolynomial.map (Rat.castHom ℝ)







@[simp] theorem ratToReal_C (q : ℚ) : ratToReal (MvPolynomial.C q)=MvPolynomial.C (q : ℝ) := by
  simp [ratToReal]
@[simp] theorem ratToReal_X (i : Fin 3) : ratToReal (MvPolynomial.X i)=MvPolynomial.X i := by
  simp [ratToReal]























local instance : DecidableRel tagLE := fun t u => inferInstanceAs (Decidable (tagKey t≤tagKey u))
local instance : IsTrans Tag tagLE := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
local instance : Std.Antisymm tagLE := ⟨fun _ _ h₁ h₂ => tagKey_injective (le_antisymm h₁ h₂)⟩
local instance : Std.Total tagLE := ⟨fun t u => le_total (tagKey t) (tagKey u)⟩
local instance : DecidableRel parityLE := fun t u => inferInstanceAs (Decidable (parityKey t≤parityKey u))
local instance : IsTrans Tag parityLE := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
local instance : Std.Antisymm parityLE := ⟨fun _ _ h₁ h₂ => by
  exact congrArg tagOfKey (le_antisymm h₁ h₂)⟩
local instance : Std.Total parityLE := ⟨fun t u => le_total (parityKey t) (parityKey u)⟩













set_option maxRecDepth 1000000
set_option maxHeartbeats 0





























































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































end RawCatalogue







#check FiniteLayoutLinkageContract
#print axioms FiniteLayoutLinkageContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_F.N_kernels =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Finite

/-- Source coefficients are extracted in the bivariate `(u,z)` coordinates,
not in the final `(u,v,t)` polynomial. -/
def parityKernelCoefficients (a : ℝ) (odd : Bool) (t v : Tag) : ℝ :=
  MvPolynomial.coeff (tagExponent v) (parityBiInterpolant a odd (paritySourceData a odd t))

def scalarS3PlusFeatures (a : ℝ) (d : ℕ) : List Poly3 :=
  ((freeRows (invariantTagList d).length (invariantPivots d)).map
    (fun i => invariantKernelFeature a ((invariantTagList d)[i]?.getD (0,0,0))))
def scalarS3SignFeatures (a : ℝ) (d : ℕ) : List Poly3 :=
  ((freeRows (invariantTagList (d-3)).length (signPivots d)).map
    (fun i => signKernelFeature a ((invariantTagList (d-3))[i]?.getD (0,0,0))))
def scalarS3StandardFeatures (minus : Bool) (a : ℝ) (d : ℕ) : List Poly3 :=
  ((freeRows (standardTagList d).length (standardPivots d)).map
    (fun i => standardKernelFeature minus a ((standardTagList d)[i]?.getD (false,0,0,0))))
def scalarS2Features (odd : Bool) (a : ℝ) (d : ℕ) : List Poly3 :=
  ((freeRows (parityTagList (d-(if odd then 1 else 0))).length (parityPivots odd d)).map
    (fun i => parityKernelFeature odd a
      ((parityTagList (d-(if odd then 1 else 0)))[i]?.getD (0,0,0))))

inductive ScalarBlockName | m0Plus | m0Sign | m0Standard | m1Even | m1Odd |
  mdetPlus | mdetSign | mdetStandard deriving DecidableEq

def scalarBlockFeatures (b : ScalarBlockName) (a : ℝ) (d : ℕ) : List (List Poly3) :=
  match b with
  | .m0Plus => [scalarS3PlusFeatures a d]
  | .m0Sign => [scalarS3SignFeatures a d]
  | .m0Standard => [scalarS3StandardFeatures false a d,scalarS3StandardFeatures true a d]
  | .m1Even => [scalarS2Features false a (d-1)]
  | .m1Odd => [scalarS2Features true a (d-1)]
  | .mdetPlus => [scalarS3PlusFeatures a (d-2)]
  | .mdetSign => [scalarS3SignFeatures a (d-2)]
  | .mdetStandard => [scalarS3StandardFeatures false a (d-2),scalarS3StandardFeatures true a (d-2)]

def scalarBlockAllowance (b : ScalarBlockName) (d : ℕ) : ℕ :=
  match b with
  | .m0Plus | .m0Sign | .m0Standard => d
  | .m1Even | .m1Odd => d-1
  | .mdetPlus | .mdetSign | .mdetStandard => d-2

/-- Row position in the source raw feature list. The column is indexed by one
free row; interpolation affects only the listed pivot rows. -/
def kernelColumnVector (pivots : List ℕ) (c : ℕ → ℝ) (free i : ℕ) : ℝ :=
  (if i=free then 1 else 0)-∑ j ∈ pivots.toFinset,if i=j then c j else 0

def CanonicalScalarKernelsContract : Prop :=
  FiniteLayoutLinkageContract ∧ S3VanishingContract ∧ StandardMetricContract ∧
  (∀ a,physical a → ∀ d,6≤d → ∀ b,∀ g ∈ scalarBlockFeatures b a d,∀ p ∈ g,
    p.totalDegree ≤ scalarBlockAllowance b d ∧
      ∀ r σ,MvPolynomial.eval (permutedContact a r σ) p=0) ∧
  (∀ pivots c free i,i∉pivots → kernelColumnVector pivots c free i=(if i=free then 1 else 0)) ∧
  (∀ a,physical a → ∀ odd t,parityKernelFeature odd a t=
    (if odd then parityOdd else 1)*parityMonomial t-
      ∑ v ∈ (parityPivotTags odd).toFinset,
        MvPolynomial.C (parityKernelCoefficients a odd t v)*
          ((if odd then parityOdd else 1)*parityMonomial v))

theorem parityPivot_third_zero (odd : Bool) (t : Tag)
    (ht : t ∈ (parityPivotTags odd).toFinset) : t.2.2=0 := by
  have h := List.mem_toFinset.mp ht
  simp only [parityPivotTags,List.mem_flatMap,List.mem_map] at h
  obtain ⟨i,hi,j,hj,rfl⟩ := h
  rfl

theorem parityBiPivot_monomial (t : Tag) (ht : t.2.2=0) :
    parityBiPivot t=MvPolynomial.monomial (tagExponent t) (1 : ℝ) := by
  rw [MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [parityBiPivot,tagExponent,Fin.prod_univ_succ,ht]

theorem parityBiInterpolant_coeff_expansion (a : ℝ) (ha : physical a) (odd : Bool)
    (V : ParityData odd) :
    parityBiInterpolant a odd V = ∑ t ∈ (parityPivotTags odd).toFinset,
      MvPolynomial.C (MvPolynomial.coeff (tagExponent t) (parityBiInterpolant a odd V))*parityBiPivot t := by
  classical
  obtain ⟨c,hc⟩ := parityBiInterpolant_expansion a ha odd V
  have hcoef (t : Tag) (ht : t ∈ (parityPivotTags odd).toFinset) :
      MvPolynomial.coeff (tagExponent t) (parityBiInterpolant a odd V)=c t := by
    rw [hc,MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single t]
    · rw [parityBiPivot_monomial t (parityPivot_third_zero odd t ht)]
      simp
    · intro b hb hbt
      rw [parityBiPivot_monomial b (parityPivot_third_zero odd b hb)]
      have hne : tagExponent b ≠ tagExponent t := fun h => hbt (tagExponent_injective h)
      simp [hne]
    · exact fun h => False.elim (h ht)
  rw [hc]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← hc,hcoef t ht]

theorem parityEmbed_biPivot (odd : Bool) (t : Tag)
    (ht : t ∈ (parityPivotTags odd).toFinset) :
    parityEmbed (parityBiPivot t)=parityMonomial t := by
  simp [parityEmbed,parityBiPivot,parityMonomial,parityPivot_third_zero odd t ht]

theorem parityKernelFeature_expansion (a : ℝ) (ha : physical a) (odd : Bool) (t : Tag) :
    parityKernelFeature odd a t=(if odd then parityOdd else 1)*parityMonomial t-
      ∑ v ∈ (parityPivotTags odd).toFinset,
        MvPolynomial.C (parityKernelCoefficients a odd t v)*
          ((if odd then parityOdd else 1)*parityMonomial v) := by
  unfold parityKernelCoefficients
  conv_lhs => rw [parityKernelFeature,parityInterpolant,parityBiInterpolant_coeff_expansion a ha odd]
  rw [mul_sub,map_sum,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  rw [map_mul,parityEmbed_biPivot odd v hv]
  simp only [parityEmbed,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  ring











theorem invariantKernelFeature_degree (a : ℝ) (ha : physical a) (d : ℕ) (hd : 4≤d)
    (t : Tag) (ht : t∈invariantTagList d) : (invariantKernelFeature a t).totalDegree≤d := by
  apply polyDegree_sub_le
  · exact (invariantMonomial_degree t).trans (mem_invariantTagList.mp ht)
  · exact (invariantProjector_degree a ha _).trans hd

theorem signKernelFeature_degree (a : ℝ) (ha : physical a) (d : ℕ) (hd : 4≤d)
    (t : Tag) (ht : t∈invariantTagList (d-3)) : (signKernelFeature a t).totalDegree≤d := by
  apply polyDegree_sub_le
  · exact s3SignRaw_degree d hd _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  · exact (alternatingProjector_degree a ha _).trans hd

theorem standardKernelFeature_raw_sub (minus : Bool) (a : ℝ) (t : StandardTag) :
    standardKernelFeature minus a t=standardRawFeature minus t-
      (if minus then standardProjector a (standardInputF t) (standardInputG t) 1-
        standardProjector a (standardInputF t) (standardInputG t) 2
       else standardProjector a (standardInputF t) (standardInputG t) 0) := by
  rw [standardRawFeature_component]
  cases minus <;> simp only [standardKernelFeature,standardKernelComponent,
    Bool.false_eq_true,if_false,if_true]
  ring

theorem standardKernelFeature_degree (a : ℝ) (ha : physical a) (d : ℕ) (hd : 4≤d)
    (minus : Bool) (t : StandardTag) (ht : t∈standardTagList d) :
    (standardKernelFeature minus a t).totalDegree≤d := by
  rw [standardKernelFeature_raw_sub]
  apply polyDegree_sub_le
  · exact s3StandardRaw_degree d hd minus _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  · cases minus
    · exact (standardProjector_degree a ha _ _ _).trans hd
    · exact (polyDegree_sub_le _ _ _ (standardProjector_degree a ha _ _ _)
        (standardProjector_degree a ha _ _ _)).trans hd

theorem parityKernelFeature_degree (a : ℝ) (ha : physical a) (d : ℕ) (hd : 4≤d)
    (odd : Bool) (t : Tag) (ht : t∈parityTagList (d-(if odd then 1 else 0))) :
    (parityKernelFeature odd a t).totalDegree≤d := by
  have hw := ((parityTagList_spec _).2.2 t).mp ht
  cases odd
  · simp only [parityKernelFeature,Bool.false_eq_true,if_false,one_mul]
    apply polyDegree_sub_le
    · exact (parityMonomial_degree t).trans (by simpa using hw)
    · exact (parityInterpolant_degree a ha false _).trans hd
  · simp only [parityKernelFeature,if_true]
    have hc : (parityMonomial t-parityInterpolant a true (paritySourceData a true t)).totalDegree≤d-1 := by
      apply polyDegree_sub_le
      · exact (parityMonomial_degree t).trans hw
      · exact (parityInterpolant_degree a ha true _).trans (by dsimp;omega)
    exact (polyDegree_mul_le _ _ 1 (d-1) parityOdd_degree hc).trans (by omega)

theorem freeRows_bound (n : ℕ) (pivots : List ℕ) (i : ℕ) (hi : i∈freeRows n pivots) : i<n := by
  have h := List.mem_filter.mp hi
  exact List.mem_range.mp h.1

theorem source_getD_mem {α : Type*} (l : List α) (default : α) (i : ℕ) (hi : i<l.length) :
    l[i]?.getD default∈l := by
  simp only [List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi

theorem scalarS3PlusFeatures_spec (a : ℝ) (ha : physical a) (d : ℕ) (hd : 4≤d)
    (p : Poly3) (hp : p∈scalarS3PlusFeatures a d) :
    p.totalDegree≤d ∧ ∀ r σ,MvPolynomial.eval (permutedContact a r σ) p=0 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact ⟨invariantKernelFeature_degree a ha d hd _
    (source_getD_mem _ _ i (freeRows_bound _ _ i hi)),invariantKernelFeature_vanish a ha _⟩

theorem scalarS3SignFeatures_spec (a : ℝ) (ha : physical a) (d : ℕ) (hd : 4≤d)
    (p : Poly3) (hp : p∈scalarS3SignFeatures a d) :
    p.totalDegree≤d ∧ ∀ r σ,MvPolynomial.eval (permutedContact a r σ) p=0 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact ⟨signKernelFeature_degree a ha d hd _
    (source_getD_mem _ _ i (freeRows_bound _ _ i hi)),signKernelFeature_vanish a ha _⟩

theorem scalarS3StandardFeatures_spec (a : ℝ) (ha : physical a) (d : ℕ) (hd : 4≤d)
    (minus : Bool) (p : Poly3) (hp : p∈scalarS3StandardFeatures minus a d) :
    p.totalDegree≤d ∧ ∀ r σ,MvPolynomial.eval (permutedContact a r σ) p=0 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact ⟨standardKernelFeature_degree a ha d hd minus _
    (source_getD_mem _ _ i (freeRows_bound _ _ i hi)),standardKernelFeature_vanish minus a ha _⟩

theorem scalarS2Features_spec (a : ℝ) (ha : physical a) (d : ℕ) (hd : 4≤d)
    (odd : Bool) (p : Poly3) (hp : p∈scalarS2Features odd a d) :
    p.totalDegree≤d ∧ ∀ r σ,MvPolynomial.eval (permutedContact a r σ) p=0 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact ⟨parityKernelFeature_degree a ha d hd odd _
    (source_getD_mem _ _ i (freeRows_bound _ _ i hi)),parityKernelFeature_vanish a ha odd _⟩

theorem scalarBlockFeatures_spec (a : ℝ) (ha : physical a) (d : ℕ) (hd : 6≤d)
    (b : ScalarBlockName) (g : List Poly3) (hg : g∈scalarBlockFeatures b a d)
    (p : Poly3) (hp : p∈g) :
    p.totalDegree≤ scalarBlockAllowance b d ∧
      ∀ r σ,MvPolynomial.eval (permutedContact a r σ) p=0 := by
  cases b <;> simp only [scalarBlockFeatures,List.mem_cons,List.not_mem_nil,or_false] at hg
  · subst g; exact scalarS3PlusFeatures_spec a ha d (by omega) p hp
  · subst g; exact scalarS3SignFeatures_spec a ha d (by omega) p hp
  · rcases hg with rfl | rfl
    · exact scalarS3StandardFeatures_spec a ha d (by omega) false p hp
    · exact scalarS3StandardFeatures_spec a ha d (by omega) true p hp
  · subst g; exact scalarS2Features_spec a ha (d-1) (by omega) false p hp
  · subst g; exact scalarS2Features_spec a ha (d-1) (by omega) true p hp
  · subst g; exact scalarS3PlusFeatures_spec a ha (d-2) (by omega) p hp
  · subst g; exact scalarS3SignFeatures_spec a ha (d-2) (by omega) p hp
  · rcases hg with rfl | rfl
    · exact scalarS3StandardFeatures_spec a ha (d-2) (by omega) false p hp
    · exact scalarS3StandardFeatures_spec a ha (d-2) (by omega) true p hp















#check CanonicalScalarKernelsContract
#print axioms CanonicalScalarKernelsContract
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_F.N_hermite =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

/-- The exact Hermite minorant, including the zero endpoint multiplicity case,
the complete equality set, and first derivative matching at interior contacts. -/
theorem hermite_minorant (s a : ℝ) (D : ℕ) (m : Fin 5 → ℕ)
    (hs : 0 ≤ s) (ha : physical a) (hm : Profile.Valid D m) :
    (∀ t, -1 ≤ t → t < 1 →
      (hermitePolynomial s a m).eval t ≤ phi s t ∧
      ((hermitePolynomial s a m).eval t=phi s t ↔
        ∃ i, 0 < m i ∧ t=canonicalNodes a i)) ∧
    (∀ i, i ≠ 0 →
      (hermitePolynomial s a m).eval (canonicalNodes a i)=phi s (canonicalNodes a i) ∧
      HasDerivAt (fun x => (hermitePolynomial s a m).eval x)
        (potentialJet s 1 (canonicalNodes a i)) (canonicalNodes a i)) := by
  constructor
  · intro t htl htu
    exact ⟨(hermite_minorant_equality s a t D m hs ha hm ⟨htl,htu⟩).1,
      (hermite_minorant_equality s a t D m hs ha hm ⟨htl,htu⟩).2.1⟩
  · exact (hermite_minorant_equality s a (-1) D m hs ha hm ⟨le_rfl,by norm_num⟩).2.2

#check hermite_minorant
#print axioms hermite_minorant
end Blueprint.Thomson.Finite
end
end
