import AllS.Units.N_AI.N_boundary_arithmetic.All1
import AllS.Units.N_FI.N_generic_moments.All
import Lean_Code.All1

/-! Amalgamation (`tools/pilot/merge.py`) of 6 modules, in this order:
  AllS.Units.N_FI.N_two_squares.N_common_A
  AllS.Units.N_FI.N_two_squares.N_square_geometry
  AllS.Units.N_FI.N_two_squares.N_first_square
  AllS.Units.N_FI.N_two_squares.N_second_square
  AllS.Units.N_FI.N_two_squares.N_opposite_centers
  AllS.Units.N_F.N_two_squares
-/

-- ===================== AllS.Units.N_FI.N_two_squares.N_common_A =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

structure CommonAPair (a : ℝ) (Y : Fin 8 → Point) (r t : Fin 8) where
  plus : Fin 8
  minus : Fin 8
  distinct : plus ≠ minus
  cell : bpairCell a Y r t 0 0={plus,minus}
  plus_coordinates : inner ℝ (bpairE a (Y r) (Y t)) (Y plus)=√a ∧
    inner ℝ (bpairF a (Y r) (Y t)) (Y plus)=0 ∧
    inner ℝ (bpairG a (Y r) (Y t)) (Y plus)=√(1-a)
  minus_coordinates : inner ℝ (bpairE a (Y r) (Y t)) (Y minus)=√a ∧
    inner ℝ (bpairF a (Y r) (Y t)) (Y minus)=0 ∧
    inner ℝ (bpairG a (Y r) (Y t)) (Y minus)= -√(1-a)

theorem bpair_AA_coordinates (a : ℝ) (x z y : Point) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : ‖x‖=1) (hz : ‖z‖=1) (hy : ‖y‖=1) (hB : inner ℝ x z=2*a-1)
    (hxy : inner ℝ x y=a) (hzy : inner ℝ z y=a) :
    inner ℝ (bpairE a x z) y=√a ∧ inner ℝ (bpairF a x z) y=0 ∧
      (inner ℝ (bpairG a x z) y=√(1-a) ∨ inner ℝ (bpairG a x z) y= -√(1-a)) := by
  obtain ⟨he,hf,hn⟩ := exclude_six_type_coordinates a x z y ha0 ha1 hx hz hy hB a a _ hxy hzy rfl
  have hsa := Real.sq_sqrt ha0.le
  have hna : √a ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
  have hq : (a+a)/(2*√a)=√a := by field_simp; nlinarith
  rw [hq] at he hn
  simp only [sub_self,zero_div,zero_pow (by decide : 2 ≠ 0),add_zero] at hf hn
  have hsb := Real.sq_sqrt (show 0 ≤ 1-a by linarith)
  have hs : (inner ℝ (bpairG a x z) y)^2=(√(1-a))^2 := by nlinarith
  exact ⟨he,hf,sq_eq_sq_iff_eq_or_eq_neg.mp hs⟩

theorem two_squares_common_A {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h1 : (∑ i, Y i)=0) (h3 : oddMoment 3 Y=0) (r t : Fin 8) (hrt : r ≠ t)
    (hB : inner ℝ (Y r) (Y t)=contacts a 1) :
    (bpairCell a Y r t 0 0).card=2 ∧ Nonempty (CommonAPair a Y r t) := by
  classical
  have ha0 : 0 < a := by have hb := packing_endpoint_bounds.1; linarith [h.physical.1]
  have ha1 : a < 1 := by linarith [h.physical.2]
  obtain ⟨h01,h02,_⟩ := exclude_six_contact_types h h1 h3 r t hrt hB
  have hr := bpairCounts_row h r t hrt hB 0
  rw [Fin.sum_univ_three,h01,h02,add_zero,add_zero] at hr
  change (bpairCell a Y r t 0 0).card=2 at hr
  refine ⟨hr,?_⟩
  obtain ⟨u,v,huv,hcell⟩ := Finset.card_eq_two.mp hr
  have hu : u ∈ bpairCell a Y r t 0 0 := by rw [hcell]; simp
  have hv : v ∈ bpairCell a Y r t 0 0 := by rw [hcell]; simp
  have coords (k : Fin 8) (hk : k ∈ bpairCell a Y r t 0 0) :=
    bpair_AA_coordinates a (Y r) (Y t) (Y k) ha0 ha1 (h.configuration.1 r)
      (h.configuration.1 t) (h.configuration.1 k) hB
      (Finset.mem_filter.mp hk).2.2.2.1 (Finset.mem_filter.mp hk).2.2.2.2
  obtain ⟨heu,hfu,hgu⟩ := coords u hu
  obtain ⟨hev,hfv,hgv⟩ := coords v hv
  have hne : inner ℝ (bpairG a (Y r) (Y t)) (Y u) ≠
      inner ℝ (bpairG a (Y r) (Y t)) (Y v) := by
    intro he
    apply huv
    apply h.configuration.2
    have hu := (exclude_six_frame a (Y r) (Y t) ha0 ha1 (h.configuration.1 r) (h.configuration.1 t) hB).2 (Y u)
    have hv := (exclude_six_frame a (Y r) (Y t) ha0 ha1 (h.configuration.1 r) (h.configuration.1 t) hB).2 (Y v)
    rw [heu,hfu] at hu
    rw [hev,hfv] at hv
    rw [hu,hv,he]
  rcases hgu with hgu | hgu <;> rcases hgv with hgv | hgv
  · exact (hne (hgu.trans hgv.symm)).elim
  · exact ⟨⟨u,v,huv,hcell,⟨heu,hfu,hgu⟩,⟨hev,hfv,hgv⟩⟩⟩
  · refine ⟨⟨v,u,Ne.symm huv,?_,⟨hev,hfv,hgv⟩,⟨heu,hfu,hgu⟩⟩⟩
    simpa only [Finset.pair_comm] using hcell
  · exact (hne (hgu.trans hgv.symm)).elim

#check two_squares_common_A
#print axioms two_squares_common_A
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_two_squares.N_square_geometry =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

/-- An actual ordered square, represented by an isometry of the target upper square. -/
structure SquareRealization (a : ℝ) (Y : Fin 8 → Point) where
  label : Fin 4 → Fin 8
  injective : Function.Injective label
  isometry : Point ≃ₗᵢ[ℝ] Point
  points : ∀ i, Y (label i)=isometry (X a (Fin.castAdd 4 i))

def SquareRealization.labels {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y) : Finset (Fin 8) :=
  Finset.univ.image S.label

def SquareRealization.center {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y) : Point :=
  S.isometry !₂[0,0,√a]

theorem SquareRealization.card {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y) :
    S.labels.card=4 := by simp [labels,Finset.card_image_of_injective _ S.injective]

theorem SquareRealization.gram {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y)
    (ha : physical a) (i j : Fin 4) :
    inner ℝ (Y (S.label i)) (Y (S.label j))=
      if i=j then 1 else contacts a (candidateContactLabel (Fin.castAdd 4 i) (Fin.castAdd 4 j)) := by
  rw [S.points,S.points,S.isometry.inner_map_map,candidate_gram_entry a ha]
  by_cases hij : i=j
  · subst j
    simp
  · rw [if_neg hij,if_neg (show Fin.castAdd 4 i ≠ Fin.castAdd 4 j from
      fun he => hij (Fin.ext (congrArg (fun k : Fin 8 => k.val) he)))]

def squareLocalNeighbors (i : Fin 4) (k : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => j ≠ i ∧ candidateContactLabel (Fin.castAdd 4 i) (Fin.castAdd 4 j)=k)

theorem squareLocalNeighbors_card (i k : Fin 4) (hk : k=0 ∨ k=1) :
    (squareLocalNeighbors i k).card=baselineCounts k := by
  have hf : ∀ i k : Fin 4, k=0 ∨ k=1 → (squareLocalNeighbors i k).card=baselineCounts k := by decide
  exact hf i k hk

theorem SquareRealization.neighbors {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y)
    (h : ContactCountData a Y) (i k : Fin 4) (hk : k=0 ∨ k=1) :
    contactNeighbors a Y (S.label i) k=(squareLocalNeighbors i k).image S.label := by
  classical
  have hsub : (squareLocalNeighbors i k).image S.label ⊆ contactNeighbors a Y (S.label i) k := by
    intro l hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hji,hkij⟩ := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,S.injective.ne hji,?_⟩
    rw [S.gram h.physical,if_neg (Ne.symm hji),hkij]
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_image_of_injective _ S.injective,squareLocalNeighbors_card i k hk]
  have hc := congrFun (h.counts (S.label i)) k
  exact le_of_eq hc

theorem SquareRealization.closed_AB {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y)
    (h : ContactCountData a Y) (i j : Fin 8) (hi : i ∈ S.labels) (hij : i ≠ j)
    (hc : inner ℝ (Y i) (Y j)=contacts a 0 ∨ inner ℝ (Y i) (Y j)=contacts a 1) : j ∈ S.labels := by
  classical
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
  have one (k : Fin 4) (hk : k=0 ∨ k=1) (hprod : inner ℝ (Y (S.label u)) (Y j)=contacts a k) : j ∈ S.labels := by
    have hj : j ∈ contactNeighbors a Y (S.label u) k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hij,hprod⟩
    rw [S.neighbors h u k hk] at hj
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  exact hc.elim (one 0 (Or.inl rfl)) (one 1 (Or.inr rfl))

theorem SquareRealization.sum {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y) :
    (∑ i ∈ S.labels, Y i)=(4:ℝ) • S.center := by
  classical
  rw [labels,Finset.sum_image (fun i _ j _ hij => S.injective hij)]
  simp_rw [S.points]
  rw [← map_sum]
  have hs : (∑ i : Fin 4, X a (Fin.castAdd 4 i))=(4:ℝ) • (!₂[0,0,√a] : Point) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_four,X] <;> ring
  rw [hs,map_smul]
  rfl

theorem SquareRealization.center_norm {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y)
    (ha : 0 ≤ a) : ‖S.center‖^2=a := by
  rw [center,S.isometry.norm_map]
  rw [← real_inner_self_eq_norm_sq]
  rw [PiLp.inner_apply]
  norm_num [Fin.sum_univ_succ,← pow_two,Real.sq_sqrt ha]

#print axioms SquareRealization.closed_AB
#print axioms SquareRealization.sum
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_two_squares.N_first_square =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

theorem square_of_common_A {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (r t : Fin 8) (hrt : r ≠ t) (hB : inner ℝ (Y r) (Y t)=contacts a 1)
    (R : CommonAPair a Y r t) :
    ∃ S : SquareRealization a Y, S.label= ![r,R.plus,t,R.minus] := by
  classical
  have hp : R.plus ∈ bpairCell a Y r t 0 0 := by rw [R.cell]; simp
  have hm : R.minus ∈ bpairCell a Y r t 0 0 := by rw [R.cell]; simp
  obtain ⟨hpr,hpt,hrp,htp⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨hmr,hmt,hrm,htm⟩ := (Finset.mem_filter.mp hm).2
  have ha := physical_mem_Ioo a h.physical
  have hpm : inner ℝ (Y R.plus) (Y R.minus)=2*a-1 := by
    have he := bpair_frame_inner a (Y r) (Y t) (Y R.plus) (Y R.minus)
      ha.1 ha.2 (h.configuration.1 r) (h.configuration.1 t) hB
    obtain ⟨hep,hfp,hgp⟩ := R.plus_coordinates
    obtain ⟨hem,hfm,hgm⟩ := R.minus_coordinates
    rw [hep,hfp,hgp,hem,hfm,hgm] at he
    have hsa := Real.sq_sqrt ha.1.le
    have hsb := Real.sq_sqrt (show 0 ≤ 1-a by linarith [ha.2])
    nlinarith
  let lab : Fin 4 → Fin 8 := ![r,R.plus,t,R.minus]
  have hinj : Function.Injective lab := by
    intro i j hij
    have hpmne := R.distinct
    fin_cases i <;> fin_cases j <;> simp_all [lab]
  have hgram := SquareAntiprismVerification.square_gram_of_diagonals (Y ∘ lab) a
    (fun i => h.configuration.1 _) hrp (by rw [real_inner_comm]; exact htp) htm
    (by rw [real_inner_comm]; exact hrm) hB hpm
  obtain ⟨U,hU⟩ := SquareAntiprismVerification.square_gram_congruent (Y ∘ lab) a ha hgram
  refine ⟨⟨lab,hinj,U,?_⟩,rfl⟩
  intro i
  have he : SquareAntiprismVerification.Xc a=X a :=
    (SquareAntiprismVerification.X_eq_Xc a).symm.trans (Blueprint.antiprism_coordinates a)
  rw [he] at hU
  exact (hU i).symm

theorem two_squares_first_square {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h1 : (∑ i, Y i)=0) (h3 : oddMoment 3 Y=0) (r t : Fin 8) (hrt : r ≠ t)
    (hB : inner ℝ (Y r) (Y t)=contacts a 1) :
    ∃ S : SquareRealization a Y, S.label 0=r ∧ S.label 2=t ∧ S.labels.card=4 ∧
      (∀ i j, i ∈ S.labels → i ≠ j →
        (inner ℝ (Y i) (Y j)=contacts a 0 ∨ inner ℝ (Y i) (Y j)=contacts a 1) → j ∈ S.labels) := by
  obtain ⟨_,⟨R⟩⟩ := two_squares_common_A h h1 h3 r t hrt hB
  obtain ⟨S,hS⟩ := square_of_common_A h r t hrt hB R
  exact ⟨S,by rw [hS]; rfl,by rw [hS]; rfl,S.card,S.closed_AB h⟩

#check two_squares_first_square
#print axioms two_squares_first_square
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_two_squares.N_second_square =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

theorem SquareRealization.offdiag {a : ℝ} {Y : Fin 8 → Point} (S : SquareRealization a Y)
    (ha : physical a) (i j : Fin 4) (hij : i ≠ j) :
    inner ℝ (Y (S.label i)) (Y (S.label j))=contacts a 0 ∨
      inner ℝ (Y (S.label i)) (Y (S.label j))=contacts a 1 := by
  rw [S.gram ha,if_neg hij]
  have ht : ∀ i j : Fin 4, i ≠ j →
      candidateContactLabel (Fin.castAdd 4 i) (Fin.castAdd 4 j)=0 ∨
      candidateContactLabel (Fin.castAdd 4 i) (Fin.castAdd 4 j)=1 := by decide
  exact (ht i j hij).imp (congrArg (contacts a)) (congrArg (contacts a))

theorem two_squares_second_square {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h1 : (∑ i, Y i)=0) (h3 : oddMoment 3 Y=0) (S : SquareRealization a Y) :
    ∃ T : SquareRealization a Y, T.labels=S.labelsᶜ ∧ T.labels.card=4 ∧
      ∀ i ∈ S.labels, ∀ j ∈ T.labels,
        inner ℝ (Y i) (Y j) ≠ contacts a 0 ∧ inner ℝ (Y i) (Y j) ≠ contacts a 1 := by
  classical
  have hcomp : S.labelsᶜ.card=4 := by rw [Finset.card_compl,S.card]; decide
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < S.labelsᶜ.card by omega)
  have hrS : r ∉ S.labels := Finset.mem_compl.mp hr
  have hbcard : (contactNeighbors a Y r 1).card=1 := congrFun (h.counts r) 1
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (contactNeighbors a Y r 1).card by omega)
  obtain ⟨htr,hB⟩ := (Finset.mem_filter.mp ht).2
  obtain ⟨T,hTr,_,_,_⟩ := two_squares_first_square h h1 h3 r t (Ne.symm htr) hB
  have hsub : T.labels ⊆ S.labelsᶜ := by
    intro l hl
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hl
    apply Finset.mem_compl.mpr
    intro hkS
    by_cases hk : k=0
    · subst k
      exact hrS (hTr ▸ hkS)
    · have hkr : T.label k ≠ r := by rw [← hTr]; exact T.injective.ne hk
      have hprod := T.offdiag h.physical k 0 hk
      rw [hTr] at hprod
      exact hrS (S.closed_AB h _ r hkS hkr hprod)
  have he : T.labels=S.labelsᶜ := Finset.eq_of_subset_of_card_le hsub (by rw [hcomp,T.card])
  refine ⟨T,he,T.card,?_⟩
  intro i hi j hj
  have hjS : j ∉ S.labels := by rw [he] at hj; exact Finset.mem_compl.mp hj
  have hij : i ≠ j := by rintro rfl; exact hjS hi
  exact ⟨fun hc => hjS (S.closed_AB h i j hi hij (Or.inl hc)),
    fun hc => hjS (S.closed_AB h i j hi hij (Or.inr hc))⟩

#check two_squares_second_square
#print axioms two_squares_second_square
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_two_squares.N_opposite_centers =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

theorem two_squares_opposite_centers {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h1 : (∑ i, Y i)=0) (S T : SquareRealization a Y) (hcomp : T.labels=S.labelsᶜ) :
    T.center= -S.center ∧
      ∀ i ∈ S.labels, ∀ j ∈ T.labels,
        inner ℝ (Y i) (Y j)=contacts a 2 ∨ inner ℝ (Y i) (Y j)=contacts a 3 := by
  classical
  have hsum := Finset.sum_add_sum_compl S.labels Y
  rw [← hcomp,S.sum,T.sum,h1] at hsum
  have hc : T.center= -S.center := by
    calc
      T.center = (1/4:ℝ) • ((4:ℝ) • S.center+(4:ℝ) • T.center)-S.center := by module
      _ = -S.center := by rw [hsum]; simp
  refine ⟨hc,?_⟩
  intro i hi j hj
  have hjS : j ∉ S.labels := by rw [hcomp] at hj; exact Finset.mem_compl.mp hj
  have hij : i ≠ j := by rintro rfl; exact hjS hi
  have hnA : inner ℝ (Y i) (Y j) ≠ contacts a 0 :=
    fun hh => hjS (S.closed_AB h i j hi hij (Or.inl hh))
  have hnB : inner ℝ (Y i) (Y j) ≠ contacts a 1 :=
    fun hh => hjS (S.closed_AB h i j hi hij (Or.inr hh))
  obtain ⟨k,hk⟩ := h.allowed_contact i j hij
  fin_cases k
  · exact (hnA hk.symm).elim
  · exact (hnB hk.symm).elim
  · exact Or.inl hk.symm
  · exact Or.inr hk.symm

#check two_squares_opposite_centers
#print axioms two_squares_opposite_centers
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_F.N_two_squares =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem recover_two_squares {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h1 : (∑ i, Y i)=0) (h3 : oddMoment 3 Y=0) :
    ∃ S T : SquareRealization a Y, T.labels=S.labelsᶜ ∧ T.center= -S.center ∧
      ‖S.center‖^2=a ∧ ‖T.center‖^2=a ∧
      ∀ i ∈ S.labels, ∀ j ∈ T.labels,
        inner ℝ (Y i) (Y j)=contacts a 2 ∨ inner ℝ (Y i) (Y j)=contacts a 3 := by
  have hbcard : (contactNeighbors a Y 0 1).card=1 := congrFun (h.counts 0) 1
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (contactNeighbors a Y 0 1).card by omega)
  obtain ⟨htr,hB⟩ := (Finset.mem_filter.mp ht).2
  obtain ⟨S,_,_,_,_⟩ := two_squares_first_square h h1 h3 0 t (Ne.symm htr) hB
  obtain ⟨T,hcomp,_,_⟩ := two_squares_second_square h h1 h3 S
  obtain ⟨hc,hcross⟩ := two_squares_opposite_centers h h1 S T hcomp
  have ha0 := (physical_mem_Ioo a h.physical).1.le
  exact ⟨S,T,hcomp,hc,S.center_norm ha0,T.center_norm ha0,hcross⟩

#check recover_two_squares
#print axioms recover_two_squares
end Blueprint.Thomson.Finite
end
end
