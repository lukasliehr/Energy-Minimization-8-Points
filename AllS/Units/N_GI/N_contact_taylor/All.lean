import Blueprint.All
import Lean_Code.All
import Lean_Code.All1

/-! Amalgamation (`tools/pilot/merge.py`) of 28 modules, in this order:
  AllS.Units.N_GI.N_constants.N_weights
  AllS.Units.N_GI.N_constants.N_algebra
  AllS.Units.N_GI.N_nearest_chart.N_frame
  AllS.Units.N_GI.N_upstream_bridge.N_coordinates
  AllS.Units.N_GI.N_setup.N_pairs
  AllS.Units.N_GI.N_constants.N_pair_table
  AllS.Units.N_GI.N_nearest_chart.N_tangent
  AllS.Units.N_GI.N_nearest_chart.N_chart_unit
  AllS.Units.N_FI.N_contact_order.N_packing_bounds
  AllS.Units.N_GI.N_contact_taylor.N_exact_expansion
  AllS.Units.N_GI.N_contact_taylor.N_radical_bounds
  AllS.Units.N_GI.N_contact_taylor.N_scalar_bounds
  AllS.Units.N_GI.N_contact_taylor.N_remainder_helpers
  AllS.Units.N_GI.N_contact_taylor.N_cubic_remainder
  AllS.Units.N_GI.N_boundary_basis.N_definitions
  AllS.Units.N_GI.N_boundary_basis.N_rotation_coordinates
  AllS.Units.N_GI.N_setup.N_positive_distance
  AllS.Units.N_GI.N_setup.N_aliases
  AllS.Units.N_GI.N_upstream_bridge.N_energy
  AllS.Units.N_GI.N_constants.N_angle_cutoff
  AllS.Units.N_FI.N_contact_order.N_ordered_contacts
  AllS.Units.N_FI.N_contact_order.N_no_opposites
  AllS.Units.N_FI.N_contact_order.N_orbit_table
  AllS.Units.N_GI.N_nearest_chart.N_positive_roots
  AllS.Units.N_GI.N_nearest_chart.N_norm_comparison
  AllS.Units.N_GI.N_boundary_basis.N_rational_algebra
  AllS.Units.N_GI.N_contact_taylor.N_quadratic_remainder
  AllS.Units.N_GI.N_upstream_bridge.N_congruence
-/

-- ===================== AllS.Units.N_GI.N_constants.N_weights =====================
section


set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem contactKappa_formula : contactKappa=1+√2/2 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < √(2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  unfold contactKappa
  field_simp
  nlinarith [hs]

theorem contactWeight_ge_one (e : ContactIndex) : 1 ≤ contactWeight e := by
  unfold contactWeight
  split_ifs
  · rfl
  · rw [contactKappa_formula]
    linarith [Real.sqrt_nonneg (2:ℝ)]

theorem contactWeight_sum : ∑ e : ContactIndex, contactWeight e=contactTotalWeight := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_succ,contactWeight,contactKappa_formula,contactTotalWeight]
  ring

theorem contactWeight_incident (i : Fin 8) :
    (∑ e : ContactIndex, if e.1=i ∨ contactNext e=i then contactWeight e else 0)=contactTotalWeight/4 := by
  have hcount : ∀ i : Fin 8,
      (Finset.univ.filter (fun e : ContactIndex => (e.1=i ∨ contactNext e=i) ∧ e.2=0)).card=2 ∧
      (Finset.univ.filter (fun e : ContactIndex => (e.1=i ∨ contactNext e=i) ∧ e.2≠0)).card=2 := by decide
  have he : (∑ e : ContactIndex, if e.1=i ∨ contactNext e=i then contactWeight e else 0)=
      (∑ e ∈ Finset.univ.filter (fun e : ContactIndex => (e.1=i ∨ contactNext e=i) ∧ e.2=0), (1:ℝ))+
      (∑ e ∈ Finset.univ.filter (fun e : ContactIndex => (e.1=i ∨ contactNext e=i) ∧ e.2≠0), contactKappa) := by
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    unfold contactWeight
    by_cases h : e.1=i ∨ contactNext e=i <;> by_cases hk : e.2=0 <;> simp [h,hk]
  rw [he]
  simp only [Finset.sum_const,nsmul_eq_mul,(hcount i).1,(hcount i).2]
  rw [contactKappa_formula]
  unfold contactTotalWeight
  norm_num
  ring













end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_constants.N_algebra =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem packingHeight_quadratic : 7*packingHeight^2+2*packingHeight-1=0 := by
  have hs : √(2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  unfold packingHeight
  nlinarith

theorem constants_algebra : 0<packingHeight ∧
    packingHeight<packingHeight+33/2000 ∧ packingHeight+33/2000<7/25 ∧
    (7:ℝ)/25<3/10 ∧ (3:ℝ)/10<1/3 := by
  have hs : √(2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have hpos := Real.sqrt_nonneg (2:ℝ)
  have hlo : (7:ℝ)/5<√2 := by nlinarith
  have hup : √(2:ℝ)<283/200 := by nlinarith
  unfold packingHeight
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  norm_num

theorem packingHeight_mem_Ioo : packingHeight∈Set.Ioo (0:ℝ) 1 := by
  have h:=constants_algebra
  exact ⟨h.1,by linarith [h.2.2.1]⟩

theorem tau_pos : 0<tau := by
  unfold tau
  linarith [packingHeight_mem_Ioo.2]

#print axioms constants_algebra
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_nearest_chart.N_frame =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem packing_parameters : 0 < packingZHeight ∧ 0 < packingRadius ∧
    packingZHeight^2=packingHeight ∧ packingRadius^2=1-packingHeight := by
  have ha : packingHeight ∈ Set.Ioo (0:ℝ) 1 := SquareAntiprismVerification.aInf_mem_Ioo
  exact ⟨Real.sqrt_pos.mpr ha.1,Real.sqrt_pos.mpr (by linarith [ha.2]),
    Real.sq_sqrt ha.1.le,Real.sq_sqrt (by linarith [ha.2])⟩

theorem angular_unit (i : Fin 8) : (angularCos i)^2+(angularSin i)^2=1 ∧ (layerSign i)^2=1 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [angularCos,angularSin,layerSign,div_pow,hs]

theorem packingReference_formula (i : Fin 8) : packingReference i=
    !₂[packingRadius*angularCos i,packingRadius*angularSin i,layerSign i*packingZHeight] := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [packingReference,cyclicIndex,X,packingRadius,packingZHeight,angularCos,angularSin,layerSign] <;> ring

def localFrame (i : Fin 8) : Fin 3 → Point := ![packingReference i,azimuthFrame i,meridianFrame i]

theorem localFrame_orthonormal (i : Fin 8) : Orthonormal ℝ (localFrame i) := by
  obtain ⟨_,_,hH,hR⟩ := packing_parameters
  obtain ⟨hc,he⟩ := angular_unit i
  have hsum : packingZHeight^2+packingRadius^2=1 := by linarith
  have hPP : inner ℝ (packingReference i) (packingReference i)=1 := by
    rw [packingReference_formula,PiLp.inner_apply]
    simp [Fin.sum_univ_succ]
    linear_combination packingRadius^2*hc+packingZHeight^2*he+hsum
  have hff : inner ℝ (azimuthFrame i) (azimuthFrame i)=1 := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_succ,azimuthFrame]
    nlinarith
  have hgg : inner ℝ (meridianFrame i) (meridianFrame i)=1 := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_succ,meridianFrame]
    linear_combination packingZHeight^2*hc+packingRadius^2*he+hsum
  have hPf : inner ℝ (packingReference i) (azimuthFrame i)=0 := by
    rw [packingReference_formula,PiLp.inner_apply]
    simp [azimuthFrame,Fin.sum_univ_succ]
    ring
  have hPg : inner ℝ (packingReference i) (meridianFrame i)=0 := by
    rw [packingReference_formula,PiLp.inner_apply]
    simp [Fin.sum_univ_succ,meridianFrame]
    linear_combination packingRadius*packingZHeight*(he-hc)
  have hfg : inner ℝ (azimuthFrame i) (meridianFrame i)=0 := by
    rw [PiLp.inner_apply]
    simp [azimuthFrame,meridianFrame,Fin.sum_univ_succ]
    ring
  have hfP : inner ℝ (azimuthFrame i) (packingReference i)=0 := by rw [real_inner_comm]; exact hPf
  have hgP : inner ℝ (meridianFrame i) (packingReference i)=0 := by rw [real_inner_comm]; exact hPg
  have hgf : inner ℝ (meridianFrame i) (azimuthFrame i)=0 := by rw [real_inner_comm]; exact hfg
  rw [orthonormal_iff_ite]
  intro j k
  fin_cases j <;> fin_cases k <;> dsimp [localFrame] <;>
    simp only [hPP,hff,hgg,hPf,hPg,hfg,hfP,hgP,hgf] <;> norm_num

#print axioms localFrame_orthonormal
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_upstream_bridge.N_coordinates =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation










theorem cyclicIndex_bijective : Function.Bijective cyclicIndex := by decide

def cyclicIndexEquiv : Equiv.Perm (Fin 8) := Equiv.ofBijective cyclicIndex cyclicIndex_bijective

@[simp] theorem cyclicIndexEquiv_apply (i : Fin 8) : cyclicIndexEquiv i = cyclicIndex i := rfl



#print axioms cyclicIndex_bijective
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_setup.N_pairs =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

/-- The 28 unordered labelled pairs are represented by increasing indices. -/
def unorderedPairs : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)



@[simp] theorem mem_unorderedPairs (i j : Fin 8) :
    (i, j) ∈ unorderedPairs ↔ i < j := by simp [unorderedPairs]

theorem squaredDistance_symm (Y : Fin 8 → Point) (i j : Fin 8) :
    squaredDistance Y i j = squaredDistance Y j i := by
  simp only [squaredDistance, norm_sub_rev (Y i) (Y j)]


#print axioms squaredDistance_symm
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_constants.N_pair_table =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem packingReference_configuration : IsConfiguration packingReference := by
  have hX := Blueprint.antiprism_is_configuration packingHeight packingHeight_mem_Ioo
  exact ⟨fun i => hX.1 (cyclicIndex i),hX.2.comp cyclicIndex_bijective.1⟩

theorem packingReference_inner_formula (i j : Fin 8) :
    inner ℝ (packingReference i) (packingReference j)=
      (1-packingHeight)*(angularCos i*angularCos j+angularSin i*angularSin j)+
      packingHeight*layerSign i*layerSign j := by
  obtain ⟨_,_,hH,hR⟩ := packing_parameters
  rw [packingReference_formula,packingReference_formula,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  linear_combination (angularCos i*angularCos j+angularSin i*angularSin j)*hR+
    (layerSign i*layerSign j)*hH

theorem packingReference_inner_cyclic (i j : Fin 8) :
    inner ℝ (packingReference i) (packingReference j)=
      if i=j then 1 else if IsCyclicContact i j then packingHeight
      else if j=i+4 then 2*packingHeight-1 else -3*packingHeight := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < √(2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have ha : (1-packingHeight)/√2=2*packingHeight := by
    apply (div_eq_iff hp.ne').mpr
    dsimp [packingHeight]
    nlinarith
  have hi : (√(2:ℝ))⁻¹ = √2/2 := by
    apply (inv_eq_iff_eq_inv).mpr
    field_simp
    nlinarith [hs]
  have hs3 : (√(2:ℝ))^3 = 2*√2 := by rw [pow_succ,hs]
  rw [packingReference_inner_formula]
  fin_cases i <;> fin_cases j <;>
    norm_num [IsCyclicContact,Fin.ext_iff,Fin.val_add,angularCos,angularSin,layerSign,div_eq_mul_inv,hi,packingHeight] <;>
    ring_nf <;> simp [hs,hs3] <;> ring

theorem cyclicContactPairs_card : cyclicContactPairs.card=16 := by decide

theorem cyclicContactPairs_subset : cyclicContactPairs ⊆ unorderedPairs := by decide

theorem cyclicContactPairs_mem (i j : Fin 8) :
    (i,j) ∈ cyclicContactPairs ↔ i < j ∧ IsCyclicContact i j := by
  revert i j
  decide

theorem contactNext_contact (e : ContactIndex) : IsCyclicContact e.1 (contactNext e) := by
  rcases e with ⟨i,k⟩
  fin_cases k <;> simp [IsCyclicContact,contactNext]

theorem contactNext_ne (e : ContactIndex) : e.1 ≠ contactNext e := by
  revert e
  decide

theorem constants_pair_table : IsConfiguration packingReference ∧
    cyclicContactPairs.card=16 ∧ (unorderedPairs \ cyclicContactPairs).card=12 ∧
    (∀ e : ContactIndex, inner ℝ (packingReference e.1) (packingReference (contactNext e))=packingHeight ∧
      squaredDistance packingReference e.1 (contactNext e)=tau) ∧
    (∀ ij ∈ unorderedPairs \ cyclicContactPairs, 2*tau ≤ squaredDistance packingReference ij.1 ij.2) := by
  refine ⟨packingReference_configuration,cyclicContactPairs_card,by decide,?_,?_⟩
  · intro e
    have hi : inner ℝ (packingReference e.1) (packingReference (contactNext e))=packingHeight := by
      rw [packingReference_inner_cyclic,if_neg (contactNext_ne e),if_pos (contactNext_contact e)]
    refine ⟨hi,?_⟩
    rw [squaredDistance,norm_sub_sq_real,packingReference_configuration.1,packingReference_configuration.1,hi]
    dsimp [tau]; ring
  · rintro ⟨i,j⟩ hij
    obtain ⟨hij,hnot⟩ := Finset.mem_sdiff.mp hij
    have hlt := (mem_unorderedPairs i j).mp hij
    have hnc : ¬ IsCyclicContact i j := by
      intro h
      exact hnot ((cyclicContactPairs_mem i j).mpr ⟨hlt,h⟩)
    rw [squaredDistance,norm_sub_sq_real,packingReference_configuration.1,packingReference_configuration.1,
      packingReference_inner_cyclic,if_neg hlt.ne,if_neg hnc]
    split_ifs
    · dsimp [tau]; ring_nf; rfl
    · have ha : 1/5 < packingHeight := by
        have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
        have hp := Real.sqrt_nonneg (2:ℝ)
        dsimp [packingHeight]
        nlinarith
      dsimp [tau]
      linarith

#check constants_pair_table
#print axioms constants_pair_table
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_nearest_chart.N_tangent =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem localFrame_inner (i : Fin 8) (j k : Fin 3) :
    inner ℝ (localFrame i j) (localFrame i k)=if j=k then 1 else 0 :=
  orthonormal_iff_ite.mp (localFrame_orthonormal i) j k

theorem packingReference_norm (i : Fin 8) : ‖packingReference i‖=1 := by
  have h := localFrame_inner i 0 0
  change inner ℝ (packingReference i) (packingReference i)=(1:ℝ) at h
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (packingReference i)]

def localOrthonormalBasis (i : Fin 8) : OrthonormalBasis (Fin 3) ℝ Point :=
  let b := basisOfOrthonormalOfCardEqFinrank (localFrame_orthonormal i) (by simp [Point])
  b.toOrthonormalBasis (by simpa [b] using localFrame_orthonormal i)

theorem localFrame_expand (i : Fin 8) (y : Point) :
    y=inner ℝ (packingReference i) y • packingReference i+
      inner ℝ (azimuthFrame i) y • azimuthFrame i+inner ℝ (meridianFrame i) y • meridianFrame i := by
  have he := (localOrthonormalBasis i).sum_repr' y
  have hb : (localOrthonormalBasis i : Fin 3 → Point)=localFrame i := by simp [localOrthonormalBasis]
  rw [hb] at he
  simpa [localFrame,Fin.sum_univ_succ,add_assoc] using he.symm

theorem tangentVector_orthogonal (q : TangentCoordinates) (i : Fin 8) :
    inner ℝ (tangentVector q i) (packingReference i)=0 := by
  have hf : inner ℝ (azimuthFrame i) (packingReference i)=0 := localFrame_inner i 1 0
  have hg : inner ℝ (meridianFrame i) (packingReference i)=0 := localFrame_inner i 2 0
  simp [tangentVector,inner_add_left,inner_smul_left,hf,hg]

theorem tangentVector_norm_sq (q : TangentCoordinates) (i : Fin 8) :
    ‖tangentVector q i‖^2=(q (i,0))^2+(q (i,1))^2 := by
  have hf : inner ℝ (azimuthFrame i) (azimuthFrame i)=1 := localFrame_inner i 1 1
  have hg : inner ℝ (meridianFrame i) (meridianFrame i)=1 := localFrame_inner i 2 2
  have hfg : inner ℝ (azimuthFrame i) (meridianFrame i)=0 := localFrame_inner i 1 2
  have hgf : inner ℝ (meridianFrame i) (azimuthFrame i)=0 := localFrame_inner i 2 1
  rw [← real_inner_self_eq_norm_sq]
  simp only [tangentVector,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    starRingEnd_apply,star_trivial,hf,hg,hfg,hgf]
  ring

theorem tangentVector_sum_norm_sq (q : TangentCoordinates) :
    (∑ i, ‖tangentVector q i‖^2)=‖q‖^2 := by
  simp_rw [tangentVector_norm_sq]
  simp [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem tangentVector_norm_le (q : TangentCoordinates) (i : Fin 8) : ‖tangentVector q i‖ ≤ ‖q‖ := by
  have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 8))) => sq_nonneg ‖tangentVector q j‖) (Finset.mem_univ i)
  rw [tangentVector_sum_norm_sq] at h
  nlinarith [norm_nonneg (tangentVector q i),norm_nonneg q]

def inverseCoordinates (Y : Fin 8 → Point) : TangentCoordinates :=
  WithLp.toLp 2 (fun ij => if ij.2=0 then inner ℝ (azimuthFrame ij.1) (Y ij.1)
    else inner ℝ (meridianFrame ij.1) (Y ij.1))

theorem inverseCoordinates_tangent (Y : Fin 8 → Point) (i : Fin 8) :
    tangentVector (inverseCoordinates Y) i=SquareAntiprismVerification.inverseSphereChart (packingReference i) (Y i) := by
  have he := localFrame_expand i (Y i)
  dsimp [tangentVector,inverseCoordinates,SquareAntiprismVerification.inverseSphereChart]
  rw [real_inner_comm (Y i) (packingReference i)] at he
  calc
    _ = (inner ℝ (Y i) (packingReference i) • packingReference i+
      inner ℝ (azimuthFrame i) (Y i) • azimuthFrame i+inner ℝ (meridianFrame i) (Y i) • meridianFrame i)-
      inner ℝ (Y i) (packingReference i) • packingReference i := by module
    _ = _ := congrArg (fun z : Point => z-inner ℝ (Y i) (packingReference i) • packingReference i) he.symm

#print axioms inverseCoordinates_tangent
#print axioms tangentVector_sum_norm_sq
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_nearest_chart.N_chart_unit =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem nearest_chart_chart_unit (q : TangentCoordinates) (hq : ‖q‖ < 1) :
    ∀ i, ‖orthographicChart q i‖=1 := by
  intro i
  exact SquareAntiprismVerification.sphereChart_norm _ _ (packingReference_norm i)
    (tangentVector_orthogonal q i) ((tangentVector_norm_le q i).trans hq.le)

#check nearest_chart_chart_unit
#print axioms nearest_chart_chart_unit
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_FI.N_contact_order.N_packing_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

/-- Exact packing endpoint facts from the quadratic equation for sqrt 2. -/
theorem packing_endpoint_bounds : 13/50 < aInf ∧ aInf < 1/3 ∧
    7*aInf^2+2*aInf-1=0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have hl : (141/100 : ℝ) < √2 := by nlinarith
  have hu : √(2 : ℝ) < 3/2 := by nlinarith
  dsimp [aInf]
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

theorem contact_order_packing_bounds (a : ℝ) (hl : aInf < a) (hu : a < 1/3) :
    (13/50 < aInf ∧ aInf < a ∧ a < 1/3) ∧ 0 < 7*a^2+2*a-1 := by
  obtain ⟨hb, _, he⟩ := packing_endpoint_bounds
  refine ⟨⟨hb, hl, hu⟩, ?_⟩
  have hprod : 0 < (a-aInf)*(7*a+7*aInf+2) :=
    mul_pos (sub_pos.mpr hl) (by linarith)
  nlinarith

#check contact_order_packing_bounds
#print axioms contact_order_packing_bounds
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_GI.N_contact_taylor.N_exact_expansion =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def chartRoot (q : TangentCoordinates) (i : Fin 8) : ℝ := √(1-‖tangentVector q i‖^2)
def contactLinear (q : TangentCoordinates) (i j : Fin 8) : ℝ :=
  -2*(inner ℝ (packingReference j) (tangentVector q i)+inner ℝ (packingReference i) (tangentVector q j))
def contactQuadratic (q : TangentCoordinates) (i j : Fin 8) : ℝ :=
  packingHeight*(‖tangentVector q i‖^2+‖tangentVector q j‖^2)-2*inner ℝ (tangentVector q i) (tangentVector q j)
def contactRemainder (q : TangentCoordinates) (i j : Fin 8) : ℝ :=
  packingHeight*(chartRoot q i-chartRoot q j)^2+
  2*(1-chartRoot q i)*inner ℝ (packingReference i) (tangentVector q j)+
  2*(1-chartRoot q j)*inner ℝ (packingReference j) (tangentVector q i)
def contactDelta (q : TangentCoordinates) (i j : Fin 8) : ℝ :=
  squaredDistance (orthographicChart q) i j-tau

theorem chartRoot_sq (q : TangentCoordinates) (hq : ‖q‖ < 1) (i : Fin 8) :
    (chartRoot q i)^2=1-‖tangentVector q i‖^2 := by
  apply Real.sq_sqrt
  have h := (tangentVector_norm_le q i).trans_lt hq
  nlinarith [norm_nonneg (tangentVector q i)]

theorem contact_taylor_exact_expansion (q : TangentCoordinates) (hq : ‖q‖ ≤ 3/10)
    (i j : Fin 8) (hc : inner ℝ (packingReference i) (packingReference j)=packingHeight) :
    contactDelta q i j=contactLinear q i j+contactQuadratic q i j+contactRemainder q i j := by
  have hq1 : ‖q‖ < 1 := by linarith
  have hi := chartRoot_sq q hq1 i
  have hj := chartRoot_sq q hq1 j
  have hn := norm_sub_sq_real (orthographicChart q i) (orthographicChart q j)
  rw [nearest_chart_chart_unit q hq1 i,nearest_chart_chart_unit q hq1 j] at hn
  have he : inner ℝ (orthographicChart q i) (orthographicChart q j)=
      chartRoot q i*chartRoot q j*packingHeight+
      chartRoot q i*inner ℝ (packingReference i) (tangentVector q j)+
      chartRoot q j*inner ℝ (packingReference j) (tangentVector q i)+
      inner ℝ (tangentVector q i) (tangentVector q j) := by
    simp only [orthographicChart,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      starRingEnd_apply,star_trivial,hc]
    rw [real_inner_comm (tangentVector q i) (packingReference j)]
    dsimp [chartRoot]
    ring
  rw [he] at hn
  dsimp [contactDelta,squaredDistance,tau,contactLinear,contactQuadratic,contactRemainder]
  linear_combination hn-packingHeight*hi-packingHeight*hj

#check contact_taylor_exact_expansion
#print axioms contact_taylor_exact_expansion
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_taylor.N_radical_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem contact_distinct (i j : Fin 8)
    (hc : inner ℝ (packingReference i) (packingReference j)=packingHeight) : i ≠ j := by
  intro he
  subst j
  rw [real_inner_self_eq_norm_sq,packingReference_norm] at hc
  have h := Blueprint.Thomson.Finite.packing_endpoint_bounds.2.1
  change packingHeight < 1/3 at h
  norm_num at hc
  linarith

theorem tangentVector_pair_norm_sq (q : TangentCoordinates) (i j : Fin 8) (hij : i ≠ j) :
    ‖tangentVector q i‖^2+‖tangentVector q j‖^2 ≤ ‖q‖^2 := by
  have hs : ∑ k ∈ ({i,j} : Finset (Fin 8)), ‖tangentVector q k‖^2 ≤
      ∑ k : Fin 8, ‖tangentVector q k‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  simpa [Finset.sum_pair hij,tangentVector_sum_norm_sq] using hs

theorem chartRoot_bounds (q : TangentCoordinates) (hq : ‖q‖ < 1) (i : Fin 8) :
    0 < √(1-‖q‖^2) ∧ √(1-‖q‖^2) ≤ chartRoot q i ∧ chartRoot q i ≤ 1 := by
  have hn := tangentVector_norm_le q i
  have hq0 := norm_nonneg q
  refine ⟨Real.sqrt_pos.mpr (by nlinarith),?_,?_⟩
  · apply Real.sqrt_le_sqrt
    nlinarith [norm_nonneg (tangentVector q i)]
  · have hs := chartRoot_sq q hq i
    have hp : 0 ≤ chartRoot q i := Real.sqrt_nonneg _
    nlinarith [sq_nonneg ‖tangentVector q i‖]

theorem chartRoot_rationalize (q : TangentCoordinates) (hq : ‖q‖ < 1) (i : Fin 8) :
    1-chartRoot q i=‖tangentVector q i‖^2/(1+chartRoot q i) := by
  have hp : 0 ≤ chartRoot q i := Real.sqrt_nonneg _
  apply (eq_div_iff (by positivity : 1+chartRoot q i ≠ 0)).mpr
  nlinarith [chartRoot_sq q hq i]
















theorem contact_inner_bound (q : TangentCoordinates) (i j : Fin 8)
    (hc : inner ℝ (packingReference i) (packingReference j)=packingHeight) :
    |inner ℝ (packingReference i) (tangentVector q j)| ≤
      √(1-packingHeight^2)*‖tangentVector q j‖ := by
  have hz : inner ℝ (packingReference j) (tangentVector q j)=0 := by
    rw [real_inner_comm]; exact tangentVector_orthogonal q j
  have he : inner ℝ (packingReference i-packingHeight • packingReference j) (tangentVector q j)=
      inner ℝ (packingReference i) (tangentVector q j) := by
    simp [inner_sub_left,inner_smul_left,hz]
  have hn : ‖packingReference i-packingHeight • packingReference j‖^2=1-packingHeight^2 := by
    rw [norm_sub_sq_real,norm_smul,packingReference_norm,packingReference_norm,
      real_inner_smul_right,hc,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have hnorm : ‖packingReference i-packingHeight • packingReference j‖=√(1-packingHeight^2) := by
    rw [← hn,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have h := abs_real_inner_le_norm (packingReference i-packingHeight • packingReference j) (tangentVector q j)
  rwa [he,hnorm] at h













end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_taylor.N_scalar_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def contactH (r : ℝ) : ℝ := packingHeight*r^2/(4*(1-r^2))+
  √(2*(1-packingHeight^2))*r/(1+√(1-r^2))
def contactGamma (r : ℝ) : ℝ := 1+
  (2*packingHeight+√(2*(1-packingHeight^2))*r)/(1+√(1-r^2))

theorem contact_packing_bounds : 13/50 < packingHeight ∧ packingHeight < 4/15 ∧
    0 ≤ 1-packingHeight^2 ∧ √(2*(1-packingHeight^2)) < 137/100 := by
  have ha : 13/50 < packingHeight := Blueprint.Thomson.Finite.packing_endpoint_bounds.1
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg (2:ℝ)
  have hau : packingHeight < 4/15 := by
    dsimp [packingHeight]
    have hh : √(2:ℝ) < 43/30 := by nlinarith
    linarith
  have hbase : 0 ≤ 1-packingHeight^2 := by nlinarith
  have hcs := Real.sq_sqrt (show 0 ≤ 2*(1-packingHeight^2) by positivity)
  have hc0 := Real.sqrt_nonneg (2*(1-packingHeight^2))
  exact ⟨ha,hau,hbase,by nlinarith⟩

theorem contact_scalar_bounds (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 3/10) :
    contactH r < 11/50 ∧ contactGamma r < 3/2 := by
  obtain ⟨ha,hau,hbase,hC⟩ := contact_packing_bounds
  have hs2 := Real.sq_sqrt (show 0 ≤ 1-r^2 by nlinarith)
  have hs0 := Real.sqrt_nonneg (1-r^2)
  have hs : 19/20 < √(1-r^2) := by nlinarith
  have hden : 0 < 1-r^2 := by nlinarith
  have hC0 := Real.sqrt_nonneg (2*(1-packingHeight^2))
  have hrr : r^2 ≤ 9/100 := by nlinarith
  have hnum : packingHeight*r^2 ≤ (4/15)*(9/100) :=
    mul_le_mul hau.le hrr (sq_nonneg r) (by norm_num)
  have hnum2 : √(2*(1-packingHeight^2))*r ≤ (137/100)*(3/10) :=
    mul_le_mul hC.le hr hr0 (by norm_num)
  have h1 : packingHeight*r^2/(4*(1-r^2)) ≤ 3/455 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have h2 : √(2*(1-packingHeight^2))*r/(1+√(1-r^2)) < 137/650 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have h3 : (2*packingHeight+√(2*(1-packingHeight^2))*r)/(1+√(1-r^2)) < 1/2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  constructor
  · dsimp [contactH]; linarith
  · dsimp [contactGamma]; linarith

theorem pair_cubic_bound (u v r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (hs : u^2+v^2 ≤ r^2) :
    u^2*v+v^2*u ≤ r*(u^2+v^2)/√2 := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp : 0 < √(2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsum : u+v ≤ √2*r := by
    have h0 : 0 ≤ √2*r := mul_nonneg hp.le hr
    nlinarith [sq_nonneg (u-v)]
  have hprod : 2*u*v ≤ u^2+v^2 := by nlinarith [sq_nonneg (u-v)]
  apply (le_div_iff₀ hp).mpr
  have hbound := mul_le_mul hprod hsum (by positivity : 0 ≤ u+v)
    (by positivity : 0 ≤ u^2+v^2)
  have hh := mul_le_mul_of_nonneg_left hbound hp.le
  have he : √2*((u^2+v^2)*(√2*r))=2*r*(u^2+v^2) := by
    linear_combination r*(u^2+v^2)*h2
  rw [he] at hh
  nlinarith

#print axioms contact_scalar_bounds
#print axioms pair_cubic_bound
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_taylor.N_remainder_helpers =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem chartRoot_scaled_loss (q : TangentCoordinates) (hq : ‖q‖ < 1) (i : Fin 8) :
    (1-chartRoot q i)*(1+√(1-‖q‖^2)) ≤ ‖tangentVector q i‖^2 := by
  obtain ⟨_,hs,hi⟩ := chartRoot_bounds q hq i
  have he := chartRoot_sq q hq i
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hs)]

theorem contact_cross_bound (q : TangentCoordinates) (hq : ‖q‖ < 1) (i j : Fin 8)
    (hc : inner ℝ (packingReference i) (packingReference j)=packingHeight) :
    |2*(1-chartRoot q i)*inner ℝ (packingReference i) (tangentVector q j)| ≤
      2*√(1-packingHeight^2)*‖tangentVector q i‖^2*‖tangentVector q j‖/(1+√(1-‖q‖^2)) := by
  have hi := (chartRoot_bounds q hq i).2.2
  have hs := (chartRoot_bounds q hq i).1
  have hc0 := Real.sqrt_nonneg (1-packingHeight^2)
  have hinner := contact_inner_bound q i j hc
  have hscaled := chartRoot_scaled_loss q hq i
  have hm := mul_le_mul_of_nonneg_right hscaled
    (show 0 ≤ 2*√(1-packingHeight^2)*‖tangentVector q j‖ by positivity)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*(1-chartRoot q i) by positivity)]
  calc
    _ ≤ 2*(1-chartRoot q i)*(√(1-packingHeight^2)*‖tangentVector q j‖) := by
      gcongr
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith

theorem chartRoot_pair_difference_sq (q : TangentCoordinates) (hq : ‖q‖ < 1)
    (i j : Fin 8) (hij : i ≠ j) :
    (chartRoot q i-chartRoot q j)^2 ≤
      ‖q‖^2*(‖tangentVector q i‖^2+‖tangentVector q j‖^2)/(4*(1-‖q‖^2)) := by
  obtain ⟨hs0,hi,_⟩ := chartRoot_bounds q hq i
  obtain ⟨_,hj,_⟩ := chartRoot_bounds q hq j
  have hq0 := norm_nonneg q
  have hden : 0 < 1-‖q‖^2 := by nlinarith
  have hs2 := Real.sq_sqrt hden.le
  have hsq : 4*(1-‖q‖^2) ≤ (chartRoot q i+chartRoot q j)^2 := by
    nlinarith
  have he : (chartRoot q i-chartRoot q j)^2*(chartRoot q i+chartRoot q j)^2=
      (‖tangentVector q i‖^2-‖tangentVector q j‖^2)^2 := by
    have hh : (chartRoot q i-chartRoot q j)*(chartRoot q i+chartRoot q j)=
        -(‖tangentVector q i‖^2-‖tangentVector q j‖^2) := by
      nlinarith [chartRoot_sq q hq i,chartRoot_sq q hq j]
    nlinarith [sq_nonneg ((chartRoot q i-chartRoot q j)*(chartRoot q i+chartRoot q j)+
      (‖tangentVector q i‖^2-‖tangentVector q j‖^2))]
  have hu := sq_nonneg ‖tangentVector q i‖
  have hv := sq_nonneg ‖tangentVector q j‖
  have hp := tangentVector_pair_norm_sq q i j hij
  have hm := mul_le_mul_of_nonneg_right hp (add_nonneg hu hv)
  have hd : (‖tangentVector q i‖^2-‖tangentVector q j‖^2)^2 ≤
      ‖q‖^2*(‖tangentVector q i‖^2+‖tangentVector q j‖^2) := by
    nlinarith [mul_nonneg hu hv]
  have hh := mul_le_mul_of_nonneg_right hsq (sq_nonneg (chartRoot q i-chartRoot q j))
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith

theorem chartRoot_product_loss (q : TangentCoordinates) (hq : ‖q‖ < 1) (i j : Fin 8) :
    0 ≤ 1-chartRoot q i*chartRoot q j ∧
    1-chartRoot q i*chartRoot q j ≤
      (‖tangentVector q i‖^2+‖tangentVector q j‖^2)/(1+√(1-‖q‖^2)) := by
  obtain ⟨hs0,hi,hi1⟩ := chartRoot_bounds q hq i
  obtain ⟨_,hj,hj1⟩ := chartRoot_bounds q hq j
  have hprod : chartRoot q i*chartRoot q j ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi1) (show 0 ≤ chartRoot q j by linarith)]
  refine ⟨sub_nonneg.mpr hprod,?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have ha := chartRoot_scaled_loss q hq i
  have hb := chartRoot_scaled_loss q hq j
  have hmul : 1-chartRoot q i*chartRoot q j ≤ (1-chartRoot q i)+(1-chartRoot q j) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi1) (sub_nonneg.mpr hj1)]
  have hh := mul_le_mul_of_nonneg_right hmul (show 0 ≤ 1+√(1-‖q‖^2) by positivity)
  linarith

#print axioms contact_cross_bound
#print axioms chartRoot_pair_difference_sq
#print axioms chartRoot_product_loss
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_taylor.N_cubic_remainder =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem contact_cross_sum_bound (q : TangentCoordinates) (hq : ‖q‖ < 1)
    (i j : Fin 8) (hc : inner ℝ (packingReference i) (packingReference j)=packingHeight) :
    |2*(1-chartRoot q i)*inner ℝ (packingReference i) (tangentVector q j)|+
    |2*(1-chartRoot q j)*inner ℝ (packingReference j) (tangentVector q i)| ≤
      √(2*(1-packingHeight^2))*‖q‖/(1+√(1-‖q‖^2))*
        (‖tangentVector q i‖^2+‖tangentVector q j‖^2) := by
  have hji : inner ℝ (packingReference j) (packingReference i)=packingHeight := by
    rwa [real_inner_comm]
  have h1 := contact_cross_bound q hq i j hc
  have h2 := contact_cross_bound q hq j i hji
  have hp := pair_cubic_bound _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (tangentVector_pair_norm_sq q i j (contact_distinct i j hc))
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 2*√(1-packingHeight^2)/(1+√(1-‖q‖^2)) by positivity)
  have hs2 : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < √(2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have he : 2*√(1-packingHeight^2)/√2=√(2*(1-packingHeight^2)) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_eq_iff (ne_of_gt hspos)).mpr
    linear_combination -√(1-packingHeight^2)*hs2
  calc
    _ ≤ 2*√(1-packingHeight^2)*‖tangentVector q i‖^2*‖tangentVector q j‖/(1+√(1-‖q‖^2))+
        2*√(1-packingHeight^2)*‖tangentVector q j‖^2*‖tangentVector q i‖/(1+√(1-‖q‖^2)) := add_le_add h1 h2
    _ = (2*√(1-packingHeight^2)/(1+√(1-‖q‖^2)))*
        (‖tangentVector q i‖^2*‖tangentVector q j‖+‖tangentVector q j‖^2*‖tangentVector q i‖) := by ring
    _ ≤ _ := hm
    _ = (2*√(1-packingHeight^2)/√2)*‖q‖/(1+√(1-‖q‖^2))*
        (‖tangentVector q i‖^2+‖tangentVector q j‖^2) := by ring
    _ = _ := by rw [he]

theorem contact_taylor_cubic_remainder (q : TangentCoordinates) (hq : ‖q‖ ≤ 3/10)
    (i j : Fin 8) (hc : inner ℝ (packingReference i) (packingReference j)=packingHeight) :
    |contactRemainder q i j| ≤ contactH ‖q‖*(‖tangentVector q i‖^2+‖tangentVector q j‖^2) ∧
    contactH ‖q‖ < 11/50 := by
  have hq1 : ‖q‖ < 1 := by linarith
  have ha : 0 ≤ packingHeight := by linarith [contact_packing_bounds.1]
  have hsq := mul_le_mul_of_nonneg_left
    (chartRoot_pair_difference_sq q hq1 i j (contact_distinct i j hc)) ha
  have hcross := contact_cross_sum_bound q hq1 i j hc
  have htri : |contactRemainder q i j| ≤
      packingHeight*(chartRoot q i-chartRoot q j)^2+
      |2*(1-chartRoot q i)*inner ℝ (packingReference i) (tangentVector q j)|+
      |2*(1-chartRoot q j)*inner ℝ (packingReference j) (tangentVector q i)| := by
    unfold contactRemainder
    calc
      _ ≤ |packingHeight*(chartRoot q i-chartRoot q j)^2+
            2*(1-chartRoot q i)*inner ℝ (packingReference i) (tangentVector q j)|+
          |2*(1-chartRoot q j)*inner ℝ (packingReference j) (tangentVector q i)| := abs_add_le _ _
      _ ≤ _ := by
        have h := abs_add_le (packingHeight*(chartRoot q i-chartRoot q j)^2)
          (2*(1-chartRoot q i)*inner ℝ (packingReference i) (tangentVector q j))
        rw [abs_of_nonneg (by positivity : 0 ≤ packingHeight*(chartRoot q i-chartRoot q j)^2)] at h
        linarith
  refine ⟨?_,(contact_scalar_bounds ‖q‖ (norm_nonneg _) hq).1⟩
  calc
    _ ≤ packingHeight*(‖q‖^2*(‖tangentVector q i‖^2+‖tangentVector q j‖^2)/(4*(1-‖q‖^2)))+
        √(2*(1-packingHeight^2))*‖q‖/(1+√(1-‖q‖^2))*
          (‖tangentVector q i‖^2+‖tangentVector q j‖^2) := by linarith
    _ = _ := by dsimp [contactH]; ring

#check contact_taylor_cubic_remainder
#print axioms contact_taylor_cubic_remainder
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_basis.N_definitions =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def boundaryCos2 : Fin 8 → ℝ := ![1,0,-1,0,1,0,-1,0]
def boundarySin2 : Fin 8 → ℝ := ![0,1,0,-1,0,1,0,-1]
def boundaryCos3 (i : Fin 8) : ℝ := layerSign i*angularCos i
def boundarySin3 (i : Fin 8) : ℝ := -layerSign i*angularSin i

def boundaryRawPair (k : Fin 16) (i : Fin 8) : Fin 2 → ℝ :=
  (![![0,1],![angularCos i,0],![angularSin i,0],![0,angularCos i],![0,angularSin i],
     ![boundaryCos2 i,0],![boundarySin2 i,0],![0,boundaryCos2 i],![0,boundarySin2 i],
     ![boundarySin3 i,packingZHeight*boundaryCos3 i],
     ![boundaryCos3 i,-packingZHeight*boundarySin3 i],
     ![layerSign i,0],![0,layerSign i],
     ![-packingZHeight*boundaryCos3 i,-boundarySin3 i],
     ![packingZHeight*boundarySin3 i,-boundaryCos3 i],![packingRadius,0]] : Fin 16 → Fin 2 → ℝ) k

def boundaryRaw (k : Fin 16) : TangentCoordinates := WithLp.toLp 2 (fun ij=>boundaryRawPair k ij.1 ij.2)

def boundaryWeight : Fin 16 → ℝ :=
  ![8,4,4,4,4,4,4,4,4,4*(1+packingZHeight^2),4*(1+packingZHeight^2),8,8,
    4*(1+packingZHeight^2),4*(1+packingZHeight^2),8*packingRadius^2]

def boundaryNormalized (k : Fin 16) : TangentCoordinates :=
  (√(boundaryWeight k))⁻¹ • boundaryRaw k

def boundaryRotationIndex (j : Fin 3) : Fin 16 := ⟨13+j.val,by omega⟩
def boundaryBasisIndex (j : Fin 13) : Fin 16 := ⟨j.val,by omega⟩
def boundaryRotation (j : Fin 3) : TangentCoordinates := boundaryRaw (boundaryRotationIndex j)
def boundaryFourier (j : Fin 13) : TangentCoordinates := boundaryNormalized (boundaryBasisIndex j)

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_basis.N_rotation_coordinates =====================
section


noncomputable section
open Real
open SquareAntiprismVerification (crossVec)
namespace Blueprint.Thomson.Tail.Implementation

set_option maxHeartbeats 4000000 in
theorem boundaryRotation_vertex (q : TangentCoordinates) (i : Fin 8) (j : Fin 3) :
    (crossVec (packingReference i) (tangentVector q i)) j=
      boundaryRawPair (boundaryRotationIndex j) i 0*q (i,0)+
      boundaryRawPair (boundaryRotationIndex j) i 1*q (i,1) := by
  obtain ⟨_,_,hH,hR⟩ := packing_parameters
  have hs : packingZHeight^2+packingRadius^2=1 := by linarith
  have hc := (angular_unit i).1
  have hf : crossVec (packingReference i) (azimuthFrame i)=
      !₂[-layerSign i*packingZHeight*angularCos i,
        -layerSign i*packingZHeight*angularSin i,packingRadius] := by
    rw [packingReference_formula]
    ext j
    fin_cases j <;> simp [crossVec,azimuthFrame] <;>
      first | ring1 | linear_combination packingRadius*hc
  have hg : crossVec (packingReference i) (meridianFrame i)=
      !₂[layerSign i*angularSin i,-layerSign i*angularCos i,0] := by
    rw [packingReference_formula]
    ext j
    fin_cases j <;> simp [crossVec,meridianFrame] <;>
      first
      | ring1
      | linear_combination layerSign i*angularSin i*hs
      | linear_combination -layerSign i*angularCos i*hs
  simp only [tangentVector,crossVec_add_right,SquareAntiprismVerification.crossVec_smul_right,hf,hg]
  fin_cases j <;> simp [boundaryRawPair,boundaryRotationIndex,boundaryCos3,boundarySin3] <;> ring

theorem boundaryRotation_inner (q : TangentCoordinates) (j : Fin 3) :
    (rotationVector q) j=inner ℝ (boundaryRotation j) q := by
  simp only [rotationVector,WithLp.ofLp_sum,Finset.sum_apply,boundaryRotation_vertex]
  simp only [boundaryRotation,boundaryRaw,PiLp.inner_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    Real.inner_apply]


theorem mem_rotationSlice_iff (q : TangentCoordinates) :
    q∈rotationSlice ↔ ∀j,inner ℝ (boundaryRotation j) q=0 := by
  change rotationVector q=0 ↔ _
  constructor
  · intro h j
    rw [←boundaryRotation_inner,h]
    rfl
  · intro h
    ext j
    simpa [boundaryRotation_inner] using h j

#print axioms boundaryRotation_inner
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_setup.N_positive_distance =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem setup_positive_distance (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (i j : Fin 8) (hij : i ≠ j) : 0 < squaredDistance Y i j := by
  have hne : Y i - Y j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hY.2 h))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

theorem squaredDistance_nonneg (Y : Fin 8 → Point) (i j : Fin 8) :
    0 ≤ squaredDistance Y i j := sq_nonneg _

#print axioms setup_positive_distance
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_setup.N_aliases =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

abbrev ContactAdj := SquareAntiprismVerification.ContactAdj
abbrev ContactReachable := SquareAntiprismVerification.ContactReachable
abbrev ContactReachableWithout := SquareAntiprismVerification.ContactReachableWithout
abbrev PackingInnerBound := SquareAntiprismVerification.PackingInnerBound
abbrev PackingIrreducible := SquareAntiprismVerification.PackingIrreducible
abbrev packingContacts := SquareAntiprismVerification.packingContacts
abbrev packingMaxInner := SquareAntiprismVerification.packingMaxInner




end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_upstream_bridge.N_energy =====================
section


noncomputable section
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem squaredEnergy_eq_upstream (p : ℝ) (Y : Fin 8 → Point) :
    squaredEnergy p Y = SquareAntiprismVerification.E (2*p) Y := by
  unfold squaredEnergy SquareAntiprismVerification.E
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [squaredDistance, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg (Y i-Y j))]
  congr 1
  ring

theorem upstream_bridge_energy (s : ℝ) (hs : 0<s) (Y : Fin 8 → Point) :
    E s Y = squaredEnergy (s/2) Y ∧ E s Y = SquareAntiprismVerification.E s Y := by
  have h := squaredEnergy_eq_upstream (s/2) Y
  have he : 2*(s/2)=s := by ring
  rw [he] at h
  exact ⟨(Blueprint.positive_energy_bridge s hs Y).trans h.symm,
    Blueprint.positive_energy_bridge s hs Y⟩

#print axioms squaredEnergy_eq_upstream
#print axioms upstream_bridge_energy
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_constants.N_angle_cutoff =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem cos_two_pi_fifths : cos (2*Real.pi/5)=(sqrt 5-1)/4 := by
  have hs : sqrt 5^2=(5:ℝ) := Real.sq_sqrt (by norm_num)
  rw [show 2*Real.pi/5=2*(Real.pi/5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith

theorem constants_angle_cutoff (c : ℝ) (hc : 0<c) (hcupper : c<3/10) :
    2*Real.pi/5<arccos c ∧ arccos c<arccos (c/(1+c)) ∧
    arccos (c/(1+c))<Real.pi/2 := by
  have hs : sqrt 5^2=(5:ℝ) := Real.sq_sqrt (by norm_num)
  have hroot : (11:ℝ)/5<sqrt 5 := by nlinarith [Real.sqrt_nonneg (5:ℝ)]
  have hcos : c<cos (2*Real.pi/5) := by rw [cos_two_pi_fifths]; linarith
  have htheta := Real.arccos_lt_arccos (by linarith : -1≤c) hcos (Real.cos_le_one _)
  rw [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at htheta
  have hden : 0<1+c := by linarith
  have hratio : 0<c/(1+c) := div_pos hc hden
  have hrlt : c/(1+c)<c := (div_lt_iff₀ hden).mpr (by nlinarith [sq_pos_of_pos hc])
  exact ⟨htheta, Real.arccos_lt_arccos (by linarith) hrlt (by linarith),
    Real.arccos_lt_pi_div_two.mpr hratio⟩

theorem equilateral_angle_gt_two_pi_fifths (c : ℝ) (hc : 0<c) (hcupper : c<3/10) :
    2*Real.pi/5<arccos (c/(1+c)) :=
  lt_trans (constants_angle_cutoff c hc hcupper).1 (constants_angle_cutoff c hc hcupper).2.1

#print axioms constants_angle_cutoff
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_FI.N_contact_order.N_ordered_contacts =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Finite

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
  dsimp [aInf] at hAC
  change -1 < -a-(1-a)/√2 ∧ -a-(1-a)/√2 < 2*a-1 ∧ 2*a-1 < 0 ∧
    0 < -a+(1-a)/√2 ∧ -a+(1-a)/√2 < a ∧ a < 1 ∧
    a+(2*a-1)=3*a-1 ∧ a+(2*a-1)<0
  simp only [div_eq_mul_inv, hinv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

#check contact_order_ordered_contacts
#print axioms contact_order_ordered_contacts
end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_order.N_no_opposites =====================
section


noncomputable section
namespace Blueprint.Thomson.Finite

theorem contact_order_no_opposites_indices (a : ℝ) (ha : physical a) (i j : Fin 4) :
    contacts a i ≠ 0 ∧ contacts a i + contacts a j ≠ 0 := by
  obtain ⟨hD, hDB, hB, hC, hCA, hA, hsum, hsumneg⟩ :=
    contact_order_ordered_contacts a ha
  change -1 < -a-(1-a)/√2 at hD
  change -a-(1-a)/√2 < 2*a-1 at hDB
  change 2*a-1 < 0 at hB
  change 0 < -a+(1-a)/√2 at hC
  change -a+(1-a)/√2 < a at hCA
  change a+(2*a-1) < 0 at hsumneg
  fin_cases i <;> fin_cases j <;> constructor <;> intro he <;>
    norm_num [contacts] at he <;> linarith

theorem contact_order_no_opposites (a x y : ℝ) (ha : physical a)
    (hx : x ∈ Set.range (contacts a)) (hy : y ∈ Set.range (contacts a)) :
    x ≠ 0 ∧ x+y ≠ 0 := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact contact_order_no_opposites_indices a ha i j



end Blueprint.Thomson.Finite
end
end

-- ===================== AllS.Units.N_FI.N_contact_order.N_orbit_table =====================
section


namespace Blueprint.Thomson.Finite

/-- AAB, ACC, ADD, ACD, BCD in the fixed A,B,C,D label order. -/
def contactRepresentative : Fin 5 → Fin 3 → Fin 4 :=
  ![![0,0,1], ![0,2,2], ![0,3,3], ![0,2,3], ![1,2,3]]

def contactLabelOrbit (r : Fin 5) : Finset (Fin 3 → Fin 4) :=
  Finset.univ.image (fun (σ : Equiv.Perm (Fin 3)) i => contactRepresentative r (σ i))

def contactOrbitSize : Fin 5 → ℕ := ![3,3,3,6,6]











noncomputable section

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








































end
end Blueprint.Thomson.Finite

end

-- ===================== AllS.Units.N_GI.N_nearest_chart.N_positive_roots =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def chordSquare (Y : Fin 8 → Point) : ℝ := ∑ i, ‖Y i-packingReference i‖^2

theorem chordSquare_nonneg (Y : Fin 8 → Point) : 0 ≤ chordSquare Y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem chordSquare_term_le (Y : Fin 8 → Point) (i : Fin 8) :
    ‖Y i-packingReference i‖^2 ≤ chordSquare Y :=
  Finset.single_le_sum (fun j _ => sq_nonneg ‖Y j-packingReference j‖) (Finset.mem_univ i)

theorem nearest_chart_positive_roots (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖=1)
    (hsmall : chordSquare Y < 1) :
    ∀ i, 0 < inner ℝ (packingReference i) (Y i) ∧ orthographicChart (inverseCoordinates Y) i=Y i := by
  intro i
  have hnorm := norm_sub_sq_real (Y i) (packingReference i)
  rw [hY i,packingReference_norm i] at hnorm
  have ht := chordSquare_term_le Y i
  have hs : 0 < inner ℝ (Y i) (packingReference i) := by nlinarith
  refine ⟨by rw [real_inner_comm]; exact hs,?_⟩
  change SquareAntiprismVerification.sphereChart (packingReference i) (tangentVector (inverseCoordinates Y) i)=Y i
  rw [inverseCoordinates_tangent]
  exact SquareAntiprismVerification.sphereChart_inverse _ _ (packingReference_norm i) (hY i) hs.le

#check nearest_chart_positive_roots
#print axioms nearest_chart_positive_roots
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_nearest_chart.N_norm_comparison =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem inverseCoordinates_norm_identity (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖=1) :
    ‖inverseCoordinates Y‖^2=chordSquare Y-(∑ i, (‖Y i-packingReference i‖^2)^2)/4 := by
  have ht (i : Fin 8) : ‖tangentVector (inverseCoordinates Y) i‖^2=
      ‖Y i-packingReference i‖^2-(‖Y i-packingReference i‖^2)^2/4 := by
    have hT := SquareAntiprismVerification.inverseSphereChart_norm_sq
      (packingReference i) (Y i) (packingReference_norm i) (hY i)
    rw [← inverseCoordinates_tangent] at hT
    have hN := norm_sub_sq_real (Y i) (packingReference i)
    rw [hY i,packingReference_norm i] at hN
    linear_combination hT+((‖Y i-packingReference i‖^2-2-2*inner ℝ (Y i) (packingReference i))/4)*hN
  rw [← tangentVector_sum_norm_sq]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib,Finset.sum_div]
  rfl

theorem nearest_chart_norm_comparison (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖=1) :
    chordSquare Y-(chordSquare Y)^2/4 ≤ ‖inverseCoordinates Y‖^2 ∧
      ‖inverseCoordinates Y‖^2 ≤ chordSquare Y := by
  have he := inverseCoordinates_norm_identity Y hY
  have hn : 0 ≤ ∑ i : Fin 8, (‖Y i-packingReference i‖^2)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : (∑ i : Fin 8, (‖Y i-packingReference i‖^2)^2) ≤ (chordSquare Y)^2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => sq_nonneg ‖Y i-packingReference i‖)
  constructor <;> linarith

#check nearest_chart_norm_comparison
#print axioms nearest_chart_norm_comparison
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_boundary_basis.N_rational_algebra =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def boundaryZ : ℝ := 1+√2/4
def boundaryM : ℝ := 2+9*√2/4
def boundaryT : ℝ := 1+√2/2

theorem boundary_field_identities :
    boundaryZ*packingRadius^2=1 ∧
    boundaryM*(packingZHeight^2*packingRadius^2)=1 ∧
    boundaryT*packingRadius^2=1+packingZHeight^2 ∧
    (1+2*√2)*packingZHeight^2=1 := by
  obtain ⟨_,_,hH,hR⟩ := packing_parameters
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  rw [hH,hR]
  dsimp [boundaryZ,boundaryM,boundaryT,packingHeight]
  constructor
  · nlinarith [hs]
  constructor
  · ring_nf
    have h3 : (√(2:ℝ))^3=2*√2 := by
      calc
        _ = (√(2:ℝ))^2*√2 := by ring
        _ = _ := by rw [hs]
    rw [h3,hs]
    ring
  constructor <;> nlinarith [hs]























#print axioms boundary_field_identities
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_contact_taylor.N_quadratic_remainder =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem contact_delta_remainder_formula (q : TangentCoordinates) (hq : ‖q‖ ≤ 3/10)
    (i j : Fin 8) (hc : inner ℝ (packingReference i) (packingReference j)=packingHeight) :
    contactDelta q i j-contactLinear q i j=
      2*packingHeight*(1-chartRoot q i*chartRoot q j)-2*inner ℝ (tangentVector q i) (tangentVector q j)+
      2*(1-chartRoot q i)*inner ℝ (packingReference i) (tangentVector q j)+
      2*(1-chartRoot q j)*inner ℝ (packingReference j) (tangentVector q i) := by
  have hq1 : ‖q‖ < 1 := by linarith
  have he := contact_taylor_exact_expansion q hq i j hc
  dsimp [contactQuadratic,contactRemainder] at he
  linear_combination he+packingHeight*(chartRoot_sq q hq1 i)+packingHeight*(chartRoot_sq q hq1 j)

theorem contact_quadratic_gamma_bound (q : TangentCoordinates) (hq : ‖q‖ ≤ 3/10)
    (i j : Fin 8) (hc : inner ℝ (packingReference i) (packingReference j)=packingHeight) :
    |contactDelta q i j-contactLinear q i j| ≤
      contactGamma ‖q‖*(‖tangentVector q i‖^2+‖tangentVector q j‖^2) := by
  have hq1 : ‖q‖ < 1 := by linarith
  have ha : 0 ≤ packingHeight := by linarith [contact_packing_bounds.1]
  have hroot := chartRoot_product_loss q hq1 i j
  have hcross := contact_cross_sum_bound q hq1 i j hc
  have hdot := abs_real_inner_le_norm (tangentVector q i) (tangentVector q j)
  have hdot2 : |2*inner ℝ (tangentVector q i) (tangentVector q j)| ≤
      ‖tangentVector q i‖^2+‖tangentVector q j‖^2 := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    nlinarith [sq_nonneg (‖tangentVector q i‖-‖tangentVector q j‖)]
  have hr := mul_le_mul_of_nonneg_left hroot.2 (show 0 ≤ 2*packingHeight by positivity)
  have ht : |contactDelta q i j-contactLinear q i j| ≤
      2*packingHeight*(1-chartRoot q i*chartRoot q j)+
      |2*inner ℝ (tangentVector q i) (tangentVector q j)|+
      |2*(1-chartRoot q i)*inner ℝ (packingReference i) (tangentVector q j)|+
      |2*(1-chartRoot q j)*inner ℝ (packingReference j) (tangentVector q i)| := by
    rw [contact_delta_remainder_formula q hq i j hc]
    have hab := abs_add_le (2*packingHeight*(1-chartRoot q i*chartRoot q j))
      (-(2*inner ℝ (tangentVector q i) (tangentVector q j)))
    simp only [abs_neg,← sub_eq_add_neg] at hab
    rw [abs_of_nonneg (mul_nonneg (by positivity) hroot.1 : 0 ≤ 2*packingHeight*(1-chartRoot q i*chartRoot q j))] at hab
    have habc := abs_add_le
      (2*packingHeight*(1-chartRoot q i*chartRoot q j)-2*inner ℝ (tangentVector q i) (tangentVector q j))
      (2*(1-chartRoot q i)*inner ℝ (packingReference i) (tangentVector q j))
    have habcd := abs_add_le
      (2*packingHeight*(1-chartRoot q i*chartRoot q j)-2*inner ℝ (tangentVector q i) (tangentVector q j)+
        2*(1-chartRoot q i)*inner ℝ (packingReference i) (tangentVector q j))
      (2*(1-chartRoot q j)*inner ℝ (packingReference j) (tangentVector q i))
    linarith
  calc
    _ ≤ 2*packingHeight*((‖tangentVector q i‖^2+‖tangentVector q j‖^2)/(1+√(1-‖q‖^2)))+
        (‖tangentVector q i‖^2+‖tangentVector q j‖^2)+
        √(2*(1-packingHeight^2))*‖q‖/(1+√(1-‖q‖^2))*
          (‖tangentVector q i‖^2+‖tangentVector q j‖^2) := by linarith
    _ = _ := by dsimp [contactGamma]; ring

theorem contact_taylor_quadratic_remainder (q : TangentCoordinates) (hq : ‖q‖ ≤ 3/10)
    (i j : Fin 8) (hc : inner ℝ (packingReference i) (packingReference j)=packingHeight) :
    |contactDelta q i j-contactLinear q i j| ≤
      (3/2)*(‖tangentVector q i‖^2+‖tangentVector q j‖^2) ∧
    (3/2)*(‖tangentVector q i‖^2+‖tangentVector q j‖^2) ≤ (3/2)*‖q‖^2 := by
  have he := contact_quadratic_gamma_bound q hq i j hc
  have hgamma := (contact_scalar_bounds ‖q‖ (norm_nonneg _) hq).2
  have hn : 0 ≤ ‖tangentVector q i‖^2+‖tangentVector q j‖^2 := by positivity
  have hp := tangentVector_pair_norm_sq q i j (contact_distinct i j hc)
  constructor
  · exact he.trans (mul_le_mul_of_nonneg_right hgamma.le hn)
  · linarith

#check contact_taylor_quadratic_remainder
#print axioms contact_taylor_quadratic_remainder
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_upstream_bridge.N_congruence =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem target_congruent_symm {Y Z : Fin 8 → Point} (h : Thomson.Congruent Y Z) :
    Thomson.Congruent Z Y := by
  obtain ⟨U, σ, h⟩ := h
  refine ⟨U.symm, σ.symm, ?_⟩
  intro i
  have hi : Y (σ.symm i) = U (Z i) := by simpa using h (σ.symm i)
  simpa using (congrArg U.symm hi).symm

theorem upstream_bridge_congruence (Y Z : Fin 8 → Point) :
    (Thomson.Congruent Y Z ↔ SquareAntiprismVerification.Congruent Z Y) ∧
    (Thomson.Congruent Y Z ↔ SquareAntiprismVerification.Congruent Y Z) := by
  refine ⟨Iff.rfl, ?_⟩
  change Thomson.Congruent Y Z ↔ Thomson.Congruent Z Y
  exact ⟨target_congruent_symm, target_congruent_symm⟩

#print axioms target_congruent_symm
#print axioms upstream_bridge_congruence
end Blueprint.Thomson.Tail.Implementation
end
end
