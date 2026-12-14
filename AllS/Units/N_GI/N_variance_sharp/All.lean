import AllS.Units.N_GI.N_continuous_annulus.All
import AllS.Units.N_GI.N_weighted_two_value.All
import AllS.Units.N_GI.N_contact_taylor.All
import AllS.Units.N_GI.N_disphenoid.All
import AllS.Units.N_GI.N_product_gauge.All
import Lean_Code.All1
import AllS.Units.N_GI.N_matching_delete.All
import AllS.Units.N_FI.N_exclude_six.All
import AllS.Units.N_GI.N_cube_k4_noE.All
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import AllS.Units.N_GI.N_variance_sharp.All1
import AllS.Units.N_GI.N_minimizer_exists.All
import AllS.Units.N_GI.N_variance_sharp.N_physical_data_exact
import AllS.Units.N_GI.N_signed_mean.All4
import AllS.Units.N_GI.N_variance_sharp.N_gram_data_exact
import AllS.Units.N_GI.N_variance_sharp.N_contraction_data_exact

/-! Amalgamation (`tools/pilot/merge.py`) of 40 modules, in this order:
  AllS.Units.N_G.N_cycle_winding
  AllS.Units.N_GI.N_cycle5.N_jensen
  AllS.Units.N_GI.N_cycle5.N_cost_jensen
  AllS.Units.N_GI.N_cycle5.N_factor_bounds
  AllS.Units.N_GI.N_cycle5.N_winding_one
  AllS.Units.N_GI.N_cycle5.N_winding_two
  AllS.Units.N_GI.N_cycle5.N_assemble
  AllS.Units.N_G.N_cycle5
  AllS.Units.N_GI.N_cycle34.N_triangle
  AllS.Units.N_GI.N_cycle34.N_quad_polynomial
  AllS.Units.N_GI.N_cycle34.N_quadrilateral
  AllS.Units.N_GI.N_cycle34.N_assemble
  AllS.Units.N_G.N_cycle34
  AllS.Units.N_GI.N_force_bound.N_flow_energy
  AllS.Units.N_GI.N_force_bound.N_sum_cycle_costs
  AllS.Units.N_GI.N_force_bound.N_endpoint_monotone
  AllS.Units.N_GI.N_force_bound.N_endpoint_force
  AllS.Units.N_GI.N_force_bound.N_assemble
  AllS.Units.N_G.N_force_bound
  AllS.Units.N_GI.N_packing_entry.N_minimum_attained
  AllS.Units.N_GI.N_packing_entry.N_force_threshold
  AllS.Units.N_GI.N_packing_entry.N_exclude_small_distance
  AllS.Units.N_G.N_exterior_irreducible
  AllS.Units.N_G.N_cube_endgame
  AllS.Units.N_GI.N_localization.N_gauge_reduction
  AllS.Units.N_GI.N_localization.N_inner_cutoff
  AllS.Units.N_GI.N_localization.N_chord_from_product
  AllS.Units.N_GI.N_localization.N_rational_log_bound
  AllS.Units.N_GI.N_localization.N_from_boundary
  AllS.Units.N_GI.N_tail_range.N_local_bounds
  AllS.Units.N_GI.N_tail_range.N_strict_segment
  AllS.Units.N_GI.N_tail_range.N_conditional_range
  AllS.Units.N_GI.N_tail_range.N_tensor_assembly
  AllS.Units.N_GI.N_variance_sharp.N_projection_physical_bridge
  AllS.Units.N_GI.N_variance_sharp.N_operator_physical_bridge
  AllS.Units.N_GI.N_variance_sharp.N_column_gram_geometry
  AllS.Units.N_GI.N_variance_sharp.N_column_gram_bound
  AllS.Units.N_GI.N_variance_sharp.N_column_dual_bound
  AllS.Units.N_GI.N_variance_sharp.N_column_contraction
  AllS.Units.N_GI.N_variance_sharp.N_cubic_absorbed
-/

-- ===================== AllS.Units.N_G.N_cycle_winding =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail
open Implementation

theorem cycle_winding (Y : Fin 8 → Point) (p m : ℝ)
    (i₀ j₀ : Fin 8) (hY : IsConfiguration Y) (hm : 0 < m) (hmmax : m ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m) (C : FlowCycle)
    (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y)) :
    let u := forceAxis Y i₀ j₀ m
    ∃ q : ℤ, 1 ≤ q ∧ (∑ i,cycleProjectedAngle Y u C i)=2*π*q ∧
    (∀ i, 0 < cycleProjectedAngle Y u C i ∧ cycleProjectedAngle Y u C i < π) ∧
    ((C.size+1=3 ∨ C.size+1=4) → q=1) ∧ (C.size+1=5 → q=1 ∨ q=2) ∧
    (∀ k, C.point k=i₀ → C.point (k+1)=j₀ →
      cycleProjectedAngle Y u C k=2*(forceAngle m/2)) :=
  cycle_winding_assemble Y p m i₀ j₀ hY hm hmmax hd C hC

#check cycle_winding
#print axioms cycle_winding
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_GI.N_cycle5.N_jensen =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem force_convex_tan : ConvexOn ℝ (Set.Ioo (0:ℝ) (π/2)) tan := by
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) (π/2)) : HasDerivAt tan (1/cos x^2) x :=
    Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hx.1],hx.2⟩).ne'
  apply MonotoneOn.convexOn_of_deriv (convex_Ioo (0:ℝ) (π/2))
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (by simpa only [interior_Ioo] using hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    simp only [interior_Ioo] at hx hy
    rw [(hd x hx).deriv,(hd y hy).deriv]
    have hcos := Real.antitoneOn_cos ⟨hx.1.le,by linarith [hx.2,Real.pi_pos]⟩
      ⟨hy.1.le,by linarith [hy.2,Real.pi_pos]⟩ hxy
    have hcy := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hy.1],hy.2⟩
    have hcx := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hx.1],hx.2⟩
    apply (div_le_div_iff₀ (sq_pos_of_pos hcx) (sq_pos_of_pos hcy)).mpr
    nlinarith

theorem force_convex_cot : ConvexOn ℝ (Set.Ioo (0:ℝ) (π/2)) (fun x => (tan x)⁻¹) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : π/2-x ∈ Set.Ioo (0:ℝ) (π/2) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hy' : π/2-y ∈ Set.Ioo (0:ℝ) (π/2) := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have h := force_convex_tan.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have he : a*(π/2-x)+b*(π/2-y)=π/2-(a*x+b*y) := by linear_combination (π/2)*hab
  rw [he,Real.tan_pi_div_two_sub,Real.tan_pi_div_two_sub,Real.tan_pi_div_two_sub] at h
  exact h

theorem force_jensen {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (α : ι → ℝ)
    (hα : ∀ i ∈ S, α i ∈ Set.Ioo (0:ℝ) (π/2)) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioo (0:ℝ) (π/2)) f) :
    (S.card:ℝ)*f ((∑ i ∈ S,α i)/S.card) ≤ ∑ i ∈ S,f (α i) := by
  have hn : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hw : ∑ _i ∈ S,(1:ℝ)/S.card=1 := by simp [hn.ne']
  have h := hf.map_sum_le (t:=S) (w:=fun _ => (1:ℝ)/S.card) (p:=α)
    (fun _ _ => by positivity) hw hα
  simp only [smul_eq_mul,← Finset.mul_sum] at h
  have hdiv : (1/(S.card:ℝ))*(∑ i ∈ S,α i)=(∑ i ∈ S,α i)/S.card := by ring
  rw [hdiv] at h
  have hh := mul_le_mul_of_nonneg_left h hn.le
  have hc : (S.card:ℝ)*((1/(S.card:ℝ))*(∑ i ∈ S,f (α i)))=∑ i ∈ S,f (α i) := by field_simp
  rwa [hc] at hh

#print axioms force_jensen
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle5.N_cost_jensen =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem force_cost_jensen {n : ℕ} (hn : 2 ≤ n) (k₀ : Fin n) (α c : Fin n → ℝ)
    (v K total : ℝ) (f : ℝ → ℝ)
    (hα : ∀ i, α i ∈ Set.Ioo (0:ℝ) π) (ha₀ : α k₀=2*v) (hc₀ : c k₀=1)
    (hsum : ∑ i,α i=total) (hK : 0 ≤ K)
    (hf : ConvexOn ℝ (Set.Ioo (0:ℝ) (π/2)) f)
    (hcost : ∀ i, K*f (α i/2) ≤ c i) :
    1+K*(n-1:ℕ)*f ((total/2-v)/(n-1:ℕ)) ≤ ∑ i,c i := by
  let S := Finset.univ.erase k₀
  have hcard : S.card=n-1 := by simp [S]
  have hS : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have hrem : ∑ i ∈ S,α i/2=total/2-v := by
    have h := Finset.sum_erase_add (Finset.univ (α:=Fin n)) (fun i => α i/2) (Finset.mem_univ k₀)
    simp only [← Finset.sum_div] at h ⊢
    rw [hsum,ha₀] at h
    dsimp [S]
    linarith
  have hJ := force_jensen S hS (fun i => α i/2)
    (fun i _ => ⟨by linarith [(hα i).1],by linarith [(hα i).2]⟩) f hf
  rw [hcard,hrem] at hJ
  have hJK := mul_le_mul_of_nonneg_left hJ hK
  have hcostsum : K*(∑ i ∈ S,f (α i/2)) ≤ ∑ i ∈ S,c i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hcost i)
  have hc := Finset.sum_erase_add (Finset.univ (α:=Fin n)) c (Finset.mem_univ k₀)
  rw [hc₀] at hc
  change (∑ i ∈ S,c i)+1=∑ i,c i at hc
  linarith

def cycleNormalizedCost (m : ℝ) (Y : Fin 8 → Point) (u : Point) (C : FlowCycle) : ℝ :=
  ∑ i,normalizedEdgeCost m u Y (C.point i) (C.point (i+1))

theorem positive_cycle_jensen (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (C : FlowCycle) (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y))
    (k₀ : Fin (C.size+1)) (hk₀ : C.point k₀=i₀) (hk₁ : C.point (k₀+1)=j₀)
    (q : ℤ) (hsum : ∑ i,cycleProjectedAngle Y (forceAxis Y i₀ j₀ m) C i=2*π*q) :
    let v := forceAngle m/2
    let u := forceAxis Y i₀ j₀ m
    1+(tan v)⁻¹*(C.size:ℝ)*tan ((π*q-v)/C.size) ≤ cycleNormalizedCost m Y u C ∧
    1+tan v*(C.size:ℝ)*(tan ((π*q-v)/C.size))⁻¹ ≤ cycleNormalizedCost m Y u C := by
  let u := forceAxis Y i₀ j₀ m
  let v := forceAngle m/2
  let α := cycleProjectedAngle Y u C
  let c := fun i => normalizedEdgeCost m u Y (C.point i) (C.point (i+1))
  have he := edge_cost Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin
  have ha (i : Fin (C.size+1)) : α i ∈ Set.Ioo (0:ℝ) π :=
    ⟨(he.1 _ _ (hC i)).2.2.1,(he.1 _ _ (hC i)).2.2.2.1⟩
  have hα₀ : α k₀=2*v := by
    dsimp [α,cycleProjectedAngle,u,v]
    rw [hk₀,hk₁,closest_projection_angle Y hY m i₀ j₀ hd]
    ring
  have hc₀ : c k₀=1 := by dsimp [c]; rw [hk₀,hk₁]; exact he.2.1
  have ht : 0 < tan v := (force_half_angle_ratios m hm hmmax).1
  have hlen := C.length_ge
  have htbound (i : Fin (C.size+1)) : (tan v)⁻¹*tan (α i/2) ≤ c i :=
    (le_max_left _ _).trans (he.1 _ _ (hC i)).2.2.2.2.2.2.2
  have hcbound (i : Fin (C.size+1)) : tan v*(tan (α i/2))⁻¹ ≤ c i :=
    (le_max_right _ _).trans (he.1 _ _ (hC i)).2.2.2.2.2.2.2
  have htJ := force_cost_jensen (by omega : 2 ≤ C.size+1) k₀ α c v (tan v)⁻¹ (2*π*q)
    tan ha hα₀ hc₀ hsum (inv_pos.mpr ht).le force_convex_tan htbound
  have hcJ := force_cost_jensen (by omega : 2 ≤ C.size+1) k₀ α c v (tan v) (2*π*q)
    (fun x => (tan x)⁻¹) ha hα₀ hc₀ hsum ht.le force_convex_cot hcbound
  have hq : 2*π*(q:ℝ)/2=π*q := by ring
  simpa only [Nat.add_sub_cancel,hq,cycleNormalizedCost,c,u,v] using And.intro htJ hcJ

#print axioms positive_cycle_jensen
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle5.N_factor_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem force_v_range (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    0 < forceAngle m/2 ∧ forceAngle m/2 < π/4 := by
  have h0 : 0 < forceAngle m := Real.arccos_pos.mpr (by linarith)
  have h1 : forceAngle m < π/2 := Real.arccos_lt_pi_div_two.mpr (by linarith)
  constructor <;> linarith

theorem force_trig_parameters (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    let v := forceAngle m/2
    0 < cos v ∧ cos v < 1 ∧ 0 < sin (v/2) ∧
    (cos v)^2=1-m/4 ∧ sqrt (1-m/4)=cos v ∧
    sqrt ((1-sqrt (1-m/4))/2)=sin (v/2) := by
  let v := forceAngle m/2
  have hv := force_v_range m hm hmmax
  have hx : 0 < cos v := Real.cos_pos_of_mem_Ioo ⟨by dsimp [v]; linarith [hv.1,Real.pi_pos],by dsimp [v]; linarith [hv.2,Real.pi_pos]⟩
  have hx1 : cos v < 1 := by
    have h := Real.strictAntiOn_cos (show (0:ℝ)∈Set.Icc 0 π by constructor <;> linarith [Real.pi_pos])
      (show v∈Set.Icc 0 π by dsimp [v]; constructor <;> linarith [hv.1,hv.2,Real.pi_pos]) hv.1
    simpa using h
  have hy : 0 < sin (v/2) := Real.sin_pos_of_pos_of_lt_pi (by dsimp [v]; linarith [hv.1])
    (by dsimp [v]; linarith [hv.2,Real.pi_pos])
  have hcos : cos (forceAngle m)=1-m/2 := Real.cos_arccos (by linarith) (by linarith)
  have hx2 : (cos v)^2=1-m/4 := by
    have he : 2*v=forceAngle m := by dsimp [v]; ring
    have h := Real.cos_two_mul v
    rw [he,hcos] at h
    linarith
  have hsx : sqrt (1-m/4)=cos v := by rw [← hx2,Real.sqrt_sq hx.le]
  have hsy : sqrt ((1-sqrt (1-m/4))/2)=sin (v/2) := by
    have h := Real.cos_two_mul' (v/2)
    rw [show 2*(v/2)=v by ring] at h
    have hsq : (1-cos v)/2=sin (v/2)^2 := by nlinarith [Real.sin_sq_add_cos_sq (v/2)]
    rw [hsx,hsq,Real.sqrt_sq hy.le]
  exact ⟨hx,hx1,hy,hx2,hsx,hsy⟩

theorem force_factor_bounds (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    1 < forceFactor m ∧ forceFactor m ≤ 2083/399 ∧ forceFactor m < 16/3 ∧ forceFactor m < 6 := by
  obtain ⟨hx,hx1,hy,hx2,hsx,hsy⟩ := force_trig_parameters m hm hmmax
  have hxlo : 399/500 ≤ cos (forceAngle m/2) := by nlinarith
  have hy2 : sin (forceAngle m/2/2)^2=(1-cos (forceAngle m/2))/2 := by
    have h := Real.cos_two_mul' (forceAngle m/2/2)
    rw [show 2*(forceAngle m/2/2)=forceAngle m/2 by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (forceAngle m/2/2)]
  have hyhi : sin (forceAngle m/2/2) ≤ 8/25 := by nlinarith
  have he : forceFactor m=(4+8*sin (forceAngle m/2/2))/cos (forceAngle m/2)-3 := by
    unfold forceFactor
    rw [hsy,hsx]
  have hl : 1 < forceFactor m := by
    rw [he]
    have hh : 4 < (4+8*sin (forceAngle m/2/2))/cos (forceAngle m/2) := (lt_div_iff₀ hx).mpr (by nlinarith)
    linarith
  have hu : forceFactor m ≤ 2083/399 := by
    rw [he]
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hx).mpr
    nlinarith
  exact ⟨hl,hu,by linarith,by linarith⟩

theorem force_factor_cot_identity (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    1+4*tan (forceAngle m/2)*(tan ((π-forceAngle m/2)/4))⁻¹=forceFactor m := by
  let v := forceAngle m/2
  have hv := force_v_range m hm hmmax
  obtain ⟨hx,hx1,hy,hx2,hsx,hsy⟩ := force_trig_parameters m hm hmmax
  have hw : 0 < cos (v/2) := Real.cos_pos_of_mem_Ioo ⟨by dsimp [v]; linarith [hv.1,Real.pi_pos],by dsimp [v]; linarith [hv.2,Real.pi_pos]⟩
  have hβ : 0 < π/2-v/2 ∧ π/2-v/2 < π := by dsimp [v]; constructor <;> linarith [hv.1,hv.2,Real.pi_pos]
  have hc := (positive_half_angle_products (π/2-v/2) hβ.1 hβ.2).2.2.2.2
  rw [Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub] at hc
  have hb : (π/2-v/2)/2=(π-v)/4 := by ring
  rw [hb] at hc
  have hsin : sin v=2*sin (v/2)*cos (v/2) := by
    simpa only [show 2*(v/2)=v by ring] using Real.sin_two_mul (v/2)
  have hysq : 2*sin (v/2)^2=1-cos v := by
    have h := Real.cos_two_mul' (v/2)
    rw [show 2*(v/2)=v by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (v/2)]
  change 1+4*tan v*(tan ((π-v)/4))⁻¹=forceFactor m
  unfold forceFactor
  rw [hsy,hsx]
  change 1+4*tan v*(tan ((π-v)/4))⁻¹=(4+8*sin (v/2))/cos v-3
  rw [Real.tan_eq_sin_div_cos,hsin]
  apply (eq_sub_iff_add_eq).mpr
  apply (eq_div_iff (show cos v ≠ 0 from hx.ne')).mpr
  field_simp [show cos v ≠ 0 from hx.ne']
  linear_combination 8*sin (v/2)*hc+4*hysq

#print axioms force_factor_bounds
#print axioms force_factor_cot_identity
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle5.N_winding_one =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem cycle5_winding_one (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (C : FlowCycle) (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y))
    (hlen : C.size+1=5) (k₀ : Fin (C.size+1)) (hk₀ : C.point k₀=i₀) (hk₁ : C.point (k₀+1)=j₀)
    (hsum : ∑ i,cycleProjectedAngle Y (forceAxis Y i₀ j₀ m) C i=2*π) :
    let v := forceAngle m/2
    1+4*tan v*(tan ((π-v)/4))⁻¹=forceFactor m ∧
      forceFactor m ≤ cycleNormalizedCost m Y (forceAxis Y i₀ j₀ m) C := by
  have hj := (positive_cycle_jensen Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC
    k₀ hk₀ hk₁ 1 (by simpa using hsum)).2
  have hn : C.size=4 := by omega
  simp only [hn,Nat.cast_ofNat,Int.cast_one,mul_one] at hj
  refine ⟨force_factor_cot_identity m hm hmmax,?_⟩
  rw [← force_factor_cot_identity m hm hmmax]
  nlinarith

#check cycle5_winding_one
#print axioms cycle5_winding_one
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle5.N_winding_two =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem force_cot_lower (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    5/4 < (tan (forceAngle m/2))⁻¹ := by
  let v := forceAngle m/2
  obtain ⟨hx,hx1,hy,hx2,_,_⟩ := force_trig_parameters m hm hmmax
  have hv := force_v_range m hm hmmax
  have hs : 0 < sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 (by dsimp [v]; linarith [hv.2,Real.pi_pos])
  change 5/4 < (tan v)⁻¹
  rw [Real.tan_eq_sin_div_cos,inv_div]
  apply (lt_div_iff₀ hs).mpr
  by_contra hh
  have hb := mul_self_le_mul_self hx.le (le_of_not_gt hh)
  have ht := Real.sin_sq_add_cos_sq v
  change cos v^2=1-m/4 at hx2
  nlinarith

theorem cycle5_winding_two (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (C : FlowCycle) (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y))
    (hlen : C.size+1=5) (k₀ : Fin (C.size+1)) (hk₀ : C.point k₀=i₀) (hk₁ : C.point (k₀+1)=j₀)
    (hsum : ∑ i,cycleProjectedAngle Y (forceAxis Y i₀ j₀ m) C i=2*π*2) :
    let v := forceAngle m/2
    forceFactor m < 6 ∧ 6 < 1+4*(tan v)⁻¹ ∧
      1+4*(tan v)⁻¹ < cycleNormalizedCost m Y (forceAxis Y i₀ j₀ m) C := by
  let v := forceAngle m/2
  have hv := force_v_range m hm hmmax
  have hj := (positive_cycle_jensen Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC
    k₀ hk₀ hk₁ 2 (by simpa using hsum)).1
  have hn : C.size=4 := by omega
  simp only [hn,Nat.cast_ofNat,Int.cast_ofNat] at hj
  have ht : 1 < tan ((π*2-v)/4) := by
    have h := Real.strictMonoOn_tan
      (show π/4 ∈ Set.Ioo (-(π/2)) (π/2) by constructor <;> linarith [Real.pi_pos])
      (show (π*2-v)/4 ∈ Set.Ioo (-(π/2)) (π/2) by dsimp [v]; constructor <;> linarith [Real.pi_pos,hv.1,hv.2])
      (show π/4 < (π*2-v)/4 by dsimp [v]; linarith [Real.pi_pos,hv.2])
    simpa using h
  have hc : 5/4 < (tan v)⁻¹ := force_cot_lower m hm hmmax
  refine ⟨(force_factor_bounds m hm hmmax).2.2.2,by linarith,?_⟩
  change 1+4*(tan v)⁻¹ < _
  change 1+(tan v)⁻¹*4*tan ((π*2-v)/4) ≤ _ at hj
  nlinarith

#check cycle5_winding_two
#print axioms cycle5_winding_two
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle5.N_assemble =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem cycle5_assemble (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (C : FlowCycle) (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y))
    (hlen : C.size+1=5) (hcontains : ∃ k₀, C.point k₀=i₀ ∧ C.point (k₀+1)=j₀) :
    forceFactor m ≤ cycleNormalizedCost m Y (forceAxis Y i₀ j₀ m) C := by
  obtain ⟨k₀,hk₀,hk₁⟩ := hcontains
  obtain ⟨q,hq,hsum,_,_,hcases,_⟩ := cycle_winding Y p m i₀ j₀ hY hm hmmax hd C hC
  rcases hcases hlen with rfl|rfl
  · have hs : ∑ i,cycleProjectedAngle Y (forceAxis Y i₀ j₀ m) C i=2*π := by simpa using hsum
    exact (cycle5_winding_one Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC hlen k₀ hk₀ hk₁ hs).2
  · have hs : ∑ i,cycleProjectedAngle Y (forceAxis Y i₀ j₀ m) C i=2*π*2 := by simpa using hsum
    obtain ⟨hG,h6,hcost⟩ := cycle5_winding_two Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC hlen k₀ hk₀ hk₁ hs
    exact (hG.trans (h6.trans hcost)).le

#check cycle5_assemble
#print axioms cycle5_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_G.N_cycle5 =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem cycle5 (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (C : FlowCycle) (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y))
    (hlen : C.size+1=5) (hcontains : ∃ k₀, C.point k₀=i₀ ∧ C.point (k₀+1)=j₀) :
    forceFactor m ≤ cycleNormalizedCost m Y (forceAxis Y i₀ j₀ m) C :=
  cycle5_assemble Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC hlen hcontains

#check cycle5
#print axioms cycle5
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_GI.N_cycle34.N_triangle =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem force_triangle_bound (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    6 < 1+2*(tan (forceAngle m/2))⁻¹*tan ((π-forceAngle m/2)/2) := by
  let v := forceAngle m/2
  obtain ⟨hx,hx1,hy,hx2,_,_⟩ := force_trig_parameters m hm hmmax
  have hv := force_v_range m hm hmmax
  have hs : 0 < sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 (by dsimp [v]; linarith [hv.2,Real.pi_pos])
  have hxlo : 5/7 < cos v := by change cos v^2=1-m/4 at hx2; nlinarith
  have hhalf := (positive_half_angle_products v hv.1 (by dsimp [v]; linarith [hv.2,Real.pi_pos])).2.2.2.2
  have hh : (tan (v/2))⁻¹=(1+cos v)/sin v := (eq_div_iff hs.ne').mpr hhalf
  have he : 1+2*(tan v)⁻¹*tan ((π-v)/2)=(1+cos v)/(1-cos v) := by
    rw [show (π-v)/2=π/2-v/2 by ring,Real.tan_pi_div_two_sub,hh,Real.tan_eq_sin_div_cos,inv_div]
    apply (eq_div_iff (show 1-cos v ≠ 0 by exact ne_of_gt (by linarith))).mpr
    field_simp [hs.ne']
    have hsq := Real.sin_sq_add_cos_sq v
    linear_combination -2*cos v*hsq
  change 6 < 1+2*(tan v)⁻¹*tan ((π-v)/2)
  rw [he]
  apply (lt_div_iff₀ (show 0 < 1-cos v by linarith)).mpr
  linarith

theorem cycle34_triangle (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (C : FlowCycle) (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y))
    (hlen : C.size+1=3) (hcontains : ∃ k₀, C.point k₀=i₀ ∧ C.point (k₀+1)=j₀) :
    forceFactor m < 6 ∧ 6 < cycleNormalizedCost m Y (forceAxis Y i₀ j₀ m) C := by
  obtain ⟨k₀,hk₀,hk₁⟩ := hcontains
  obtain ⟨q,_,hsum,_,hcases,_,_⟩ := cycle_winding Y p m i₀ j₀ hY hm hmmax hd C hC
  have hq := hcases (Or.inl hlen)
  subst q
  have hj := (positive_cycle_jensen Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC k₀ hk₀ hk₁ 1 hsum).1
  have hn : C.size=2 := by omega
  simp only [hn,Nat.cast_ofNat,Int.cast_one,mul_one] at hj
  exact ⟨(force_factor_bounds m hm hmmax).2.2.2,by nlinarith [force_triangle_bound m hm hmmax]⟩

#check cycle34_triangle
#print axioms cycle34_triangle
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle34.N_quad_polynomial =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem force_cot_sq_lower (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    51/29 ≤ ((tan (forceAngle m/2))⁻¹)^2 := by
  let v := forceAngle m/2
  obtain ⟨hx,hx1,hy,hx2,_,_⟩ := force_trig_parameters m hm hmmax
  have hv := force_v_range m hm hmmax
  have hs : 0 < sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 (by dsimp [v]; linarith [hv.2,Real.pi_pos])
  change 51/29 ≤ ((tan v)⁻¹)^2
  rw [Real.tan_eq_sin_div_cos,inv_div,div_pow]
  apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
  change cos v^2=1-m/4 at hx2
  nlinarith [Real.sin_sq_add_cos_sq v]

theorem force_quad_triple (v : ℝ) (hv0 : 0 < v) (hv1 : v < π/4) :
    let b := tan ((π-v)/3)
    1 < b ∧ b < sqrt 3 ∧ (tan v)⁻¹*b*(3-b^2)=3*b^2-1 := by
  let β := (π-v)/3
  have hβ : π/4 < β ∧ β < π/3 := by dsimp [β]; constructor <;> linarith
  have hb1 : 1 < tan β := by
    have h := Real.strictMonoOn_tan
      (show π/4 ∈ Set.Ioo (-(π/2)) (π/2) by constructor <;> linarith [Real.pi_pos])
      (show β ∈ Set.Ioo (-(π/2)) (π/2) by constructor <;> linarith [Real.pi_pos,hβ.1,hβ.2]) hβ.1
    simpa using h
  have hb3 : tan β < sqrt 3 := by
    have h := Real.strictMonoOn_tan
      (show β ∈ Set.Ioo (-(π/2)) (π/2) by constructor <;> linarith [Real.pi_pos,hβ.1,hβ.2])
      (show π/3 ∈ Set.Ioo (-(π/2)) (π/2) by constructor <;> linarith [Real.pi_pos]) hβ.2
    simpa using h
  have hs : 0 < sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hc : 0 < cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hβ.1],by linarith [Real.pi_pos,hβ.2]⟩
  have hs3 := Real.sin_three_mul β
  have hc3 := Real.cos_three_mul β
  rw [show 3*β=π-v by dsimp [β]; ring,Real.sin_pi_sub] at hs3
  rw [show 3*β=π-v by dsimp [β]; ring,Real.cos_pi_sub] at hc3
  have hsq := Real.sin_sq_add_cos_sq β
  have hsv : sin v=sin β*(3*cos β^2-sin β^2) := by
    linear_combination hs3-3*sin β*hsq
  have hcv : cos v=cos β*(3*sin β^2-cos β^2) := by
    linear_combination -hc3-3*cos β*hsq
  refine ⟨hb1,hb3,?_⟩
  change (tan v)⁻¹*tan β*(3-tan β^2)=3*tan β^2-1
  rw [Real.tan_eq_sin_div_cos,inv_div,Real.tan_eq_sin_div_cos]
  field_simp [hs.ne',hc.ne']
  rw [hsv,hcv]
  ring

theorem cycle34_quad_polynomial (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    let v := forceAngle m/2
    let q := tan ((π-v)/3)^2
    1 < q ∧ q < 3 ∧ 6/5 ≤ q := by
  let v := forceAngle m/2
  let b := tan ((π-v)/3)
  let q := b^2
  have hv := force_v_range m hm hmmax
  obtain ⟨hb1,hb3,hrel⟩ := force_quad_triple v hv.1 hv.2
  have hq1 : 1 < q := by dsimp [q,b]; nlinarith
  have hq3 : q < 3 := by
    have hr := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
    dsimp [q,b]
    nlinarith
  have ht := force_cot_sq_lower m hm hmmax
  have he : ((tan v)⁻¹)^2*q*(3-q)^2=(3*q-1)^2 := by
    have h := congrArg (fun x : ℝ => x^2) hrel
    simpa only [mul_pow,q,b] using h
  have hnonneg : 0 ≤ q*(3-q)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hineq : 845*q*(3-q)^2 ≤ 486*(3*q-1)^2 := by
    have hbnd : (845/486:ℝ) ≤ ((tan v)⁻¹)^2 := le_trans (by norm_num) ht
    have hmul := mul_le_mul_of_nonneg_right hbnd hnonneg
    nlinarith [he]
  have hid : 486*(3*q-1)^2-845*q*(3-q)^2=(5*q-6)*(-169*q^2+1686*q-81) := by ring
  have hpos : 0 < -169*q^2+1686*q-81 := by
    have hh := mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ 3-q by linarith)
    nlinarith
  have hprod : 0 ≤ (5*q-6)*(-169*q^2+1686*q-81) := by rw [← hid]; linarith
  have hfin := nonneg_of_mul_nonneg_left hprod hpos
  refine ⟨hq1,hq3,?_⟩
  change 6/5 ≤ q
  linarith

#check cycle34_quad_polynomial
#print axioms cycle34_quad_polynomial
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle34.N_quadrilateral =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem force_quad_bound (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    16/3 ≤ 1+3*(tan (forceAngle m/2))⁻¹*tan ((π-forceAngle m/2)/3) := by
  let v := forceAngle m/2
  let b := tan ((π-v)/3)
  let q := b^2
  have hv := force_v_range m hm hmmax
  obtain ⟨_,_,hrel⟩ := force_quad_triple v hv.1 hv.2
  obtain ⟨hq1,hq3,hq6⟩ := cycle34_quad_polynomial m hm hmmax
  have hd : 0 < 3-q := by dsimp [q,b,v]; linarith
  have he : 1+3*(tan v)⁻¹*b=8*q/(3-q) := by
    apply (eq_div_iff hd.ne').mpr
    dsimp [q,b]
    linear_combination 3*hrel
  change 16/3 ≤ 1+3*(tan v)⁻¹*b
  rw [he]
  apply (le_div_iff₀ hd).mpr
  change 6/5 ≤ q at hq6
  linarith

theorem cycle34_quadrilateral (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (C : FlowCycle) (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y))
    (hlen : C.size+1=4) (hcontains : ∃ k₀, C.point k₀=i₀ ∧ C.point (k₀+1)=j₀) :
    forceFactor m < 16/3 ∧ 16/3 ≤ cycleNormalizedCost m Y (forceAxis Y i₀ j₀ m) C := by
  obtain ⟨k₀,hk₀,hk₁⟩ := hcontains
  obtain ⟨q,_,hsum,_,hcases,_,_⟩ := cycle_winding Y p m i₀ j₀ hY hm hmmax hd C hC
  have hq := hcases (Or.inr hlen)
  subst q
  have hj := (positive_cycle_jensen Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC k₀ hk₀ hk₁ 1 hsum).1
  have hn : C.size=3 := by omega
  simp only [hn,Nat.cast_ofNat,Int.cast_one,mul_one] at hj
  exact ⟨(force_factor_bounds m hm hmmax).2.2.1,by nlinarith [force_quad_bound m hm hmmax]⟩

#check cycle34_quadrilateral
#print axioms cycle34_quadrilateral
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_cycle34.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem cycle34_assemble (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (C : FlowCycle) (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y))
    (hlen : C.size+1=3 ∨ C.size+1=4) (hcontains : ∃ k₀, C.point k₀=i₀ ∧ C.point (k₀+1)=j₀) :
    forceFactor m < cycleNormalizedCost m Y (forceAxis Y i₀ j₀ m) C := by
  rcases hlen with hlen|hlen
  · obtain ⟨hG,hcost⟩ := cycle34_triangle Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC hlen hcontains
    exact hG.trans hcost
  · obtain ⟨hG,hcost⟩ := cycle34_quadrilateral Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC hlen hcontains
    exact hG.trans_le hcost

#check cycle34_assemble
#print axioms cycle34_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_G.N_cycle34 =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem cycle34 (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (C : FlowCycle) (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y))
    (hlen : C.size+1=3 ∨ C.size+1=4) (hcontains : ∃ k₀, C.point k₀=i₀ ∧ C.point (k₀+1)=j₀) :
    forceFactor m < cycleNormalizedCost m Y (forceAxis Y i₀ j₀ m) C :=
  cycle34_assemble Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC hlen hcontains

#check cycle34
#print axioms cycle34
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_GI.N_force_bound.N_flow_energy =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem directed_pair_sum (g : Fin 8 → Fin 8 → ℝ) (hg : ∀ i,g i i=0) :
    (∑ i,∑ j,g i j)=∑ i,∑ j with i < j,(g i j+g j i) := by
  simp [Fin.sum_univ_succ,Finset.sum_filter,hg]
  ring

theorem forceFlow_mul_cost (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (p m : ℝ) (u : Point) (i j : Fin 8) (hij : i ≠ j) :
    forceFlow p u Y i j*normalizedEdgeCost m u Y i j=
    if 0 < orientedArea u Y i j then
      (sin (forceAngle m)/m)*(squaredDistance Y i j)^(-p) else 0 := by
  have hd : 0 < squaredDistance Y i j := setup_positive_distance Y hY i j hij
  by_cases ha : 0 < orientedArea u Y i j
  · rw [if_pos ha,forceFlow,normalizedEdgeCost,max_eq_left ha.le]
    have he : (squaredDistance Y i j)^(-p-1)*squaredDistance Y i j=(squaredDistance Y i j)^(-p) := by
      calc
        _ = (squaredDistance Y i j)^(-p-1)*(squaredDistance Y i j)^(1:ℝ) := by rw [Real.rpow_one]
        _ = (squaredDistance Y i j)^((-p-1)+1) := (Real.rpow_add hd _ _).symm
        _ = _ := by congr 1; ring
    calc
      _ = (sin (forceAngle m)/m)*((squaredDistance Y i j)^(-p-1)*squaredDistance Y i j) := by field_simp
      _ = _ := by rw [he]
  · simp [forceFlow,max_eq_right (le_of_not_gt ha),ha]

theorem forceFlow_total_cost_le (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (p m : ℝ) (u : Point) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    (∑ i,∑ j,forceFlow p u Y i j*normalizedEdgeCost m u Y i j) ≤
      (sin (forceAngle m)/m)*squaredEnergy p Y := by
  have hθ0 : 0 < forceAngle m := by have hv := force_v_range m hm hmmax; linarith
  have hθπ : forceAngle m < π := by have hv := force_v_range m hm hmmax; linarith [Real.pi_pos]
  have hscale : 0 ≤ sin (forceAngle m)/m := (div_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ) hm).le
  rw [directed_pair_sum _ (by intro i; simp)]
  unfold squaredEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
  rw [forceFlow_mul_cost Y hY p m u i j hij,forceFlow_mul_cost Y hY p m u j i hij.symm,
    orientedArea_swap u Y i j,squaredDistance_symm Y j i]
  have hnonneg : 0 ≤ (sin (forceAngle m)/m)*(squaredDistance Y i j)^(-p) :=
    mul_nonneg hscale (Real.rpow_nonneg (squaredDistance_nonneg Y i j) _)
  split_ifs <;> linarith

theorem FlowCycle.unitFlow_weighted_sum (C : FlowCycle) (c : Fin 8 → Fin 8 → ℝ) :
    (∑ i,∑ j,C.unitFlow i j*c i j)=∑ k,c (C.point k) (C.point (k+1)) := by
  classical
  simp_rw [C.unitFlow_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [ite_mul,one_mul,zero_mul]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem list_flow_cost_sum (L : List (ℝ × FlowCycle)) (c : Fin 8 → Fin 8 → ℝ) :
    (∑ i,∑ j,(L.map (fun b => b.1*b.2.unitFlow i j)).sum*c i j)=
      (L.map (fun b => b.1*(∑ k,c (b.2.point k) (b.2.point (k+1))))).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ih]
    congr 1
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [b.2.unitFlow_weighted_sum]

#print axioms forceFlow_total_cost_le
#print axioms list_flow_cost_sum
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_force_bound.N_sum_cycle_costs =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail.Implementation

theorem positive_cycle_cost_lower (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j)
    (C : FlowCycle) (hC : C.Positive (forceFlow p (forceAxis Y i₀ j₀ m) Y)) :
    forceFactor m*C.unitFlow i₀ j₀ ≤ cycleNormalizedCost m Y (forceAxis Y i₀ j₀ m) C := by
  classical
  have he := edge_cost Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin
  have hbase : (C.size+1:ℕ) ≤ cycleNormalizedCost m Y (forceAxis Y i₀ j₀ m) C := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (he.1 _ _ (hC k)).2.2.2.2.2.2.1)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,cycleNormalizedCost] using h
  by_cases hcontains : ∃ k₀, C.point k₀=i₀ ∧ C.point (k₀+1)=j₀
  · rw [FlowCycle.unitFlow,if_pos hcontains,mul_one]
    by_cases hsmall : C.size+1=3 ∨ C.size+1=4
    · exact (cycle34 Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC hsmall hcontains).le
    by_cases hfive : C.size+1=5
    · exact cycle5 Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin C hC hfive hcontains
    have hlen : 6 ≤ C.size+1 := by have h := C.length_ge; omega
    have hlenR : (6:ℝ) ≤ (C.size+1:ℕ) := by exact_mod_cast hlen
    exact (force_factor_bounds m hm hmmax).2.2.2.le.trans (hlenR.trans hbase)
  · rw [FlowCycle.unitFlow,if_neg hcontains,mul_zero]
    exact le_trans (by positivity) hbase

theorem force_bound_sum_cycle_costs (Y : Fin 8 → Point) (p m : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 0 < p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmmax : m ≤ 29/20) (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j) :
    forceFactor m*m^(-p) ≤ squaredEnergy p Y := by
  let u := forceAxis Y i₀ j₀ m
  let f := forceFlow p u Y
  let c := normalizedEdgeCost m u Y
  obtain ⟨hf,hclosest,_⟩ := stationary_flow Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin
  obtain ⟨L,hL,hrecon⟩ := cycle_decomposition f hf
  have hbound : (L.map (fun b => forceFactor m*(b.1*b.2.unitFlow i₀ j₀))).sum ≤
      (L.map (fun b => b.1*cycleNormalizedCost m Y u b.2)).sum := by
    clear hrecon
    induction L with
    | nil => simp
    | cons b L ih =>
      simp only [List.map_cons,List.sum_cons]
      have hb := hL b (by simp)
      have hcost := positive_cycle_cost_lower Y p m i₀ j₀ hY hp hstat hne hm hmmax hd hmin b.2 hb.2
      have hbnd : forceFactor m*(b.1*b.2.unitFlow i₀ j₀) ≤ b.1*cycleNormalizedCost m Y u b.2 := by
        nlinarith [mul_le_mul_of_nonneg_left hcost hb.1.le]
      exact add_le_add hbnd (ih (fun a ha => hL a (by simp [ha])))
  have hleft : (L.map (fun b => forceFactor m*(b.1*b.2.unitFlow i₀ j₀))).sum=forceFactor m*f i₀ j₀ := by
    rw [hrecon i₀ j₀]
    clear hL hrecon hbound
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]
  have hright : (L.map (fun b => b.1*cycleNormalizedCost m Y u b.2)).sum=
      ∑ i,∑ j,f i j*c i j := by
    simp_rw [hrecon]
    exact (list_flow_cost_sum L c).symm
  rw [hleft,hright] at hbound
  have henergy := forceFlow_total_cost_le Y hY p m u hm hmmax
  have h := hbound.trans henergy
  have hs : 0 < sin (forceAngle m) := (forceAxis_spec Y hY m hm hmmax i₀ j₀ hd).2.1
  have hscale : 0 < sin (forceAngle m)/m := div_pos hs hm
  have he : forceFactor m*f i₀ j₀=(sin (forceAngle m)/m)*(forceFactor m*m^(-p)) := by
    change forceFactor m*forceFlow p (forceAxis Y i₀ j₀ m) Y i₀ j₀=_
    rw [hclosest]
    have hpow : m^(-p-1)=m^(-p)/m := by rw [Real.rpow_sub hm,Real.rpow_one]
    rw [hpow]
    ring
  rw [he] at h
  exact (mul_le_mul_iff_right₀ hscale).mp h

#check force_bound_sum_cycle_costs
#print axioms force_bound_sum_cycle_costs
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_force_bound.N_endpoint_monotone =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def forceX (m : ℝ) : ℝ := sqrt (1-m/4)
def forceY (m : ℝ) : ℝ := sqrt ((1-forceX m)/2)
def forceFactorDeriv (m : ℝ) : ℝ :=
  1/(4*(forceX m)^2*forceY m)+(1+2*forceY m)/(2*(forceX m)^3)

theorem force_radical_parameters (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    0 < forceX m ∧ forceX m < 1 ∧ 0 < forceY m ∧ forceY m ≤ 8/25 ∧
    forceX m=1-2*(forceY m)^2 ∧ m=4*(1-(forceX m)^2) := by
  obtain ⟨hx,hx1,hy,hx2,hsx,hsy⟩ := force_trig_parameters m hm hmmax
  have hy2 : (forceY m)^2=(1-forceX m)/2 := Real.sq_sqrt (by dsimp [forceX]; rw [hsx]; linarith)
  have hxx : 399/500 ≤ forceX m := by dsimp [forceX]; rw [hsx]; nlinarith
  have hyy : forceY m ≤ 8/25 := by
    have hn : 0 ≤ forceY m := Real.sqrt_nonneg _
    nlinarith
  refine ⟨by simpa [forceX,hsx] using hx,by simpa [forceX,hsx] using hx1,
    by simpa [forceY,forceX,hsy] using hy,hyy,by linarith,?_⟩
  dsimp [forceX]
  rw [hsx]
  linarith

theorem forceFactor_hasDerivAt (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    HasDerivAt forceFactor (forceFactorDeriv m) m := by
  obtain ⟨hx,hx1,hy,_,_,_⟩ := force_radical_parameters m hm hmmax
  have hdx : HasDerivAt forceX (-1/(8*forceX m)) m := by
    have h := (((hasDerivAt_id m).div_const 4).const_sub 1).sqrt
      (show 1-m/4 ≠ 0 by linarith)
    convert! h using 1
    dsimp [forceX]
    ring
  have hdy : HasDerivAt forceY (1/(32*forceX m*forceY m)) m := by
    have h := ((hdx.const_sub 1).div_const 2).sqrt (show (1-forceX m)/2 ≠ 0 by linarith)
    convert! h using 1
    dsimp [forceY]
    field_simp
    ring
  have h := (((hdy.const_mul 8).const_add 4).div hdx hx.ne').sub_const 3
  convert! h using 1
  dsimp [forceFactorDeriv]
  field_simp
  ring

/-- Exact polynomial form of the logarithmic-derivative estimate. -/
theorem force_derivative_polynomial_pos (y : ℝ) (hy : 0 < y) (hymax : y ≤ 8/25) :
    0 < 3+16*y-10*y^2-104*y^3-44*y^4+112*y^5+72*y^6 := by
  have h2 : y^2 ≤ (8/25)*y := by nlinarith
  have h3 : y^3 ≤ (64/625)*y := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hymax 2) hy.le
    nlinarith
  have h4 : y^4 ≤ (512/15625)*y := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hymax 3) hy.le
    nlinarith
  nlinarith [pow_nonneg hy.le 5,pow_nonneg hy.le 6]

theorem forceFactor_derivative_bound (m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    m*forceFactorDeriv m < (3/2)*forceFactor m := by
  let x := forceX m
  let y := forceY m
  obtain ⟨hx,hx1,hy,hymax,hxy,hmx⟩ := force_radical_parameters m hm hmmax
  have hg : forceFactor m=(4+8*y)/x-3 := rfl
  have hD : 0 < 2*x^3*y := by dsimp [x,y]; positivity
  have hid : 3*x^2*y*(4+8*y-3*x)-m*(x/2+y+2*y^2)=
      y*(3+16*y-10*y^2-104*y^3-44*y^4+112*y^5+72*y^6) := by
    change x=1-2*y^2 at hxy
    change m=4*(1-x^2) at hmx
    rw [hmx,hxy]
    ring
  have hp : 0 < 3*x^2*y*(4+8*y-3*x)-m*(x/2+y+2*y^2) := by
    rw [hid]
    exact mul_pos hy (force_derivative_polynomial_pos y hy hymax)
  apply (mul_lt_mul_iff_left₀ hD).mp
  have heL : m*forceFactorDeriv m*(2*x^3*y)=m*(x/2+y+2*y^2) := by
    dsimp [forceFactorDeriv]
    change m*(1/(4*x^2*y)+(1+2*y)/(2*x^3))*(2*x^3*y)=_
    field_simp [show x ≠ 0 from hx.ne',show y ≠ 0 from hy.ne']
    ring
  have heR : ((3/2)*forceFactor m)*(2*x^3*y)=3*x^2*y*(4+8*y-3*x) := by
    rw [hg]
    field_simp [show x ≠ 0 from hx.ne'] <;> ring
  rw [heL,heR]
  linarith

theorem forceEnergy_hasDerivAt (p m : ℝ) (hm : 0 < m) (hmmax : m ≤ 29/20) :
    HasDerivAt (fun x => forceFactor x*x^(-p))
      (m^(-p-1)*(m*forceFactorDeriv m-p*forceFactor m)) m := by
  have h := (forceFactor_hasDerivAt m hm hmmax).mul
    (Real.hasDerivAt_rpow_const (x:=m) (p:= -p) (Or.inl hm.ne'))
  convert! h using 1
  have he : m^(-p)=m^(-p-1)*m := by
    calc
      _ = m^((-p-1)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hm,Real.rpow_one]
  rw [he]
  ring

theorem force_bound_endpoint_monotone (p : ℝ) (hp : 3/2 ≤ p) :
    StrictAntiOn (fun x : ℝ => forceFactor x*x^(-p)) (Set.Ioc 0 (29/20)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc (0:ℝ) (29/20))
  · intro x hx
    exact (forceEnergy_hasDerivAt p x hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioc (0:ℝ) (29/20) := interior_subset hx
    rw [(forceEnergy_hasDerivAt p x hx'.1 hx'.2).deriv]
    have h := forceFactor_derivative_bound x hx'.1 hx'.2
    have hG : 0 < forceFactor x := lt_trans (by norm_num) (force_factor_bounds x hx'.1 hx'.2).1
    have hneg : x*forceFactorDeriv x-p*forceFactor x < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx'.1 _) hneg

#check force_bound_endpoint_monotone
#print axioms force_bound_endpoint_monotone
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_force_bound.N_endpoint_force =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem force_bound_endpoint_force (Y : Fin 8 → Point) (p m m₀ : ℝ) (i₀ j₀ : Fin 8)
    (hY : IsConfiguration Y) (hp : 3/2 ≤ p) (hstat : Stationary p Y) (hne : i₀ ≠ j₀)
    (hm : 0 < m) (hmm₀ : m ≤ m₀) (hm₀max : m₀ ≤ 29/20)
    (hd : squaredDistance Y i₀ j₀=m)
    (hmin : ∀ i j, i ≠ j → m ≤ squaredDistance Y i j) :
    forceFactor m₀*m₀^(-p) ≤ squaredEnergy p Y := by
  have hmm : m ≤ 29/20 := hmm₀.trans hm₀max
  have hmono := (force_bound_endpoint_monotone p hp).antitoneOn
    (show m ∈ Set.Ioc (0:ℝ) (29/20) from ⟨hm,hmm⟩)
    (show m₀ ∈ Set.Ioc (0:ℝ) (29/20) from ⟨hm.trans_le hmm₀,hm₀max⟩) hmm₀
  exact hmono.trans (force_bound_sum_cycle_costs Y p m i₀ j₀ hY (by linarith)
    hstat hne hm hmm hd hmin)

#check force_bound_endpoint_force
#print axioms force_bound_endpoint_force
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_force_bound.N_assemble =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem force_bound_assemble : ForceSpec ∧ ForceEndpointSpec := by
  constructor
  · intro p m Y hY hp hstat hm hmmax hmin hattain
    obtain ⟨i,j,hij,hd⟩ := hattain
    exact force_bound_sum_cycle_costs Y p m i j hY hp hstat hij hm hmmax hd hmin
  · intro p m m₀ Y hY hp hstat hm hmm₀ hm₀max hmin hattain
    obtain ⟨i,j,hij,hd⟩ := hattain
    exact force_bound_endpoint_force Y p m m₀ i j hY hp hstat hij hm hmm₀ hm₀max hd hmin

#check force_bound_assemble
#print axioms force_bound_assemble
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_G.N_force_bound =====================
section


namespace Blueprint.Thomson.Tail

theorem force_bound : ForceSpec ∧ ForceEndpointSpec := Implementation.force_bound_assemble

#check force_bound
#print axioms force_bound
end Blueprint.Thomson.Tail

end

-- ===================== AllS.Units.N_GI.N_packing_entry.N_minimum_attained =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def entryDistance : ℝ := tau-33/1000

theorem entryDistance_bounds : 0<entryDistance ∧ entryDistance<29/20 := by
  obtain ⟨_,_,hl,hu,_,_,_,_⟩ := tail_geometric_constants
  dsimp [entryDistance]
  constructor <;> linarith

theorem packing_entry_minimum_attained (Y : Fin 8→Point) (hY : IsConfiguration Y) :
    ∃ m : ℝ, 0< m ∧ (∀ i j : Fin 8, i≠j → m≤ squaredDistance Y i j) ∧
      (∃ i j : Fin 8, i≠j ∧ squaredDistance Y i j=m) ∧ 0<entryDistance ∧ entryDistance<29/20 := by
  obtain ⟨ij,hij,hm⟩ := Finset.exists_min_image unorderedPairs
    (fun ij=>squaredDistance Y ij.1 ij.2) (show unorderedPairs.Nonempty from ⟨(0,1),by decide⟩)
  have hne : ij.1≠ij.2 := ne_of_lt ((mem_unorderedPairs _ _).mp hij)
  refine ⟨squaredDistance Y ij.1 ij.2,setup_positive_distance Y hY _ _ hne,?_,⟨ij.1,ij.2,hne,rfl⟩,entryDistance_bounds⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact hm (i,j) ((mem_unorderedPairs _ _).mpr hij)
  · rw [squaredDistance_symm Y i j]
    exact hm (j,i) ((mem_unorderedPairs _ _).mpr hij)

#print axioms packing_entry_minimum_attained
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_packing_entry.N_force_threshold =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem forceFactor_entry_lower : (6469:ℝ)/1250<forceFactor entryDistance := by
  obtain ⟨hm0,hmU⟩ := entryDistance_bounds
  have hs0 : 0<√(1-entryDistance/4) := Real.sqrt_pos.mpr (by linarith)
  have hs : (√(1-entryDistance/4))^2=1-entryDistance/4 := Real.sq_sqrt (by linarith)
  have ht := tail_geometric_constants.2.2.1
  have hx : √(1-entryDistance/4)<799283/10^6 := by
    have hrel : entryDistance=tau-33/1000 := rfl
    nlinarith [Real.sqrt_nonneg (1-entryDistance/4)]
  have hy0 : 0≤(1-√(1-entryDistance/4))/2 := by linarith
  have hy := Real.sq_sqrt hy0
  have hyl : (31679:ℝ)/100000<√((1-√(1-entryDistance/4))/2) := by
    nlinarith [Real.sqrt_nonneg ((1-√(1-entryDistance/4))/2)]
  have hnum : (4:ℝ)+8*(31679/100000)<4+8*√((1-√(1-entryDistance/4))/2) := by linarith
  have hd := (div_lt_div_of_pos_left (by norm_num : (0:ℝ)<4+8*(31679/100000)) hs0 hx).trans
    (div_lt_div_of_pos_right hnum hs0)
  have hrat : (6469:ℝ)/1250+3<(4+8*(31679/100000))/(799283/10^6) := by norm_num
  dsimp [forceFactor]
  linarith

theorem entry_ratio_lower : 1+(165:ℝ)/7223≤tau/entryDistance := by
  apply (le_div_iff₀ entryDistance_bounds.1).mpr
  have h := tail_geometric_constants.2.2.2.1
  dsimp [entryDistance]
  linarith

theorem entry_rpow_lower (p : ℝ) (hp : (97:ℝ)/2≤p) :
    ((1+(165:ℝ)/7223)^48)*((422113787:ℝ)/417373832)≤(tau/entryDistance)^p := by
  let b : ℝ := 1+165/7223
  have hb : 0<b := by norm_num [b]
  have hs : ((422113787:ℝ)/417373832)≤√b := by
    have h := Real.sq_sqrt hb.le
    have hn := Real.sqrt_nonneg b
    dsimp [b] at h hn
    nlinarith
  have he : b^((97:ℝ)/2)=b^48*√b := by
    rw [show (97:ℝ)/2=(48:ℝ)+(1/2) by norm_num,Real.rpow_add hb,←Real.sqrt_eq_rpow]
    norm_num
  have hpow : b^((97:ℝ)/2)≤(tau/entryDistance)^p :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num [b] : 1≤b) hp).trans
      (Real.rpow_le_rpow hb.le entry_ratio_lower (by linarith : 0≤p))
  rw [he] at hpow
  exact (mul_le_mul_of_nonneg_left hs (pow_nonneg hb.le 48)).trans hpow

theorem force_entry_strict (p : ℝ) (hp : (97:ℝ)/2≤p) :
    (619:ℝ)/40<forceFactor entryDistance*(tau/entryDistance)^p := by
  have hpow := entry_rpow_lower p hp
  have hf := forceFactor_entry_lower
  have hpR : 0<(tau/entryDistance)^p := Real.rpow_pos_of_pos (div_pos tau_pos entryDistance_bounds.1) p
  have hmul := (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤6469/1250)).trans_lt
    (mul_lt_mul_of_pos_right hf hpR)
  have he : (619:ℝ)/40<((6469:ℝ)/1250)*(((1+(165:ℝ)/7223)^48)*((422113787:ℝ)/417373832)) := by norm_num
  exact he.trans hmul

#print axioms force_entry_strict
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_packing_entry.N_exclude_small_distance =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem packing_entry_exclude_small_distance (p : ℝ) (hp : (97:ℝ)/2≤p)
    (Y : Fin 8→Point) (hY : IsConfiguration Y) (hstat : Stationary p Y)
    (henergy : tau^p*squaredEnergy p Y≤ceiling)
    (m : ℝ) (hm : 0< m) (hlower : ∀ i j : Fin 8, i≠j → m≤ squaredDistance Y i j)
    (hatt : ∃ i j : Fin 8, i≠j ∧ squaredDistance Y i j=m) : entryDistance< m := by
  by_contra hnot
  have hsmall : m≤entryDistance := le_of_not_gt hnot
  have hforce := force_bound.2 p m entryDistance Y hY (by linarith) hstat hm hsmall entryDistance_bounds.2.le hlower hatt
  have hE := mul_le_mul_of_nonneg_left hforce (Real.rpow_nonneg tau_pos.le p)
  have he : tau^p*(forceFactor entryDistance*entryDistance^(-p))=forceFactor entryDistance*(tau/entryDistance)^p := by
    have hh : tau^p*entryDistance^(-p)=(tau/entryDistance)^p := by
      rw [Real.rpow_def_of_pos tau_pos,Real.rpow_def_of_pos entryDistance_bounds.1,Real.rpow_def_of_pos (div_pos tau_pos entryDistance_bounds.1),
        ←Real.exp_add,Real.log_div tau_pos.ne' entryDistance_bounds.1.ne']
      congr 1
      ring
    calc
      _ = forceFactor entryDistance*(tau^p*entryDistance^(-p)) := by ring
      _ = _ := by rw [hh]
  rw [he] at hE
  have hbound := hE.trans henergy
  have hstrict := force_entry_strict p hp
  dsimp [ceiling] at hbound
  linarith

theorem stationary_sublevel_separation (p : ℝ) (hp : (97:ℝ)/2≤p)
    (Y : Fin 8→Point) (hY : IsConfiguration Y) (hstat : Stationary p Y)
    (henergy : tau^p*squaredEnergy p Y≤ceiling) :
    ∀ i j : Fin 8, i≠j → entryDistance<squaredDistance Y i j := by
  obtain ⟨m,hm,hlower,hatt,_,_⟩ := packing_entry_minimum_attained Y hY
  have h := packing_entry_exclude_small_distance p hp Y hY hstat henergy m hm hlower hatt
  exact fun i j hij=>h.trans_le (hlower i j hij)

#print axioms packing_entry_exclude_small_distance
#print axioms stationary_sublevel_separation
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_G.N_exterior_irreducible =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem exterior_irreducible (H : (Fin 8 → Point) → ℝ) (η cstar : ℝ)
    (hH : ContinuousOn H packingUnitSet) (hc : cstar<1)
    (hboundary : ¬∃Y,Y∈packingUnitSet ∧ H Y=η ∧ packingMaxInner Y≤cstar)
    (hstart : ∃Y,Y∈packingExterior H η ∧ packingMaxInner Y≤cstar) :
    ∃Y,IsConfiguration Y ∧ H Y<η ∧ 0<packingMaxInner Y ∧ packingMaxInner Y≤cstar ∧
      PackingLocalMinimum Y ∧ PackingIrreducible (packingMaxInner Y) Y ∧
      (packingContacts (packingMaxInner Y) Y).Nonempty := exterior_irreducible_assemble H η cstar hH hc hboundary hstart

#print axioms exterior_irreducible
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_G.N_cube_endgame =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail
open Implementation

theorem cube_endgame (Y : Fin 8 → Point) (hY : IsConfiguration Y)
    (hc : 0<packingMaxInner Y) (hcub : packingMaxInner Y<7/25)
    (hspan : HasSpanningCube (actualContactGraph Y (packingMaxInner Y))) (hmin : PackingLocalMinimum Y) :
    packingMaxInner Y=packingHeight ∧ Congruent Y packingReference :=
  cube_endgame_assemble Y hY hc hcub hspan hmin

#print axioms cube_endgame
end Blueprint.Thomson.Tail
end
end

-- ===================== AllS.Units.N_GI.N_localization.N_gauge_reduction =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem exterior_geometric_localization (H : (Fin 8 → Point) → ℝ) (η : ℝ)
    (hH : ContinuousOn H packingUnitSet)
    (hinv : ∀Y Z,Congruent Y Z → H Y=H Z) (hP : η<H packingReference)
    (hboundary : ¬∃Y,Y∈packingUnitSet ∧ H Y=η ∧ packingMaxInner Y≤packingHeight+33/2000)
    (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1) (hb : packingMaxInner Y≤packingHeight+33/2000) : η<H Y := by
  by_contra hn
  have hex : ∃Z,Z∈packingExterior H η ∧ packingMaxInner Z≤packingHeight+33/2000 :=
    ⟨Y,⟨hY,le_of_not_gt hn⟩,hb⟩
  have hcstar : packingHeight+33/2000<1 := by linarith [constants_algebra.2.2.1]
  obtain ⟨Z,hZ,hHZ,hZp,hZb,hlocal,hirr,hcontacts⟩ :=
    exterior_irreducible H η _ hH hcstar hboundary hex
  have hcub : packingMaxInner Z<7/25 := hZb.trans_lt constants_algebra.2.2.1
  have hspan := spanning_cube Z (packingMaxInner Z) hZ hZp (by linarith) hirr
    ((SquareAntiprismVerification.packingMaxInner_le_iff Z _).mp le_rfl) hcontacts
  have hc := (cube_endgame Z hZ hZp hcub hspan hlocal).2
  have he := hinv Z packingReference hc
  linarith

theorem localization_gauge_above_of_boundary
    (hboundary : ¬∃Y,Y∈packingUnitSet ∧ productGauge Y=239/250 ∧ packingMaxInner Y≤packingHeight+33/2000)
    (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1) (hb : packingMaxInner Y≤packingHeight+33/2000) :
    (239/250:ℝ)<productGauge Y := by
  apply exterior_geometric_localization productGauge (239/250)
    product_gauge_continuous_extrema.1.continuousOn
    (fun Y Z h=>(gauges_congruence_invariant h).1) ?_ hboundary Y hY hb
  have hp : productGauge packingReference=1 :=
    (productGauge_eq_one_iff packingReference packingReference_norm).mpr
      ⟨LinearIsometryEquiv.refl ℝ Point,Equiv.refl _,fun _=>rfl⟩
  rw [hp]
  norm_num

#print axioms exterior_geometric_localization
#print axioms localization_gauge_above_of_boundary
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_localization.N_inner_cutoff =====================
section


noncomputable section
open SquareAntiprismVerification (packingMaxInner packingMaxInner_le_iff)
namespace Blueprint.Thomson.Tail.Implementation

theorem localization_inner_cutoff (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hd : ∀i j,i≠j → tau-gap≤ squaredDistance Y i j) : packingMaxInner Y≤packingHeight+33/2000 := by
  apply (packingMaxInner_le_iff Y _).mpr
  intro i j hij
  have h := hd i j hij
  rw [squaredDistance,norm_sub_sq_real,hY i,hY j] at h
  dsimp [tau,gap] at h
  nlinarith

#print axioms localization_inner_cutoff
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_localization.N_chord_from_product =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem aligned_chord_le_log_product (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hal : IsProductAligned Y) (hp : 0<productGauge Y) : chordSquare Y≤-2*log (productGauge Y) := by
  have hpos := fun i=>(product_slice_positive_factors Y hal hp i).1
  have he : productGauge Y=∏i,productFactor Y i := by
    rw [productGauge_aligned_value Y hal]
    exact Finset.prod_congr rfl (fun i _=>max_eq_left (hpos i).le)
  have hs := Finset.sum_le_sum (s:=Finset.univ)
    (fun i (_ : i∈(Finset.univ:Finset (Fin 8)))=>Real.log_le_sub_one_of_pos (hpos i))
  rw [←Real.log_prod (fun i _=>(hpos i).ne'),←he] at hs
  rw [chordSquare_correlation Y hY]
  change 16-2*(∑i,productFactor Y i)≤-2*log (productGauge Y)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  norm_num at hs
  linarith

theorem localization_chord_from_product (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hp : 0<productGauge Y) :
    ∃(U : Point ≃ₗᵢ[ℝ] Point)(σ : Equiv.Perm (Fin 8)),
      chordSquare (fun i=>U (Y (σ i)))≤-2*log (productGauge Y) ∧
      chordOrbitSquare Y≤chordSquare (fun i=>U (Y (σ i))) := by
  obtain ⟨U,σ,hZ,hal,hg,_⟩ := product_alignment_exists Y hY
  let Z : Fin 8 → Point := fun i=>U (Y (σ i))
  have hpZ : 0<productGauge Z := by rw [hg];exact hp
  refine ⟨U,σ,?_,?_⟩
  · have h := aligned_chord_le_log_product Z hZ hal hpZ
    rwa [hg] at h
  · have hc : Congruent Z Y := ⟨U,σ,fun _=>rfl⟩
    rw [←(gauges_congruence_invariant hc).2]
    exact chordOrbitSquare_le_gaugeChordSquare Z (ContinuousLinearMap.id ℝ Point,Equiv.refl _)
      ⟨fun _=>rfl,Set.mem_univ _⟩

#print axioms localization_chord_from_product
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_localization.N_rational_log_bound =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem product_threshold_log_bound :
    -2*log (239/250:ℝ)≤4032919/44812500 ∧ (4032919/44812500:ℝ)<9/100 := by
  have h := (Blueprint.CAP.elementary_series_log_geometric (11/489) 0 (by norm_num) (by norm_num)).2
  have ha : ((1+(11/489:ℝ))/(1-11/489))=(239/250:ℝ)⁻¹ := by norm_num
  rw [ha,Real.log_inv] at h
  norm_num [Blueprint.CAP.logOddPartial,Finset.sum_range_succ] at h
  constructor
  · linarith
  · norm_num

theorem localization_rational_log_bound (Y : Fin 8 → Point) (hY : ∀i,‖Y i‖=1)
    (hg : (239/250:ℝ)≤productGauge Y) : chordOrbitRadius Y<3/10 := by
  have hp : 0<productGauge Y := lt_of_lt_of_le (by norm_num) hg
  obtain ⟨U,σ,hch,hmin⟩ := localization_chord_from_product Y hY hp
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<239/250) hg
  have hsq := chordOrbitRadius_sq Y hY
  have hconst := product_threshold_log_bound
  have hrad : 0≤chordOrbitRadius Y := Real.sqrt_nonneg _
  nlinarith [hch,hmin,hlog,hsq,hconst.1,hconst.2]

#print axioms product_threshold_log_bound
#print axioms localization_rational_log_bound
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_localization.N_from_boundary =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

theorem gauge_boundary_exclusion_of_spec (hboundary : ProductBoundarySpec) :
    ¬∃Y,Y∈packingUnitSet ∧ productGauge Y=239/250 ∧ packingMaxInner Y≤packingHeight+33/2000 := by
  rintro ⟨Y,hY,hg,hm⟩
  have hb : ∀i j,i≠j → inner ℝ (Y i) (Y j)≤packingHeight+gap/2 := by
    intro i j hij
    have h := (SquareAntiprismVerification.packingMaxInner_le_iff Y _).mp hm i j hij
    dsimp [gap]
    linarith
  obtain ⟨_,_,_,_,_,_,⟨U,σ,hatt,hmax⟩,_⟩ := product_gauge_assemble Y hY
  exact hboundary Y hY hb ⟨U,σ,hatt.symm.trans hg,hmax⟩

theorem localization_from_productBoundarySpec (hboundary : ProductBoundarySpec) : LocalizationSpec := by
  intro Y hY hd
  have hm := localization_inner_cutoff Y hY hd
  have hg := localization_gauge_above_of_boundary (gauge_boundary_exclusion_of_spec hboundary) Y hY hm
  have hr := localization_rational_log_bound Y hY hg.le
  obtain ⟨U,σ,hZ,he,_,_⟩ := chord_alignment_exists Y hY
  refine ⟨U,σ,?_⟩
  change chordSquare (fun i=>U (Y (σ i)))<radius^2
  rw [he,←chordOrbitRadius_sq Y hY]
  have hp : 0≤chordOrbitRadius Y := Real.sqrt_nonneg _
  dsimp [radius]
  nlinarith

theorem localization_from_checked_polynomials (hcap : BoundarySOSInfeasible) : LocalizationSpec :=
  localization_from_productBoundarySpec (productBoundarySpec_of_checked_polynomials hcap)

#print axioms localization_from_productBoundarySpec
#print axioms localization_from_checked_polynomials
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_tail_range.N_local_bounds =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

/-- The three remaining local estimates. This structure is a hypothesis bundle,
not a certificate or an assertion that the estimates have been proved. -/
structure TailLocalBounds : Prop where
  quadratic : ∀ q : TangentCoordinates, q∈rotationSlice → ‖q‖≤3/10 →
    contactNorm (contactCenter (contactQuadraticArray q))≤2*‖q‖^2
  variance : ∀ q : TangentCoordinates, q∈rotationSlice → ‖q‖≤3/10 →
    outerF ‖q‖≤contactNorm (contactCenter (contactDeltaArray q))
  mean : ∀ p : ℝ, (97:ℝ)/2≤p → ∀ q : TangentCoordinates, q∈rotationSlice → ‖q‖≤3/10 →
    balancedMean p q≤p*‖q‖^2/(5*tau)

theorem squaredEnergy_congruent (p : ℝ) {Y Z : Fin 8→Point} (h : Thomson.Congruent Y Z) :
    squaredEnergy p Y=squaredEnergy p Z := by
  rw [squaredEnergy_eq_upstream,squaredEnergy_eq_upstream]
  exact SquareAntiprismVerification.congruent_energy ((Blueprint.congruence_bridge Y Z).mp h)

theorem stationary_orbit_bound_of_boundary (hcap : BoundarySOSInfeasible)
    (p : ℝ) (hp : (97:ℝ)/2≤p) (Y : Fin 8→Point) (hY : IsConfiguration Y)
    (hstat : Stationary p Y) (henergy : tau^p*squaredEnergy p Y≤ceiling) : chordOrbitRadius Y<3/10 := by
  have hsep := stationary_sublevel_separation p hp Y hY hstat henergy
  have hd : ∀ i j : Fin 8,i≠j → tau-gap ≤ squaredDistance Y i j := by
    intro i j hij
    have hh := hsep i j hij
    dsimp [entryDistance,gap] at hh ⊢
    linarith
  obtain ⟨U,σ,hclose⟩ := localization_from_checked_polynomials hcap Y hY.1 hd
  have hmin := chordOrbitSquare_le_gaugeChordSquare Y
    (U.toLinearIsometry.toContinuousLinearMap,σ) ⟨U.norm_map,Set.mem_univ _⟩
  change chordOrbitSquare Y≤∑ i : Fin 8,‖U (Y (σ i))-packingReference i‖^2 at hmin
  have hs := chordOrbitRadius_sq Y hY.1
  have hrad : 0≤chordOrbitRadius Y := Real.sqrt_nonneg _
  dsimp [radius] at hclose
  nlinarith

theorem stationary_chart_of_local_bounds (hcap : BoundarySOSInfeasible) (hb : TailLocalBounds)
    (p : ℝ) (hp : (97:ℝ)/2≤p) (Y : Fin 8→Point) (hY : IsConfiguration Y)
    (hstat : Stationary p Y) (henergy : tau^p*squaredEnergy p Y≤ceiling) :
    ∃ q : TangentCoordinates, q∈convexTailDomain p ∧ Thomson.Congruent (orthographicChart q) Y ∧
      squaredEnergy p (orthographicChart q)=squaredEnergy p Y := by
  have hrad := stationary_orbit_bound_of_boundary hcap p hp Y hY hstat henergy
  obtain ⟨U,σ,q,hqV,hq1,hal,hch,hnlo,hnhi⟩ := (nearest_chart Y hY.1 (by linarith)).1
  have hc : Thomson.Congruent (orthographicChart q) Y := ⟨U,σ,hal⟩
  have he := squaredEnergy_congruent p hc
  have hrad0 : 0≤chordOrbitRadius Y := Real.sqrt_nonneg _
  have hq3 : ‖q‖≤3/10 := by nlinarith [norm_nonneg q]
  have hEq : tau^p*squaredEnergy p (orthographicChart q)≤ceiling := by rwa [he]
  have hmean := hb.mean p hp q hqV hq3
  have hsharp := hb.variance q hqV hq3
  have hM := hb.quadratic q hqV hq3
  have hr6 := outer_annulus_of_sharp_mean p hp q hq3 hsharp hmean hEq
  have hrK := continuous_annulus_of_quadratic_mean p hp q hqV hq3 hr6 hM hmean hEq
  exact ⟨q,convexDomain_of_small_sublevel p hp q hqV hrK.le hEq,hc,he⟩

#print axioms squaredEnergy_congruent
#print axioms stationary_chart_of_local_bounds
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_tail_range.N_strict_segment =====================
section


noncomputable section
open Real Set
namespace Blueprint.Thomson.Tail.Implementation

theorem energy_line_second_derivative_at (p : ℝ) (q ξ : TangentCoordinates) (t : ℝ)
    (hq : ‖q+t • ξ‖<3/10) :
    HasDerivAt (deriv (fun u : ℝ=>squaredEnergy p (orthographicChart (q+u • ξ))))
      (energySecond p (q+t • ξ) ξ) t := by
  let g : ℝ→ℝ := fun u=>squaredEnergy p (orthographicChart (q+u • ξ))
  have h0 := energy_line_second_derivative p (q+t • ξ) ξ hq
  have he : (fun u : ℝ=>squaredEnergy p (orthographicChart (q+t • ξ+u • ξ)))=
      fun u : ℝ=>g (t+u) := by
    funext u
    dsimp [g]
    have hv : q+t • ξ+u • ξ=q+(t+u) • ξ := by module
    rw [hv]
  rw [he] at h0
  have hshift : deriv (fun u : ℝ=>g (t+u))=(fun u : ℝ=>deriv g (t+u)) :=
    funext (fun u=>deriv_comp_const_add g t u)
  rw [hshift] at h0
  have h : HasDerivAt (fun u : ℝ=>deriv g (t+u)) (energySecond p (q+t • ξ) ξ) (t-t) := by
    simpa using h0
  have hh := HasDerivAt.comp_sub_const t t h
  have heq : (fun u : ℝ=>deriv g (t+(u-t)))=deriv g := by
    funext u
    congr 1
    ring
  rw [heq] at hh
  exact hh

theorem strict_minimum_from_second_derivative (g : ℝ→ℝ)
    (hg : ∀ t∈Icc (0:ℝ) 1, DifferentiableAt ℝ g t)
    (hg' : ∀ t∈Icc (0:ℝ) 1, DifferentiableAt ℝ (deriv g) t)
    (hg'' : ∀ t∈Ioo (0:ℝ) 1, 0<deriv (deriv g) t)
    (hzero : deriv g 0=0) : g 0<g 1 := by
  have hm' : StrictMonoOn (deriv g) (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      exact (hg' t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact hg'' t (by simpa only [interior_Icc] using ht)
  have hm : StrictMonoOn g (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      exact (hg t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
      have h := hm' (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num) ⟨ht'.1.le,ht'.2.le⟩ ht'.1
      simpa only [hzero] using h
  exact hm (by norm_num) (by norm_num) (by norm_num)

theorem convexTailDomain_line_mem (p : ℝ) (q z : TangentCoordinates)
    (hq : q∈convexTailDomain p) (hz : z∈convexTailDomain p) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    q+t • (z-q)∈convexTailDomain p := by
  have h := convex_domain_convexity p hq hz (sub_nonneg.mpr ht.2) ht.1 (show (1-t)+t=1 by ring)
  have he : q+t • (z-q)=(1-t) • q+t • z := by module
  rwa [he]

theorem tail_range_strict_segment (p a : ℝ) (hp : (97:ℝ)/2≤p) (ha : a∈Ioo (0:ℝ) 1)
    (hF : F (2*p) a=0) (qh q : TangentCoordinates)
    (hqh : qh∈convexTailDomain p) (hq : q∈convexTailDomain p)
    (hc : Thomson.Congruent (orthographicChart qh) (X a)) :
    squaredEnergy p (orthographicChart qh)≤ squaredEnergy p (orthographicChart q) ∧
    (squaredEnergy p (orthographicChart qh)=squaredEnergy p (orthographicChart q) ↔ q=qh) := by
  by_cases he : q=qh
  · subst q
    simp
  have hξ : q-qh∈rotationSlice := rotationSlice.sub_mem hq.1 hqh.1
  have hξ0 : q-qh≠0 := sub_ne_zero.mpr he
  have hline (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : qh+t • (q-qh)∈convexTailDomain p :=
    convexTailDomain_line_mem p qh q hqh hq t ht
  let g : ℝ→ℝ := fun t=>squaredEnergy p (orthographicChart (qh+t • (q-qh)))
  have hg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : DifferentiableAt ℝ g t :=
    (energy_line_hasDerivAt p qh (q-qh) t (convexTailDomain_norm_lt p hp _ (hline t ht)).le).differentiableAt
  have hsecond (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (deriv g) (energySecond p (qh+t • (q-qh)) (q-qh)) t :=
    energy_line_second_derivative_at p qh (q-qh) t (convexTailDomain_norm_lt p hp _ (hline t ht))
  have hz : deriv g 0=0 :=
    (stationary_chart_chart_zero p a ha hF qh (q-qh) (by linarith [convexTailDomain_norm_lt p hp qh hqh]) hc).deriv
  have hstrict : g 0<g 1 := by
    apply strict_minimum_from_second_derivative g hg (fun t ht=>(hsecond t ht).differentiableAt) ?_ hz
    intro t ht
    rw [(hsecond t ⟨ht.1.le,ht.2.le⟩).deriv]
    exact energySecond_pos p hp _ _ (hline t ⟨ht.1.le,ht.2.le⟩) hξ hξ0
  have hg0 : g 0=squaredEnergy p (orthographicChart qh) := by simp [g]
  have hg1 : g 1=squaredEnergy p (orthographicChart q) := by
    simp only [g,one_smul]
    have hv : qh+(q-qh)=q := by module
    rw [hv]
  rw [hg0,hg1] at hstrict
  exact ⟨hstrict.le,iff_of_false (ne_of_lt hstrict) he⟩

#print axioms tail_range_strict_segment
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_tail_range.N_conditional_range =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

/-- Exact tail-range assembly. Its two explicit premises remain separate proof
obligations; this is not the unconditional target theorem. -/
theorem tail_range_of_boundary_and_local_bounds (hcap : BoundarySOSInfeasible)
    (hb : TailLocalBounds) : TailRangeSpec := by
  intro s hs a ha hFa
  let p : ℝ := s/2
  have hp : (97:ℝ)/2≤ p := by dsimp [p];linarith
  have hpP : 0< p := by linarith
  have h2p : 2*p=s := by dsimp [p];ring
  have hF : F (2*p) a=0 := by rwa [h2p]
  have hXa := Blueprint.antiprism_is_configuration a ha
  have hstatXa := (stationary_chart p a ha hF).1
  have hceiling := (trial_ceiling p hp).2.2.1 a ha hF
  obtain ⟨qh,hqh,hch,hEh⟩ := stationary_chart_of_local_bounds hcap hb p hp (X a) hXa hstatXa hceiling.le
  obtain ⟨Z,hZ,hstatZ,hZX,hglobZ,hZsep,hZmin,hZdist⟩ := minimizer_exists p (X a) hpP hXa
  have hZE := (trial_ceiling p hp).2.2.2 Z hglobZ
  obtain ⟨qZ,hqZ,hcZ,hEZ⟩ := stationary_chart_of_local_bounds hcap hb p hp Z hZ hstatZ hZE.le
  have hcandidate : squaredEnergy p (X a)≤ squaredEnergy p Z := by
    have h := (tail_range_strict_segment p a hp ha hF qh qZ hqh hqZ hch).1
    rwa [hEh,hEZ] at h
  have hglobal (Y : Fin 8→Point) (hY : IsConfiguration Y) :
      squaredEnergy p (X a)≤ squaredEnergy p Y := hcandidate.trans (hglobZ Y hY)
  have heq (Y : Fin 8→Point) (hY : IsConfiguration Y) :
      squaredEnergy p Y=squaredEnergy p (X a) ↔ Thomson.Congruent Y (X a) := by
    constructor
    · intro hEq
      have hYglob (W : Fin 8→Point) (hW : IsConfiguration W) : squaredEnergy p Y≤ squaredEnergy p W := by
        rw [hEq]
        exact hglobal W hW
      have hYstat := minimizer_exists_stationarity p Y hY hYglob
      have hYE : tau^p*squaredEnergy p Y≤ ceiling := by rw [hEq];exact hceiling.le
      obtain ⟨q,hq,hc,hE⟩ := stationary_chart_of_local_bounds hcap hb p hp Y hY hYstat hYE
      have hcompare := (tail_range_strict_segment p a hp ha hF qh q hqh hq hch).2
      have hqq : q=qh := hcompare.mp (by rw [hEh,hE,hEq])
      apply gauge_congruent_trans (gauge_congruent_symm hc)
      rw [hqq]
      exact hch
    · intro hc
      exact squaredEnergy_congruent p hc
  refine ⟨hXa,?_⟩
  intro Y hY
  have hEs (W : Fin 8→Point) : E s W=squaredEnergy p W :=
    (upstream_bridge_energy s (by linarith) W).1
  rw [hEs (X a),hEs Y]
  exact ⟨hglobal Y hY,heq Y hY⟩

#print axioms tail_range_of_boundary_and_local_bounds
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_tail_range.N_tensor_assembly =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

/-- Assembly from the four remaining actual certificate statements. Each input
is an explicit hypothesis; none is postulated as an axiom or a completed result. -/
theorem tail_range_of_tensor_certificates
    (hboundary : BoundarySOSInfeasible)
    (hQ : ∀ q : TangentCoordinates, q∈rotationSlice →
      (∑ e : ContactIndex, contactWeight e *
        ‖sliceProjection (contactM e q-contactMeanM q)‖^2) ≤ 4*‖q‖^2)
    (hmean : MeanCubicAbsorption)
    (hvariance : VarianceCubicAbsorption) : TailRangeSpec := by
  apply tail_range_of_boundary_and_local_bounds hboundary
  constructor
  · intro q hq _
    exact variance_quadratic_norm_of_projected_bound q hq (hQ q hq)
  · intro q hq hr
    exact sharp_variance_of_cubic hvariance q hq hr
  · intro p hp q _ hr
    exact balancedMean_bound_of_cubic hmean p (by linarith) q hr

#print axioms tail_range_of_tensor_certificates
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_sharp.N_projection_physical_bridge =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem varianceRotationProjectionData_inner (i k : Fin 16) :
    inner ℝ (meanFlatBasis i) (rotationProjection (meanFlatBasis k))=
      meanRadicalEval (varianceRotationProjectionData i k) := by
  rw [varianceRotationKernel_eval,← varianceRotationFromCoeff_exact]
  simp only [varianceRotationKernel,varianceRotationFromCoeff,varianceRotationCoeffData_exact]

theorem varianceSliceProjectionData_inner (i k : Fin 16) :
    inner ℝ (meanFlatBasis i) (sliceProjection (meanFlatBasis k))=
      meanRadicalEval (varianceSliceProjectionData i k) := by
  rw [sliceProjection,inner_sub_right,varianceRotationProjectionData_inner,
    varianceSliceProjectionData_exact,meanRadicalEval_sub]
  have hon := orthonormal_iff_ite.mp meanFlatBasis.orthonormal
  rw [hon]
  by_cases h : i=k <;> simp [h,meanRadicalEval,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons]

theorem varianceSliceProjection_basis (i : Fin 16) :
    sliceProjection (meanFlatBasis i)=∑b : Fin 2,
      meanRadicalEval (varianceSliceProjectionData (varianceBlockEntry i b) i) •
        meanFlatBasis (varianceBlockEntry i b) := by
  have hfull : (∑k : Fin 16,meanRadicalEval (varianceSliceProjectionData k i) • meanFlatBasis k)=
      sliceProjection (meanFlatBasis i) := by
    simpa only [OrthonormalBasis.repr_apply_apply,varianceSliceProjectionData_inner] using
      meanFlatBasis.sum_repr' (sliceProjection (meanFlatBasis i))
  rw [← hfull,← (finProdFinEquiv (m:=8) (n:=2)).sum_comp,Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single ((finProdFinEquiv (m:=8) (n:=2)).symm i).1]
  · rfl
  · intro g _ hg
    have hz := varianceSliceProjectionData_block (finProdFinEquiv (g,b)) i
      (by simpa only [Equiv.symm_apply_apply] using hg)
    rw [hz]
    simp [meanRadicalEval]
  · simp

theorem varianceProjectedLinearData_eval (e : ContactIndex) (i : Fin 16) :
    contactLinearArray (sliceProjection (meanFlatBasis i)) e=
      packingRadius*meanRadicalEval (varianceProjectedLinearData (finProdFinEquiv e) i) := by
  rw [varianceSliceProjection_basis,← varianceProjectedLinearData_exact]
  change contactLinearMap e (∑b : Fin 2,
      meanRadicalEval (varianceSliceProjectionData (varianceBlockEntry i b) i) •
        meanFlatBasis (varianceBlockEntry i b))=_
  simp only [map_sum,map_smul,smul_eq_mul,contactLinearMap,LinearMap.coe_mk,AddHom.coe_mk]
  change (∑b : Fin 2,meanRadicalEval (varianceSliceProjectionData (varianceBlockEntry i b) i)*
    contactLinearArray (meanFlatBasis (varianceBlockEntry i b)) e)=_
  simp only [varianceLinearKernel_eval,varianceLinearData_exact,varianceProjectedLinearFromData,
    meanRadicalEval_sum,meanRadicalEval_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem varianceProjectedMData_eval (e : ContactIndex) (i j : Fin 16) :
    inner ℝ (sliceProjection (meanFlatBasis i)) (contactM e (sliceProjection (meanFlatBasis j)))=
      meanRadicalEval (varianceProjectedMData (finProdFinEquiv e) i j) := by
  rw [varianceSliceProjection_basis,varianceSliceProjection_basis,← varianceProjectedMData_exact]
  change inner ℝ (∑b : Fin 2,
      meanRadicalEval (varianceSliceProjectionData (varianceBlockEntry i b) i) •
        meanFlatBasis (varianceBlockEntry i b))
    (contactMLinear e (∑c : Fin 2,
      meanRadicalEval (varianceSliceProjectionData (varianceBlockEntry j c) j) •
        meanFlatBasis (varianceBlockEntry j c)))=_
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    contactMLinear,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,varianceMKernel_eval,
    varianceMData_exact,varianceProjectedMFromData,meanRadicalEval_sum,meanRadicalEval_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem varianceCubicKernelData_eval (i j k : Fin 16) :
    varianceTrilinear (sliceProjection (meanFlatBasis i)) (sliceProjection (meanFlatBasis j))
      (sliceProjection (meanFlatBasis k))=
      packingRadius*meanRadicalEval (varianceCubicKernelData i j k) := by
  simp only [varianceTrilinear,varianceProjectedLinearData_eval,varianceProjectedMData_eval,
    varianceCubicKernelData,meanRadicalEval_smul,meanRadicalEval_sum,meanRadicalEval_mul,
    meanRadicalEval_add,varianceWeightData_eval]
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

#print axioms varianceSliceProjection_basis
#print axioms varianceCubicKernelData_eval
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_sharp.N_operator_physical_bridge =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem varianceAbsorptionOperator_isSymmetric : varianceAbsorptionOperator.IsSymmetric := by
  intro q v
  calc
    inner ℝ (varianceAbsorptionOperator q) v=inner ℝ v (varianceAbsorptionOperator q) := real_inner_comm _ _
    _=inner ℝ q (varianceAbsorptionOperator v) := varianceAbsorptionOperator_symmetric v q

theorem varianceLinearData_eval (e : ContactIndex) (i : Fin 16) :
    contactLinearArray (meanFlatBasis i) e=
      packingRadius*meanRadicalEval (varianceLinearData (finProdFinEquiv e) i) := by
  rw [varianceLinearKernel_eval,varianceLinearData_exact]






theorem varianceRotationProjectionData_eval (i k : Fin 16) :
    inner ℝ (meanFlatBasis i) (rotationProjection (meanFlatBasis k))=
      meanRadicalEval (varianceRotationProjectionData i k) := by
  rw [varianceRotationKernel_eval,← varianceRotationFromCoeff_exact]
  simp only [varianceRotationKernel,varianceRotationFromCoeff,varianceRotationCoeffData_exact]

theorem varianceAFromData_eval (i j : Fin 16) :
    inner ℝ (meanFlatBasis i) (varianceAbsorptionOperator (meanFlatBasis j))=
      meanRadicalEval (varianceAFromData i j) := by
  have hon := orthonormal_iff_ite.mp meanFlatBasis.orthonormal
  have hrot : (∑k : Fin 3,inner ℝ (normalizedRotation k) (meanFlatBasis i)*
      inner ℝ (normalizedRotation k) (meanFlatBasis j))=
      meanRadicalEval (varianceRotationProjectionData i j) := by
    rw [← varianceRotationProjectionData_eval]
    simp only [rotationProjection,inner_sum,real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro k _
    have hc : inner ℝ (normalizedRotation k) (meanFlatBasis i)=
      inner ℝ (meanFlatBasis i) (normalizedRotation k) := real_inner_comm _ _
    rw [hc]
    ring
  rw [varianceAbsorptionOperator_inner,hrot,hon]
  simp only [varianceAFromData,meanRadicalEval_add,meanRadicalEval_sub,meanRadicalEval_smul,
    meanRadicalEval_mul,meanRadicalEval_sum,varianceLinearData_eval,
    (varianceScalarData_eval 0).2.2.1,varianceWeightData_eval]
  have hd : meanRadicalEval (if i=j then (![17/5,0,0,0]:MeanRadical) else 0)=
      (17/5:ℝ)*(if i=j then 1 else 0) := by
    split_ifs <;> norm_num [meanRadicalEval,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons]
  rw [hd,Finset.mul_sum]
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  congr 2
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem varianceAbsorptionOperator_flat_entries (i j : Fin 16) :
    inner ℝ (meanFlatBasis i) (varianceAbsorptionOperator (meanFlatBasis j))=
      if ((finProdFinEquiv (m:=8) (n:=2)).symm i).1=((finProdFinEquiv (m:=8) (n:=2)).symm j).1 then
        meanRadicalEval (varianceBlockAData ((finProdFinEquiv (m:=8) (n:=2)).symm i).1
          ((finProdFinEquiv (m:=8) (n:=2)).symm i).2 ((finProdFinEquiv (m:=8) (n:=2)).symm j).2) else 0 := by
  rw [varianceAFromData_eval,varianceAFromData_exact]
  split_ifs <;> simp [meanRadicalEval]

theorem varianceAbsorptionOperator_block_entries (j k : Fin 8 × Fin 2) :
    inner ℝ (meanBlockBasis j) (varianceAbsorptionOperator (meanBlockBasis k))=
      if j.1=k.1 then meanRadicalEval (varianceBlockAData j.1 j.2 k.2) else 0 := by
  simpa only [meanFlatBasis,OrthonormalBasis.reindex_apply,Equiv.symm_apply_apply] using
    varianceAbsorptionOperator_flat_entries (finProdFinEquiv j) (finProdFinEquiv k)

#print axioms varianceAbsorptionOperator_block_entries
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_sharp.N_column_gram_geometry =====================
section

noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def varianceUniformColumn (a : Fin 16 × Fin 16) : TangentCoordinates :=
  packingRadius • ∑i : Fin 8 × Fin 2,
    meanRadicalEval (varianceUniformUData (finProdFinEquiv i) a.1 a.2) • meanBlockBasis i

theorem varianceUniformColumn_A_inner (j : Fin 8) (b : Fin 2) (a : Fin 16 × Fin 16) :
    inner ℝ (meanBlockBasis (j,b)) (varianceAbsorptionOperator (varianceUniformColumn a))=
      packingRadius*(∑c : Fin 2,meanRadicalEval (varianceBlockAData j b c)*
        meanRadicalEval (varianceUniformUData (finProdFinEquiv (j,c)) a.1 a.2)) := by
  simp only [varianceUniformColumn,map_smul,map_sum,inner_sum,real_inner_smul_right,
    varianceAbsorptionOperator_block_entries,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [mul_ite,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  ring




















#print axioms varianceUniformColumn_A_inner

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_sharp.N_column_gram_bound =====================
section

noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem varianceRadiusSquared_eval : meanRadicalEval varianceRadiusSquaredData=packingRadius^2 := by
  rw [packing_parameters.2.2.2]
  norm_num [varianceRadiusSquaredData,meanRadicalEval,packingHeight,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons]
  ring

theorem varianceUniformColumn_inner (i : Fin 8 × Fin 2) (a : Fin 16 × Fin 16) :
    inner ℝ (meanBlockBasis i) (varianceUniformColumn a)=
      packingRadius*meanRadicalEval (varianceUniformUData (finProdFinEquiv i) a.1 a.2) := by
  have hon := orthonormal_iff_ite.mp meanBlockBasis.orthonormal
  simp only [varianceUniformColumn,real_inner_smul_right,inner_sum,hon,mul_ite,mul_one,mul_zero]
  simp

section Certificate

theorem varianceUniformColumn_gram (hG : ∀i j,varianceUniformGramFromU i j=varianceUniformGramData i j) (i j : Fin 8 × Fin 2) :
    (∑a : Fin 16 × Fin 16,inner ℝ (meanBlockBasis i) (varianceUniformColumn a)*
      inner ℝ (meanBlockBasis j) (varianceUniformColumn a))=
        meanRadicalEval (varianceUniformGramData (finProdFinEquiv i) (finProdFinEquiv j)) := by
  rw [← hG]
  simp only [varianceUniformGramFromU,meanRadicalEval_mul,meanRadicalEval_sum,
    varianceRadiusSquared_eval,varianceUniformColumn_inner,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem varianceUniformColumn_A_inner_sum (i : Fin 8 × Fin 2) (a : Fin 16 × Fin 16) :
    inner ℝ (meanBlockBasis i) (varianceAbsorptionOperator (varianceUniformColumn a))=
      ∑c : Fin 2,meanRadicalEval (varianceBlockAData i.1 i.2 c)*
        inner ℝ (meanBlockBasis (i.1,c)) (varianceUniformColumn a) := by
  rcases i with ⟨j,b⟩
  rw [varianceUniformColumn_A_inner]
  simp only [varianceUniformColumn_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem varianceUniformColumn_metricGram (hG : ∀i j,varianceUniformGramFromU i j=varianceUniformGramData i j) (i j : Fin 8 × Fin 2) :
    (∑a : Fin 16 × Fin 16,
      inner ℝ (meanBlockBasis i) (varianceAbsorptionOperator (varianceUniformColumn a))*
      inner ℝ (meanBlockBasis j) (varianceAbsorptionOperator (varianceUniformColumn a)))=
    (15:ℝ)*inner ℝ (meanBlockBasis i) (varianceAbsorptionOperator (meanBlockBasis j))-
      (if i.1=j.1 then meanRadicalEval (varianceUniformSlackData i.1 i.2 j.2) else 0) := by
  simp only [varianceUniformColumn_A_inner_sum]
  rw [finite_cross_gram_sum]
  simp only [varianceUniformColumn_gram hG,varianceAbsorptionOperator_block_entries]
  rcases i with ⟨f,b⟩
  rcases j with ⟨g,c⟩
  dsimp only
  by_cases hfg : f=g
  · subst g
    simp only [ite_true]
    have hs := congrArg meanRadicalEval (varianceUniformSlack_data f b c)
    simp only [varianceUniformSlackFromGram,meanRadicalEval_sub,meanRadicalEval_smul,
      meanRadicalEval_sum,meanRadicalEval_mul] at hs
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hs
    rw [← hs]
    have he : (∑s : Fin 2,∑t : Fin 2,meanRadicalEval (varianceBlockAData f b s)*
        meanRadicalEval (varianceBlockAData f c t)*
        meanRadicalEval (varianceUniformGramData (finProdFinEquiv (f,s)) (finProdFinEquiv (f,t))))=
      ∑s : Fin 2,∑t : Fin 2,
        (meanRadicalEval (varianceBlockAData f b s)*
        meanRadicalEval (varianceUniformGramData (finProdFinEquiv (f,s)) (finProdFinEquiv (f,t))))*
        meanRadicalEval (varianceBlockAData f t c) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      rw [varianceBlockAData_symm f c t]
      ring
    rw [he]
    ring
  · have hz (s t : Fin 2) : varianceUniformGramData (finProdFinEquiv (f,s)) (finProdFinEquiv (g,t))=0 := by
      rw [varianceUniformGramData_block]
      simp [hfg]
    simp [hfg,hz,meanRadicalEval]

end Certificate
#print axioms varianceUniformColumn_metricGram
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_sharp.N_column_dual_bound =====================
section

set_option maxRecDepth 8192
noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem varianceUniformSlack_form_nonnegative (x : Fin 8 × Fin 2 → ℝ) :
    0 ≤ ∑i : Fin 8 × Fin 2,∑j : Fin 8 × Fin 2,
      x i*x j*(if i.1=j.1 then meanRadicalEval (varianceUniformSlackData i.1 i.2 j.2) else 0) := by
  have he : (∑i : Fin 8 × Fin 2,∑j : Fin 8 × Fin 2,
      x i*x j*(if i.1=j.1 then meanRadicalEval (varianceUniformSlackData i.1 i.2 j.2) else 0))=
    ∑j : Fin 8,(meanRadicalEval (varianceUniformSlackData j 0 0)*(x (j,0))^2+
      2*meanRadicalEval (varianceUniformSlackData j 0 1)*x (j,0)*x (j,1)+
      meanRadicalEval (varianceUniformSlackData j 1 1)*(x (j,1))^2) := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    have hrow (b : Fin 2) : (∑g : Fin 8,∑c : Fin 2,x (j,b)*x (g,c)*
        (if j=g then meanRadicalEval (varianceUniformSlackData j b c) else 0))=
        ∑c : Fin 2,x (j,b)*x (j,c)*meanRadicalEval (varianceUniformSlackData j b c) := by
      rw [Finset.sum_comm]
      simp [mul_ite,Finset.sum_ite_eq]
    change (∑b : Fin 2,∑g : Fin 8,∑c : Fin 2,x (j,b)*x (g,c)*
      (if j=g then meanRadicalEval (varianceUniformSlackData j b c) else 0))=_
    simp_rw [hrow]
    simp only [Fin.sum_univ_two]
    rw [varianceUniformSlack_symm j 1 0]
    ring
  rw [he]
  exact Finset.sum_nonneg (fun j _=>varianceUniformSlack_psd j _ _)

theorem varianceUniformColumn_dual_bound
    (hG : ∀i j,varianceUniformGramFromU i j=varianceUniformGramData i j) (v : TangentCoordinates) :
    (∑a : Fin 16 × Fin 16,(inner ℝ (varianceAbsorptionOperator v) (varianceUniformColumn a))^2) ≤
      (15:ℝ)*inner ℝ v (varianceAbsorptionOperator v) := by
  let x := meanBlockBasis.repr v
  have hc (a : Fin 16 × Fin 16) : inner ℝ (varianceAbsorptionOperator v) (varianceUniformColumn a)=
      ∑i : Fin 8 × Fin 2,x i*inner ℝ (meanBlockBasis i) (varianceAbsorptionOperator (varianceUniformColumn a)) := by
    rw [varianceAbsorptionOperator_isSymmetric]
    conv_lhs => rw [← meanBlockBasis_repr_synthesis v]
    simp only [sum_inner,real_inner_smul_left]
    rfl
  have hv : (∑i : Fin 8 × Fin 2,∑j : Fin 8 × Fin 2,
      x i*x j*inner ℝ (meanBlockBasis i) (varianceAbsorptionOperator (meanBlockBasis j)))=
        inner ℝ v (varianceAbsorptionOperator v) := by
    conv_rhs => rw [← meanBlockBasis_repr_synthesis v]
    simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [x]
    rw [← varianceAbsorptionOperator_isSymmetric (meanBlockBasis i) (meanBlockBasis j),real_inner_comm]
    ring
  simp_rw [hc]
  rw [finiteGram_sum]
  simp only [varianceUniformColumn_metricGram hG]
  have he (i j : Fin 8 × Fin 2) :
      x i*x j*((15:ℝ)*inner ℝ (meanBlockBasis i) (varianceAbsorptionOperator (meanBlockBasis j))-
        (if i.1=j.1 then meanRadicalEval (varianceUniformSlackData i.1 i.2 j.2) else 0))=
      (15:ℝ)*(x i*x j*inner ℝ (meanBlockBasis i) (varianceAbsorptionOperator (meanBlockBasis j)))-
        x i*x j*(if i.1=j.1 then meanRadicalEval (varianceUniformSlackData i.1 i.2 j.2) else 0) := by ring
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [hv]
  exact sub_le_self _ (varianceUniformSlack_form_nonnegative x)

theorem varianceUniformColumn_norm_bound
    (hG : ∀i j,varianceUniformGramFromU i j=varianceUniformGramData i j) (z : Fin 16 × Fin 16 → ℝ) :
    inner ℝ (∑a,z a • varianceUniformColumn a) (varianceAbsorptionOperator (∑a,z a • varianceUniformColumn a)) ≤
      (15:ℝ)*(∑a,(z a)^2) :=
  tensorMap_bound_of_dual_gram varianceAbsorptionOperator varianceUniformColumn 15
    varianceAbsorptionOperator_nonnegative (by norm_num) (varianceUniformColumn_dual_bound hG) z

#print axioms varianceUniformColumn_norm_bound
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_sharp.N_column_contraction =====================
section


set_option maxRecDepth 8192
noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def varianceUniformU (q : TangentCoordinates) : TangentCoordinates :=
  ∑a : Fin 16 × Fin 16,(meanFlatBasis.repr q a.1*meanFlatBasis.repr q a.2) • varianceUniformColumn a

theorem varianceUniformU_norm_bound
    (hG : ∀i j,varianceUniformGramFromU i j=varianceUniformGramData i j) (q : TangentCoordinates) :
    inner ℝ (varianceUniformU q) (varianceAbsorptionOperator (varianceUniformU q)) ≤ (15:ℝ)*‖q‖^4 := by
  have h := varianceUniformColumn_norm_bound hG (fun a=>meanFlatBasis.repr q a.1*meanFlatBasis.repr q a.2)
  change inner ℝ (varianceUniformU q) (varianceAbsorptionOperator (varianceUniformU q)) ≤ _ at h
  have he : (∑a : Fin 16 × Fin 16,(meanFlatBasis.repr q a.1*meanFlatBasis.repr q a.2)^2)=‖q‖^4 := by
    rw [← meanFlatBasis.repr.norm_map q,← orderedSquare_norm_sq]
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rwa [he] at h

theorem varianceUniformColumn_flat_A_inner (i j k : Fin 16) :
    inner ℝ (meanFlatBasis i) (varianceAbsorptionOperator (varianceUniformColumn (j,k)))=
      packingRadius*meanRadicalEval (varianceAUData i j k) := by
  simp only [meanFlatBasis,OrthonormalBasis.reindex_apply]
  rw [show (finProdFinEquiv (m:=8) (n:=2)).symm i=
    (((finProdFinEquiv (m:=8) (n:=2)).symm i).1,((finProdFinEquiv (m:=8) (n:=2)).symm i).2) from rfl]
  rw [varianceUniformColumn_A_inner]
  simp only [varianceAUData,varianceBlockEntry,meanRadicalEval_sum,meanRadicalEval_mul]

theorem varianceUniformU_contraction
    (hC : ∀i j k,varianceSymAUData i j k=varianceCubicKernelData i j k) (q : TangentCoordinates) :
    inner ℝ q (varianceAbsorptionOperator (varianceUniformU q))=varianceCubic (sliceProjection q) := by
  let x := meanFlatBasis.repr q
  have hq : (∑i : Fin 16,x i • meanFlatBasis i)=q := by
    simpa only [x,OrthonormalBasis.repr_apply_apply] using meanFlatBasis.sum_repr' q
  have he : inner ℝ q (varianceAbsorptionOperator (varianceUniformU q))=
      tensorCubic (fun i j k=>packingRadius*meanRadicalEval (varianceAUData k i j)) x := by
    conv_lhs => lhs; rw [← hq]
    simp only [varianceUniformU,map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
      real_inner_smul_right,Finset.mul_sum,Fintype.sum_prod_type,varianceUniformColumn_flat_A_inner,tensorCubic]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [x]
    ring
  have hcycle : tensorCubic (fun i j k=>packingRadius*meanRadicalEval (varianceAUData k i j)) x=
      tensorCubic (fun i j k=>packingRadius*meanRadicalEval (varianceAUData i j k)) x :=
    (tensorCubic_swap23 (fun i j k=>packingRadius*meanRadicalEval (varianceAUData j i k)) x).trans
      (tensorCubic_swap12 (fun i j k=>packingRadius*meanRadicalEval (varianceAUData i j k)) x)
  rw [he,hcycle,← tensorCubic_symSix]
  have ht : tensorSymSix (fun i j k=>packingRadius*meanRadicalEval (varianceAUData i j k))=
      (fun i j k=>varianceTrilinear (sliceProjection (meanFlatBasis i))
        (sliceProjection (meanFlatBasis j)) (sliceProjection (meanFlatBasis k))) := by
    funext i j k
    rw [varianceCubicKernelData_eval,← hC]
    simp only [tensorSymSix,varianceSymAUData,meanRadicalEval_smul,meanRadicalEval_add]
    norm_num
    ring
  rw [ht]
  exact varianceProjectedTensor_contraction q

#print axioms varianceUniformU_norm_bound
#print axioms varianceUniformU_contraction
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_variance_sharp.N_cubic_absorbed =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem variance_cubic_absorption : VarianceCubicAbsorption := by
  apply variance_absorption_of_full_space_square varianceAbsorptionOperator
    varianceAbsorptionOperator_nonnegative varianceAbsorptionOperator_symmetric
    varianceAbsorptionOperator_quad varianceUniformU
  · intro q hq
    rw [varianceUniformU_contraction varianceContractionData_exact,sliceProjection_eq_self q hq,
      varianceTrilinear_diagonal]
  · intro q _
    exact varianceUniformU_norm_bound varianceUniformGram_exact q

#print axioms variance_cubic_absorption
end Blueprint.Thomson.Tail.Implementation
end
end
