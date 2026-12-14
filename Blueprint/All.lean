import MathPart
import Lean_Code.All

/-! Amalgamation (`tools/pilot/merge.py`) of 10 modules, in this order:
  Blueprint.Target
  Blueprint.RootBridge
  Blueprint.Cover
  Blueprint.Tail
  Blueprint.TailLocalCoordinates
  Blueprint.TailContactData
  Blueprint.FiniteDefinitions
  Blueprint.TailEulerArithmetic
  Blueprint.CAPContracts
  Blueprint.FiniteJetPilot
-/

-- ===================== Blueprint.Target =====================
section


/-! Exact target definitions. No imports of the admitted Showcase theorem. -/
noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Eight distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 8 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The energy `E_s`, summed over the 28 unordered pairs; `s = 0` is logarithmic.
For real exponents, `d ^ t` denotes the real power `Real.rpow d t`. -/
def E (s : ℝ) (Y : Fin 8 → Point) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
    if s = 0 then -log ‖Y i - Y j‖ else ‖Y i - Y j‖ ^ (-s)

/-- Congruence up to an orthogonal transformation and a permutation of the labels. -/
def Congruent (Y Z : Fin 8 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 8)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` attains the global minimum, and equality occurs exactly at its congruent copies. -/
def IsUniqueMinimizer (s : ℝ) (Z : Fin 8 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E s Z ≤ E s Y ∧ (E s Y = E s Z ↔ Congruent Y Z)

/-! ## The square antiprism and its optimal height -/

/-- `X(a)` consists of two squares at heights `±√a`, with relative rotation `π/4`.
Here `!₂[x, y, z]` is the Euclidean vector with coordinates `(x,y,z)`. -/
def X (a : ℝ) : Fin 8 → Point :=
  let r := √(1 - a)
  let h := √a
  let d := r / √2
  ![!₂[r, 0, h], !₂[0, r, h], !₂[-r, 0, h], !₂[0, -r, h],
    !₂[d, d, -h], !₂[-d, d, -h], !₂[-d, -d, -h], !₂[d, -d, -h]]

/-- The four squared distances in `X(a)`. -/
def dA (a : ℝ) : ℝ := 2 * (1 - a)
def dB (a : ℝ) : ℝ := 4 * (1 - a)
def dC (a : ℝ) : ℝ := 2 - √2 + (2 + √2) * a
def dD (a : ℝ) : ℝ := 2 + √2 + (2 - √2) * a

/-- The stationarity equation from the paper; `a` is the squared height. -/
def F (s a : ℝ) : ℝ :=
  let q := 1 + s / 2
  16 * dA a ^ (-q) + 16 * dB a ^ (-q)
    - 8 * (2 + √2) * dC a ^ (-q) - 8 * (2 - √2) * dD a ^ (-q)

end Blueprint.Thomson

namespace Blueprint
open Thomson

def RootSpec : Prop :=
  ∃ a : ℝ → ℝ,
    (∀ s ≥ (0 : ℝ), a s ∈ Set.Ioo 0 1 ∧
      ∀ b ∈ Set.Ioo (0 : ℝ) 1, F s b = 0 ↔ b = a s) ∧
    a 0 = (2 * √58 - 13) / 7

def FiniteSpec : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ 97 → ∀ a : ℝ,
    a ∈ Set.Ioo (0 : ℝ) 1 → F s a = 0 → IsUniqueMinimizer s (X a)

def TailSpec : Prop :=
  ∀ s : ℝ, 97 ≤ s → ∀ a : ℝ,
    a ∈ Set.Ioo (0 : ℝ) 1 → F s a = 0 → IsUniqueMinimizer s (X a)

def Target : Prop :=
  ∃ a : ℝ → ℝ,
    (∀ s ≥ (0 : ℝ), a s ∈ Set.Ioo 0 1 ∧
      ∀ b ∈ Set.Ioo (0 : ℝ) 1, F s b = 0 ↔ b = a s) ∧
    a 0 = (2 * √58 - 13) / 7 ∧
    ∀ s ≥ (0 : ℝ), IsUniqueMinimizer s (X (a s))

/-- This checks the final logical assembly; its finite and tail premises remain to prove. -/
theorem assemble (hroot : RootSpec) (hfinite : FiniteSpec) (htail : TailSpec) : Target := by
  obtain ⟨a, ha, ha0⟩ := hroot
  refine ⟨a, ha, ha0, ?_⟩
  intro s hs
  have hamem := (ha s hs).1
  have hF : F s (a s) = 0 := ((ha s hs).2 (a s) hamem).2 rfl
  by_cases h : s ≤ 97
  · exact hfinite s hs h (a s) hamem hF
  · exact htail s (le_of_lt (lt_of_not_ge h)) (a s) hamem hF

#print axioms assemble
end Blueprint
end
end

-- ===================== Blueprint.RootBridge =====================
section


noncomputable section
open Real

namespace Blueprint
open Thomson

theorem root_spec : RootSpec := by
  refine ⟨SquareAntiprismVerification.aStar, ?_, SquareAntiprismVerification.aStar_zero⟩
  intro s hs
  refine ⟨(SquareAntiprismVerification.aStar_spec s hs).1, ?_⟩
  intro b hb
  constructor
  · exact SquareAntiprismVerification.aStar_unique s hs b hb
  · intro h
    rw [h]
    exact (SquareAntiprismVerification.aStar_spec s hs).2

theorem stationary_root_unique (s : ℝ) (hs : 0 ≤ s) :
    ∃! a : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 ∧ F s a = 0 :=
  SquareAntiprismVerification.F_root_exists_unique s hs

theorem antiprism_coordinates (a : ℝ) : SquareAntiprismVerification.X a = X a := by
  have htwo : (2 : ℝ) * π / 2 = π := by ring
  have hthree : (3 : ℝ) * π / 2 = π + π / 2 := by ring
  have hsqrt : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : √(2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hdiv : ∀ r : ℝ, r * (√2 / 2) = r / √2 := by
    intro r
    field_simp
    linear_combination r * hsqrt
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, SquareAntiprismVerification.X, SquareAntiprismVerification.r,
      SquareAntiprismVerification.h, Fin.append, Fin.addCases, htwo, hthree,
      Real.cos_add, Real.sin_add, hdiv, mul_neg]

theorem antiprism_is_configuration (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsConfiguration (X a) := by
  rw [← antiprism_coordinates]
  exact SquareAntiprismVerification.X_isConfiguration a ha

theorem positive_energy_bridge (s : ℝ) (hs : 0 < s) (Y : Fin 8 → Point) :
    E s Y = SquareAntiprismVerification.E s Y := by
  simp only [E, SquareAntiprismVerification.E, if_neg (ne_of_gt hs)]




-- The upstream relation is written in the reverse direction.
theorem congruence_bridge (Y Z : Fin 8 → Point) :
    Thomson.Congruent Y Z ↔ SquareAntiprismVerification.Congruent Z Y := Iff.rfl

#print axioms root_spec
#print axioms antiprism_coordinates
end Blueprint
end
end

-- ===================== Blueprint.Cover =====================
section


noncomputable section
namespace Blueprint

/-- Closed endpoints in increasing left-endpoint order; exact rational literals. -/
def lower : Fin 30 → ℝ := ![0, (2 / 5), (13 / 10), (19 / 10), (12 / 5), (14 / 5), (19 / 5), (39 / 10), (49 / 10), (11 / 2), (61 / 10), (67 / 10), (36 / 5), 8, (177 / 20), (19 / 2), (101 / 10), (87 / 8), 15, 16, (43 / 2), (55 / 2), (67 / 2), (79 / 2), (167 / 4), (97 / 2), 50, 62, 81, 87]
def upper : Fin 30 → ℝ := ![(2 / 5), (8 / 5), (19 / 10), (5 / 2), (14 / 5), (19 / 5), (21 / 5), (49 / 10), (11 / 2), (61 / 10), (67 / 10), (73 / 10), 8, (89 / 10), (191 / 20), (101 / 10), 11, 15, 16, (43 / 2), (55 / 2), (67 / 2), (79 / 2), (85 / 2), (197 / 4), (103 / 2), 62, 82, 87, 97]

def CellSpec (i : Fin 30) : Prop :=
  ∀ s : ℝ, 0 ≤ s → lower i ≤ s → s ≤ upper i → ∀ a : ℝ,
    a ∈ Set.Ioo (0 : ℝ) 1 → Thomson.F s a = 0 →
      Thomson.IsUniqueMinimizer s (Thomson.X a)

theorem cover (s : ℝ) (hs0 : 0 ≤ s) (hs97 : s ≤ 97) :
    ∃ i : Fin 30, lower i ≤ s ∧ s ≤ upper i := by
  by_contra h
  push Not at h
  have h0 : (2 / 5) < s := by
    have hx := h (0 : Fin 30)
    change (0 : ℝ) ≤ s → (2 / 5 : ℝ) < s at hx
    exact hx (by linarith [hs0])
  have h1 : (8 / 5) < s := by
    have hx := h (1 : Fin 30)
    change (2 / 5 : ℝ) ≤ s → (8 / 5 : ℝ) < s at hx
    exact hx (by linarith [h0])
  have h2 : (19 / 10) < s := by
    have hx := h (2 : Fin 30)
    change (13 / 10 : ℝ) ≤ s → (19 / 10 : ℝ) < s at hx
    exact hx (by linarith [h1])
  have h3 : (5 / 2) < s := by
    have hx := h (3 : Fin 30)
    change (19 / 10 : ℝ) ≤ s → (5 / 2 : ℝ) < s at hx
    exact hx (by linarith [h2])
  have h4 : (14 / 5) < s := by
    have hx := h (4 : Fin 30)
    change (12 / 5 : ℝ) ≤ s → (14 / 5 : ℝ) < s at hx
    exact hx (by linarith [h3])
  have h5 : (19 / 5) < s := by
    have hx := h (5 : Fin 30)
    change (14 / 5 : ℝ) ≤ s → (19 / 5 : ℝ) < s at hx
    exact hx (by linarith [h4])
  have h6 : (21 / 5) < s := by
    have hx := h (6 : Fin 30)
    change (19 / 5 : ℝ) ≤ s → (21 / 5 : ℝ) < s at hx
    exact hx (by linarith [h5])
  have h7 : (49 / 10) < s := by
    have hx := h (7 : Fin 30)
    change (39 / 10 : ℝ) ≤ s → (49 / 10 : ℝ) < s at hx
    exact hx (by linarith [h6])
  have h8 : (11 / 2) < s := by
    have hx := h (8 : Fin 30)
    change (49 / 10 : ℝ) ≤ s → (11 / 2 : ℝ) < s at hx
    exact hx (by linarith [h7])
  have h9 : (61 / 10) < s := by
    have hx := h (9 : Fin 30)
    change (11 / 2 : ℝ) ≤ s → (61 / 10 : ℝ) < s at hx
    exact hx (by linarith [h8])
  have h10 : (67 / 10) < s := by
    have hx := h (10 : Fin 30)
    change (61 / 10 : ℝ) ≤ s → (67 / 10 : ℝ) < s at hx
    exact hx (by linarith [h9])
  have h11 : (73 / 10) < s := by
    have hx := h (11 : Fin 30)
    change (67 / 10 : ℝ) ≤ s → (73 / 10 : ℝ) < s at hx
    exact hx (by linarith [h10])
  have h12 : 8 < s := by
    have hx := h (12 : Fin 30)
    change (36 / 5 : ℝ) ≤ s → (8 : ℝ) < s at hx
    exact hx (by linarith [h11])
  have h13 : (89 / 10) < s := by
    have hx := h (13 : Fin 30)
    change (8 : ℝ) ≤ s → (89 / 10 : ℝ) < s at hx
    exact hx (by linarith [h12])
  have h14 : (191 / 20) < s := by
    have hx := h (14 : Fin 30)
    change (177 / 20 : ℝ) ≤ s → (191 / 20 : ℝ) < s at hx
    exact hx (by linarith [h13])
  have h15 : (101 / 10) < s := by
    have hx := h (15 : Fin 30)
    change (19 / 2 : ℝ) ≤ s → (101 / 10 : ℝ) < s at hx
    exact hx (by linarith [h14])
  have h16 : 11 < s := by
    have hx := h (16 : Fin 30)
    change (101 / 10 : ℝ) ≤ s → (11 : ℝ) < s at hx
    exact hx (by linarith [h15])
  have h17 : 15 < s := by
    have hx := h (17 : Fin 30)
    change (87 / 8 : ℝ) ≤ s → (15 : ℝ) < s at hx
    exact hx (by linarith [h16])
  have h18 : 16 < s := by
    have hx := h (18 : Fin 30)
    change (15 : ℝ) ≤ s → (16 : ℝ) < s at hx
    exact hx (by linarith [h17])
  have h19 : (43 / 2) < s := by
    have hx := h (19 : Fin 30)
    change (16 : ℝ) ≤ s → (43 / 2 : ℝ) < s at hx
    exact hx (by linarith [h18])
  have h20 : (55 / 2) < s := by
    have hx := h (20 : Fin 30)
    change (43 / 2 : ℝ) ≤ s → (55 / 2 : ℝ) < s at hx
    exact hx (by linarith [h19])
  have h21 : (67 / 2) < s := by
    have hx := h (21 : Fin 30)
    change (55 / 2 : ℝ) ≤ s → (67 / 2 : ℝ) < s at hx
    exact hx (by linarith [h20])
  have h22 : (79 / 2) < s := by
    have hx := h (22 : Fin 30)
    change (67 / 2 : ℝ) ≤ s → (79 / 2 : ℝ) < s at hx
    exact hx (by linarith [h21])
  have h23 : (85 / 2) < s := by
    have hx := h (23 : Fin 30)
    change (79 / 2 : ℝ) ≤ s → (85 / 2 : ℝ) < s at hx
    exact hx (by linarith [h22])
  have h24 : (197 / 4) < s := by
    have hx := h (24 : Fin 30)
    change (167 / 4 : ℝ) ≤ s → (197 / 4 : ℝ) < s at hx
    exact hx (by linarith [h23])
  have h25 : (103 / 2) < s := by
    have hx := h (25 : Fin 30)
    change (97 / 2 : ℝ) ≤ s → (103 / 2 : ℝ) < s at hx
    exact hx (by linarith [h24])
  have h26 : 62 < s := by
    have hx := h (26 : Fin 30)
    change (50 : ℝ) ≤ s → (62 : ℝ) < s at hx
    exact hx (by linarith [h25])
  have h27 : 82 < s := by
    have hx := h (27 : Fin 30)
    change (62 : ℝ) ≤ s → (82 : ℝ) < s at hx
    exact hx (by linarith [h26])
  have h28 : 87 < s := by
    have hx := h (28 : Fin 30)
    change (81 : ℝ) ≤ s → (87 : ℝ) < s at hx
    exact hx (by linarith [h27])
  have h29 : 97 < s := by
    have hx := h (29 : Fin 30)
    change (87 : ℝ) ≤ s → (97 : ℝ) < s at hx
    exact hx (by linarith [h28])
  linarith [h29]

theorem finite_of_cells (hc : ∀ i : Fin 30, CellSpec i) : FiniteSpec := by
  intro s hs0 hs97 a ha hF
  obtain ⟨i, hlo, hhi⟩ := cover s hs0 hs97
  exact hc i s hs0 hlo hhi a ha hF


#print axioms finite_of_cells
end Blueprint
end
end

-- ===================== Blueprint.Tail =====================
section


/-! Typed tail contracts. Definitions name obligations; they do not prove them.
The final theorem is only the definitional match to the parent's TailSpec.
-/
noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.Thomson.Tail

def packingHeight : ℝ := (2 * √2 - 1) / 7
def tau : ℝ := 2 * (1 - packingHeight)
def gap : ℝ := 33 / 1000
def radius : ℝ := 3 / 10
def contraction : ℝ := 77 / 100
def ceiling : ℝ := 1547 / 100
def pStart : ℝ := 97 / 2

def squaredDistance (Y : Fin 8 → Point) (i j : Fin 8) : ℝ := ‖Y i - Y j‖ ^ 2
def squaredEnergy (p : ℝ) (Y : Fin 8 → Point) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j, (squaredDistance Y i j) ^ (-p)

def Stationary (p : ℝ) (Y : Fin 8 → Point) : Prop :=
  ∀ γ : ℝ → Fin 8 → Point, γ 0 = Y →
    (∀ i, DifferentiableAt ℝ (fun t => γ t i) 0) →
    (∀ᶠ t in nhds (0 : ℝ), ∀ i, ‖γ t i‖ = 1) →
    HasDerivAt (fun t => squaredEnergy p (γ t)) 0 0

def forceFactor (m : ℝ) : ℝ :=
  (4 + 8 * √((1 - √(1 - m / 4)) / 2)) / √(1 - m / 4) - 3

def ForceSpec : Prop :=
  ∀ (p m : ℝ) (Y : Fin 8 → Point), IsConfiguration Y → 0 < p →
    Stationary p Y → 0 < m → m ≤ 29 / 20 →
    (∀ i j, i ≠ j → m ≤ squaredDistance Y i j) →
    (∃ i j, i ≠ j ∧ squaredDistance Y i j = m) →
    forceFactor m * m ^ (-p) ≤ squaredEnergy p Y

def ForceEndpointSpec : Prop :=
  ∀ (p m m₀ : ℝ) (Y : Fin 8 → Point), IsConfiguration Y → 3 / 2 ≤ p →
    Stationary p Y → 0 < m → m ≤ m₀ → m₀ ≤ 29 / 20 →
    (∀ i j, i ≠ j → m ≤ squaredDistance Y i j) →
    (∃ i j, i ≠ j ∧ squaredDistance Y i j = m) →
    forceFactor m₀ * m₀ ^ (-p) ≤ squaredEnergy p Y

/-- Explicit reference reordering: paper even/odd layers versus target blocks. -/
def cyclicIndex : Fin 8 → Fin 8 := ![0, 4, 1, 5, 2, 6, 3, 7]
def packingReference (i : Fin 8) : Point := X packingHeight (cyclicIndex i)

def productObjective (Y : Fin 8 → Point) (U : Point ≃ₗᵢ[ℝ] Point)
    (σ : Equiv.Perm (Fin 8)) : ℝ :=
  ∏ i : Fin 8, max (inner ℝ (packingReference i) (U (Y (σ i)))) 0

def ProductBoundarySpec : Prop :=
  ∀ (Y : Fin 8 → Point), (∀ i, ‖Y i‖ = 1) →
    (∀ i j, i ≠ j → inner ℝ (Y i) (Y j) ≤ packingHeight + gap / 2) →
    ¬ ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 8)),
      productObjective Y U σ = 239 / 250 ∧
      ∀ (V : Point ≃ₗᵢ[ℝ] Point) (σ' : Equiv.Perm (Fin 8)),
        productObjective Y V σ' ≤ productObjective Y U σ

/-- Existence of a close alignment avoids an infimum convention in the contract. -/
def LocalizationSpec : Prop :=
  ∀ Y : Fin 8 → Point, (∀ i, ‖Y i‖ = 1) →
    (∀ i j, i ≠ j → tau - gap ≤ squaredDistance Y i j) →
    ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 8)),
      (∑ i : Fin 8, ‖U (Y (σ i)) - packingReference i‖ ^ 2) < radius ^ 2

abbrev TangentCoordinates := EuclideanSpace ℝ (Fin 8 × Fin 2)

/-- The final quantified target, without an existential unspecified cutoff. -/
def TailRangeSpec : Prop :=
  ∀ s : ℝ, 97 ≤ s → ∀ a : ℝ,
    a ∈ Set.Ioo (0 : ℝ) 1 → F s a = 0 → IsUniqueMinimizer s (X a)



end Blueprint.Thomson.Tail
end
end

-- ===================== Blueprint.TailLocalCoordinates =====================
section


/-! Exact finite coordinates for the paper's orthographic rotation slice.
The angular tables are the values of cosine/sine at i*pi/4, in cyclicIndex order.
This module defines the common objects; the nearest-chart units prove their
geometric and analytic properties. No local-minimum or CAP fact is assumed. -/
noncomputable section
open Real
open SquareAntiprismVerification (crossVec crossVec_smul_right)
namespace Blueprint.Thomson.Tail

def packingRadius : ℝ := √(1-packingHeight)
def packingZHeight : ℝ := √packingHeight

def angularCos : Fin 8 → ℝ := ![1,1/√2,0,-(1/√2),-1,-(1/√2),0,1/√2]
def angularSin : Fin 8 → ℝ := ![0,1/√2,1,1/√2,0,-(1/√2),-1,-(1/√2)]
def layerSign : Fin 8 → ℝ := ![1,-1,1,-1,1,-1,1,-1]

def azimuthFrame (i : Fin 8) : Point := !₂[-angularSin i,angularCos i,0]
def meridianFrame (i : Fin 8) : Point :=
  !₂[-packingZHeight*angularCos i,-packingZHeight*angularSin i,layerSign i*packingRadius]

def tangentVector (q : TangentCoordinates) (i : Fin 8) : Point :=
  q (i,0) • azimuthFrame i+q (i,1) • meridianFrame i

def rotationVector (q : TangentCoordinates) : Point :=
  ∑ i, crossVec (packingReference i) (tangentVector q i)

theorem crossVec_add_right (x y z : Point) : crossVec x (y+z)=crossVec x y+crossVec x z := by
  ext i
  fin_cases i <;> simp [crossVec] <;> ring

theorem tangentVector_add (q v : TangentCoordinates) (i : Fin 8) :
    tangentVector (q+v) i=tangentVector q i+tangentVector v i := by
  simp only [tangentVector,PiLp.add_apply,add_smul]
  module

theorem tangentVector_smul (c : ℝ) (q : TangentCoordinates) (i : Fin 8) :
    tangentVector (c • q) i=c • tangentVector q i := by
  simp only [tangentVector,PiLp.smul_apply,smul_eq_mul]
  module

def rotationLinearMap : TangentCoordinates →ₗ[ℝ] Point where
  toFun := rotationVector
  map_add' q v := by simp only [rotationVector,tangentVector_add,crossVec_add_right,Finset.sum_add_distrib]
  map_smul' c q := by
    simp only [rotationVector,tangentVector_smul,crossVec_smul_right,Finset.smul_sum,RingHom.id_apply]

def rotationSlice : Submodule ℝ TangentCoordinates := rotationLinearMap.ker

def orthographicChart (q : TangentCoordinates) (i : Fin 8) : Point :=
  √(1-‖tangentVector q i‖^2) • packingReference i+tangentVector q i

#print axioms rotationLinearMap
end Blueprint.Thomson.Tail
end
end

-- ===================== Blueprint.TailContactData =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail

/-- Cyclic contacts: shift one joins the layers; shift two lies within a layer. -/
abbrev ContactIndex := Fin 8 × Fin 2

def contactNext (e : ContactIndex) : Fin 8 := e.1 + if e.2=0 then 1 else 2

def contactPair (e : ContactIndex) : Fin 8 × Fin 8 :=
  (min e.1 (contactNext e),max e.1 (contactNext e))

def cyclicContactPairs : Finset (Fin 8 × Fin 8) := Finset.univ.image contactPair

def IsCyclicContact (i j : Fin 8) : Prop := j=i+1 ∨ j=i+2 ∨ i=j+1 ∨ i=j+2
instance (i j : Fin 8) : Decidable (IsCyclicContact i j) := by unfold IsCyclicContact; infer_instance

def contactKappa : ℝ := 1+1/Real.sqrt 2

def contactWeight (e : ContactIndex) : ℝ := if e.2=0 then 1 else contactKappa

def contactTotalWeight : ℝ := 16+4*Real.sqrt 2

end Blueprint.Thomson.Tail
end
end

-- ===================== Blueprint.FiniteDefinitions =====================
section


/-! Fixed finite-proof representations. Enumeration, degree and analytic theorems
are separate work items. No theorem from the admitted root showcase is imported. -/
noncomputable section
open Real
open scoped BigOperators

namespace Blueprint.Thomson.Finite

abbrev Configuration := Fin 8 → Point
abbrev Poly3 := MvPolynomial (Fin 3) ℝ
abbrev Tag := ℕ × ℕ × ℕ

def aInf : ℝ := (2 * √2 - 1) / 7
def aS (s : ℝ) : ℝ := SquareAntiprismVerification.aStar s
def physical (a : ℝ) : Prop := aInf < a ∧ a < 1 / 3

/-- Contact order in the source: A, B, C, D. -/
def contacts (a : ℝ) : Fin 4 → ℝ :=
  ![a, 2 * a - 1, -a + (1 - a) / √2, -a - (1 - a) / √2]

/-- Entire normalization used at and near the logarithmic endpoint. -/
def phi (s t : ℝ) : ℝ :=
  if s = 0 then -(1 / 2 : ℝ) * log (2 - 2 * t)
  else ((2 - 2 * t) ^ (-s / 2) - 1) / s

def PairSum (f : Fin 8 → Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j, f i j

def DistinctSum (f : Fin 8 → Fin 8 → Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
    if i ≠ j ∧ j ≠ k ∧ k ≠ i then f i j k else 0

def Ehat (s : ℝ) (Y : Configuration) : ℝ :=
  PairSum (fun i j => phi s (inner ℝ (Y i) (Y j)))

def tagWeight (t : Tag) : ℕ := t.1 + 2 * t.2.1 + 3 * t.2.2

/-- Mathematical index set; ordered export lists must prove their enumeration. -/
def InvariantTags (D : ℕ) : Finset Tag :=
  ((Finset.range (D + 1)).product
    ((Finset.range (D + 1)).product (Finset.range (D + 1)))).filter
      (fun t => tagWeight t ≤ D)

def RetainedTags (D : ℕ) : Finset Tag :=
  (InvariantTags D).erase (0, 0, 0) |>.erase (2, 0, 0)

def sigma : Poly3 := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
def e2 : Poly3 := MvPolynomial.X 0 * MvPolynomial.X 1 +
  MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2
def e3 : Poly3 := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
def invariantMonomial (t : Tag) : Poly3 := sigma ^ t.1 * e2 ^ t.2.1 * e3 ^ t.2.2

@[simp] theorem phi_zero (t : ℝ) : phi 0 t = -(1 / 2 : ℝ) * log (2 - 2 * t) := by
  simp [phi]

theorem phi_of_ne_zero (s t : ℝ) (hs : s ≠ 0) :
    phi s t = ((2 - 2 * t) ^ (-s / 2) - 1) / s := by
  simp [phi, hs]

theorem aS_mem_and_root (s : ℝ) (hs : 0 ≤ s) :
    aS s ∈ Set.Ioo (0 : ℝ) 1 ∧ F s (aS s) = 0 :=
  SquareAntiprismVerification.aStar_spec s hs

theorem candidate_is_configuration (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsConfiguration (X a) := Blueprint.antiprism_is_configuration a ha

#print axioms phi_zero
#print axioms phi_of_ne_zero
#print axioms aS_mem_and_root
end Blueprint.Thomson.Finite
end
end

-- ===================== Blueprint.TailEulerArithmetic =====================
section


noncomputable section
open Real
open scoped BigOperators
namespace Blueprint.TailEulerArithmetic

/-- A concave function with equal endpoint values lies above that value. -/
theorem concave_endpoint_lower {f : ℝ → ℝ} {a b x L : ℝ}
    (hab : a ≤ b) (hf : ConcaveOn ℝ (Set.Icc a b) f)
    (ha : f a = L) (hb : f b = L) (hx : x ∈ Set.Icc a b) : L ≤ f x := by
  have h := hf.min_le_of_mem_Icc (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩) hx
  simpa [ha, hb] using h

/-- Exact Euler count from the angle sum, the weak permutation Euler bound,
and the elementary rhombus excess lower bound. No planar topology is assumed. -/
theorem euler_count_of_excess (T Q E : ℕ) (α S₄ : ℝ)
    (hD : 3 * T + 4 * Q = 2 * E)
    (hweak : 12 ≤ T + 2 * Q)
    (hα : 2 * Real.pi / 5 < α)
    (hquad : 2 * (Q : ℝ) * (3 * α - Real.pi) ≤ S₄)
    (htotal : (T : ℝ) * (3 * α - Real.pi) + S₄ =
      (16 - ((T : ℝ) + 2 * (Q : ℝ))) * Real.pi) :
    T + 2 * Q = 12 := by
  have hbound : 3 * ((T : ℝ) + 2 * (Q : ℝ)) * α ≤ 16 * Real.pi := by
    nlinarith
  have hαpos : 0 < α := by linarith [Real.pi_pos]
  have hlt : T + 2 * Q < 14 := by
    by_contra hn
    have h14 : 14 ≤ T + 2 * Q := by omega
    have h14r : (14 : ℝ) ≤ (T : ℝ) + 2 * (Q : ℝ) := by exact_mod_cast h14
    have hm := mul_le_mul_of_nonneg_right h14r hαpos.le
    nlinarith [Real.pi_pos]
  omega

#print axioms concave_endpoint_lower
#print axioms euler_count_of_excess

end Blueprint.TailEulerArithmetic
end
end

-- ===================== Blueprint.CAPContracts =====================
section


/-!
Concrete representations for the all-s CAP implementation. These definitions
and the elementary lemmas below do not prove any numerical certificate or
analytic operation soundness. In particular `Valid` is a proposition to prove,
not an axiom obtained by constructing a data record.
-/
noncomputable section
open scoped BigOperators

namespace Blueprint.CAP

structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

namespace Box

def WellFormed (I : Box) : Prop := I.lo ≤ I.hi

def Contains (I : Box) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def point (q : ℚ) : Box := ⟨q, q⟩

def AddGate (I J K : Box) : Prop := K.lo ≤ I.lo + J.lo ∧ I.hi + J.hi ≤ K.hi

def MulGate (I J K : Box) : Prop :=
  ∀ x ∈ ({I.lo, I.hi} : Finset ℚ), ∀ y ∈ ({J.lo, J.hi} : Finset ℚ),
    K.lo ≤ x * y ∧ x * y ≤ K.hi

def InvGate (I K : Box) : Prop :=
  (0 < I.lo ∨ I.hi < 0) ∧ K.lo ≤ 1 / I.hi ∧ 1 / I.lo ≤ K.hi

def SqrtGate (I K : Box) : Prop :=
  0 ≤ I.lo ∧ 0 ≤ K.lo ∧ K.lo ^ 2 ≤ I.lo ∧ I.hi ≤ K.hi ^ 2















end Box

def cellDomain : Set ℝ := Set.Icc (-1) 1

def scalarEval {N : ℕ} (a : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k, a k * x ^ k.val

structure TM (N : ℕ) where
  coeff : Fin (N + 1) → Box
  error : ℚ

namespace TM

def CoeffContains {N : ℕ} (M : TM N) (a : Fin (N + 1) → ℝ) : Prop :=
  ∀ k, (M.coeff k).Contains (a k)

def Valid {N : ℕ} (M : TM N) (f : ℝ → ℝ) : Prop :=
  0 ≤ M.error ∧ ∃ a : Fin (N + 1) → ℝ,
    M.CoeffContains a ∧ ∀ x ∈ cellDomain,
      |f x - scalarEval a x| ≤ (M.error : ℝ)

/-- A selected coefficient vector is shared by all cell coordinates and all
uses of this witness. In proofs, select it once before invoking operation
recurrences; do not select unrelated vectors at individual cell points. -/
structure Witness {N : ℕ} (M : TM N) (f : ℝ → ℝ) where
  coeff : Fin (N + 1) → ℝ
  coeff_mem : M.CoeffContains coeff
  error_nonneg : 0 ≤ M.error
  remainder : ∀ x ∈ cellDomain, |f x - scalarEval coeff x| ≤ (M.error : ℝ)









def pointPolynomial {N : ℕ} (a : Fin (N + 1) → ℚ) : TM N :=
  ⟨fun k => Box.point (a k), 0⟩








/-- The same lower bound applies to the polynomial, represented function,
and their connecting segments. Proving this is an explicit numeric gate. -/
def CommonPositiveHull {N : ℕ} (M : TM N) (I : Box) (μ : ℚ) : Prop :=
  0 < μ ∧ μ ≤ I.lo ∧ ∀ a : Fin (N + 1) → ℝ,
    M.CoeffContains a → ∀ x ∈ cellDomain, ∀ r : ℝ,
      |r| ≤ (M.error : ℝ) → I.Contains (scalarEval a x + r)

end TM

structure MatrixTM (N m n : ℕ) where
  coeff : Fin (N + 1) → Matrix (Fin m) (Fin n) Box
  error : Matrix (Fin m) (Fin n) ℚ

def matrixEval {N m n : ℕ}
    (a : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ) (x : ℝ) :
    Matrix (Fin m) (Fin n) ℝ := fun i j => ∑ k, a k i j * x ^ k.val

def MatrixTM.Valid {N m n : ℕ} (M : MatrixTM N m n)
    (f : ℝ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M.error i j) ∧
  ∃ a : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ,
    (∀ k i j, (M.coeff k i j).Contains (a k i j)) ∧
    ∀ x ∈ cellDomain, ∀ i j,
      |f x i j - matrixEval a x i j| ≤ (M.error i j : ℝ)

def evalQPoly (p : Polynomial ℚ) (a : ℝ) : ℝ :=
  p.eval₂ (algebraMap ℚ ℝ) a

structure RatFun where
  rational : Polynomial ℚ
  irrational : Polynomial ℚ
  denominator : Polynomial ℚ

def RatFun.DefinedAt (f : RatFun) (a : ℝ) : Prop :=
  evalQPoly f.denominator a ≠ 0

def RatFun.eval (f : RatFun) (a : ℝ) : ℝ :=
  (evalQPoly f.rational a + Real.sqrt 2 * evalQPoly f.irrational a) /
    evalQPoly f.denominator a

def RatFun.zero : RatFun := ⟨0, 0, 1⟩

def RatFun.one : RatFun := ⟨1, 0, 1⟩

/-- Unreduced arithmetic is intentional: no gcd or cancellation oracle is
needed to represent a coefficient in the linkage plan. -/
def RatFun.add (f g : RatFun) : RatFun :=
  ⟨f.rational * g.denominator + g.rational * f.denominator,
   f.irrational * g.denominator + g.irrational * f.denominator,
   f.denominator * g.denominator⟩

def RatFun.mul (f g : RatFun) : RatFun :=
  ⟨f.rational * g.rational + 2 * f.irrational * g.irrational,
   f.rational * g.irrational + f.irrational * g.rational,
   f.denominator * g.denominator⟩

/-- A predecessor is in Fin j, so an acyclic plan cannot read a missing or
future value. No getD/default-zero operation is part of this representation. -/
inductive LinearStep (inputs prior : ℕ) where
  | input (i : Fin inputs)
  | zero
  | add (i j : Fin prior)
  | scale (c : RatFun) (i : Fin prior)

structure LinearPlan (n : ℕ) where
  length : ℕ
  step : (j : Fin length) → LinearStep n j.val
  output : Fin n → Fin length

def earlier {len : ℕ} (j : Fin len) (i : Fin j.val) : Fin len :=
  ⟨i.val, i.isLt.trans j.isLt⟩

def LinearPlan.Values {n : ℕ} (P : LinearPlan n) (a : ℝ)
    (input : Fin n → ℝ) (values : Fin P.length → ℝ) : Prop :=
  ∀ j, values j = match P.step j with
    | .input i => input i
    | .zero => 0
    | .add i k => values (earlier j i) + values (earlier j k)
    | .scale c i => c.eval a * values (earlier j i)

def LinearPlan.DefinedAt {n : ℕ} (P : LinearPlan n) (a : ℝ) : Prop :=
  ∀ j, match P.step j with
    | .scale c _ => c.DefinedAt a
    | _ => True

def LinearPlan.Outputs {n : ℕ} (P : LinearPlan n) (a : ℝ)
    (input output : Fin n → ℝ) : Prop :=
  P.DefinedAt a ∧ ∃ values, P.Values a input values ∧
    ∀ i, output i = values (P.output i)

def squaredEuclidean {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, (v i) ^ 2

def quadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * M i j * v j

def QuadraticBound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∀ v : Fin n → ℝ, |quadratic M v| ≤ γ * squaredEuclidean v

def FloorGate (δ θ γ : ℚ) : Prop :=
  0 < δ ∧ 0 ≤ γ ∧ γ < δ * (1 - θ)


























end Blueprint.CAP
end
end

-- ===================== Blueprint.FiniteJetPilot =====================
section


/-! A complete representative analytic leaf, including the logarithmic branch.
Higher jets, Rolle/Hermite and the full finite theorem remain separate work. -/
noncomputable section
open Real
namespace Blueprint.Thomson.Finite

theorem hasDerivAt_phi (s t : ℝ) (_hs : 0 ≤ s) (ht : t < 1) :
    HasDerivAt (phi s) ((2 - 2 * t) ^ (-1 - s / 2)) t := by
  have hdpos : 0 < 2 - 2 * t := by linarith
  have hd : HasDerivAt (fun x : ℝ => 2 - 2 * x) (-2) t := by
    convert! (hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id t).const_mul 2) using 1 <;> norm_num
  by_cases hs : s = 0
  · subst s
    have h := (hd.log (ne_of_gt hdpos)).const_mul (-(1 / 2 : ℝ))
    convert! h using 1
    · ext x
      simp [phi]
    · simp only [zero_div, sub_zero, Real.rpow_neg_one]
      ring
  · have h := ((hd.rpow_const (p := -s / 2) (Or.inl (ne_of_gt hdpos))).sub_const 1).div_const s
    convert! h using 1
    · ext x
      simp [phi, hs]
    · have he : -s / 2 - 1 = -1 - s / 2 := by ring
      rw [he]
      field_simp [hs]

#print axioms hasDerivAt_phi
end Blueprint.Thomson.Finite
end
end
