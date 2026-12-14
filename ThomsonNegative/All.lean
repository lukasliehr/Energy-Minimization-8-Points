import Mathlib

/-! Amalgamation (`tools/pilot/merge.py`) of 9 modules, in this order:
  ThomsonNegative.GramFactors
  ThomsonNegative.Definitions
  ThomsonNegative.Series
  ThomsonNegative.SeriesIdentity
  ThomsonNegative.Energy
  ThomsonNegative.Root
  ThomsonNegative.Auxiliary
  ThomsonNegative.RootBridge
  ThomsonNegative.SeriesTail
-/

-- ===================== ThomsonNegative.GramFactors =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative
























end ThomsonNegative
end
end

-- ===================== ThomsonNegative.Definitions =====================
section


/-! Definitions copied from the local showcase; no proof placeholders. -/

noncomputable section
open Real
open scoped BigOperators

namespace ThomsonNegative

/-! ## Configurations and energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Eight distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 8 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The normalized energy `E_s`, summed over the 28 unordered pairs; `s = 0` is logarithmic.
For `s < 0`, division by `s` is essential: minimizing this energy maximizes
the unnormalized sum of distance powers. Omitting the additive constant
`-28 / s` from the manuscript does not change the minimizers.
For real exponents, `d ^ t` denotes the real power `Real.rpow d t`. -/
def E (s : ℝ) (Y : Fin 8 → Point) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i < j,
    if s = 0 then -log ‖Y i - Y j‖ else ‖Y i - Y j‖ ^ (-s) / s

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

end ThomsonNegative
end
end

-- ===================== ThomsonNegative.Series =====================
section


/-!
Positive coefficient recurrence for the rescaled auxiliary potential.
`seriesCoeff q n = (q+1)...(q+n)/(n+2)!`.
The separate identification with the Riesz potential is required before this
series can discharge an energy obligation.
-/

noncomputable section
open scoped BigOperators
namespace ThomsonNegative

def seriesCoeff (q : ℝ) : ℕ → ℝ
  | 0 => 1/2
  | n+1 => seriesCoeff q n * (q+n+1) / (n+3)

/-- Uniform coefficient bounds, including both removable endpoints. -/
theorem seriesCoeff_bounds (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 < seriesCoeff q n ∧ seriesCoeff q n * (n+2) ≤ 1 := by
  induction n with
  | zero => norm_num [seriesCoeff]
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hp : (0 : ℝ) < n+3 := by positivity
    constructor
    · simp only [seriesCoeff]
      exact div_pos (mul_pos ih.1 (by linarith [hq.1])) hp
    · simp only [seriesCoeff, Nat.cast_add, Nat.cast_one]
      have he : (n : ℝ)+1+2 = n+3 := by ring
      rw [he, div_mul_cancel₀ _ (ne_of_gt hp)]
      nlinarith [hq.2]

/-- The coefficient sequence decreases; this also simplifies tail bounds. -/
theorem seriesCoeff_antitone (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (seriesCoeff q) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [seriesCoeff]
  apply (div_le_iff₀ (show (0 : ℝ) < n+3 by positivity)).mpr
  apply mul_le_mul_of_nonneg_left _ (seriesCoeff_bounds q hq n).1.le
  linarith [hq.2]

/-- Each potential-series term is dominated by a geometric term. -/
theorem seriesTerm_bound (q x : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ seriesCoeff q n * x^(n+2) ∧
    seriesCoeff q n * x^(n+2) ≤ x^(n+2) / (n+2) := by
  have hn : (0 : ℝ) < n+2 := by positivity
  have hc : seriesCoeff q n ≤ 1/(n+2) :=
    (le_div_iff₀ hn).mpr (seriesCoeff_bounds q hq n).2
  refine ⟨mul_nonneg (seriesCoeff_bounds q hq n).1.le (pow_nonneg hx _), ?_⟩
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using
    mul_le_mul_of_nonneg_right hc (pow_nonneg hx (n+2))

#print axioms seriesCoeff_bounds
#print axioms seriesCoeff_antitone
#print axioms seriesTerm_bound
end ThomsonNegative
end
end

-- ===================== ThomsonNegative.SeriesIdentity =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative

lemma choose_step (a : ℝ) (n : ℕ) :
    Ring.choose a (n+1) = Ring.choose a n * (a-n) / (n+1) := by
  simp only [Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, pow_one, smul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev]
  ring

/-- The Taylor coefficients of the Riesz power beyond its affine part. -/
lemma riesz_choose_coeff (q : ℝ) (n : ℕ) :
    Ring.choose (1-q) (n+2) * (-1 : ℝ)^(n+2) =
      -q*(1-q)*seriesCoeff q n := by
  induction n with
  | zero =>
    rw [show (0+2 : ℕ)=1+1 by rfl,choose_step,Ring.choose_one_right]
    norm_num [seriesCoeff]
    ring
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,choose_step,pow_succ]
    simp only [seriesCoeff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have he :
        Ring.choose (1-q) (n+2) * ((1-q)-(n+2)) / ((n+2)+1) *
          ((-1 : ℝ)^(n+2)*(-1)) =
        (Ring.choose (1-q) (n+2) * (-1 : ℝ)^(n+2)) * (q+n+1)/(n+3) := by ring
    rw [he,ih]
    ring

/-- Closed form on the open parameter interval. This is the potential with
its constant and centroid parts removed, after a positive rescaling. -/
def normalizedAux (q x : ℝ) : ℝ :=
  (1-(1-q)*x-(1-x)^(1-q))/(q*(1-q))

/-- The positive-coefficient series is exactly the rescaled Riesz potential. -/
theorem normalizedAux_hasSum (q x : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hx : |x| < 1) :
    HasSum (fun n => seriesCoeff q n * x^(n+2)) (normalizedAux q x) := by
  have hball : -x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.dist_eq, abs_neg] using hx
  have hb := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1-q)).hasSum hball
  simp only [zero_add, binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, add_neg_cancel_right, ← sub_eq_add_neg] at hb
  have ht : HasSum (fun n => Ring.choose (1-q) (n+2) * (-x)^(n+2))
      ((1-x)^(1-q)-1+(1-q)*x) := by
    apply (hasSum_nat_add_iff (f := fun n : ℕ => Ring.choose (1-q) n * (-x)^n) 2).mpr
    convert! hb using 1
    simp [Finset.sum_range_succ, Ring.choose_zero_right, Ring.choose_one_right]
    ring
  have hc : -q*(1-q) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq.1.ne') (by linarith [hq.2])
  have he (n : ℕ) :
      Ring.choose (1-q) (n+2) * (-x)^(n+2) / (-q*(1-q)) =
        seriesCoeff q n * x^(n+2) := by
    rw [neg_pow]
    rw [← mul_assoc,riesz_choose_coeff]
    field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
  convert! ht.div_const (-q*(1-q)) using 1
  · funext n
    exact (he n).symm
  · unfold normalizedAux
    field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
    ring

#print axioms normalizedAux_hasSum
end ThomsonNegative
end
end

-- ===================== ThomsonNegative.Energy =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative

def pairSum (f : Fin 8 → Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8 with i<j, f i j













lemma pairSum_const (c : ℝ) : pairSum (fun _ _ => c) = 28*c := by
  have hn : (∑ i : Fin 8, (Finset.univ.filter (fun j : Fin 8 => i<j)).card) = 28 := by
    decide +kernel
  simp only [pairSum,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,← Nat.cast_sum,hn,Nat.cast_ofNat]

/-- Exact centroid identity. It does not assume distinctness. -/
theorem pair_inner_centroid (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖=1) :
    pairSum (fun i j => inner ℝ (Y i) (Y j)) = (‖∑ i,Y i‖^2-8)/2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner,inner_sum]
  simp [pairSum,Fin.sum_univ_succ,Finset.sum_filter,real_inner_comm,real_inner_self_eq_norm_sq,hY]
  ring

lemma pairSum_add (f g : Fin 8 → Fin 8 → ℝ) :
    pairSum (fun i j => f i j+g i j) = pairSum f+pairSum g := by
  simp [pairSum,Finset.sum_add_distrib]

lemma pairSum_mul (c : ℝ) (f : Fin 8 → Fin 8 → ℝ) :
    pairSum (fun i j => c*f i j) = c*pairSum f := by
  simp [pairSum,Finset.mul_sum]

/-- The auxiliary pair potential in the polynomial-series coordinate. -/
def auxEnergy (q : ℝ) (Y : Fin 8 → Point) : ℝ :=
  pairSum (fun i j => normalizedAux q ((1+inner ℝ (Y i) (Y j))/2))

/-- Remove the constant and centroid terms before constructing a certificate. -/
theorem potential_decomposition (q x : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hx : x ≤ 1) :
    (4*(1-x))^(1-q)/(2*q-2) =
      (4:ℝ)^(1-q)/(2*q-2)+2*(4:ℝ)^(-q)*x+
        2*q*(4:ℝ)^(-q)*normalizedAux q x := by
  have hp : (4:ℝ)^(1-q) = 4*(4:ℝ)^(-q) := by
    rw [show 1-q = 1+(-q) by ring,Real.rpow_add (by norm_num),Real.rpow_one]
  rw [Real.mul_rpow (by norm_num) (by linarith),hp]
  unfold normalizedAux
  rw [show 2*q-2 = -2*(1-q) by ring]
  field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
  ring

/-- Squared distance and inner-product powers agree, including zero distance. -/
theorem pair_power (q : ℝ) (y z : Point) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    ‖y-z‖^(-(2*q-2)) = (4*(1-(1+inner ℝ y z)/2))^(1-q) := by
  have hd : ‖y-z‖^2 = 4*(1-(1+inner ℝ y z)/2) := by
    rw [norm_sub_sq_real,hy,hz]
    ring
  calc
    _ = ‖y-z‖^((2:ℝ)*(1-q)) := by congr 1; ring
    _ = (‖y-z‖^(2:ℝ))^(1-q) := Real.rpow_mul (norm_nonneg _) _ _
    _ = _ := by rw [Real.rpow_two,hd]

/-- Exact energy decomposition; this is the bridge back to the showcase. -/
theorem energy_decomposition (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (Y : Fin 8 → Point) (hY : ∀ i, ‖Y i‖=1) :
    E (2*q-2) Y = 28*((4:ℝ)^(1-q)/(2*q-2))+
      (4:ℝ)^(-q)*(24+‖∑ i,Y i‖^2/2)+2*q*(4:ℝ)^(-q)*auxEnergy q Y := by
  have hp (i j : Fin 8) :
      ‖Y i-Y j‖^(-(2*q-2))/(2*q-2) =
        (4:ℝ)^(1-q)/(2*q-2)+(4:ℝ)^(-q)*(1+inner ℝ (Y i) (Y j))+
          2*q*(4:ℝ)^(-q)*normalizedAux q ((1+inner ℝ (Y i) (Y j))/2) := by
    rw [pair_power q (Y i) (Y j) (hY i) (hY j)]
    have hd := sq_nonneg ‖Y i-Y j‖
    rw [norm_sub_sq_real,hY i,hY j] at hd
    have hx : (1+inner ℝ (Y i) (Y j))/2 ≤ 1 := by nlinarith
    rw [potential_decomposition q _ hq hx]
    ring
  simp only [E,if_neg (show 2*q-2 ≠ 0 by linarith [hq.2])]
  change pairSum (fun i j => ‖Y i-Y j‖^(-(2*q-2))/(2*q-2)) = _
  simp_rw [hp]
  rw [pairSum_add,pairSum_add,pairSum_const,pairSum_mul,pairSum_mul]
  change 28*((4:ℝ)^(1-q)/(2*q-2))+
    (4:ℝ)^(-q)*pairSum (fun i j => 1+inner ℝ (Y i) (Y j))+
    2*q*(4:ℝ)^(-q)*auxEnergy q Y = _
  rw [pairSum_add,pairSum_const,pair_inner_centroid Y hY]
  ring

/-- Auxiliary optimality suffices: the discarded centroid term is nonnegative. -/
theorem energy_le_of_auxEnergy_le (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (Y Z : Fin 8 → Point) (hY : ∀ i, ‖Y i‖=1) (hZ : ∀ i, ‖Z i‖=1)
    (hcentroid : ∑ i,Z i=0) (haux : auxEnergy q Z ≤ auxEnergy q Y) :
    E (2*q-2) Z ≤ E (2*q-2) Y := by
  rw [energy_decomposition q hq Y hY,energy_decomposition q hq Z hZ,hcentroid]
  simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero]
  have hs : 0 < (4:ℝ)^(-q) := Real.rpow_pos_of_pos (by norm_num) _
  have hm := mul_le_mul_of_nonneg_left haux (show 0 ≤ 2*q*(4:ℝ)^(-q) by positivity [hq.1])
  have hn := mul_nonneg hs.le (sq_nonneg ‖∑ i,Y i‖)
  nlinarith
























/-- The candidate's centroid vanishes identically, even without height bounds. -/
theorem antiprism_centroid (a : ℝ) : ∑ i : Fin 8, X a i=0 := by
  ext j
  fin_cases j <;> simp [X,Fin.sum_univ_succ] <;> ring









#print axioms antiprism_centroid


#print axioms potential_decomposition
#print axioms energy_decomposition
#print axioms energy_le_of_auxEnergy_le


#print axioms pair_inner_centroid
end ThomsonNegative
end
end

-- ===================== ThomsonNegative.Root =====================
section


/-!
Analytic root existence and uniqueness for the entire range `s > -2`.
Monotonicity and the upper-end argument adapt the read-only ThomsonV2
`Lean_Code/Parameter.lean`; the Jensen argument at zero is new.
-/

noncomputable section
open Real
namespace ThomsonNegative

def q (s : ℝ) : ℝ := 1 + s / 2

lemma sqrt_two_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

lemma sqrt_two_lt_two : √(2 : ℝ) < 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith

lemma one_lt_sqrt_two : 1 < √(2 : ℝ) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := sqrt_two_pos
  nlinarith


lemma q_pos (s : ℝ) (hs : -2 < s) : 0 < q s := by
  unfold q
  linarith

lemma dA_pos {a : ℝ} (ha : a < 1) : 0 < dA a := by
  unfold dA
  linarith

lemma dB_pos {a : ℝ} (ha : a < 1) : 0 < dB a := by
  unfold dB
  linarith

lemma dC_pos {a : ℝ} (ha : 0 ≤ a) : 0 < dC a := by
  unfold dC
  have hs₂ := sqrt_two_pos
  have hs₂' := sqrt_two_lt_two
  nlinarith

lemma dD_pos {a : ℝ} (ha : 0 ≤ a) : 0 < dD a := by
  unfold dD
  have hs₂ := sqrt_two_pos
  have hs₂' := sqrt_two_lt_two
  nlinarith

lemma rpow_neg_lt_rpow_neg {x y p : ℝ} (hx : 0 < x) (hxy : x < y) (hp : 0 < p) :
    y ^ (-p) < x ^ (-p) := by
  rw [Real.rpow_neg (le_of_lt hx), Real.rpow_neg (le_of_lt (hx.trans hxy))]
  simpa only [one_div] using one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hx p)
    (Real.rpow_lt_rpow (le_of_lt hx) hxy hp)

lemma F_strictMonoOn (s : ℝ) (hs : -2 < s) : StrictMonoOn (F s) (Set.Ico 0 1) := by
  intro a ha b hb hab
  have hq := q_pos s hs
  have hAa : 0 < dA a := dA_pos ha.2
  have hAb : 0 < dA b := dA_pos hb.2
  have hBa : 0 < dB a := dB_pos ha.2
  have hBb : 0 < dB b := dB_pos hb.2
  have hCa : 0 < dC a := dC_pos ha.1
  have hCb : 0 < dC b := dC_pos hb.1
  have hDa : 0 < dD a := dD_pos ha.1
  have hDb : 0 < dD b := dD_pos hb.1
  have hdA : dA b < dA a := by unfold dA; linarith
  have hdB : dB b < dB a := by unfold dB; linarith
  have hdC : dC a < dC b := by
    unfold dC
    have : 0 < 2 + √(2 : ℝ) := by positivity
    nlinarith
  have hdD : dD a < dD b := by
    unfold dD
    have : 0 < 2 - √(2 : ℝ) := sub_pos.2 sqrt_two_lt_two
    nlinarith
  have hA := rpow_neg_lt_rpow_neg hAb hdA hq
  have hB := rpow_neg_lt_rpow_neg hBb hdB hq
  have hC := rpow_neg_lt_rpow_neg hCa hdC hq
  have hD := rpow_neg_lt_rpow_neg hDa hdD hq
  have hA' : 16 * dA a ^ (-q s) < 16 * dA b ^ (-q s) :=
    mul_lt_mul_of_pos_left hA (by norm_num)
  have hB' : 16 * dB a ^ (-q s) < 16 * dB b ^ (-q s) :=
    mul_lt_mul_of_pos_left hB (by norm_num)
  have hC' : 8 * (2 + √2) * dC b ^ (-q s) < 8 * (2 + √2) * dC a ^ (-q s) :=
    mul_lt_mul_of_pos_left hC (by positivity)
  have hD' : 8 * (2 - √2) * dD b ^ (-q s) < 8 * (2 - √2) * dD a ^ (-q s) :=
    mul_lt_mul_of_pos_left hD (mul_pos (by norm_num) (sub_pos.2 sqrt_two_lt_two))
  simp only [F]
  dsimp only [q] at *
  linarith

lemma continuousAt_F (s a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) : ContinuousAt (F s) a := by
  have hA : ContinuousAt (fun x => dA x ^ (-q s)) a :=
    (Real.continuousAt_rpow_const (dA a) (-q s) (Or.inl (ne_of_gt (dA_pos ha1)))).comp
      (by unfold dA; fun_prop)
  have hB : ContinuousAt (fun x => dB x ^ (-q s)) a :=
    (Real.continuousAt_rpow_const (dB a) (-q s) (Or.inl (ne_of_gt (dB_pos ha1)))).comp
      (by unfold dB; fun_prop)
  have hC : ContinuousAt (fun x => dC x ^ (-q s)) a :=
    (Real.continuousAt_rpow_const (dC a) (-q s) (Or.inl (ne_of_gt (dC_pos ha0)))).comp
      (by unfold dC; fun_prop)
  have hD : ContinuousAt (fun x => dD x ^ (-q s)) a :=
    (Real.continuousAt_rpow_const (dD a) (-q s) (Or.inl (ne_of_gt (dD_pos ha0)))).comp
      (by unfold dD; fun_prop)
  unfold F
  dsimp only [q] at *
  fun_prop


/-- A two-point Jensen inequality removes the numerical lower-end root test. -/
lemma F_zero_neg (s : ℝ) (hs : -2 < s) : F s 0 < 0 := by
  have hq := q_pos s hs
  have hr := sqrt_two_pos
  have hr2 := sqrt_two_lt_two
  have hs2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let x : ℝ := (2 + √2) / 2
  let y : ℝ := (2 - √2) / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; linarith
  have hmean : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = 1 := by dsimp [x,y]; ring
  have hj := (convexOn_rpow (show 1 ≤ q s + 1 by linarith)).2
    hx.le hy.le (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  simp only [smul_eq_mul, hmean, Real.one_rpow] at hj
  have hcx : dC 0 = x⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ (ne_of_gt hx)).mp
    dsimp [dC,x]
    nlinarith
  have hdy : dD 0 = y⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ (ne_of_gt hy)).mp
    dsimp [dD,y]
    nlinarith
  have hC : 8 * (2 + √2) * dC 0 ^ (-q s) = 16 * x ^ (q s + 1) := by
    rw [hcx, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg,
      Real.rpow_add hx, Real.rpow_one]
    dsimp [x]
    ring
  have hD : 8 * (2 - √2) * dD 0 ^ (-q s) = 16 * y ^ (q s + 1) := by
    rw [hdy, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_neg,
      Real.rpow_add hy, Real.rpow_one]
    dsimp [y]
    ring
  have hA : dA 0 ^ (-q s) < 1 := by
    simpa [dA] using rpow_neg_lt_rpow_neg (x := (1 : ℝ)) (y := 2)
      (by norm_num) (by norm_num) hq
  have hB : dB 0 ^ (-q s) < 1 := by
    simpa [dB] using rpow_neg_lt_rpow_neg (x := (1 : ℝ)) (y := 4)
      (by norm_num) (by norm_num) hq
  simp only [F]
  dsimp only [q] at *
  rw [hC,hD]
  linarith

lemma F_three_fourths_pos (s : ℝ) (hs : -2 < s) : F s (3 / 4) > 0 := by
  have hq := q_pos s hs
  have hA : 1 < dA (3 / 4) ^ (-q s) := by
    have h := rpow_neg_lt_rpow_neg (x := (1 / 2 : ℝ)) (y := 1) (by norm_num) (by norm_num) hq
    convert h using 1 <;> norm_num [dA, Real.one_rpow]
  have hB : dB (3 / 4) ^ (-q s) = 1 := by norm_num [dB, Real.one_rpow]
  have hcBase : 1 < dC (3 / 4) := by
    unfold dC
    nlinarith [sqrt_two_lt_two]
  have hdBase : 1 < dD (3 / 4) := by
    unfold dD
    nlinarith [sqrt_two_pos, sqrt_two_lt_two]
  have hC : dC (3 / 4) ^ (-q s) < 1 := by
    simpa only [Real.one_rpow] using
      rpow_neg_lt_rpow_neg (x := (1 : ℝ)) (y := dC (3 / 4)) (by norm_num) hcBase hq
  have hD : dD (3 / 4) ^ (-q s) < 1 := by
    simpa only [Real.one_rpow] using
      rpow_neg_lt_rpow_neg (x := (1 : ℝ)) (y := dD (3 / 4)) (by norm_num) hdBase hq
  have hA' : 16 < 16 * dA (3 / 4) ^ (-q s) :=
    by simpa only [mul_one] using
      mul_lt_mul_of_pos_left hA (by norm_num : (0 : ℝ) < 16)
  have hC' : 8 * (2 + √2) * dC (3 / 4) ^ (-q s) < 8 * (2 + √2) :=
    by
      have hc : 0 < 8 * (2 + √(2 : ℝ)) := by nlinarith [sqrt_two_pos]
      have ht := mul_lt_mul_of_pos_left hC hc
      simpa only [mul_one] using ht
  have hD' : 8 * (2 - √2) * dD (3 / 4) ^ (-q s) < 8 * (2 - √2) :=
    by
      have hd : 0 < 8 * (2 - √(2 : ℝ)) :=
        mul_pos (by norm_num) (sub_pos.2 sqrt_two_lt_two)
      have ht := mul_lt_mul_of_pos_left hD hd
      simpa only [mul_one] using ht
  simp only [F]
  dsimp only [q] at *
  rw [hB]
  nlinarith

/-- Paper Lemma 2.1, existence and uniqueness portion. -/
theorem F_root_exists_unique (s : ℝ) (hs : -2 < s) :
    ∃! a : ℝ, a ∈ Set.Ioo 0 1 ∧ F s a = 0 := by
  have hcont : ContinuousOn (F s) (Set.Icc (0 : ℝ) (3 / 4)) := by
    intro a ha
    exact (continuousAt_F s a ha.1 (by linarith [ha.2])).continuousWithinAt
  have hz : (0 : ℝ) ∈ Set.Icc (F s 0) (F s (3 / 4)) :=
    ⟨le_of_lt (F_zero_neg s hs), le_of_lt (F_three_fourths_pos s hs)⟩
  have himage : (0 : ℝ) ∈ F s '' Set.Icc (0 : ℝ) (3 / 4) :=
    (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4) hcont) hz
  obtain ⟨a, ha, hFa⟩ := himage
  have ha0 : 0 < a := by
    rcases lt_or_eq_of_le ha.1 with h | h
    · exact h
    · subst a
      linarith [F_zero_neg s hs]
  have ha1 : a < 1 := by linarith [ha.2]
  refine ⟨a, ⟨⟨ha0, ha1⟩, hFa⟩, ?_⟩
  intro b hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hba | hab
  · have hlt := F_strictMonoOn s hs ⟨le_of_lt hb.1.1, hb.1.2⟩
        ⟨le_of_lt ha0, ha1⟩ hba
    rw [hb.2, hFa] at hlt
    exact (lt_irrefl 0 hlt)
  · have hlt := F_strictMonoOn s hs ⟨le_of_lt ha0, ha1⟩
        ⟨le_of_lt hb.1.1, hb.1.2⟩ hab
    rw [hFa, hb.2] at hlt
    exact (lt_irrefl 0 hlt)


/-- Analytic choice of the stationary height, with no CAP assumptions. -/
def aStar (s : ℝ) : ℝ :=
  if hs : -2 < s then Classical.choose (F_root_exists_unique s hs) else 0

theorem aStar_spec (s : ℝ) (hs : -2 < s) :
    aStar s ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ b ∈ Set.Ioo (0 : ℝ) 1, F s b = 0 ↔ b = aStar s := by
  have h := Classical.choose_spec (F_root_exists_unique s hs)
  have he : aStar s = Classical.choose (F_root_exists_unique s hs) := by
    simp only [aStar, dif_pos hs]
  rw [he]
  refine ⟨h.1.1, fun b hb => ⟨fun hf => h.2 b ⟨hb,hf⟩,?_⟩⟩
  intro heq
  rw [heq]
  exact h.1.2

#print axioms F_root_exists_unique
end ThomsonNegative
end
end

-- ===================== ThomsonNegative.Auxiliary =====================
section


noncomputable section
open Real
namespace ThomsonNegative

/-- Derivative in `x=(1+t)/2` of the rescaled auxiliary potential. -/
def auxSlope (q x : ℝ) : ℝ := ((1-x)^(-q)-1)/q

theorem auxSlope_hasDerivAt (q x : ℝ) (hq : q ≠ 0) (hx : x < 1) :
    HasDerivAt (auxSlope q) ((1-x)^(-q-1)) x := by
  have hbase : HasDerivAt (fun y : ℝ => 1-y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hp := (Real.hasDerivAt_rpow_const (p := -q)
    (Or.inl (show 1-x ≠ 0 by linarith))).comp x hbase
  have h := (hp.sub_const 1).div_const q
  convert! h using 1
  field_simp

theorem normalizedAux_hasDerivAt (q x : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x < 1) : HasDerivAt (normalizedAux q) (auxSlope q x) x := by
  have hbase : HasDerivAt (fun y : ℝ => 1-y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hp := (Real.hasDerivAt_rpow_const (p := 1-q)
    (Or.inl (show 1-x ≠ 0 by linarith))).comp x hbase
  have ha := (((hasDerivAt_id x).const_mul (1-q)).const_sub 1).sub hp
  have h := ha.div_const (q*(1-q))
  convert! h using 1
  unfold auxSlope
  rw [show 1-q-1 = -q by ring]
  field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
  ring

/-- Uniform scalar curvature bounds on the entire contact interval. -/
theorem aux_curvature_bounds (q x : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) (2/3)) :
    1 ≤ (1-x)^(-q-1) ∧ (1-x)^(-q-1) ≤ 9 := by
  have hb : 0 < 1-x := by linarith [hx.2]
  have he : -q-1 ≤ 0 := by linarith [hq.1]
  constructor
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb (by linarith [hx.1]) he
  · have h1 : (1-x)^(-q-1) ≤ (1/3 : ℝ)^(-q-1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hx.2]) he
    have h2 : (1/3 : ℝ)^(-q-1) ≤ (1/3 : ℝ)^(-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hq.2])
    have h3 : (1/3 : ℝ)^(-2 : ℝ) = 9 := by norm_num [Real.rpow_neg, Real.rpow_two]
    exact h1.trans (h2.trans_eq h3)

/-- The analytic lower bound replacing the interval derivative gate.
The four arguments are the antiprism contact values `(1+t)/2`. -/
theorem root_curvature_bounds (q xA xB xC xD : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hA : xA ∈ Set.Icc (0 : ℝ) (2/3)) (hB : xB ∈ Set.Icc (0 : ℝ) (2/3))
    (hC : xC ∈ Set.Icc (0 : ℝ) (2/3)) (hD : xD ∈ Set.Icc (0 : ℝ) (2/3)) :
    let L := 8*(1-xA)^(-q-1)+16*(1-xB)^(-q-1)+
      2*(2+√2)^2*(1-xC)^(-q-1)+2*(2-√2)^2*(1-xD)^(-q-1)
    48 ≤ L ∧ L ≤ 432 := by
  have a := aux_curvature_bounds q xA hq hA
  have b := aux_curvature_bounds q xB hq hB
  have c := aux_curvature_bounds q xC hq hC
  have d := aux_curvature_bounds q xD hq hD
  have hc : 0 ≤ 2*(2+√(2:ℝ))^2 := by positivity
  have hd : 0 ≤ 2*(2-√(2:ℝ))^2 := by positivity
  have c0 := mul_le_mul_of_nonneg_left c.1 hc
  have c1 := mul_le_mul_of_nonneg_left c.2 hc
  have d0 := mul_le_mul_of_nonneg_left d.1 hd
  have d1 := mul_le_mul_of_nonneg_left d.2 hd
  have hs : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : 8+16+2*(2+√(2:ℝ))^2+2*(2-√(2:ℝ))^2 = 48 := by nlinarith
  dsimp only
  constructor <;> nlinarith

#print axioms normalizedAux_hasDerivAt
#print axioms aux_curvature_bounds
#print axioms root_curvature_bounds
end ThomsonNegative
end
end

-- ===================== ThomsonNegative.RootBridge =====================
section


noncomputable section
open Real
namespace ThomsonNegative

def seriesRoot (q a : ℝ) : ℝ :=
  16*auxSlope q ((1+a)/2)+16*auxSlope q a-
    8*(2+√2)*auxSlope q ((1-a)*(2+√2)/4)-
    8*(2-√2)*auxSlope q ((1-a)*(2-√2)/4)

lemma power_auxSlope (q d : ℝ) (hq : q ≠ 0) (hd : 0<d) :
    d^(-q) = (4:ℝ)^(-q)+q*(4:ℝ)^(-q)*auxSlope q (1-d/4) := by
  have hp : (4:ℝ)^(-q) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  unfold auxSlope
  rw [show 1-(1-d/4)=d/4 by ring,Real.div_rpow hd.le (by norm_num)]
  field_simp
  ring

/-- The polynomial-series root is exactly the showcase's stationarity equation,
up to a strictly positive factor. -/
theorem stationarity_series_bridge (q a : ℝ) (hq : q ≠ 0) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    F (2*q-2) a = q*(4:ℝ)^(-q)*seriesRoot q a := by
  have hA : 1-dA a/4=(1+a)/2 := by unfold dA; ring
  have hB : 1-dB a/4=a := by unfold dB; ring
  have hC : 1-dC a/4=(1-a)*(2+√2)/4 := by unfold dC; ring
  have hD : 1-dD a/4=(1-a)*(2-√2)/4 := by unfold dD; ring
  dsimp only [F]
  rw [show 1+(2*q-2)/2=q by ring]
  rw [power_auxSlope q (dA a) hq (dA_pos ha.2),
      power_auxSlope q (dB a) hq (dB_pos ha.2),
      power_auxSlope q (dC a) hq (dC_pos ha.1.le),
      power_auxSlope q (dD a) hq (dD_pos ha.1.le),hA,hB,hC,hD]
  unfold seriesRoot
  ring

theorem stationarity_series_iff (q a : ℝ) (hq : 0<q) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    F (2*q-2) a=0 ↔ seriesRoot q a=0 := by
  rw [stationarity_series_bridge q a hq.ne' ha]
  have hp : q*(4:ℝ)^(-q) ≠ 0 := mul_ne_zero hq.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne'
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hp
  · intro h
    rw [h,mul_zero]

/-- One fixed rational height interval controls all four series arguments. -/
theorem contact_series_domain (a : ℝ) (ha : a ∈ Set.Icc (1/4:ℝ) (1/3)) :
    (1+a)/2 ∈ Set.Icc (0:ℝ) (2/3) ∧ a ∈ Set.Icc (0:ℝ) (2/3) ∧
    (1-a)*(2+√2)/4 ∈ Set.Icc (0:ℝ) (2/3) ∧
    (1-a)*(2-√2)/4 ∈ Set.Icc (0:ℝ) (2/3) := by
  have hr : 0 ≤ √(2:ℝ) := Real.sqrt_nonneg _
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hr3 : √(2:ℝ) ≤ 3/2 := by nlinarith
  have hprod := mul_le_mul (show 1-a ≤ (3/4:ℝ) by linarith [ha.1])
    (show 2+√(2:ℝ) ≤ 7/2 by linarith) (by positivity : (0:ℝ) ≤ 2+√2) (by norm_num : (0:ℝ) ≤ 3/4)
  have hprodD := mul_le_mul (show 1-a ≤ (3/4:ℝ) by linarith [ha.1])
    (show 2-√(2:ℝ) ≤ 2 by linarith) (by linarith : (0:ℝ) ≤ 2-√2) (by norm_num : (0:ℝ) ≤ 3/4)
  have hposC := mul_nonneg (show 0 ≤ 1-a by linarith [ha.2]) (show 0 ≤ 2+√(2:ℝ) by positivity)
  have hposD := mul_nonneg (show 0 ≤ 1-a by linarith [ha.2]) (show 0 ≤ 2-√(2:ℝ) by linarith)
  exact ⟨⟨by linarith [ha.1],by linarith [ha.2]⟩,
    ⟨by linarith [ha.1],by linarith [ha.2]⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

#print axioms stationarity_series_bridge
#print axioms contact_series_domain
end ThomsonNegative
end
end

-- ===================== ThomsonNegative.SeriesTail =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative

def auxSeries (q x : ℝ) : ℝ := ∑' n, seriesCoeff q n * x^(n+2)

def auxPartial (q x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, seriesCoeff q n * x^(n+2)

lemma series_shift_term_bound (q x : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (N n : ℕ) :
    seriesCoeff q (n+N) * x^(n+N+2) ≤ (x^(N+2)/(N+2))*x^n := by
  have hc : seriesCoeff q (n+N) ≤ 1/(N+2) :=
    (seriesCoeff_antitone q hq (Nat.le_add_left N n)).trans
      ((le_div_iff₀ (by positivity : (0 : ℝ) < N+2)).mpr (seriesCoeff_bounds q hq N).2)
  have hp : x^(n+N+2) = x^(N+2)*x^n := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (1/(N+2))*x^(n+N+2) := mul_le_mul_of_nonneg_right hc (pow_nonneg hx _)
    _ = _ := by rw [hp]; ring

lemma auxSeries_summable (q x : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n => seriesCoeff q n*x^(n+2)) := by
  have h := ((hasSum_geometric_of_lt_one hx.1 hx.2).mul_left (x^2/2)).summable
  apply Summable.of_nonneg_of_le (fun n => (seriesTerm_bound q x hq hx.1 n).1) _ h
  intro n
  simpa using series_shift_term_bound q x hq hx.1 0 n

/-- One uniform geometric tail for the full closed parameter interval. -/
theorem auxSeries_tail (q x : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    0 ≤ auxSeries q x - auxPartial q x N ∧
    auxSeries q x - auxPartial q x N ≤ x^(N+2)/((N+2)*(1-x)) := by
  have hs := auxSeries_summable q x hq hx
  have hshift : Summable (fun n => seriesCoeff q (n+N)*x^(n+N+2)) :=
    (summable_nat_add_iff N).mpr hs
  have hgeom := (hasSum_geometric_of_lt_one hx.1 hx.2).mul_left (x^(N+2)/(N+2))
  have he : auxSeries q x-auxPartial q x N =
      ∑' n, seriesCoeff q (n+N)*x^(n+N+2) := by
    have h := hs.sum_add_tsum_nat_add N
    change auxPartial q x N + _ = auxSeries q x at h
    linarith
  rw [he]
  refine ⟨tsum_nonneg (fun n => (seriesTerm_bound q x hq hx.1 (n+N)).1),?_⟩
  calc
    _ ≤ ∑' n, (x^(N+2)/(N+2))*x^n :=
      Summable.tsum_le_tsum (series_shift_term_bound q x hq hx.1 N) hshift hgeom.summable
    _ = _ := by rw [hgeom.tsum_eq]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

#print axioms auxSeries_tail
end ThomsonNegative
end
end
