import ThomsonNegative.All
import Mathlib

/-! Amalgamation (`tools/pilot/merge.py`) of 7 modules, in this order:
  ThomsonNegative.Analytic.RootBounds
  ThomsonNegative.Analytic.ScalarReduction
  ThomsonNegative.Analytic.RootLower
  ThomsonNegative.Analytic.RootMargin
  ThomsonNegative.Analytic.Rolle
  ThomsonNegative.Analytic.HermiteSeven
  ThomsonNegative.Analytic.LipschitzTransfer
-/

-- ===================== ThomsonNegative.Analytic.RootBounds =====================
section


/-!
Analytic root bracket and the positive series for the regularized stationarity
function. These results use no numerical certificate and include the entire
negative-exponent interval.
-/

noncomputable section
open Real
open scoped BigOperators
namespace ThomsonNegative

/-- Positive coefficients of the derivative of the auxiliary potential. -/
def slopeCoeff (q : ℝ) (n : ℕ) : ℝ := (n+2)*seriesCoeff q n

lemma slopeCoeff_pos (q : ℝ) (hq : 0 ≤ q) (n : ℕ) : 0 < slopeCoeff q n := by
  have hc : 0 < seriesCoeff q n := by
    induction n with
    | zero => norm_num [seriesCoeff]
    | succ n ih =>
      rw [seriesCoeff]
      exact div_pos (mul_pos ih (by positivity)) (by positivity)
  exact mul_pos (by positivity) hc

lemma slope_choose_coeff (q : ℝ) (n : ℕ) :
    Ring.choose (-q) (n+1) * (-1 : ℝ)^(n+1) = q*slopeCoeff q n := by
  induction n with
  | zero => simp [slopeCoeff, seriesCoeff]
  | succ n ih =>
    rw [show n+1+1=n+1+1 by rfl, choose_step, pow_succ]
    have he :
        Ring.choose (-q) (n+1) * (-q-(n+1)) / (n+1+1) *
          ((-1:ℝ)^(n+1)*(-1)) =
        (Ring.choose (-q) (n+1)*(-1:ℝ)^(n+1))*(q+n+1)/(n+2) := by
      ring
    simp only [Nat.cast_add, Nat.cast_one]
    rw [he,ih]
    simp only [slopeCoeff, seriesCoeff, Nat.cast_add, Nat.cast_one]
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    have h3 : (n:ℝ)+3 ≠ 0 := by positivity
    field_simp
    ring

/-- The slope series is valid without the removable endpoint at `q=1` causing
any division; only `q=0` is excluded from the closed-form representation. -/
theorem auxSlope_hasSum (q x : ℝ) (hq : q ≠ 0) (hx : |x| < 1) :
    HasSum (fun n => slopeCoeff q n * x^(n+1)) (auxSlope q x) := by
  have hball : -x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.dist_eq, abs_neg] using hx
  have hb := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -q)).hasSum hball
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, ← sub_eq_add_neg] at hb
  have ht : HasSum (fun n => Ring.choose (-q) (n+1)*(-x)^(n+1))
      ((1-x)^(-q)-1) := by
    apply (hasSum_nat_add_iff (f := fun n : ℕ => Ring.choose (-q) n * (-x)^n) 1).mpr
    convert! hb using 1
    simp [sub_eq_add_neg]
  convert! ht.div_const q using 1
  · funext n
    rw [neg_pow, ← mul_assoc, slope_choose_coeff]
    field_simp

/-- The power moment multiplying the positive `n`th slope coefficient. -/
def rootMoment (a : ℝ) (n : ℕ) : ℝ :=
  16*((1+a)/2)^(n+1)+16*a^(n+1)-
    8*(2+√2)*((1-a)*(2+√2)/4)^(n+1)-
    8*(2-√2)*((1-a)*(2-√2)/4)^(n+1)

theorem seriesRoot_hasSum (q a : ℝ) (hq : q ≠ 0)
    (ha : a ∈ Set.Icc (1/4:ℝ) (1/3)) :
    HasSum (fun n => slopeCoeff q n*rootMoment a n) (seriesRoot q a) := by
  obtain ⟨hA,hB,hC,hD⟩ := contact_series_domain a ha
  have hA' : |(1+a)/2| < 1 := by rw [abs_of_nonneg hA.1]; linarith [hA.2]
  have hB' : |a| < 1 := by rw [abs_of_nonneg hB.1]; linarith [hB.2]
  have hC' : |(1-a)*(2+√2)/4| < 1 := by rw [abs_of_nonneg hC.1]; linarith [hC.2]
  have hD' : |(1-a)*(2-√2)/4| < 1 := by rw [abs_of_nonneg hD.1]; linarith [hD.2]
  have h := (((auxSlope_hasSum q _ hq hA').mul_left 16).add
    ((auxSlope_hasSum q _ hq hB').mul_left 16)).sub
    ((auxSlope_hasSum q _ hq hC').mul_left (8*(2+√2)))
  have h' := h.sub ((auxSlope_hasSum q _ hq hD').mul_left (8*(2-√2)))
  convert! h' using 1
  funext n
  unfold rootMoment
  ring

/-- The universal limiting height where contacts A and C coincide. -/
def limitingHeight : ℝ := (2*√2-1)/7

lemma limitingHeight_range : limitingHeight ∈ Set.Ioo (1/4:ℝ) (1/3) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := sqrt_two_pos
  dsimp [limitingHeight]
  constructor <;> nlinarith

lemma limitingHeight_contact :
    (1-limitingHeight)*(2+√2)/4=(1+limitingHeight)/2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  dsimp [limitingHeight]
  nlinarith

lemma rootMoment_limitingHeight_neg (n : ℕ) : rootMoment limitingHeight n < 0 := by
  have ha := limitingHeight_range
  have hdom := contact_series_domain limitingHeight ⟨ha.1.le,ha.2.le⟩
  let x : ℝ := (1+limitingHeight)/2
  have hx : 0 < x := by dsimp [x]; linarith [ha.1]
  have ha0 : 0 ≤ limitingHeight := by linarith [ha.1]
  have hax : limitingHeight ≤ x := by dsimp [x]; linarith [ha.2]
  have ha2 : 2*limitingHeight < x := by dsimp [x]; linarith [ha.2]
  have hpow := pow_le_pow_left₀ ha0 hax n
  have hleft : 2*limitingHeight^(n+1) < x^(n+1) := by
    rw [pow_succ, pow_succ]
    have hh := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 2*limitingHeight by positivity)
    have hh' := mul_lt_mul_of_pos_left ha2 (pow_pos hx n)
    nlinarith
  have hsqrt := one_lt_sqrt_two
  have hxp := pow_pos hx (n+1)
  have hd := pow_nonneg hdom.2.2.2.1 (n+1)
  have hdc : 0 ≤ 8*(2-√(2:ℝ)) := by nlinarith [sqrt_two_lt_two]
  have hdp := mul_nonneg hdc hd
  unfold rootMoment
  rw [limitingHeight_contact]
  change 16*x^(n+1)+16*limitingHeight^(n+1)-8*(2+√2)*x^(n+1)-
      8*(2-√2)*((1-limitingHeight)*(2-√2)/4)^(n+1) < 0
  nlinarith

/-- Integer-power obstruction at the rational upper height. -/
def upperMoment (n : ℕ) : ℝ :=
  2^n+1-(1+√2/2)^(n+1)-(1-√2/2)^(n+1)

lemma upperMoment_zero : upperMoment 0 = 0 := by norm_num [upperMoment]; ring
lemma upperMoment_one : upperMoment 1 = 0 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  norm_num [upperMoment]
  nlinarith

lemma upperMoment_recurrence (n : ℕ) :
    upperMoment (n+2) = 2*upperMoment (n+1)-upperMoment n/2+(2^n-1)/2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold upperMoment
  simp only [pow_succ]
  linear_combination -((1+√(2:ℝ)/2)^n*(1+√2/2)+(1-√(2:ℝ)/2)^n*(1-√2/2))/4 * hs

lemma upperMoment_nonneg_mono (n : ℕ) :
    0 ≤ upperMoment n ∧ upperMoment n ≤ upperMoment (n+1) := by
  induction n with
  | zero => rw [upperMoment_zero,upperMoment_one]; constructor <;> norm_num
  | succ n ih =>
    have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hr := upperMoment_recurrence n
    constructor <;> nlinarith

lemma upperMoment_three : upperMoment 3 = 1/2 := by
  have h0 := upperMoment_recurrence 0
  have h1 := upperMoment_recurrence 1
  rw [upperMoment_zero,upperMoment_one] at h0
  norm_num at h0
  rw [upperMoment_one,h0] at h1
  norm_num at h1
  exact h1

lemma rootMoment_upper_eq (n : ℕ) :
    rootMoment (1/3) n = 16*(1/3:ℝ)^(n+1)*upperMoment (n+1) := by
  unfold rootMoment upperMoment
  rw [show (1+(1/3:ℝ))/2=2*(1/3) by ring,
    show (1-(1/3:ℝ))*(2+√2)/4=(1+√2/2)*(1/3) by ring,
    show (1-(1/3:ℝ))*(2-√2)/4=(1-√2/2)*(1/3) by ring]
  rw [mul_pow,mul_pow,mul_pow,pow_succ (1+√(2:ℝ)/2),pow_succ (1-√(2:ℝ)/2)]
  ring

lemma rootMoment_upper_nonneg (n : ℕ) : 0 ≤ rootMoment (1/3) n := by
  rw [rootMoment_upper_eq]
  exact mul_nonneg (by positivity) (upperMoment_nonneg_mono (n+1)).1

lemma rootMoment_upper_two_pos : 0 < rootMoment (1/3) 2 := by
  rw [rootMoment_upper_eq]
  norm_num [upperMoment_three]

/-- The lower sign is analytic for all positive q, not just the negative-s range. -/
theorem seriesRoot_limitingHeight_neg (q : ℝ) (hq : 0 < q) :
    seriesRoot q limitingHeight < 0 := by
  have ha := limitingHeight_range
  have hs := seriesRoot_hasSum q limitingHeight hq.ne' ⟨ha.1.le,ha.2.le⟩
  have hn (n : ℕ) : slopeCoeff q n*rootMoment limitingHeight n < 0 :=
    mul_neg_of_pos_of_neg (slopeCoeff_pos q hq.le n) (rootMoment_limitingHeight_neg n)
  have h := hs.neg.summable.le_tsum 0 (fun n _ => (neg_pos.mpr (hn n)).le)
  rw [hs.neg.tsum_eq] at h
  have h0 := hn 0
  linarith

theorem seriesRoot_one_third_pos (q : ℝ) (hq : 0 < q) :
    0 < seriesRoot q (1/3) := by
  have hs := seriesRoot_hasSum q (1/3) hq.ne' ⟨by norm_num,le_rfl⟩
  have hn (n : ℕ) : 0 ≤ slopeCoeff q n*rootMoment (1/3) n :=
    mul_nonneg (slopeCoeff_pos q hq.le n).le (rootMoment_upper_nonneg n)
  have h := hs.summable.le_tsum 2 (fun n _ => hn n)
  rw [hs.tsum_eq] at h
  exact (mul_pos (slopeCoeff_pos q hq.le 2) rootMoment_upper_two_pos).trans_le h

theorem F_limitingHeight_neg (s : ℝ) (hs : -2 < s) : F s limitingHeight < 0 := by
  have ha := limitingHeight_range
  have hq := q_pos s hs
  have hb := stationarity_series_bridge (q s) limitingHeight hq.ne'
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  rw [show 2*q s-2=s by unfold q; ring] at hb
  rw [hb]
  exact mul_neg_of_pos_of_neg (mul_pos hq (Real.rpow_pos_of_pos (by norm_num) _))
    (seriesRoot_limitingHeight_neg _ hq)

theorem F_one_third_pos (s : ℝ) (hs : -2 < s) : 0 < F s (1/3) := by
  have hq := q_pos s hs
  have hb := stationarity_series_bridge (q s) (1/3) hq.ne' ⟨by norm_num,by norm_num⟩
  rw [show 2*q s-2=s by unfold q; ring] at hb
  rw [hb]
  exact mul_pos (mul_pos hq (Real.rpow_pos_of_pos (by norm_num) _))
    (seriesRoot_one_third_pos _ hq)

/-- Global analytic root bracket: no numerical root-range gate remains. -/
theorem aStar_analytic_range (s : ℝ) (hs : -2 < s) :
    aStar s ∈ Set.Ioo limitingHeight (1/3) := by
  have ha := aStar_spec s hs
  have hf : F s (aStar s)=0 := (ha.2 _ ha.1).mpr rfl
  have hl := limitingHeight_range
  have hm := (F_strictMonoOn s hs).monotoneOn
  constructor
  · by_contra hh
    have hle : aStar s ≤ limitingHeight := le_of_not_gt hh
    have hv := hm ⟨ha.1.1.le,ha.1.2⟩
      ⟨by linarith [hl.1],by linarith [hl.2]⟩ hle
    rw [hf] at hv
    linarith [F_limitingHeight_neg s hs]
  · by_contra hh
    have hle : (1/3:ℝ) ≤ aStar s := le_of_not_gt hh
    have hv := hm ⟨by norm_num,by norm_num⟩ ⟨ha.1.1.le,ha.1.2⟩ hle
    rw [hf] at hv
    linarith [F_one_third_pos s hs]












/-- Actual height derivative of the regularized stationarity function. -/
def rootCurvature (q a : ℝ) : ℝ :=
  8*(1-(1+a)/2)^(-q-1)+16*(1-a)^(-q-1)+
    2*(2+√2)^2*(1-(1-a)*(2+√2)/4)^(-q-1)+
    2*(2-√2)^2*(1-(1-a)*(2-√2)/4)^(-q-1)

theorem seriesRoot_hasDerivAt (q a : ℝ) (hq : q ≠ 0)
    (ha : a ∈ Set.Icc (1/4:ℝ) (1/3)) :
    HasDerivAt (seriesRoot q) (rootCurvature q a) a := by
  obtain ⟨hA,hB,hC,hD⟩ := contact_series_domain a ha
  have hAa : HasDerivAt (fun y : ℝ => (1+y)/2) (1/2) a := by
    convert! ((hasDerivAt_id a).const_add 1).div_const 2 using 1
  have hCa := (((hasDerivAt_id a).const_sub 1).mul_const (2+√2)).div_const 4
  have hDa := (((hasDerivAt_id a).const_sub 1).mul_const (2-√2)).div_const 4
  simp only [id_eq] at hCa hDa
  have dA := (auxSlope_hasDerivAt q _ hq (by linarith [hA.2])).comp a hAa
  have dB := auxSlope_hasDerivAt q a hq (by linarith [hB.2])
  have dC := (auxSlope_hasDerivAt q _ hq (by linarith [hC.2])).comp a hCa
  have dD := (auxSlope_hasDerivAt q _ hq (by linarith [hD.2])).comp a hDa
  have hh := (((dA.const_mul 16).add (dB.const_mul 16)).sub
    (dC.const_mul (8*(2+√2)))).sub (dD.const_mul (8*(2-√2)))
  convert! hh using 1
  unfold rootCurvature
  ring

lemma aux_curvature_ge_four_mul (q x : ℝ) (hq : 0 ≤ q)
    (hx : x ∈ Set.Ico (0:ℝ) 1) : 4*x ≤ (1-x)^(-q-1) := by
  have hb : 0 < 1-x := by linarith [hx.2]
  have h1 : (1-x)^(-1:ℝ) ≤ (1-x)^(-q-1) :=
    Real.rpow_le_rpow_of_exponent_ge hb (by linarith [hx.1]) (by linarith)
  have h2 : 4*x ≤ (1-x)^(-1:ℝ) := by
    rw [Real.rpow_neg_one,← one_div]
    apply (le_div_iff₀ hb).mpr
    nlinarith [sq_nonneg (2*x-1)]
  exact h2.trans h1

/-- The weighted contact mean is exactly one half. The tangent inequality
`1/(1-x) ≥ 4x` therefore doubles the earlier derivative lower bound. -/
theorem rootCurvature_bounds (q a : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (1/4:ℝ) (1/3)) :
    96 ≤ rootCurvature q a ∧ rootCurvature q a ≤ 432 := by
  obtain ⟨hA,hB,hC,hD⟩ := contact_series_domain a ha
  have hA' := aux_curvature_ge_four_mul q _ hq.1 ⟨hA.1,by linarith [hA.2]⟩
  have hB' := aux_curvature_ge_four_mul q _ hq.1 ⟨hB.1,by linarith [hB.2]⟩
  have hC' := aux_curvature_ge_four_mul q _ hq.1 ⟨hC.1,by linarith [hC.2]⟩
  have hD' := aux_curvature_ge_four_mul q _ hq.1 ⟨hD.1,by linarith [hD.2]⟩
  have hCw := mul_le_mul_of_nonneg_left hC' (by positivity : 0 ≤ 2*(2+√(2:ℝ))^2)
  have hDw := mul_le_mul_of_nonneg_left hD' (by positivity : 0 ≤ 2*(2-√(2:ℝ))^2)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have he : 8*(4*((1+a)/2))+16*(4*a)+
      2*(2+√2)^2*(4*((1-a)*(2+√2)/4))+
      2*(2-√2)^2*(4*((1-a)*(2-√2)/4))=96 := by
    linear_combination 24*(1-a)*hs
  constructor
  · unfold rootCurvature
    nlinarith
  · exact (root_curvature_bounds q _ _ _ _ hq hA hB hC hD).2

/-- A single residual controls the root displacement; no iterative root or
numerical derivative validation is required. -/
theorem seriesRoot_residual_error (q a b : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (1/4:ℝ) (1/3)) (hb : b ∈ Set.Icc (1/4:ℝ) (1/3))
    (hroot : seriesRoot q a=0) :
    |a-b| ≤ |seriesRoot q b|/96 := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc (1/4:ℝ) (1/3)) :=
    seriesRoot_hasDerivAt q x hq.1.ne' hx
  have hc : ContinuousOn (seriesRoot q) (Set.Icc (1/4:ℝ) (1/3)) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (seriesRoot q) (interior (Set.Icc (1/4:ℝ) (1/3))) :=
    fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hderiv (x : ℝ) (hx : x ∈ interior (Set.Icc (1/4:ℝ) (1/3))) :
      96 ≤ deriv (seriesRoot q) x := by
    rw [(hd x (interior_subset hx)).deriv]
    exact (rootCurvature_bounds q x ⟨hq.1.le,hq.2⟩ (interior_subset hx)).1
  have hinc := (convex_Icc (1/4:ℝ) (1/3)).mul_sub_le_image_sub_of_le_deriv hc hdiff hderiv
  rcases le_total a b with hab | hba
  · have h := hinc a ha b hb hab
    rw [hroot] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    nlinarith [le_abs_self (seriesRoot q b)]
  · have h := hinc b hb a ha hba
    rw [hroot] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    nlinarith [neg_le_abs (seriesRoot q b)]

/-- Direct checker interface: evaluate one residual at any proposed height in
the fixed rational interval to enclose the exact analytic root. -/
theorem aStar_residual_error (q b : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (1/4:ℝ) (1/3)) :
    |aStar (2*q-2)-b| ≤ |seriesRoot q b|/96 := by
  have hs : -2 < 2*q-2 := by linarith [hq.1]
  have ha := aStar_analytic_range (2*q-2) hs
  have hl := limitingHeight_range
  have ha' : aStar (2*q-2) ∈ Set.Icc (1/4:ℝ) (1/3) :=
    ⟨by linarith [ha.1,hl.1],ha.2.le⟩
  have hspec := aStar_spec (2*q-2) hs
  have hf := (hspec.2 _ hspec.1).mpr rfl
  have hr := (stationarity_series_iff q _ hq.1 hspec.1).mp hf
  exact seriesRoot_residual_error q _ b hq ha' hb hr

#print axioms aStar_analytic_range
#print axioms seriesRoot_hasDerivAt
#print axioms rootCurvature_bounds
#print axioms seriesRoot_residual_error
end ThomsonNegative
end
end

-- ===================== ThomsonNegative.Analytic.ScalarReduction =====================
section


/-!
Scalar evaluation reductions. The slope has an endpoint-safe positive series
with a geometric tail. Exact half-argument identities let the A contact reuse
B and move C below one third, without logarithms or exponentials.
-/

noncomputable section
open Real
open scoped BigOperators
namespace ThomsonNegative

lemma slopeCoeff_le_one (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    slopeCoeff q n ≤ 1 := by
  simpa [slopeCoeff,mul_comm] using (seriesCoeff_bounds q hq n).2

def slopeSeries (q x : ℝ) : ℝ := ∑' n, slopeCoeff q n*x^(n+1)

def slopePartial (q x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, slopeCoeff q n*x^(n+1)

lemma slope_shift_term_bound (q x : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (N n : ℕ) :
    slopeCoeff q (n+N)*x^(n+N+1) ≤ x^(N+1)*x^n := by
  have hc := slopeCoeff_le_one q hq (n+N)
  have hp : x^(n+N+1)=x^(N+1)*x^n := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ 1*x^(n+N+1) := mul_le_mul_of_nonneg_right hc (pow_nonneg hx _)
    _ = _ := by rw [one_mul,hp]

lemma slopeSeries_summable (q x : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Ico (0:ℝ) 1) :
    Summable (fun n => slopeCoeff q n*x^(n+1)) := by
  have h := ((hasSum_geometric_of_lt_one hx.1 hx.2).mul_left x).summable
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (slopeCoeff_pos q hq.1 n).le (pow_nonneg hx.1 _)) _ h
  intro n
  simpa using slope_shift_term_bound q x hq hx.1 0 n

/-- A uniform slope tail including both q endpoints. -/
theorem slopeSeries_tail (q x : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Ico (0:ℝ) 1) (N : ℕ) :
    0 ≤ slopeSeries q x-slopePartial q x N ∧
    slopeSeries q x-slopePartial q x N ≤ x^(N+1)/(1-x) := by
  have hs := slopeSeries_summable q x hq hx
  have hshift : Summable (fun n => slopeCoeff q (n+N)*x^(n+N+1)) :=
    (summable_nat_add_iff N).mpr hs
  have hgeom := (hasSum_geometric_of_lt_one hx.1 hx.2).mul_left (x^(N+1))
  have he : slopeSeries q x-slopePartial q x N =
      ∑' n, slopeCoeff q (n+N)*x^(n+N+1) := by
    have h := hs.sum_add_tsum_nat_add N
    change slopePartial q x N+_=slopeSeries q x at h
    linarith
  rw [he]
  refine ⟨tsum_nonneg (fun n =>
    mul_nonneg (slopeCoeff_pos q hq.1 _).le (pow_nonneg hx.1 _)),?_⟩
  calc
    _ ≤ ∑' n, x^(N+1)*x^n :=
      Summable.tsum_le_tsum (slope_shift_term_bound q x hq hx.1 N) hshift hgeom.summable
    _ = _ := by rw [hgeom.tsum_eq]; ring

theorem auxSlope_eq_slopeSeries (q x : ℝ) (hq : q ≠ 0) (hx : |x| < 1) :
    auxSlope q x=slopeSeries q x := (auxSlope_hasSum q x hq hx).tsum_eq.symm

theorem auxSlope_tail (q x : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Ico (0:ℝ) 1) (N : ℕ) :
    0 ≤ auxSlope q x-slopePartial q x N ∧
    auxSlope q x-slopePartial q x N ≤ x^(N+1)/(1-x) := by
  rw [auxSlope_eq_slopeSeries q x hq.1.ne' (by rw [abs_of_nonneg hx.1]; exact hx.2)]
  exact slopeSeries_tail q x ⟨hq.1.le,hq.2⟩ hx N

/-- Exact recentering of the slope. Only the usual positive series is needed
at the anchor and the reduced argument. -/
theorem auxSlope_recenter (q c y : ℝ) (hq : q ≠ 0) (hc : c < 1) (hy : y < 1) :
    auxSlope q (c+(1-c)*y)=
      auxSlope q c+(1+q*auxSlope q c)*auxSlope q y := by
  have hcb : 0 < 1-c := by linarith
  have hyb : 0 < 1-y := by linarith
  have he : 1-(c+(1-c)*y)=(1-c)*(1-y) := by ring
  unfold auxSlope
  rw [he,Real.mul_rpow hcb.le hyb.le]
  field_simp
  ring

/-- Exact recentering of the potential, preserving the endpoint-safe scalar
representation and all affine terms. -/
theorem normalizedAux_recenter (q c y : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hc : c < 1) (hy : y < 1) :
    normalizedAux q (c+(1-c)*y)=normalizedAux q c+(1-c)*y*auxSlope q c+
      (1-c)*(1+q*auxSlope q c)*normalizedAux q y := by
  have hcb : 0 < 1-c := by linarith
  have hyb : 0 < 1-y := by linarith
  have he : 1-(c+(1-c)*y)=(1-c)*(1-y) := by ring
  have hpow : (1-c)^(1-q)=(1-c)*(1-c)^(-q) := by
    rw [show 1-q=(1:ℝ)+(-q) by ring,Real.rpow_add hcb,Real.rpow_one]
  unfold normalizedAux auxSlope
  rw [he,Real.mul_rpow hcb.le hyb.le,hpow]
  field_simp [hq.1.ne',(sub_pos.mpr hq.2).ne']
  ring

theorem auxSlope_half_recenter (q y : ℝ) (hq : q ≠ 0) (hy : y < 1) :
    auxSlope q ((1+y)/2)=auxSlope q (1/2)+
      (1+q*auxSlope q (1/2))*auxSlope q y := by
  simpa only [show (1/2:ℝ)+(1-1/2)*y=(1+y)/2 by ring] using
    auxSlope_recenter q (1/2) y hq (by norm_num) hy

theorem normalizedAux_half_recenter (q y : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hy : y < 1) :
    normalizedAux q ((1+y)/2)=normalizedAux q (1/2)+(y/2)*auxSlope q (1/2)+
      ((1+q*auxSlope q (1/2))/2)*normalizedAux q y := by
  convert normalizedAux_recenter q (1/2) y hq (by norm_num) hy using 1 <;> congr 1 <;> ring

/-- C after recentering at one half. A after the same recentering is exactly B. -/
def recenteredC (a : ℝ) : ℝ := (1-a)*(2+√2)/2-1














































#print axioms slopeSeries_tail
#print axioms auxSlope_recenter
#print axioms normalizedAux_recenter


end ThomsonNegative
end
end

-- ===================== ThomsonNegative.Analytic.RootLower =====================
section


/-!
A narrow analytic lower root bound on the negative-exponent range. At 5/16
there is a single sign change in the root moments. The slope coefficients
are decreasing, so the worst sign is controlled by the rational q=1 case.
-/

noncomputable section
open Real
open scoped BigOperators
namespace ThomsonNegative

lemma slopeCoeff_succ (q : ℝ) (n : ℕ) :
    slopeCoeff q (n+1)=slopeCoeff q n*(q+n+1)/(n+2) := by
  unfold slopeCoeff
  simp only [seriesCoeff,Nat.cast_add,Nat.cast_one]
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  have h3 : (n:ℝ)+3 ≠ 0 := by positivity
  field_simp
  ring

lemma slopeCoeff_one (n : ℕ) : slopeCoeff 1 n=1 := by
  induction n with
  | zero => norm_num [slopeCoeff,seriesCoeff]
  | succ n ih =>
    rw [slopeCoeff_succ,ih]
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    field_simp
    ring

lemma slopeCoeff_antitone (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Antitone (slopeCoeff q) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [slopeCoeff_succ]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<n+2)).mpr
  apply mul_le_mul_of_nonneg_left _ (slopeCoeff_pos q hq.1 n).le
  linarith [hq.2]

lemma rootMoment_five_sixteenths_zero : rootMoment (5/16) 0 = -1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold rootMoment
  linear_combination (-11/4:ℝ)*hs

lemma rootMoment_five_sixteenths_one : rootMoment (5/16) 1 = -1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold rootMoment
  linear_combination (-363/128:ℝ)*hs

lemma rootMoment_five_sixteenths_two : rootMoment (5/16) 2 = -2105/4096 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold rootMoment
  linear_combination (-1331*(√(2:ℝ))^2/16384-17303/8192)*hs

lemma rootMoment_five_sixteenths_three : rootMoment (5/16) 3 = -15627/131072 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold rootMoment
  linear_combination (-73205*(√(2:ℝ))^2/524288-366025/262144)*hs

lemma rootMoment_five_sixteenths_initial (n : ℕ) (hn : n < 4) :
    rootMoment (5/16) n ≤ 0 := by
  interval_cases n
  · rw [rootMoment_five_sixteenths_zero]; norm_num
  · rw [rootMoment_five_sixteenths_one]; norm_num
  · rw [rootMoment_five_sixteenths_two]; norm_num
  · rw [rootMoment_five_sixteenths_three]; norm_num

lemma five_sixteenths_domination_start :
    16*((1+(5/16:ℝ))/2)^5-
      8*(2+√2)*((1-(5/16:ℝ))*(2+√2)/4)^5-
      8*(2-√2)*((1-(5/16:ℝ))*(2-√2)/4)^5=392355/8388608 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination (-161051*(√(2:ℝ))^4/67108864-
    4992581*(√(2:ℝ))^2/33554432-14655641/16777216)*hs

lemma weighted_power_domination (A C D u v : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hCA : C ≤ A) (hDA : D ≤ A) (N : ℕ)
    (hN : u*C^N+v*D^N ≤ 16*A^N) (n : ℕ) :
    u*C^(N+n)+v*D^(N+n) ≤ 16*A^(N+n) := by
  induction n with
  | zero => simpa using hN
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_right ih hA
    have hCmul := mul_le_mul_of_nonneg_left hCA (mul_nonneg hu (pow_nonneg hC (N+n)))
    have hDmul := mul_le_mul_of_nonneg_left hDA (mul_nonneg hv (pow_nonneg hD (N+n)))
    rw [show N+(n+1)=(N+n)+1 by omega,pow_succ,pow_succ,pow_succ]
    nlinarith

lemma rootMoment_five_sixteenths_tail (n : ℕ) (hn : 4 ≤ n) :
    0 ≤ rootMoment (5/16) n := by
  have hdom := contact_series_domain (5/16) (by constructor <;> norm_num)
  have hr := sqrt_two_pos
  have hr2 := sqrt_two_lt_two
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hr3 : √(2:ℝ) ≤ 3/2 := by nlinarith
  have hC : (1-(5/16:ℝ))*(2+√2)/4 ≤ (1+(5/16:ℝ))/2 := by nlinarith
  have hD : (1-(5/16:ℝ))*(2-√2)/4 ≤ (1+(5/16:ℝ))/2 := by nlinarith
  have hstart := five_sixteenths_domination_start
  have hmain := weighted_power_domination ((1+(5/16:ℝ))/2)
    ((1-(5/16:ℝ))*(2+√2)/4) ((1-(5/16:ℝ))*(2-√2)/4)
    (8*(2+√2)) (8*(2-√2)) hdom.1.1 hdom.2.2.1.1 hdom.2.2.2.1
    (by positivity) (by nlinarith) hC hD 5 (by linarith) (n-4)
  have he : n+1=5+(n-4) := by omega
  have hB : 0 ≤ 16*(5/16:ℝ)^(n+1) := by positivity
  unfold rootMoment
  rw [he] at hB ⊢
  linarith

lemma auxSlope_one (x : ℝ) (hx : x < 1) : auxSlope 1 x=x/(1-x) := by
  unfold auxSlope
  norm_num [Real.rpow_neg_one]
  have hne : 1-x ≠ 0 := by linarith
  field_simp [hne]
  ring

lemma seriesRoot_one_five_sixteenths : seriesRoot 1 (5/16) = -12544/8371 := by
  have hdom := contact_series_domain (5/16) (by constructor <;> norm_num)
  have hr := sqrt_two_pos
  have hr2 := sqrt_two_lt_two
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold seriesRoot
  rw [auxSlope_one _ (by linarith [hdom.1.2]),auxSlope_one _ (by norm_num),
    auxSlope_one _ (by linarith [hdom.2.2.1.2]),auxSlope_one _ (by linarith [hdom.2.2.2.2])]
  have hC : 1-(1-(5/16:ℝ))*(2+√2)/4 ≠ 0 := by linarith [hdom.2.2.1.2]
  have hD : 1-(1-(5/16:ℝ))*(2-√2)/4 ≠ 0 := by linarith [hdom.2.2.2.2]
  have hC' : (16*4-(16-5)*(2+√(2:ℝ))) ≠ 0 := by nlinarith
  have hD' : (16*4-(16-5)*(2-√(2:ℝ))) ≠ 0 := by nlinarith
  field_simp [hC,hD,hC',hD']
  nlinarith

/-- Monotone coefficient reweighting turns one rational endpoint calculation
into a uniform analytic sign on the full negative-s parameter interval. -/
theorem seriesRoot_five_sixteenths_neg (q : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) 1) :
    seriesRoot q (5/16) < 0 := by
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨hq.1.le,hq.2⟩
  have hsum := seriesRoot_hasSum q (5/16) hq.1.ne' (by constructor <;> norm_num)
  have hsum1 := seriesRoot_hasSum 1 (5/16) (by norm_num) (by constructor <;> norm_num)
  simp only [slopeCoeff_one,one_mul] at hsum1
  have hg := hsum1.mul_left (slopeCoeff q 3)
  have hterm (n : ℕ) : slopeCoeff q n*rootMoment (5/16) n ≤
      slopeCoeff q 3*rootMoment (5/16) n := by
    by_cases hn : n < 4
    · exact mul_le_mul_of_nonpos_right
        (slopeCoeff_antitone q hq' (by omega : n ≤ 3))
        (rootMoment_five_sixteenths_initial n hn)
    · exact mul_le_mul_of_nonneg_right
        (slopeCoeff_antitone q hq' (by omega : 3 ≤ n))
        (rootMoment_five_sixteenths_tail n (by omega))
  have hle := Summable.tsum_le_tsum hterm hsum.summable hg.summable
  rw [hsum.tsum_eq,hg.tsum_eq,seriesRoot_one_five_sixteenths] at hle
  exact hle.trans_lt (mul_neg_of_pos_of_neg (slopeCoeff_pos q hq.1.le 3) (by norm_num))

/-- The exact negative-s root satisfies the narrow rational physical range
needed for the one-moment contact-count equality argument. -/
theorem aStar_negative_range (q : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) 1) :
    aStar (2*q-2) ∈ Set.Ioo (5/16:ℝ) (1/3) := by
  have hs : -2 < 2*q-2 := by linarith [hq.1]
  have hspec := aStar_spec (2*q-2) hs
  have hf : F (2*q-2) (aStar (2*q-2))=0 := (hspec.2 _ hspec.1).mpr rfl
  have hF : F (2*q-2) (5/16)<0 := by
    rw [stationarity_series_bridge q (5/16) hq.1.ne' ⟨by norm_num,by norm_num⟩]
    exact mul_neg_of_pos_of_neg (mul_pos hq.1 (Real.rpow_pos_of_pos (by norm_num) _))
      (seriesRoot_five_sixteenths_neg q hq)
  refine ⟨?_,(aStar_analytic_range (2*q-2) hs).2⟩
  by_contra hh
  have hle : aStar (2*q-2) ≤ (5/16:ℝ) := le_of_not_gt hh
  have hm := (F_strictMonoOn (2*q-2) hs).monotoneOn
    ⟨hspec.1.1.le,hspec.1.2⟩ ⟨by norm_num,by norm_num⟩ hle
  rw [hf] at hm
  linarith

#print axioms seriesRoot_five_sixteenths_neg
#print axioms aStar_negative_range
end ThomsonNegative
end
end

-- ===================== ThomsonNegative.Analytic.RootMargin =====================
section


/-! A uniform separation from the upper rational height, useful for the exact
right-inverse denominators. All constants come from analytic inequalities. -/

noncomputable section
open Real
open scoped BigOperators
namespace ThomsonNegative




































































































end ThomsonNegative
end
end

-- ===================== ThomsonNegative.Analytic.Rolle =====================
section


/-!
Generic repeated-node Rolle theorem, adapted from read-only ThomsonV2 source.
The source-file hashes and original paths are recorded in
`analysis/root_scalar/rolle_provenance.json`. Only imports and namespace changed;
this copy compiles against the project's existing Lean 4.32/mathlib.
-/

noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Analytic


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



open scoped BigOperators

private theorem count_ofFn_eq_fiber_card {n : ℕ} (z : Fin n → ℝ) (x : ℝ) :
    (List.ofFn z).count x=(Finset.univ.filter (fun i => z i=x)).card := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons,ih]
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_succ]
    by_cases h : z 0=x <;> simp [h,add_comm]

/-- A list-form consumer interface: count records all repeated nodes. -/
theorem rolle_multiset_list (N : ℕ) (f : ℕ → ℝ → ℝ) (l u : ℝ)
    (htower : DerivativeTowerOn f N l u) (L : List ℝ) (hlen : L.length=N+1)
    (hmono : L.SortedLE) (hmem : ∀ x ∈ L, x ∈ Set.Icc l u)
    (hjet : ∀ x ∈ L, ∀ k < L.count x, f k x=0) :
    ∃ ξ ∈ Set.Icc l u, f N ξ=0 := by
  have hz : JetZeroList f L.get := JetZeroList.of_fiber_jets L.get hmono (by
    intro i k hk
    apply hjet (L.get i) (List.get_mem _ _) k
    have hc := count_ofFn_eq_fiber_card L.get (L.get i)
    rw [List.ofFn_get] at hc
    rwa [hc])
  let z : Fin (N+1) → ℝ := fun i => L.get (Fin.cast hlen.symm i)
  apply rolle_multiset_induction N f l u htower z
  · intro i j hij
    exact hmono (show Fin.cast hlen.symm i ≤ Fin.cast hlen.symm j from hij)
  · intro i
    exact hmem _ (List.get_mem _ _)
  · intro i j hij he
    exact hz (Fin.cast hlen.symm i) (Fin.cast hlen.symm j) hij he

/-- Repeated-node Rolle, with the exact total multiplicity and all endpoint
jets represented by a multiset. No ordering assumption is required of inputs. -/
theorem rolle_multiset (N : ℕ) (f : ℕ → ℝ → ℝ) (l u : ℝ)
    (htower : DerivativeTowerOn f N l u) (Z : Multiset ℝ) (hcard : Z.card=N+1)
    (hmem : ∀ x ∈ Z, x ∈ Set.Icc l u)
    (hjet : ∀ x ∈ Z, ∀ k < Z.count x, f k x=0) :
    ∃ ξ ∈ Set.Icc l u, f N ξ=0 := by
  let L := Z.sort (· ≤ ·)
  have hlen : L.length=N+1 := by simpa [L] using hcard
  have hmono : L.SortedLE := (Multiset.pairwise_sort Z (· ≤ ·)).sortedLE
  apply rolle_multiset_list N f l u htower L hlen hmono
  · intro x hx
    exact hmem x ((Multiset.mem_sort (· ≤ ·)).mp hx)
  · intro x hx k hk
    apply hjet x ((Multiset.mem_sort (· ≤ ·)).mp hx) k
    have hc : L.count x=Z.count x := by
      rw [← Multiset.coe_count x L,Multiset.sort_eq]
    rwa [← hc]

/-- Canonical blueprint declaration, retaining the short consumer alias. -/
alias rolle_with_multiplicities := rolle_multiset

#print axioms rolle_multiset
end ThomsonNegative.Analytic
end
end

-- ===================== ThomsonNegative.Analytic.HermiteSeven =====================
section


/-!
The degree-seven Hermite minorant at four double contacts. The proof uses the
new auxiliary potential directly and a generic repeated-node Rolle theorem;
it does not import the positive-s certificate or a numerical matrix witness.
-/

noncomputable section
open Real
open scoped BigOperators
namespace ThomsonNegative.Analytic

/-- Products in the higher derivatives of A. -/
def risingCoeff (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => risingCoeff q n*(q+n+1)

/-- Derivative tower of the auxiliary potential in x. -/
def auxiliaryJet (q : ℝ) : ℕ → ℝ → ℝ
  | 0 => normalizedAux q
  | 1 => auxSlope q
  | n+2 => fun x => risingCoeff q n*(1-x)^(-q-1-n)

lemma auxiliaryJet_hasDerivAt (q x : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hx : x < 1) (k : ℕ) :
    HasDerivAt (auxiliaryJet q k) (auxiliaryJet q (k+1) x) x := by
  rcases k with _ | k
  · exact normalizedAux_hasDerivAt q x hq hx
  rcases k with _ | n
  · simpa [auxiliaryJet,risingCoeff] using auxSlope_hasDerivAt q x hq.1.ne' hx
  · have hbase := (hasDerivAt_id x).const_sub 1
    have hp := (Real.hasDerivAt_rpow_const (p := -q-1-(n:ℝ))
      (Or.inl (show 1-x ≠ 0 by linarith))).comp x hbase
    have hh := hp.const_mul (risingCoeff q n)
    convert! hh using 1
    simp only [auxiliaryJet,risingCoeff,Nat.cast_add,Nat.cast_one]
    rw [show -q-1-((n:ℝ)+1)=(-q-1-n)-1 by ring]
    ring

lemma risingCoeff_ge_factorial (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    (n.factorial:ℝ) ≤ risingCoeff q n := by
  induction n with
  | zero => norm_num [risingCoeff]
  | succ n ih =>
    have hc : 0 ≤ risingCoeff q n := (by positivity : (0:ℝ) ≤ n.factorial).trans ih
    have h := mul_le_mul ih (show (n:ℝ)+1 ≤ q+n+1 by linarith)
      (by positivity : (0:ℝ) ≤ (n:ℝ)+1) hc
    simpa [risingCoeff,Nat.factorial_succ,mul_comm] using h

lemma auxiliaryJet_eight_lower (q x : ℝ) (hq : 0 ≤ q)
    (hx : x ∈ Set.Ico (0:ℝ) 1) : 720 ≤ auxiliaryJet q 8 x := by
  have hc := risingCoeff_ge_factorial q hq 6
  norm_num at hc
  have hp : 1 ≤ (1-x)^(-q-1-(6:ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hx.2])
      (by linarith [hx.1]) (by linarith)
  change 720 ≤ risingCoeff q 6*(1-x)^(-q-1-(6:ℝ))
  nlinarith

/-- The potential in the geometric inner-product variable t. -/
def auxiliaryT (q t : ℝ) : ℝ := normalizedAux q ((1+t)/2)

def auxiliaryTJet (q : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  auxiliaryJet q k ((1+t)/2)/(2:ℝ)^k

lemma auxiliaryTJet_hasDerivAt (q t : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (ht : t < 1) (k : ℕ) :
    HasDerivAt (auxiliaryTJet q k) (auxiliaryTJet q (k+1) t) t := by
  have harg : HasDerivAt (fun y : ℝ => (1+y)/2) (1/2) t := by
    convert! ((hasDerivAt_id t).const_add 1).div_const 2 using 1
  have hh := ((auxiliaryJet_hasDerivAt q ((1+t)/2) hq (by linarith) k).comp t harg).div_const ((2:ℝ)^k)
  convert! hh using 1
  unfold auxiliaryTJet
  rw [pow_succ]
  ring

lemma auxiliaryTJet_eight_lower (q t : ℝ) (hq : 0 ≤ q)
    (ht : t ∈ Set.Ico (-1:ℝ) 1) : 45/16 ≤ auxiliaryTJet q 8 t := by
  have h := auxiliaryJet_eight_lower q ((1+t)/2) hq ⟨by linarith [ht.1],by linarith [ht.2]⟩
  unfold auxiliaryTJet
  norm_num
  linarith

/-- Ordinary polynomial derivatives evaluated at a point. -/
def polynomialJet (P : Polynomial ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.derivative^[k]) P).eval x

lemma polynomialJet_hasDerivAt (P : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (polynomialJet P k) (polynomialJet P (k+1) x) x := by
  convert! ((Polynomial.derivative^[k]) P).hasDerivAt x using 1
  simp [polynomialJet,Function.iterate_succ_apply']

/-- Monic degree-eight contact product. -/
def contactOmega (z : Fin 4 → ℝ) : Polynomial ℝ :=
  ∏ i, (Polynomial.X-Polynomial.C (z i))^2

lemma contactOmega_monic (z : Fin 4 → ℝ) : (contactOmega z).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro i hi
  exact (Polynomial.monic_X_sub_C _).pow _

lemma contactOmega_degree (z : Fin 4 → ℝ) : (contactOmega z).degree=8 := by
  rw [contactOmega,Polynomial.degree_prod_of_monic]
  · norm_num [Polynomial.degree_pow]
  · intro i hi
    exact (Polynomial.monic_X_sub_C _).pow _

lemma monic_top_polynomialJet (P : Polynomial ℝ) (N : ℕ)
    (hP : P.Monic) (hN : P.degree=N) (x : ℝ) : polynomialJet P N x=N.factorial := by
  have hn : P.natDegree=N := Polynomial.natDegree_eq_of_degree_eq_some hN
  have he : (Polynomial.derivative^[N]) P=Polynomial.C (N.factorial:ℝ) := by
    ext k
    rw [Polynomial.coeff_iterate_derivative]
    by_cases hk : k=0
    · subst k
      have hc : P.coeff N=1 := hn ▸ hP.coeff_natDegree
      simp [hc,Nat.descFactorial_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [hk]
  simp [polynomialJet,he]

lemma contactOmega_jet_zero (z : Fin 4 → ℝ) (i : Fin 4) (k : ℕ) (hk : k < 2) :
    polynomialJet (contactOmega z) k (z i)=0 := by
  classical
  have hd : (Polynomial.X-Polynomial.C (z i))^2 ∣ contactOmega z :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨P,hP⟩ := hd
  interval_cases k <;> simp [polynomialJet,hP,Polynomial.derivative_mul,Polynomial.derivative_pow]

lemma contactOmega_eval (z : Fin 4 → ℝ) (t : ℝ) :
    (contactOmega z).eval t=∏ i, (t-z i)^2 := by
  simp only [contactOmega,Polynomial.eval_prod,Polynomial.eval_pow,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

lemma contactOmega_eval_nonneg (z : Fin 4 → ℝ) (t : ℝ) : 0 ≤ (contactOmega z).eval t := by
  rw [contactOmega_eval]
  exact Finset.prod_nonneg (fun i _ => sq_nonneg _)

lemma contactOmega_eval_pos (z : Fin 4 → ℝ) (t : ℝ) (hne : ∀ i, t ≠ z i) :
    0 < (contactOmega z).eval t := by
  rw [contactOmega_eval]
  exact Finset.prod_pos (fun i _ => sq_pos_of_ne_zero (sub_ne_zero.mpr (hne i)))

def doubleContactMultiset (z : Fin 4 → ℝ) : Multiset ℝ :=
  ∑ i, Multiset.replicate 2 (z i)

lemma doubleContactMultiset_card (z : Fin 4 → ℝ) : (doubleContactMultiset z).card=8 := by
  simp [doubleContactMultiset,Multiset.card_sum]

lemma doubleContactMultiset_mem (z : Fin 4 → ℝ) (x : ℝ) :
    x ∈ doubleContactMultiset z ↔ ∃ i, x=z i := by
  simp [doubleContactMultiset,Multiset.mem_sum]

lemma doubleContactMultiset_count (z : Fin 4 → ℝ) (hz : Function.Injective z) (i : Fin 4) :
    (doubleContactMultiset z).count (z i)=2 := by
  classical
  change Multiset.count (z i) ((Finset.univ.val.map
    (fun j => Multiset.replicate 2 (z j))).sum)=_
  rw [Multiset.count_sum]
  simp only [Multiset.count_replicate,hz.eq_iff]
  fin_cases i <;> decide

/-- A supplied degree-seven polynomial matching the four values and slopes
has the exact eighth-derivative remainder. -/
theorem hermiteSeven_remainder (q : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (z : Fin 4 → ℝ) (hz : Function.Injective z) (u : ℝ) (hu : u < 1)
    (hzm : ∀ i, z i ∈ Set.Icc (-1:ℝ) u) (H : Polynomial ℝ) (hH : H.degree < 8)
    (hmatch : ∀ i, ∀ k < 2, polynomialJet H k (z i)=auxiliaryTJet q k (z i))
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) u) (hne : ∀ i, t ≠ z i) :
    ∃ ξ ∈ Set.Icc (-1:ℝ) u,
      auxiliaryT q t-H.eval t=auxiliaryTJet q 8 ξ*(contactOmega z).eval t/40320 := by
  classical
  let O := contactOmega z
  let K := (auxiliaryT q t-H.eval t)/O.eval t
  let f : ℕ → ℝ → ℝ := fun k x =>
    auxiliaryTJet q k x-polynomialJet H k x-K*polynomialJet O k x
  have hder (k : ℕ) (x : ℝ) (hx : x < 1) : HasDerivAt (f k) (f (k+1) x) x :=
    ((auxiliaryTJet_hasDerivAt q x hq hx k).sub (polynomialJet_hasDerivAt H k x)).sub
      ((polynomialJet_hasDerivAt O k x).const_mul K)
  have htower : DerivativeTowerOn f 8 (-1) u := by
    constructor
    · intro k hk x hx
      exact (hder k x (hx.2.trans_lt hu)).continuousAt.continuousWithinAt
    · intro k hk x hx
      exact hder k x (hx.2.trans hu)
  have hO : O.eval t ≠ 0 := (contactOmega_eval_pos z t hne).ne'
  have hft : f 0 t=0 := by
    simp only [f,auxiliaryTJet,auxiliaryJet,pow_zero,div_one,polynomialJet,Function.iterate_zero_apply]
    change auxiliaryT q t-H.eval t-K*O.eval t=0
    rw [show K*O.eval t=auxiliaryT q t-H.eval t from div_mul_cancel₀ _ hO]
    ring
  have hfn (i : Fin 4) (k : ℕ) (hk : k < 2) : f k (z i)=0 := by
    dsimp [f,O]
    rw [hmatch i k hk,contactOmega_jet_zero z i k hk]
    ring
  let Z := t ::ₘ doubleContactMultiset z
  have hcard : Z.card=8+1 := by simp [Z,doubleContactMultiset_card]
  have hmem : ∀ x ∈ Z, x ∈ Set.Icc (-1) u := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ht
    · obtain ⟨i,rfl⟩ := (doubleContactMultiset_mem z x).mp hx
      exact hzm i
  have hjet : ∀ x ∈ Z, ∀ k < Z.count x, f k x=0 := by
    intro x hx k hk
    by_cases hxt : x=t
    · subst x
      have hn : t ∉ doubleContactMultiset z := by
        intro hn
        obtain ⟨i,he⟩ := (doubleContactMultiset_mem z t).mp hn
        exact hne i he
      have hk0 : k=0 := by simpa [Z,Multiset.count_eq_zero.mpr hn] using hk
      simpa [hk0] using hft
    · have hn : x ∈ doubleContactMultiset z := (Multiset.mem_cons.mp hx).resolve_left hxt
      obtain ⟨i,rfl⟩ := (doubleContactMultiset_mem z x).mp hn
      have hki : k < 2 := by
        simpa [Z,Multiset.count_cons,hxt,doubleContactMultiset_count z hz i] using hk
      exact hfn i k hki
  obtain ⟨ξ,hξ,hf⟩ := rolle_multiset 8 f (-1) u htower Z hcard hmem hjet
  have hHzero : polynomialJet H 8 ξ=0 := by
    simp only [polynomialJet,Polynomial.iterate_derivative_eq_zero_of_degree_lt hH,
      Polynomial.eval_zero]
  have hOtop : polynomialJet O 8 ξ=40320 := by
    have hh := monic_top_polynomialJet _ 8 (contactOmega_monic z) (contactOmega_degree z) ξ
    norm_num at hh
    exact hh
  change auxiliaryTJet q 8 ξ-polynomialJet H 8 ξ-K*polynomialJet O 8 ξ=0 at hf
  rw [hHzero,hOtop] at hf
  have hK : K=auxiliaryTJet q 8 ξ/40320 := by linarith
  refine ⟨ξ,hξ,?_⟩
  calc
    _ = K*O.eval t := (div_mul_cancel₀ _ hO).symm
    _ = _ := by rw [hK]; ring

/-- Uniform quantitative minorant gap on any compact interval below one. -/
theorem hermiteSeven_gap_on (q : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (z : Fin 4 → ℝ) (hz : Function.Injective z) (u : ℝ) (hu : u < 1)
    (hzm : ∀ i, z i ∈ Set.Icc (-1:ℝ) u) (H : Polynomial ℝ) (hH : H.degree < 8)
    (hmatch : ∀ i, ∀ k < 2, polynomialJet H k (z i)=auxiliaryTJet q k (z i))
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) u) :
    (∏ i, (t-z i)^2)/14336 ≤ auxiliaryT q t-H.eval t := by
  by_cases hnode : ∃ i, t=z i
  · obtain ⟨i,rfl⟩ := hnode
    have hv := hmatch i 0 (by norm_num)
    have ho := contactOmega_jet_zero z i 0 (by norm_num)
    change (contactOmega z).eval (z i)=0 at ho
    have he : ∏ j, (z i-z j)^2=0 := by rwa [contactOmega_eval] at ho
    have hv' : H.eval (z i)=auxiliaryT q (z i) := by
      simpa [polynomialJet,auxiliaryTJet,auxiliaryJet,auxiliaryT] using hv
    rw [he,hv']
    norm_num
  · have hne : ∀ i, t ≠ z i := fun i he => hnode ⟨i,he⟩
    obtain ⟨ξ,hξ,he⟩ := hermiteSeven_remainder q hq z hz u hu hzm H hH hmatch t ht hne
    have hj := auxiliaryTJet_eight_lower q ξ hq.1.le ⟨hξ.1,hξ.2.trans_lt hu⟩
    have ho := contactOmega_eval_nonneg z t
    have hp := mul_le_mul_of_nonneg_right hj ho
    rw [he,← contactOmega_eval]
    nlinarith

/-- Equality holds exactly at the four contacts; the endpoint -1 is not
added unless it was explicitly one of those contacts. -/
theorem hermiteSeven_equality_on (q : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (z : Fin 4 → ℝ) (hz : Function.Injective z) (u : ℝ) (hu : u < 1)
    (hzm : ∀ i, z i ∈ Set.Icc (-1:ℝ) u) (H : Polynomial ℝ) (hH : H.degree < 8)
    (hmatch : ∀ i, ∀ k < 2, polynomialJet H k (z i)=auxiliaryTJet q k (z i))
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) u) :
    H.eval t=auxiliaryT q t ↔ ∃ i, t=z i := by
  constructor
  · intro heq
    by_contra hn
    have hp := contactOmega_eval_pos z t (fun i he => hn ⟨i,he⟩)
    have hg := hermiteSeven_gap_on q hq z hz u hu hzm H hH hmatch t ht
    rw [← contactOmega_eval,heq] at hg
    linarith
  · rintro ⟨i,rfl⟩
    simpa [polynomialJet,auxiliaryTJet,auxiliaryJet,auxiliaryT] using hmatch i 0 (by norm_num)

/-- Full geometric-variable interface: any polynomial of degree at most seven
matching A and its first derivative at four distinct contacts has a uniform
positive gap away from exactly those contacts. No endpoint contact is needed. -/
theorem hermiteSeven_minorant (q : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (z : Fin 4 → ℝ) (hz : Function.Injective z)
    (hzm : ∀ i, z i ∈ Set.Ico (-1:ℝ) 1) (H : Polynomial ℝ) (hH : H.degree < 8)
    (hvalue : ∀ i, H.eval (z i)=auxiliaryT q (z i))
    (hslope : ∀ i, H.derivative.eval (z i)=auxSlope q ((1+z i)/2)/2)
    (t : ℝ) (ht : t ∈ Set.Ico (-1:ℝ) 1) :
    H.eval t ≤ auxiliaryT q t ∧
      (∏ i, (t-z i)^2)/14336 ≤ auxiliaryT q t-H.eval t ∧
      (H.eval t=auxiliaryT q t ↔ ∃ i, t=z i) := by
  let u := max t (max (z 0) (max (z 1) (max (z 2) (z 3))))
  have hu : u < 1 := max_lt ht.2
    (max_lt (hzm 0).2 (max_lt (hzm 1).2 (max_lt (hzm 2).2 (hzm 3).2)))
  have hn (i : Fin 4) : z i ∈ Set.Icc (-1:ℝ) u := by
    refine ⟨(hzm i).1,?_⟩
    fin_cases i <;> dsimp [u] <;> order
  have ht' : t ∈ Set.Icc (-1:ℝ) u := ⟨ht.1,le_max_left _ _⟩
  have hmatch (i : Fin 4) (k : ℕ) (hk : k < 2) :
      polynomialJet H k (z i)=auxiliaryTJet q k (z i) := by
    interval_cases k
    · simpa [polynomialJet,auxiliaryTJet,auxiliaryJet,auxiliaryT] using hvalue i
    · simpa [polynomialJet,auxiliaryTJet,auxiliaryJet] using hslope i
  have hg := hermiteSeven_gap_on q hq z hz u hu hn H hH hmatch t ht'
  have he := hermiteSeven_equality_on q hq z hz u hu hn H hH hmatch t ht'
  have hp : 0 ≤ ∏ i, (t-z i)^2 := Finset.prod_nonneg (fun i _ => sq_nonneg _)
  exact ⟨by linarith,hg,he⟩

#print axioms auxiliaryTJet_eight_lower
#print axioms hermiteSeven_remainder
#print axioms hermiteSeven_gap_on
#print axioms hermiteSeven_equality_on
#print axioms hermiteSeven_minorant
end ThomsonNegative.Analytic
end
end

-- ===================== ThomsonNegative.Analytic.LipschitzTransfer =====================
section


/-! Cache scalar models at a proposed height, then transfer them to the exact
root using the already proved residual bound. No second series evaluation is
needed when these analytic error inflations are used. -/

noncomputable section
open Real
namespace ThomsonNegative

lemma auxSlope_bounds (q x : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) (2/3)) : 0 ≤ auxSlope q x ∧ auxSlope q x ≤ 2 := by
  have ht := auxSlope_tail q x hq ⟨hx.1,by linarith [hx.2]⟩ 0
  norm_num [slopePartial] at ht
  refine ⟨ht.1,ht.2.trans ?_⟩
  apply (div_le_iff₀ (by linarith [hx.2] : 0 < 1-x)).mpr
  linarith [hx.2]

theorem auxSlope_lipschitz (q x y : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) (2/3)) (hy : y ∈ Set.Icc (0:ℝ) (2/3)) :
    |auxSlope q x-auxSlope q y| ≤ 9*|x-y| := by
  have hd (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) (2/3)) :
      HasDerivWithinAt (auxSlope q) ((1-z)^(-q-1)) (Set.Icc (0:ℝ) (2/3)) z :=
    (auxSlope_hasDerivAt q z hq.1.ne' (by linarith [hz.2])).hasDerivWithinAt
  have hb (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) (2/3)) : ‖(1-z)^(-q-1)‖ ≤ 9 := by
    have h := aux_curvature_bounds q z ⟨hq.1.le,hq.2⟩ hz
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    exact h.2
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_Icc (0:ℝ) (2/3)) hy hx
  simpa only [Real.norm_eq_abs] using h

theorem normalizedAux_lipschitz (q x y : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) (2/3)) (hy : y ∈ Set.Icc (0:ℝ) (2/3)) :
    |normalizedAux q x-normalizedAux q y| ≤ 2*|x-y| := by
  have hd (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) (2/3)) :
      HasDerivWithinAt (normalizedAux q) (auxSlope q z) (Set.Icc (0:ℝ) (2/3)) z :=
    (normalizedAux_hasDerivAt q z hq (by linarith [hz.2])).hasDerivWithinAt
  have hb (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) (2/3)) : ‖auxSlope q z‖ ≤ 2 := by
    have h := auxSlope_bounds q z ⟨hq.1,hq.2.le⟩ hz
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_Icc (0:ℝ) (2/3)) hy hx
  simpa only [Real.norm_eq_abs] using h

lemma affine_argument_lipschitz (m c a b : ℝ) (hm : |m| ≤ 1) :
    |(m*a+c)-(m*b+c)| ≤ |a-b| := by
  rw [show (m*a+c)-(m*b+c)=m*(a-b) by ring,abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (abs_nonneg (a-b))

/-- Every contact argument changes by at most the change in squared height. -/
theorem contact_argument_lipschitz (a b : ℝ) :
    |(1+a)/2-(1+b)/2| ≤ |a-b| ∧
    |a-b| ≤ |a-b| ∧
    |(1-a)*(2+√2)/4-(1-b)*(2+√2)/4| ≤ |a-b| ∧
    |(1-a)*(2-√2)/4-(1-b)*(2-√2)/4| ≤ |a-b| := by
  have hr := sqrt_two_pos
  have hr2 := sqrt_two_lt_two
  have hA := affine_argument_lipschitz (1/2) (1/2) a b (by norm_num)
  have hCp : |-(2+√(2:ℝ))/4| ≤ 1 := by
    rw [abs_div,abs_neg,abs_of_pos (by positivity),abs_of_pos (by norm_num)]
    linarith
  have hDp : |-(2-√(2:ℝ))/4| ≤ 1 := by
    rw [abs_div,abs_neg,abs_of_pos (by linarith),abs_of_pos (by norm_num)]
    linarith
  have hC := affine_argument_lipschitz (-(2+√2)/4) ((2+√2)/4) a b hCp
  have hD := affine_argument_lipschitz (-(2-√2)/4) ((2-√2)/4) a b hDp
  refine ⟨?_,le_rfl,?_,?_⟩
  · convert! hA using 1 <;> congr 1 <;> ring
  · convert! hC using 1 <;> congr 1 <;> ring
  · convert! hD using 1 <;> congr 1 <;> ring


















#print axioms auxSlope_lipschitz
#print axioms normalizedAux_lipschitz
#print axioms contact_argument_lipschitz

end ThomsonNegative
end
end
