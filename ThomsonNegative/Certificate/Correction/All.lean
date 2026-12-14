import ThomsonNegative.Certificate.Correction.CenterKernel
import ThomsonNegative.Certificate.Correction.RecordSound
import ThomsonNegative.Structure.Packed.All
import ThomsonNegative.Certificate.Correction.RowKernel
import ThomsonNegative.Certificate.Correction.RatioSound
import ThomsonNegative.Certificate.StoredSound
import ThomsonNegative.Certificate.MetricSound
import ThomsonNegative.Certificate.All
import ThomsonNegative.Certificate.Correction.SourceData
import ThomsonNegative.Certificate.Correction.SourceLayout
import ThomsonNegative.Compact.Target.All
import ThomsonNegative.Certificate.Correction.BoundsKernel
import ThomsonNegative.Compact.Packed.Comp
import ThomsonNegative.Certificate.Correction.CongruenceSound

/-! Amalgamation (`tools/pilot/merge.py`) of 8 modules, in this order:
  ThomsonNegative.Certificate.Correction.CenterSound
  ThomsonNegative.Certificate.Correction.RowSound
  ThomsonNegative.Certificate.Correction.SourceSound
  ThomsonNegative.Certificate.Correction.SourceBlock
  ThomsonNegative.Certificate.Correction.InputSound
  ThomsonNegative.Certificate.Correction.BoundsSound
  ThomsonNegative.Certificate.Correction.ErrorSound
  ThomsonNegative.Certificate.Correction.DenominatorSound
-/

-- ===================== ThomsonNegative.Certificate.Correction.CenterSound =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000

open ThomsonNegative.Compact.Packed
open ThomsonNegative.Structure.Exact (recCoeffs)
local notation "seval" => ThomsonNegative.Structure.Packed.evalZ

lemma constantRecord_coeffs (w slot : ℕ) (hw : 0<w) (hw' : w<4096)
    (hs : slot<2^w) :
    recCoeffs (Nat.add (Nat.shiftLeft slot 32)
      (Nat.add (Nat.shiftLeft w 20) 4096))=[(slot:ℤ)-2^(w-1)] := by
  let word := Nat.add (Nat.shiftLeft slot 32) (Nat.add (Nat.shiftLeft w 20) 4096)
  have hL : ThomsonNegative.Structure.Exact.hdrL word=1 := by
    unfold ThomsonNegative.Structure.Exact.hdrL word
    simp only [ThomsonNegative.Structure.Exact.nat_shiftLeft,ThomsonNegative.Structure.Exact.nat_shiftRight,ThomsonNegative.Structure.Exact.nat_land,ThomsonNegative.Structure.Exact.nat_add]
    change ((slot*4294967296+(w*1048576+4096))/4096) &&& (2^8-1)=1
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hW : ThomsonNegative.Structure.Exact.hdrW word=w := by
    unfold ThomsonNegative.Structure.Exact.hdrW word
    simp only [ThomsonNegative.Structure.Exact.nat_shiftLeft,ThomsonNegative.Structure.Exact.nat_shiftRight,ThomsonNegative.Structure.Exact.nat_land,ThomsonNegative.Structure.Exact.nat_add]
    change ((slot*4294967296+(w*1048576+4096))/1048576) &&& (2^12-1)=w
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hP : Nat.shiftRight word 32=slot := by
    unfold word
    simp only [ThomsonNegative.Structure.Exact.nat_shiftLeft,ThomsonNegative.Structure.Exact.nat_shiftRight,ThomsonNegative.Structure.Exact.nat_land,ThomsonNegative.Structure.Exact.nat_add]
    change (slot*4294967296+(w*1048576+4096))/4294967296=slot
    omega
  change recCoeffs word=_
  rw [ThomsonNegative.Structure.Exact.recCoeffs,hL,hW,hP]
  simp only [ThomsonNegative.Structure.Packed.digitsN,List.range_one,List.map_cons,
    List.map_nil,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,
    List.map_nil,Nat.mul_zero,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hs]

lemma decode_get (c : Ctx) (T : TM) (k : ℕ) (hk : k<c.m) :
    (decode c T.v).getD k 0=
      (((T.v+c.hb)%2^c.K/2^(c.W*k)%2^c.W:ℕ):ℤ)-2^(c.W-1) := by
  unfold decode digitsN
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hk,Option.map_some,Option.getD_some]

lemma coefficientRecord_coeffs (T : TM) (k : ℕ) (hk : k<11) :
    recCoeffs (coefficientRecord T k)=[(decode sourceContext T.v).getD k 0] := by
  let payload := Nat.land (Nat.add T.v sourceContext.hb) sourceContext.maskK
  let slot := Nat.land (Nat.shiftRight payload (Nat.mul 1024 k)) sourceContext.maskW
  have hmaskW : sourceContext.maskW=2^1024-1 := rfl
  have hmaskK : sourceContext.maskK=2^sourceContext.K-1 := rfl
  have hs : slot<2^1024 := by
    dsimp [slot]
    rw [hmaskW,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have h := constantRecord_coeffs 1024 slot (by omega) (by omega) hs
  change recCoeffs (coefficientRecord T k)=[(slot:ℤ)-2^1023] at h
  rw [h]
  congr 1
  rw [decode_get sourceContext T k hk]
  change (slot:ℤ)-2^1023 =
    (((T.v+sourceContext.hb)%2^sourceContext.K/2^(1024*k)%2^1024:ℕ):ℤ)-2^1023
  congr 2
  dsimp [slot,payload]
  rw [hmaskW,hmaskK,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod]

lemma coefficientRecord_eval (T : TM) (k : ℕ) (hk : k<11) (a : ℝ) :
    seval (recCoeffs (coefficientRecord T k)) a=
      (((decode sourceContext T.v).getD k 0:ℤ):ℝ) := by
  rw [coefficientRecord_coeffs T k hk]
  simp [ThomsonNegative.Structure.Packed.evalZ,ThomsonNegative.Structure.Packed.horner]

/-- One integer-polynomial identity validates all real height values at once. -/
theorem centerEquation_sound (numerator : ℕ → ℕ) (residual : ℕ → TM)
    (centerWord radix length width k : ℕ) (hk : k<11)
    (hcheck : (centerEquation numerator residual centerWord radix length width k).check=true)
    (a : ℝ) :
    seval (recCoeffs centerWord) a/(2:ℝ)^384=
      ∑ j : Fin 68, seval (recCoeffs (numerator j)) a*
        ((((decode sourceContext (residual j).v).getD k 0:ℤ):ℝ)/(2:ℝ)^384) := by
  have h := (centerEquation numerator residual centerWord radix length width k).sound hcheck a
  simp only [centerEquation] at h
  have hone : seval (recCoeffs 0x300201000) a=1 := by
    change seval [1] a=1
    simp [ThomsonNegative.Structure.Packed.evalZ,ThomsonNegative.Structure.Packed.horner]
  simp only [hone,mul_one] at h ⊢
  rw [← h,Finset.sum_div,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coefficientRecord_eval _ _ hk]
  ring

#print axioms coefficientRecord_coeffs
#print axioms centerEquation_sound
end ThomsonNegative.Certificate.Correction
end
end

-- ===================== ThomsonNegative.Certificate.Correction.RowSound =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Correction
open ThomsonNegative.Compact.Packed
open ThomsonNegative.Structure.Exact (recCoeffs)
local notation "seval" => ThomsonNegative.Structure.Packed.evalZ

lemma context_good : Good 0 384 640 1408 := by
  constructor
  · omega
  · omega
  · omega
  · exact Nat.one_le_two_pow

/-- The exact coefficient centers of the verified residual checkpoints. -/
def residualCenters (residual : ℕ → TM) (k : Fin 11) (j : Fin 68) : ℝ :=
  (((decode sourceContext (residual j).v).getD k 0:ℤ):ℝ)/2^384

/-- A row of the exact rational correction operator, with its shared denominator. -/
def rowMap (numerator : ℕ → ℕ) (denominator : ℕ) (a : ℝ) :
    (Fin 68 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j : Fin 68, (seval (recCoeffs (numerator j)) a/seval (recCoeffs denominator) a) •
    (LinearMap.proj j : (Fin 68 → ℝ) →ₗ[ℝ] ℝ)

lemma rowMap_apply (numerator : ℕ → ℕ) (denominator : ℕ) (a : ℝ) (x : Fin 68 → ℝ) :
    rowMap numerator denominator a x=
      ∑ j : Fin 68,(seval (recCoeffs (numerator j)) a/seval (recCoeffs denominator) a)*x j := by
  simp only [rowMap,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

lemma rowMap_unit (numerator : ℕ → ℕ) (denominator : ℕ) (a : ℝ) (j : Fin 68) :
    rowMap numerator denominator a (unitVector 68 j)=
      seval (recCoeffs (numerator j)) a/seval (recCoeffs denominator) a := by
  classical
  rw [rowMap_apply]
  simp [unitVector,Pi.single_apply]

structure RowCertified (A : TM) (residual : ℕ → TM) (r : RowWitness) : Prop where
  normalizer_pos : 0<r.normalizer
  inverse_checked : sameTM (denominatorInverse context A r.denominator r.normalizer) r.inverse=true
  columns_checked : allBelowC 68 (fun j =>
    let M := ratioTM context A r.inverse (r.numerator j) r.normalizer 1
    M.ok && Nat.beq (rangeX context M) (r.columns j))=true
  centers_checked : allBelowC 11 (fun k => sameTM
    (ratioTM context A r.inverse (r.centers k) r.normalizer (Nat.pow 2 384)) (r.models k))=true
  contraction_checked : ∀ k : Fin 11,
    (centerEquation r.numerator residual (r.centers k) r.radix r.length r.width k).check=true

theorem RowCertified.inverse_encl {A : TM} {residual : ℕ → TM} {r : RowWitness}
    (h : RowCertified A residual r) {a : ℝ → ℝ} (ha : Encl context A a) :
    Encl context r.inverse
      (fun t => (seval (recCoeffs r.denominator) (a t)/(r.normalizer:ℝ))⁻¹) := by
  have hok : (denominatorInverse context A r.denominator r.normalizer).ok=true := by
    have hh := h.inverse_checked
    simp only [sameTM,Bool.and_eq_true] at hh
    exact hh.1.2
  have hi := denominatorInverse_sound context_good ha r.denominator r.normalizer hok
  change Encl context (denominatorInverse context A r.denominator r.normalizer) _ at hi
  rwa [sameTM_eq h.inverse_checked] at hi

theorem RowCertified.column_bound {A : TM} {residual : ℕ → TM} {r : RowWitness}
    (h : RowCertified A residual r) {a : ℝ → ℝ} (ha : Encl context A a)
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) (j : Fin 68) :
    |rowMap r.numerator r.denominator (a t) (unitVector 68 j)|≤(r.columns j:ℝ)/2^384 := by
  have hc := allBelow_sound _ _ h.columns_checked j j.isLt
  simp only [Bool.and_eq_true,Nat.beq_eq] at hc
  have hn := ratioTM_sound context_good ha (r.numerator j) r.denominator r.normalizer 1
    (Nat.ne_of_gt h.normalizer_pos) (h.inverse_encl ha) hc.1
  have hb := rangeX_sound context_good hn t ht
  rw [rowMap_unit]
  simp only [context] at hc
  simpa only [Nat.cast_one,div_one,hc.2] using hb

theorem RowCertified.center_encl {A : TM} {residual : ℕ → TM} {r : RowWitness}
    (h : RowCertified A residual r) {a : ℝ → ℝ} (ha : Encl context A a) (k : Fin 11) :
    Encl context (r.models k)
      (fun t => rowMap r.numerator r.denominator (a t) (residualCenters residual k)) := by
  have he := sameTM_eq (allBelow_sound _ _ h.centers_checked k k.isLt)
  have hok : (ratioTM context A r.inverse (r.centers k) r.normalizer (Nat.pow 2 384)).ok=true := by
    have hh := allBelow_sound _ _ h.centers_checked k k.isLt
    simp only [sameTM,Bool.and_eq_true] at hh
    exact hh.1.2
  have hh := ratioTM_sound context_good ha (r.centers k) r.denominator r.normalizer
    (Nat.pow 2 384) (Nat.ne_of_gt h.normalizer_pos) (h.inverse_encl ha) hok
  change Encl context (ratioTM context A r.inverse (r.centers k) r.normalizer (Nat.pow 2 384)) _ at hh
  rw [he] at hh
  apply hh.congr
  intro t ht
  have hc := centerEquation_sound r.numerator residual (r.centers k)
    r.radix r.length r.width k k.isLt (h.contraction_checked k) (a t)
  simp only [Nat.pow_eq,Nat.cast_pow,Nat.cast_ofNat]
  rw [hc,rowMap_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [residualCenters]
  ring

#print axioms RowCertified.center_encl
#print axioms RowCertified.column_bound
end ThomsonNegative.Certificate.Correction
end
end

-- ===================== ThomsonNegative.Certificate.Correction.SourceSound =====================
section


noncomputable section
namespace ThomsonNegative.Certificate.Correction.Source

/-- Canonical shared-table row. The argument is shifted by `83/256`.
The sentinel row 68 and every later row represent a structurally zero entry. -/
def rowLinear (u : ℝ) (row : ℕ) : (Fin 68 → ℝ) →ₗ[ℝ] ℝ :=
  if row<68 then Correction.rowMap (rowNumerator row) (rowDenominator row) u else 0

lemma rowLinear_apply (u : ℝ) (row : Fin 68) (x : Fin 68 → ℝ) :
    rowLinear u row x=∑ j : Fin 68,
      (Structure.Packed.evalZ (Structure.Exact.recCoeffs (rowNumerator row j)) u /
        Structure.Packed.evalZ (Structure.Exact.recCoeffs (rowDenominator row)) u)*x j := by
  rw [rowLinear,if_pos row.isLt,Correction.rowMap_apply]

lemma rowLinear_sentinel (u : ℝ) : rowLinear u 68=0 := by simp [rowLinear]

end ThomsonNegative.Certificate.Correction.Source
end
end

-- ===================== ThomsonNegative.Certificate.Correction.SourceBlock =====================
section


noncomputable section
namespace ThomsonNegative.Certificate.Correction.Source

/-- Physical symmetric Gram block of the shared correction table. -/
def blockLinear (u : ℝ) (b : Fin 8) (x : Fin 68 → ℝ) :
    Matrix (Fin (blockSize b)) (Fin (blockSize b)) ℝ :=
  fun i j => rowLinear u (blockIndex b i j) x

lemma blockLinear_symmetric (u : ℝ) (b : Fin 8) (x : Fin 68 → ℝ)
    (i j : Fin (blockSize b)) : blockLinear u b x i j=blockLinear u b x j i := by
  simp only [blockLinear,blockIndex_symmetric b i j]

end ThomsonNegative.Certificate.Correction.Source
end
end

-- ===================== ThomsonNegative.Certificate.Correction.InputSound =====================
section


noncomputable section
namespace ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open ThomsonNegative.Compact.Packed

/-- Shift the height argument without changing the global parameter domain. -/
theorem shiftedHeight_sound {A : TM} {a : ℝ → ℝ} (ha : Encl context A a)
    (hok : (refresh context (addC context true (83*2^376) 1 A)).ok=true) :
    Encl context (refresh context (addC context true (83*2^376) 1 A))
      (fun t => a t-83/256) := by
  have he : ((83*2^376:ℕ):ℝ)/(2:ℝ)^384=83/256 := by
    push_cast
    rw [show (384:ℕ)=376+8 from rfl,pow_add]
    rw [show (2:ℝ)^8=256 by norm_num,mul_comm ((2:ℝ)^376) 256]
    exact mul_div_mul_right (83:ℝ) 256 (pow_ne_zero 376 (by norm_num))
  have h := addC_sound ha true (83*2^376) 1 (-83/256) (by
    simp only [Bool.true_eq,if_true,he,neg_div]
    norm_num) hok context_good
  exact (refresh_sound context_good h).congr (fun t _ => by ring)

end ThomsonNegative.Certificate.Correction

namespace ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open ThomsonNegative.Compact.Packed

noncomputable def buildArgument (height : TM) (center : ℕ) : TM :=
  refresh context (addC context true (83*2^376) 1
    (collapseAt sourceContext context false center height))

theorem buildArgument_sound {height : TM} {a : ℝ → ℝ}
    (ha : Encl sourceContext height a) (center : ℕ)
    (hok : (buildArgument height center).ok=true) :
    Encl context (buildArgument height center) (fun t => a t-83/256) := by
  have hrefresh (c : Ctx) (A : TM) : (refresh c A).ok=A.ok := rfl
  rw [buildArgument,hrefresh] at hok
  have hc : (collapseAt sourceContext context false center height).ok=true :=
    addC_ok (c := context) (A := collapseAt sourceContext context false center height)
      (ng := true) (mag := 83*2^376) (dq := 1) hok
  exact shiftedHeight_sound
    (collapseAt_sound Compact.Target.Cells.context_good context_good ha false center hc) hok

end ThomsonNegative.Certificate.Correction
end
end

-- ===================== ThomsonNegative.Certificate.Correction.BoundsSound =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Correction
open ThomsonNegative.Compact.Packed

lemma sumNat_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    sumNat n f=∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumNat n f + f n = _
    rw [ih,Finset.sum_range_succ]

lemma sumNat_cast (n : ℕ) (f : ℕ → ℕ) :
    (sumNat n f:ℝ)=∑ i : Fin n, (f i:ℝ) := by
  rw [sumNat_eq_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]

lemma rowCheck_spec (S n : ℕ) (majorant : ℕ → ℕ → ℕ) (weight : ℕ → ℕ)
    (h : rowCheck S n majorant weight=true) :
    (∀ i : Fin n,0<(weight i:ℝ)) ∧
    (∀ i : Fin n,∑ j : Fin n,
      ((majorant i j:ℝ)/2^S)*(weight j:ℝ)/(weight i:ℝ)≤(1:ℝ)/3) := by
  have hall : ∀ i < n, (Nat.blt 0 (weight i) &&
      Nat.ble (Nat.mul 3 (sumNat n (fun j => Nat.mul (majorant i j) (weight j))))
        (Nat.mul (Nat.pow 2 S) (weight i)))=true := by
    exact allBelow_sound _ _ h
  have hw (i : Fin n) : 0 < weight i := by
    have hh := hall i i.isLt
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hh
    exact hh.1
  refine ⟨fun i => by exact_mod_cast hw i, ?_⟩
  intro i
  have hh := hall i i.isLt
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hh
  have hn : 3*sumNat n (fun j => majorant i j*weight j) ≤ 2^S*weight i := by
    exact hh.2
  have hr : (3:ℝ)*(∑ j : Fin n, (majorant i j:ℝ)*(weight j:ℝ))≤2^S*(weight i:ℝ) := by
    have hcast : (3:ℝ)*(sumNat n (fun j => majorant i j*weight j):ℝ)≤2^S*(weight i:ℝ) := by
      exact_mod_cast hn
    simpa only [sumNat_cast,Nat.cast_mul] using hcast
  have hp : (0:ℝ)<2^S := pow_pos (by norm_num) _
  have hwi : (0:ℝ)<(weight i:ℝ) := by exact_mod_cast hw i
  calc
    _ = (∑ j : Fin n,(majorant i j:ℝ)*(weight j:ℝ))/(2^S*(weight i:ℝ)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ 1/3 := by
      apply (div_le_iff₀ (mul_pos hp hwi)).mpr
      linarith

/-- A row-check leaf turns any verified entry majorant into the same uniform
one-third bound. Its weight search has no semantic role in the proof. -/
theorem weighted_rows_of_majorant {n S : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (M : ℕ → ℕ → ℕ) (w : ℕ → ℕ)
    (hM : ∀ i j, |C i j|≤(M i j:ℝ)/2^S)
    (hcheck : rowCheck S n M w=true) :
    (∀ i : Fin n,0<(w i:ℝ)) ∧
    (∀ i : Fin n,∑ j : Fin n,|C i j| * (w j:ℝ)/(w i:ℝ)≤(1:ℝ)/3) := by
  obtain ⟨hw,hrow⟩ := rowCheck_spec S n M w hcheck
  refine ⟨hw,fun i => le_trans (Finset.sum_le_sum (fun j _ => ?_)) (hrow i)⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM i j) (hw j).le) (hw i).le

lemma ceilShift_bound (s x : ℕ) : (x:ℝ)/2^s≤(ceilShift s x:ℝ) := by
  exact le_cdiv s x

#print axioms rowCheck_spec
#print axioms weighted_rows_of_majorant
end ThomsonNegative.Certificate.Correction

namespace ThomsonNegative.Certificate.Correction

lemma entryMajorantFromRaw_eq (S n inputs centers : ℕ) (J : FactorData)
    (bound : ℕ → ℕ → ℕ → ℕ) (error : ℕ → ℕ)
    (column : ℕ → ℕ → ℕ → ℕ) (raw : ℕ → ℕ → ℕ)
    (hraw : ∀ u v, raw u v=errorNumerator inputs error column u v) (i j : ℕ) :
    entryMajorantFromRaw S n centers J bound raw i j=
      entryMajorant S n inputs centers J bound error column i j := by
  unfold entryMajorantFromRaw entryMajorant congruenceFromRaw congruenceErrorNumerator
  simp only [hraw]

end ThomsonNegative.Certificate.Correction
end
end

-- ===================== ThomsonNegative.Certificate.Correction.ErrorSound =====================
section


noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate.Correction
open ThomsonNegative.Compact.Packed

lemma metricMagnitude_bound (J : FactorData) (i j : ℕ) :
    |J.eval i j|≤(metricMagnitude J i j:ℝ)/2^J.bits := by
  rw [FactorData.eval,abs_div,abs_of_pos (show (0:ℝ)<2^J.bits from pow_pos (by norm_num) _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold pairReal metricMagnitude
  push_cast
  have hp : (0:ℝ)≤(factorEntry J i j).1 := Nat.cast_nonneg _
  have hn : (0:ℝ)≤(factorEntry J i j).2 := Nat.cast_nonneg _
  simpa only [Nat.add_eq,Nat.cast_add,sub_zero,zero_sub,abs_neg,abs_of_nonneg hp,abs_of_nonneg hn] using
    (abs_sub_le ((factorEntry J i j).1:ℝ) 0 ((factorEntry J i j).2:ℝ))

lemma errorNumerator_bound {inputs S : ℕ}
    (L : (Fin inputs → ℝ) →ₗ[ℝ] ℝ) (v : Fin inputs → ℝ)
    (error : ℕ → ℕ) (column : ℕ → ℕ → ℕ → ℕ) (u w : ℕ)
    (hv : ∀ j, |v j|≤(error j:ℝ)/2^S)
    (hc : ∀ j, |L (unitVector inputs j)|≤(column u w j:ℝ)/2^S) :
    |L v|≤(errorNumerator inputs error column u w:ℝ)/(2^S*2^S) := by
  have h := linearMap_box_bound L v
    (fun j => (error j:ℝ)/2^S) (fun j => (column u w j:ℝ)/2^S) hv hc
  refine h.trans_eq ?_
  simp only [errorNumerator,Nat.mul_eq,sumNat_cast,Nat.cast_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma congruence_entry_eq {n : ℕ} (J E : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (J*E*J.transpose) i j=∑ u,∑ v,J i u*E u v*J j v := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

lemma congruence_abs_le {n : ℕ} (J E M : Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ u v, |E u v|≤M u v) (i j : Fin n) :
    |(J*E*J.transpose) i j|≤∑ u,∑ v,|J i u| * M u v*|J j v| := by
  rw [congruence_entry_eq]
  calc
    _ ≤ ∑ u, |∑ v,J i u*E u v*J j v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u,∑ v,|J i u*E u v*J j v| := Finset.sum_le_sum
      (fun u _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hE u v) (abs_nonneg _)) (abs_nonneg _)

/-- All independent residual errors survive both exact metric multiplications. -/
theorem congruence_error_bound {n inputs S : ℕ} (J : FactorData)
    (E : Matrix (Fin n) (Fin n) ℝ) (error : ℕ → ℕ)
    (column : ℕ → ℕ → ℕ → ℕ)
    (hE : ∀ u v, |E u v|≤(errorNumerator inputs error column u v:ℝ)/(2^S*2^S))
    (i j : Fin n) :
    |(J.matrix n*E*(J.matrix n).transpose) i j|≤
      (ceilShift (S+2*J.bits) (congruenceErrorNumerator n inputs J error column i j):ℝ)/2^S := by
  have h := congruence_abs_le (J.matrix n) E
    (fun u v => (errorNumerator inputs error column u v:ℝ)/(2^S*2^S)) hE i j
  have hmajor :
      (∑ u : Fin n,∑ v : Fin n, |J.matrix n i u| * 
        ((errorNumerator inputs error column u v:ℝ)/(2^S*2^S))*|J.matrix n j v|) ≤
      ∑ u : Fin n,∑ v : Fin n,
        ((metricMagnitude J i u:ℝ)/2^J.bits)*
        ((errorNumerator inputs error column u v:ℝ)/(2^S*2^S))*
        ((metricMagnitude J j v:ℝ)/2^J.bits) := by
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro v hv
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (metricMagnitude_bound J i u) (by positivity))
      (metricMagnitude_bound J j v) (abs_nonneg _) (by positivity)
  have heq :
      (∑ u : Fin n,∑ v : Fin n,
        ((metricMagnitude J i u:ℝ)/2^J.bits)*
        ((errorNumerator inputs error column u v:ℝ)/(2^S*2^S))*
        ((metricMagnitude J j v:ℝ)/2^J.bits)) =
      ((congruenceErrorNumerator n inputs J error column i j:ℝ)/2^(S+2*J.bits))/2^S := by
    simp only [congruenceErrorNumerator,Nat.mul_eq,sumNat_cast,Nat.cast_mul,
      Finset.sum_div,show 2*J.bits=J.bits+J.bits by omega,pow_add]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    ring
  exact (h.trans hmajor).trans (heq.trans_le
    (div_le_div_of_nonneg_right (ceilShift_bound _ _) (by positivity)))

/-- Entry of congruence as a linear map on coefficient residuals. -/
def normalizedMap {n inputs : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (D : Fin n → Fin n → (Fin inputs → ℝ) →ₗ[ℝ] ℝ) (i j : Fin n) :
    (Fin inputs → ℝ) →ₗ[ℝ] ℝ :=
  ∑ u, ∑ v, (J i u*J j v) • D u v

lemma normalizedMap_apply {n inputs : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (D : Fin n → Fin n → (Fin inputs → ℝ) →ₗ[ℝ] ℝ) (i j : Fin n)
    (x : Fin inputs → ℝ) :
    normalizedMap J D i j x=(J*(Matrix.of (fun u v => D u v x))*J.transpose) i j := by
  rw [congruence_entry_eq]
  simp only [Matrix.of_apply,normalizedMap,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  ring

lemma polynomial_remainder_bound {inputs degree : ℕ}
    (L : (Fin inputs → ℝ) →ₗ[ℝ] ℝ) (r : Fin inputs → ℝ)
    (center : Fin degree → Fin inputs → ℝ) (bound : Fin degree → ℝ)
    (t E : ℝ) (ht : |t|≤1)
    (he : |L (r-∑ k : Fin degree,t^(k:ℕ) • center k)|≤E)
    (hc : ∀ k,|L (center k)|≤bound k) :
    |L r|≤(∑ k,bound k)+E := by
  let p : Fin inputs → ℝ := ∑ k : Fin degree,t^(k:ℕ) • center k
  have hp : |L p|≤∑ k,bound k := by
    simp only [p,map_sum,map_smul,smul_eq_mul]
    calc
      _ ≤ ∑ k : Fin degree,|t^(k:ℕ)*L (center k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_pow]
        have hpow : |t|^(k:ℕ)≤1 := pow_le_one₀ (abs_nonneg _) ht
        exact (mul_le_mul hpow (hc k) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hsplit : L r=L p+L (r-p) := by rw [map_sub]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hp he)

/-- Final entrywise interface consumed by the four floor checks. -/
theorem entryMajorant_sound {n inputs degree S : ℕ} (J : FactorData)
    (D : Fin n → Fin n → (Fin inputs → ℝ) →ₗ[ℝ] ℝ)
    (r : Fin inputs → ℝ) (center : Fin degree → Fin inputs → ℝ)
    (error : ℕ → ℕ) (column : ℕ → ℕ → ℕ → ℕ)
    (centerBound : ℕ → ℕ → ℕ → ℕ) (t : ℝ) (ht : |t|≤1)
    (hr : ∀ j,|r j-∑ k : Fin degree,center k j*t^(k:ℕ)|≤(error j:ℝ)/2^S)
    (hcol : ∀ u v j,|D u v (unitVector inputs j)|≤(column u v j:ℝ)/2^S)
    (hcenter : ∀ (k : Fin degree) (i j : Fin n),
      |((J.matrix n)*(Matrix.of (fun u v => D u v (center k)))*(J.matrix n).transpose) i j|≤
        (centerBound k i j:ℝ)/2^S) :
    ∀ i j : Fin n,
      |((J.matrix n)*(Matrix.of (fun u v => D u v r))*(J.matrix n).transpose) i j|≤
        (entryMajorant S n inputs degree J centerBound error column i j:ℝ)/2^S := by
  intro i j
  let p : Fin inputs → ℝ := ∑ k : Fin degree,t^(k:ℕ) • center k
  have hrem : ∀ j,|(r-p) j|≤(error j:ℝ)/2^S := by
    intro j
    simpa only [p,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hr j
  have hE : ∀ u v,|D u v (r-p)|≤
      (errorNumerator inputs error column u v:ℝ)/(2^S*2^S) :=
    fun u v => errorNumerator_bound (D u v) (r-p) error column u v hrem (hcol u v)
  have he := congruence_error_bound J (fun u v => D u v (r-p)) error column hE i j
  have h := polynomial_remainder_bound (normalizedMap (J.matrix n) D i j) r center
    (fun k => (centerBound k i j:ℝ)/2^S) t
    ((ceilShift (S+2*J.bits) (congruenceErrorNumerator n inputs J error column i j):ℝ)/2^S)
    ht (by
      rw [normalizedMap_apply]
      have heq : Matrix.of (fun u v => D u v (r-p)) = (fun u v => D u v (r-p)) := by ext u v; rfl
      rw [show Matrix.of (fun u v => D u v (r-∑ k : Fin degree,t^(k:ℕ) • center k)) =
        (fun u v => D u v (r-p)) from heq]
      exact he)
    (fun k => by simpa only [normalizedMap_apply] using hcenter k i j)
  rw [normalizedMap_apply] at h
  refine h.trans_eq ?_
  change (∑ k : Fin degree, (centerBound k i j:ℝ)/2^S)+_ =
    ((sumNat degree (fun k => centerBound k i j) +
      ceilShift (S+2*J.bits) (congruenceErrorNumerator n inputs J error column i j):ℕ):ℝ)/2^S
  rw [Nat.cast_add,add_div,sumNat_cast,Finset.sum_div]

#print axioms entryMajorant_sound
end ThomsonNegative.Certificate.Correction
end
end

-- ===================== ThomsonNegative.Certificate.Correction.DenominatorSound =====================
section


noncomputable section
namespace ThomsonNegative.Certificate.Correction
open ThomsonNegative.Compact.Packed

/-- The direct reciprocal check also certifies the structural table's actual
common denominator. No additional factor-sign certificate is needed. -/
theorem RowCertified.denominator_ne_zero {A : TM} {residual : ℕ → TM} {r : RowWitness}
    (h : RowCertified A residual r) {a : ℝ → ℝ} (ha : Encl context A a)
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    Structure.Packed.evalZ (Structure.Exact.recCoeffs r.denominator) (a t)≠0 := by
  have hok : (denominatorInverse context A r.denominator r.normalizer).ok=true := by
    have hh := h.inverse_checked
    simp only [sameTM,Bool.and_eq_true] at hh
    exact hh.1.2
  have hd : (recordTM context A r.denominator r.normalizer).ok=true :=
    (mul_ok (recip_ok hok).2).2
  have hinv := invN_sound context_good
    (recordTM_sound context_good ha r.denominator r.normalizer hd) 9 1 hok
  intro hz
  apply hinv.1 t ht
  rw [hz,zero_div]

#print axioms RowCertified.denominator_ne_zero
end ThomsonNegative.Certificate.Correction
end
end
