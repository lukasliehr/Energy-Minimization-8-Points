import ThomsonNegative.Certificate.FactorSound
import ThomsonNegative.Certificate.MetricSound
import ThomsonNegative.Reduction.All
import ThomsonNegative.Certificate.CoefficientKernel
import ThomsonNegative.Certificate.ResidualKernel
import ThomsonNegative.Certificate.LayoutCheck
import ThomsonNegative.Certificate.StoredSound
import ThomsonNegative.Compact.Packed.InputSound

/-! Amalgamation (`tools/pilot/merge.py`) of 6 modules, in this order:
  ThomsonNegative.Certificate.GramSound
  ThomsonNegative.Certificate.CoefficientSound
  ThomsonNegative.Certificate.ImageSound
  ThomsonNegative.Certificate.ResidualSound
  ThomsonNegative.Certificate.ProgramSound
  ThomsonNegative.Certificate.ResidualBound
-/

-- ===================== ThomsonNegative.Certificate.GramSound =====================
section


/-! The same square-factor data prove positivity and coefficient enclosures. -/
noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate
open ThomsonNegative.Compact.Packed

def bernsteinWeight (degree r : ℕ) (t : ℝ) : ℝ :=
  (degree.choose r:ℝ) * ((1+t)/2)^r * ((1-t)/2)^(degree-r)

def gramValue (degree count : ℕ) (K : FactorData) (F : ℕ → FactorData)
    (t : ℝ) (i j : ℕ) : ℝ :=
  (1/2:ℝ) * K.square i j +
    ∑ r ∈ Finset.range count, bernsteinWeight degree r t * (F r).square i j

variable {N S B W : ℕ}

theorem blockEntryTM_sound (hg : Good N S B W) {T : TM} {x : ℝ → ℝ}
    (hT : Encl (mkCtx N S B W) T x) (degree count : ℕ) (K : FactorData)
    (F : ℕ → FactorData) (i j : ℕ)
    (hok : (blockEntryTM (mkCtx N S B W) degree count T K F i j).ok=true) :
    Encl (mkCtx N S B W) (blockEntryTM (mkCtx N S B W) degree count T K F i j)
      (fun t => gramValue degree count K F (x t) i j) := by
  have hparts := add_ok hok
  have hf := mul_ok hparts.1
  have hhalf := rationalTM_sound hg (false,1,2) hf.1
  have hK := squareEntryTM_sound hg K i j hf.2
  have hfloor := mul_sound hg hhalf hK hparts.1
  have hs : Encl (mkCtx N S B W)
      (sumTM (mkCtx N S B W) (fun r => mul (mkCtx N S B W)
        (bernsteinTM (mkCtx N S B W) degree r T) (squareEntryTM (mkCtx N S B W) (F r) i j)) count)
      (fun t => ∑ r ∈ Finset.range count, bernsteinWeight degree r (x t) * (F r).square i j) := by
    apply sumTM_sound hg _ _ count _ hparts.2
    intro r hr
    have hok' := sumTM_ok _ _ count hparts.2 r hr
    have hrow := mul_ok hok'
    exact mul_sound hg (bernsteinTM_sound hg hT degree r hrow.1)
      (squareEntryTM_sound hg (F r) i j hrow.2) hok'
  have h := refresh_sound hg (add_sound hfloor hs hok)
  exact h.congr (fun t _ => by simp only [qval,gramValue]; norm_num)

theorem factor_square_psd (n : ℕ) (F : FactorData) :
    Matrix.PosSemidef (fun i j : Fin n => F.square i.val j.val) := by
  let L : Matrix (Fin n) (Fin F.order) ℝ := fun i j => F.eval i.val j.val
  have h := Reduction.factor_gram_psd L
  convert h using 1
  refine Iff.of_eq (congrArg Matrix.PosSemidef ?_)
  ext i j
  simp only [L,FactorData.square]
  exact (Fin.sum_univ_eq_sum_range (fun k => F.eval i.val k * F.eval j.val k) F.order).symm

theorem gramValue_psd (n degree count : ℕ) (K : FactorData) (F : ℕ → FactorData)
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    Matrix.PosSemidef (fun i j : Fin n => gramValue degree count K F t i.val j.val) := by
  have hfloor := (factor_square_psd n K).smul (show (0:ℝ) ≤ 1/2 by norm_num)
  have hs : Matrix.PosSemidef (∑ r ∈ Finset.range count,
      bernsteinWeight degree r t • (fun i j : Fin n => (F r).square i.val j.val)) := by
    apply Matrix.posSemidef_sum
    intro r hr
    exact (factor_square_psd n (F r)).smul (Reduction.bernstein_weight_nonneg degree r t ht)
  have hfun : (fun i j : Fin n => gramValue degree count K F t i.val j.val) =
      (1/2:ℝ) • (fun i j : Fin n => K.square i.val j.val) + ∑ r ∈ Finset.range count,
        bernsteinWeight degree r t • (fun i j : Fin n => (F r).square i.val j.val) := by
    funext i j
    simp [gramValue,Finset.sum_apply,smul_eq_mul]
  rw [hfun]
  exact hfloor.add hs

#print axioms blockEntryTM_sound
#print axioms gramValue_psd
end ThomsonNegative.Certificate
end
end

-- ===================== ThomsonNegative.Certificate.CoefficientSound =====================
section


/-! Soundness of the common coefficient contraction, before its geometric bridge. -/
noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate
open ThomsonNegative.Compact.Packed
open Bridges

theorem list_all_getD {α : Type*} (p : α → Bool) (xs : List α) (default : α)
    (hd : p default=true) (h : xs.all p=true) (i : ℕ) : p (xs.getD i default)=true := by
  induction xs generalizing i with
  | nil => simpa using hd
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using ih h.2 i

theorem allOk_entry {A : TMMatrix} (h : allOk A=true) (i j : ℕ) : (entry A i j).ok=true := by
  have hi := list_all_getD (fun row : List TM => row.all TM.ok) A [] rfl h i
  exact list_all_getD TM.ok (A.getD i []) zeroTM rfl hi j

theorem shiftedHeight_sound {N S B W : ℕ} (hg : Good N S B W) {A : TM} {a : ℝ → ℝ}
    (ha : Encl (mkCtx N S B W) A a) (hok : (shiftedHeight (mkCtx N S B W) A).ok=true) :
    Encl (mkCtx N S B W) (shiftedHeight (mkCtx N S B W) A) (fun t => a t-83/256) := by
  have h := refresh_sound hg (addC_sound ha true (ratMag (mkCtx N S B W) 83 256) 1
    (qval (true,83,256)) (ratMag_err (true,83,256)) hok hg)
  exact h.congr (fun t _ => by simp [qval]; ring)

theorem getD_map {α β : Type*} (f : α → β) (L : List α) (d : α) (e : β)
    (i : ℕ) (hi : i<L.length) : (L.map f).getD i e=f (L.getD i d) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

theorem basisModels_sound {N S B W : ℕ} (hg : Good N S B W) {A : TM} {a : ℝ → ℝ}
    (ha : Encl (mkCtx N S B W) A a) (hok : basisGate (mkCtx N S B W) A=true)
    (i : ℕ) (hi : i<BasisData.records.length) :
    Encl (mkCtx N S B W) ((basisModels (mkCtx N S B W) A).getD i zeroTM)
      (fun t => (BasisData.record i).eval (a t-83/256)) := by
  have hh : (shiftedHeight (mkCtx N S B W) A).ok=true ∧
      (basisModels (mkCtx N S B W) A).all TM.ok=true := by
    simpa only [basisGate,Bool.and_eq_true] using hok
  have he : (basisModels (mkCtx N S B W) A).getD i zeroTM =
      rationalFunctionTM (mkCtx N S B W) 9 1 (shiftedHeight (mkCtx N S B W) A) (BasisData.record i) :=
    getD_map _ _ BasisData.rf0 zeroTM i hi
  rw [he]
  exact rationalFunctionTM_sound hg (shiftedHeight_sound hg ha hh.1) 9 1 _
    (by rw [← he]; exact list_all_getD TM.ok _ zeroTM rfl hh.2 i)

theorem rationalScale_sound {N S B W : ℕ} (hg : Good N S B W) {A : TM} {a : ℝ → ℝ}
    (ha : Encl (mkCtx N S B W) A a) (ng : Bool) (n d : ℕ)
    (hok : (rationalScale (mkCtx N S B W) ng n d A).ok=true) :
    Encl (mkCtx N S B W) (rationalScale (mkCtx N S B W) ng n d A)
      (fun t => qval (ng,n,d) * a t) :=
  smul_sound hg ha ng _ 1 _ (ratMag_err (ng,n,d)) hok

def rawCoefficient (b row i j : ℕ) : ℝ :=
  ((RawData.coefficient b row i j : ℤ):ℝ) / RawData.denominator b

theorem rawTermTM_sound {N S B W : ℕ} (hg : Good N S B W) (b row i j : ℕ)
    (G : TMMatrix) (g : ℝ → ℝ)
    (hG : Encl (mkCtx N S B W) (entry G i j) g)
    (hok : (rawTermTM (mkCtx N S B W) b row i j G).ok=true) :
    Encl (mkCtx N S B W) (rawTermTM (mkCtx N S B W) b row i j G)
      (fun t => rawCoefficient b row i j * g t) := by
  let p := RawData.positiveSlot b row i j
  let n := RawData.negativeSlot b row i j
  have he : rawCoefficient b row i j = ((p:ℝ)-n)/RawData.denominator b := by
    simp [rawCoefficient,RawData.coefficient,p,n]
  by_cases hp : p=n
  · have hz : rawTermTM (mkCtx N S B W) b row i j G=zeroTM := by
      simp only [rawTermTM,Bool.cond_eq_ite,Nat.beq_eq]
      exact if_pos hp
    rw [hz]
    exact zero_sound.congr (fun t _ => by rw [he,hp]; simp)
  · have hz : rawTermTM (mkCtx N S B W) b row i j G =
        rationalScale (mkCtx N S B W) (Nat.blt p n) (Nat.add (Nat.sub p n) (Nat.sub n p))
          (RawData.denominator b) (entry G i j) := by
      simp only [rawTermTM,Bool.cond_eq_ite,Nat.beq_eq]
      exact if_neg hp
    rw [hz] at hok ⊢
    have h := rationalScale_sound hg hG _ _ _ hok
    apply h.congr
    intro t ht
    have hv := differenceArg_val (p,n) (RawData.denominator b)
    change qval (differenceArg (p,n) (RawData.denominator b)) * g t = _
    rw [hv,he]
    rfl

theorem rawRowTM_sound {N S B W : ℕ} (hg : Good N S B W) (b row : ℕ)
    (G : TMMatrix) (g : ℕ → ℕ → ℝ → ℝ)
    (hG : ∀ i<RawData.size b, ∀ j<RawData.size b,
      Encl (mkCtx N S B W) (entry G i j) (g i j))
    (hok : (rawRowTM (mkCtx N S B W) b row G).ok=true) :
    Encl (mkCtx N S B W) (rawRowTM (mkCtx N S B W) b row G)
      (fun t => ∑ i ∈ Finset.range (RawData.size b),
        ∑ j ∈ Finset.range (RawData.size b), rawCoefficient b row i j * g i j t) := by
  apply refresh_sound hg
  apply sumTM_sound hg _ _ (RawData.size b) _ hok
  intro i hi
  have hrow := sumTM_ok _ _ (RawData.size b) hok i hi
  apply sumTM_sound hg _ _ (RawData.size b) _ hrow
  intro j hj
  exact rawTermTM_sound hg b row i j G _ (hG i hi j hj)
    (sumTM_ok _ _ (RawData.size b) hrow j hj)

#print axioms basisModels_sound
#print axioms rawRowTM_sound
end ThomsonNegative.Certificate
end
end

-- ===================== ThomsonNegative.Certificate.ImageSound =====================
section


/-! Matrix multiplication and the raw coefficient map compose uniformly. -/
noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate
open ThomsonNegative.Compact.Packed
open Bridges

def multiplyFunction (n : ℕ) (a b : ℕ → ℕ → ℝ → ℝ) (i j : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, a i k t * b k j t

def imageFunction (block row : ℕ) (basis gram : ℕ → ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (RawData.size block), ∑ j ∈ Finset.range (RawData.size block),
    rawCoefficient block (BasisLayout.fullRow row) i j *
      multiplyFunction (BasisLayout.freeOrder block)
        (multiplyFunction (BasisLayout.freeOrder block) basis gram)
        (fun u v => basis v u) i j t

lemma layout_raw_size (b : Fin 8) : RawData.size b.val=BasisLayout.rawOrder b.val := by
  fin_cases b <;> rfl

theorem blockImage_sound {N S B W : ℕ} (hg : Good N S B W)
    (models : List TM) (b : Fin 8) (G : TMMatrix) (basis gram : ℕ → ℕ → ℝ → ℝ)
    (hB : ∀ i<BasisLayout.rawOrder b.val, ∀ j<BasisLayout.freeOrder b.val,
      Encl (mkCtx N S B W) (entry (basisMatrix models b.val) i j) (basis i j))
    (hG : ∀ i<BasisLayout.freeOrder b.val, ∀ j<BasisLayout.freeOrder b.val,
      Encl (mkCtx N S B W) (entry G i j) (gram i j))
    (hok : (blockImage (mkCtx N S B W) models b.val G).ok=true)
    (r : ℕ) (hr : r<68) :
    Encl (mkCtx N S B W)
      ((blockImage (mkCtx N S B W) models b.val G).coefficients.getD r zeroTM)
      (imageFunction b.val r basis gram) := by
  let c := mkCtx N S B W
  let m := BasisLayout.rawOrder b.val
  let n := BasisLayout.freeOrder b.val
  let B := basisMatrix models b.val
  let BG := matmulTM c m n n B G
  let raw := matmulTM c m n m BG (transposeTM m n B)
  have hh : allOk BG=true ∧ allOk raw=true ∧
      ((List.range 68).map (fun r => rawRowTM c b.val (BasisLayout.fullRow r) raw)).all TM.ok=true := by
    have he : (allOk BG && allOk raw &&
      ((List.range 68).map (fun r => rawRowTM c b.val (BasisLayout.fullRow r) raw)).all TM.ok)=true := hok
    simp only [Bool.and_eq_true] at he
    exact ⟨he.1.1,he.1.2,he.2⟩
  have hBG := matmulTM_sound hg m n n B G basis gram hB hG
    (fun i _ j _ => allOk_entry hh.1 i j)
  have hBt (i : ℕ) (hi : i<n) (j : ℕ) (hj : j < m) :
      Encl c (entry (transposeTM m n B) i j) (basis j i) := by
    rw [show entry (transposeTM m n B) i j=entry B j i from entry_tabulate _ hi hj]
    exact hB j hj i hi
  have hraw := matmulTM_sound hg m n m BG (transposeTM m n B)
    (multiplyFunction n basis gram) (fun i j => basis j i) hBG hBt
    (fun i _ j _ => allOk_entry hh.2.1 i j)
  have he : ((blockImage c models b.val G).coefficients.getD r zeroTM)=
      rawRowTM c b.val (BasisLayout.fullRow r) raw := by
    change ((List.range 68).map (fun r => rawRowTM c b.val (BasisLayout.fullRow r) raw)).getD r zeroTM=_
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hr]
  rw [he]
  apply rawRowTM_sound hg b.val (BasisLayout.fullRow r) raw
    (multiplyFunction n (multiplyFunction n basis gram) (fun i j => basis j i))
  · intro i hi j hj
    rw [layout_raw_size b] at hi hj
    exact hraw i hi j hj
  · have h := list_all_getD TM.ok _ zeroTM rfl hh.2.2 r
    change ((blockImage c models b.val G).coefficients.getD r zeroTM).ok=true at h
    simpa only [he] using h

#print axioms blockImage_sound
end ThomsonNegative.Certificate
end
end

-- ===================== ThomsonNegative.Certificate.ResidualSound =====================
section


/-! Enclosures of all retained target-minus-Gram coefficients. -/
noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate
open ThomsonNegative.Compact.Packed

theorem basis_index_lt (b : Fin 8) (i j : ℕ)
    (hi : i<BasisLayout.rawOrder b.val) (hj : j<BasisLayout.freeOrder b.val) :
    BasisLayout.index b.val i j<BasisData.records.length := by
  have hb := allBelow_sound 8 _ basis_indices_pass b.val b.isLt
  have hrow := allBelow_sound _ _ hb i hi
  have hcol := allBelow_sound _ _ hrow j hj
  simpa only [Nat.blt_eq] using hcol

theorem target_degree_lt (r : ℕ) (hr : r<68) (hz : (TargetData.entry r).2.2 ≠ 0) :
    (TargetData.entry r).1<8 := by
  have h := allBelow_sound 68 _ target_degrees_pass r hr
  simpa only [Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq,hz,false_or] using h

def targetFunction (H : ℕ → ℝ → ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  let d := TargetData.entry r
  qval (d.2.1,d.2.2,3) * H d.1 t

theorem targetRowTM_sound {N S B W : ℕ} (hg : Good N S B W) (H : List TM)
    (h : ℕ → ℝ → ℝ) (hH : ∀ i<8, Encl (mkCtx N S B W) (H.getD i zeroTM) (h i))
    (r : ℕ) (hr : r<68) (hok : (targetRowTM (mkCtx N S B W) H r).ok=true) :
    Encl (mkCtx N S B W) (targetRowTM (mkCtx N S B W) H r) (targetFunction h r) := by
  by_cases hz : (TargetData.entry r).2.2=0
  · have he : targetRowTM (mkCtx N S B W) H r=zeroTM := by
      simp only [targetRowTM,Bool.cond_eq_ite,Nat.beq_eq,hz,if_true]
    rw [he]
    exact zero_sound.congr (fun t _ => by simp [targetFunction,qval,hz])
  · have he : targetRowTM (mkCtx N S B W) H r=
        rationalScale (mkCtx N S B W) (TargetData.entry r).2.1 (TargetData.entry r).2.2 3
          (H.getD (TargetData.entry r).1 zeroTM) := by
      simp only [targetRowTM,Bool.cond_eq_ite,Nat.beq_eq,hz,if_false]
    rw [he] at hok ⊢
    exact rationalScale_sound hg (hH _ (target_degree_lt r hr hz)) _ _ _ hok

theorem residualRowTM_sound {N S B W : ℕ} (hg : Good N S B W)
    (images : List (List TM)) (H : List TM) (image : ℕ → ℕ → ℝ → ℝ) (h : ℕ → ℝ → ℝ)
    (hI : ∀ b<8, ∀ r<68, Encl (mkCtx N S B W) ((images.getD b []).getD r zeroTM) (image b r))
    (hH : ∀ i<8, Encl (mkCtx N S B W) (H.getD i zeroTM) (h i))
    (r : ℕ) (hr : r<68) (hok : (residualRowTM (mkCtx N S B W) images H r).ok=true) :
    Encl (mkCtx N S B W) (residualRowTM (mkCtx N S B W) images H r)
      (fun t => targetFunction h r t - ∑ b ∈ Finset.range 8, image b r t) := by
  have hp := add_ok hok
  have htarget := targetRowTM_sound hg H h hH r hr hp.1
  have himage := refresh_sound hg (sumTM_sound hg _ _ 8 (fun b hb => hI b hb r hr) hp.2)
  have hm := refresh_sound hg (add_sound htarget (neg_sound himage) hok)
  exact hm.congr (fun t _ => by ring)

#print axioms residualRowTM_sound
end ThomsonNegative.Certificate
end
end

-- ===================== ThomsonNegative.Certificate.ProgramSound =====================
section


/-! Shared semantic composition for every cell and every Gram block. -/
noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate
open ThomsonNegative.Compact.Packed

def basisFunction (a : ℝ → ℝ) (b i j : ℕ) (t : ℝ) : ℝ :=
  (BasisData.record (BasisLayout.index b i j)).eval (a t-83/256)

theorem basisMatrix_sound {N S B W : ℕ} (hg : Good N S B W) {A : TM} {a : ℝ → ℝ}
    (ha : Encl (mkCtx N S B W) A a) (hok : basisGate (mkCtx N S B W) A=true)
    (b : Fin 8) (i j : ℕ) (hi : i<BasisLayout.rawOrder b.val) (hj : j<BasisLayout.freeOrder b.val) :
    Encl (mkCtx N S B W) (entry (basisMatrix (basisModels (mkCtx N S B W) A) b.val) i j)
      (basisFunction a b.val i j) := by
  rw [show entry (basisMatrix (basisModels (mkCtx N S B W) A) b.val) i j =
    (basisModels (mkCtx N S B W) A).getD (BasisLayout.index b.val i j) zeroTM from
      entry_tabulate _ hi hj]
  exact basisModels_sound hg ha hok _ (basis_index_lt b i j hi hj)

theorem blockTM_sound {N S B W : ℕ} (hg : Good N S B W) {T : TM} {x : ℝ → ℝ}
    (hT : Encl (mkCtx N S B W) T x) (order degree count : ℕ) (K : FactorData)
    (F : ℕ → FactorData) (hok : allOk (blockTM (mkCtx N S B W) order degree count T K F)=true)
    (i j : ℕ) (hi : i<order) (hj : j<order) :
    Encl (mkCtx N S B W) (entry (blockTM (mkCtx N S B W) order degree count T K F) i j)
      (fun t => gramValue degree count K F (x t) i j) := by
  have he : entry (blockTM (mkCtx N S B W) order degree count T K F) i j=
      blockEntryTM (mkCtx N S B W) degree count T K F i j := entry_tabulate _ hi hj
  rw [he]
  exact blockEntryTM_sound hg hT degree count K F i j (by rw [← he]; exact allOk_entry hok i j)

theorem image_checkpoint_sound {N S B W : ℕ} (hg : Good N S B W)
    {A T : TM} {a x : ℝ → ℝ}
    (ha : Encl (mkCtx N S B W) A a) (hT : Encl (mkCtx N S B W) T x)
    (b : Fin 8) (degree count : ℕ) (K : FactorData) (F : ℕ → FactorData)
    (hBasis : basisGate (mkCtx N S B W) A=true)
    (hGram : allOk (blockTM (mkCtx N S B W) (BasisLayout.freeOrder b.val) degree count T K F)=true)
    (hImage : (blockImage (mkCtx N S B W) (basisModels (mkCtx N S B W) A) b.val
      (blockTM (mkCtx N S B W) (BasisLayout.freeOrder b.val) degree count T K F)).ok=true)
    (stored : List TM)
    (hStored : sameModels
      (blockImage (mkCtx N S B W) (basisModels (mkCtx N S B W) A) b.val
        (blockTM (mkCtx N S B W) (BasisLayout.freeOrder b.val) degree count T K F)).coefficients stored=true)
    (r : ℕ) (hr : r<68) :
    Encl (mkCtx N S B W) (stored.getD r zeroTM)
      (imageFunction b.val r (basisFunction a b.val)
        (fun i j t => gramValue degree count K F (x t) i j)) := by
  rw [← sameModels_eq hStored]
  exact blockImage_sound hg _ b _ _ _
    (fun i hi j hj => basisMatrix_sound hg ha hBasis b i j hi hj)
    (fun i hi j hj => blockTM_sound hg hT _ degree count K F hGram i j hi hj)
    hImage r hr

def standardContext : Ctx := mkCtx 10 384 448 1024
def standardTau : TM := ofPQ standardContext (Nat.shiftLeft standardContext.twoS standardContext.W) 0 0

theorem standardContext_good : Good 10 384 448 1024 := by
  constructor <;> decide +kernel

theorem standardTau_sound : Encl standardContext standardTau (fun t => t) := by
  have h := affineInput_zero_sound standardContext_good 0 (2^384)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have he : affineInput standardContext 0 (2^384) 0=standardTau := by
    unfold affineInput standardTau
    rw [Nat.add_eq,zero_add]
    rfl
  change Encl standardContext (affineInput standardContext 0 (2^384) 0) _ at h
  rw [he] at h
  exact h.congr (fun t _ => by push_cast; field_simp <;> ring)

#print axioms image_checkpoint_sound
#print axioms standardTau_sound
end ThomsonNegative.Certificate
end
end

-- ===================== ThomsonNegative.Certificate.ResidualBound =====================
section


/-!
# A single soundness interface for all residual corrections

Contract the exact polynomial centers before bounding them. Retain the entire
independent error box. No cancellation between centers is discarded early.
-/
noncomputable section
open scoped BigOperators
namespace ThomsonNegative.Certificate

def unitVector (n : ℕ) (i : Fin n) : Fin n → ℝ := Pi.single i 1

lemma sum_unitVector (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, x i • unitVector n i) = x := by
  classical
  ext j
  simp [unitVector,Finset.sum_apply,Pi.single_apply]

lemma linearMap_coordinates {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    L x = ∑ i, x i * L (unitVector n i) := by
  calc
    L x = L (∑ i, x i • unitVector n i) := congrArg L (sum_unitVector n x).symm
    _ = _ := by rw [map_sum]; simp only [map_smul,smul_eq_mul]

/-- Error propagation uses absolute column bounds of the exact linear map. -/
theorem linearMap_box_bound {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (x e m : Fin n → ℝ) (hx : ∀ i, |x i| ≤ e i)
    (hm : ∀ i, |L (unitVector n i)| ≤ m i) :
    |L x| ≤ ∑ i, e i * m i := by
  rw [linearMap_coordinates]
  calc
    _ ≤ ∑ i, |x i * L (unitVector n i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hx i) (hm i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))


































end ThomsonNegative.Certificate
end
end
