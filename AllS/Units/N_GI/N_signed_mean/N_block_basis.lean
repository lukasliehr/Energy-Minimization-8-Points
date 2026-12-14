import AllS.Units.N_GI.N_signed_mean.All
import AllS.Units.N_GI.N_signed_mean.All3
import AllS.Units.N_GI.N_boundary_basis.N_raw_gram


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanBlockIndex (j : Fin 8 × Fin 2) : Fin 8 × Fin 2 :=
  (if j.2=0 then j.1 else meanPartner j.1,j.2)

def meanBlockEquiv : (Fin 8 × Fin 2) ≃ (Fin 8 × Fin 2) where
  toFun := meanBlockIndex
  invFun := meanBlockIndex
  left_inv := by
    rintro ⟨j,b⟩
    fin_cases j <;> fin_cases b <;> decide
  right_inv := by
    rintro ⟨j,b⟩
    fin_cases j <;> fin_cases b <;> decide

def meanBlockBasis : OrthonormalBasis (Fin 8 × Fin 2) ℝ TangentCoordinates :=
  meanTangentBasis.reindex meanBlockEquiv

theorem meanBlockBasis_apply (j : Fin 8 × Fin 2) : meanBlockBasis j=meanTangentNormalized (meanBlockIndex j) := by
  rw [meanBlockBasis,OrthonormalBasis.reindex_apply,meanTangentBasis_apply]
  rfl

def meanNormalization (j : Fin 8) : ℝ := if j=0 ∨ j=7 then √2/4 else 1/2

theorem meanNormalization_eq (j : Fin 8) : (√(meanScalarWeight j))⁻¹=meanNormalization j := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hp : 0<√(2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h8 : √(8:ℝ)=2*√2 := by
    rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  unfold meanScalarWeight meanNormalization
  split_ifs
  · rw [h8]
    field_simp
    nlinarith
  · norm_num

theorem stressH_normalized (j k : Fin 8 × Fin 2) :
    stressH (meanTangentNormalized j) (meanTangentNormalized k)=
      meanNormalization j.1*meanNormalization k.1*meanHEntry j k := by
  unfold meanTangentNormalized
  rw [stressH_smul_left,stressH_symm,stressH_smul_left,stressH_symm,meanH_raw,
    meanNormalization_eq,meanNormalization_eq]
  ring

/-! ### The entries in the tower

In the published repository every one of the 256 entries is a goal for `norm_num`, `ring_nf` and `simp` (44 s).
Here the factors are numbers of the tower (`Q4`, `brgEv` of `N_boundary_basis/N_raw_gram.lean`), and the
kernel compares all entries with the table `meanBlockAData` at once (`mbbL_eq`). (Not in the published
repository: added for the time of the build.) -/

def mbbNormQ (j : Fin 8) : Q4 := if j=0 ∨ j=7 then (0, 1/4, 0, 0) else (1/2, 0, 0, 0)
def mbbWQ (j : Fin 8) : Q4 := if j=0 ∨ j=7 then (8, 0, 0, 0) else (4, 0, 0, 0)
def mbbPhiQ : Fin 8 → Q4 :=
  ![(0, 0, 0, 0), (-1, 1, 0, 0), (-1, 1, 0, 0), (0, 1, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (1, 1, 0, 0), (0, 2, 0, 0)]
def mbbMerQ : Fin 8 → Q4 :=
  ![(0, 0, 0, 0), (-3/7, 13/7, 0, 0), (-3/7, 13/7, 0, 0), (12/7, 11/7, 0, 0), (12/7, 11/7, 0, 0),
    (3/7, 1/7, 0, 0), (3/7, 1/7, 0, 0), (-24/7, 6/7, 0, 0)]
def mbbBetaQ : Fin 8 → Q4 :=
  ![(0, 0, 0, 0), (3, 1, 0, 0), (3, 1, 0, 0), (0, 1, 0, 0), (0, 1, 0, 0), (-1, -1, 0, 0), (-1, -1, 0, 0), (0, 0, 0, 0)]
def mbbSinQ : Fin 8 → Q4 :=
  ![(0, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0)]

theorem mbbNormQ_eval (j : Fin 8) : brgEv (mbbNormQ j) = meanNormalization j := by
  unfold mbbNormQ meanNormalization
  split_ifs <;> simp [brgEv] <;> ring

theorem mbbWQ_eval (j : Fin 8) : brgEv (mbbWQ j) = meanScalarWeight j := by
  unfold mbbWQ meanScalarWeight
  split_ifs <;> simp [brgEv]

theorem mbbPhiQ_eval (j : Fin 8) : brgEv (mbbPhiQ j) = meanPhiEigen j := by
  fin_cases j <;> simp [mbbPhiQ, brgEv, meanPhiEigen] <;> ring

theorem mbbMerQ_eval (j : Fin 8) : brgEv (mbbMerQ j) = meanMeridianEigen j := by
  fin_cases j <;> simp [mbbMerQ, brgEv, meanMeridianEigen] <;> ring

theorem mbbBetaQ_eval (j : Fin 8) : brgEv (mbbBetaQ j) = meanBetaFactor j := by
  fin_cases j <;> simp [mbbBetaQ, brgEv, meanBetaFactor] <;> ring

theorem mbbSinQ_eval (j : Fin 8) : brgEv (mbbSinQ j) = meanSinSign j := by
  fin_cases j <;> simp [mbbSinQ, brgEv, meanSinSign]

theorem mbb_z_eval : brgEv ((0, 0, 1, 0) : Q4) = packingZHeight := by simp [brgEv]

theorem mbb_mone_eval : brgEv ((-1, 0, 0, 0) : Q4) = -1 := by simp [brgEv]

theorem brgEv_sub (x y : Q4) : brgEv (x - y) = brgEv x - brgEv y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨a', b', c', d'⟩ := y
  simp only [brgEv, Prod.mk_sub_mk, Rat.cast_sub]
  ring

/-- `meanNormalization j.1 · meanNormalization k.1 · meanHEntry j k` in the tower; zero entries without a
product -/
def mbbNHQ (j k : Fin 8 × Fin 2) : Q4 :=
  if j=k then mulQ (mulQ (mbbNormQ j.1) (mbbNormQ k.1)) (mulQ (mbbWQ j.1) (if j.2=0 then mbbPhiQ j.1 else mbbMerQ j.1))
  else if j.1=meanPartner k.1 ∧ j.2≠k.2 then
    mulQ (mulQ (mbbNormQ j.1) (mbbNormQ k.1))
      (mulQ (mulQ (mulQ (mulQ (mbbWQ j.1) (0, 0, 1, 0)) (mbbBetaQ j.1)) (mbbSinQ j.1))
        (if j.2=0 then (1, 0, 0, 0) else (-1, 0, 0, 0)))
  else (0, 0, 0, 0)

theorem mbbNHQ_eval (j k : Fin 8 × Fin 2) :
    brgEv (mbbNHQ j k) = meanNormalization j.1*meanNormalization k.1*meanHEntry j k := by
  unfold mbbNHQ meanHEntry
  split_ifs <;>
    simp only [brgEv_mul, mbbNormQ_eval, mbbWQ_eval, mbbPhiQ_eval, mbbMerQ_eval, mbbBetaQ_eval, mbbSinQ_eval,
      mbb_z_eval, mbb_mone_eval, brgEv_one, brgEv_zero, mul_zero] <;> ring

/-- the left side of an entry in the tower -/
def mbbL (j k : Fin 8 × Fin 2) : Q4 :=
  (if j=k then (829/200, 0, 0, 0) else (0, 0, 0, 0)) - mbbNHQ (meanBlockIndex j) (meanBlockIndex k)

/-- all 256 entries at once -/
theorem mbbL_eq : ∀ j k : Fin 8 × Fin 2, qv (mbbL j k) = if j.1=k.1 then meanBlockAData j.1 j.2 k.2 else 0 := by
  decide +kernel




theorem meanAbsorptionOperator_block_entries (j k : Fin 8 × Fin 2) :
    inner ℝ (meanBlockBasis j) (meanAbsorptionOperator (meanBlockBasis k))=
      if j.1=k.1 then meanRadicalEval (meanBlockAData j.1 j.2 k.2) else 0 := by
  rw [meanAbsorptionOperator_inner]
  have hg := (orthonormal_iff_ite.mp meanBlockBasis.orthonormal) j k
  rw [hg,meanBlockBasis_apply,meanBlockBasis_apply,stressH_normalized, ← mbbNHQ_eval]
  have hL : (829:ℝ)/200*(if j=k then 1 else 0) - brgEv (mbbNHQ (meanBlockIndex j) (meanBlockIndex k)) =
      brgEv (mbbL j k) := by
    unfold mbbL
    rw [brgEv_sub]
    split_ifs <;> simp [brgEv]
  rw [hL, brgEv_eq, mbbL_eq]
  split_ifs
  · rfl
  · simp [meanRadicalEval]

#print axioms meanAbsorptionOperator_block_entries
end Blueprint.Thomson.Tail.Implementation
