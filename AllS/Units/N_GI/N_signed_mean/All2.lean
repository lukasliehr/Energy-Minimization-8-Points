import AllS.Units.N_GI.N_signed_mean.N_edge_forms
import AllS.Units.N_GI.N_boundary_basis.All
import AllS.Units.N_GI.N_signed_mean.All
import ThomsonCompact.TailC.Centered.Defs
import ThomsonCompact.TailC.StageReal
import AllS.Units.N_GI.N_contact_spectrum.All
import ThomsonCompact.TailC.Centered.PackData

/-! Amalgamation (`tools/pilot/merge.py`) of 7 modules, in this order:
  AllS.Units.N_GI.N_centered_quadratic.N_contact_operator
  AllS.Units.N_GI.N_signed_mean.N_spectral_data
  ThomsonCompact.TailC.Centered.MirrorBase
  AllS.Units.N_GI.N_signed_mean.N_bilinear
  AllS.Units.N_GI.N_signed_mean.N_synthesis
  AllS.Units.N_GI.N_signed_mean.N_spectral_inequalities
  ThomsonCompact.TailC.Centered.PackRows
-/

-- ===================== AllS.Units.N_GI.N_centered_quadratic.N_contact_operator =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

def contactMComponents (e : ContactIndex) (q : TangentCoordinates) : Fin 4 → ℝ :=
  let c := contactCosine e.2
  let s := contactSine e.2
  let d := packingHeight*c+(1-packingHeight)*contactParity e.2
  ![packingHeight*q (e.1,0)-c*q (contactNext e,0)+packingZHeight*s*q (contactNext e,1),
    packingHeight*q (e.1,1)-packingZHeight*s*q (contactNext e,0)-d*q (contactNext e,1),
    packingHeight*q (contactNext e,0)-c*q (e.1,0)-packingZHeight*s*q (e.1,1),
    packingHeight*q (contactNext e,1)+packingZHeight*s*q (e.1,0)-d*q (e.1,1)]

def contactM (e : ContactIndex) (q : TangentCoordinates) : TangentCoordinates :=
  localEvaluation e.1 (contactMComponents e q 0) (contactMComponents e q 1)+
    localEvaluation (contactNext e) (contactMComponents e q 2) (contactMComponents e q 3)

def contactMBilinear (e : ContactIndex) (q v : TangentCoordinates) : ℝ :=
  packingHeight*(q (e.1,0)*v (e.1,0)+q (e.1,1)*v (e.1,1)+
      (q (contactNext e,0)*v (contactNext e,0)+q (contactNext e,1)*v (contactNext e,1)))-
    contactFrameDot q v e-contactFrameDot v q e

theorem contactM_inner (e : ContactIndex) (q v : TangentCoordinates) :
    inner ℝ q (contactM e v)=contactMBilinear e q v := by
  simp only [contactM,inner_add_right,localEvaluation_inner]
  norm_num [contactMComponents,contactMBilinear,contactFrameDot,Fin.instOfNat,Fin.ofNat,Fin.succ]
  dsimp
  ring

theorem contactM_symmetric (e : ContactIndex) (q v : TangentCoordinates) :
    inner ℝ q (contactM e v)=inner ℝ v (contactM e q) := by
  rw [contactM_inner,contactM_inner]
  unfold contactMBilinear
  ring

theorem contactM_quadratic (e : ContactIndex) (q : TangentCoordinates) :
    inner ℝ q (contactM e q)=contactQuadratic q e.1 (contactNext e) := by
  rw [contactM_inner]
  unfold contactMBilinear contactQuadratic
  rw [tangentVector_norm_sq,tangentVector_norm_sq,tangentVector_contact_inner]
  ring

theorem localEvaluation_pair_inner (i j : Fin 8) (u v s t : ℝ) :
    inner ℝ (localEvaluation i u v) (localEvaluation j s t)=if i=j then u*s+v*t else 0 := by
  rw [localEvaluation_inner]
  by_cases h : i=j
  · subst j
    simp [localEvaluation]
  · simp [localEvaluation,h,Ne.symm h]

theorem contactM_pair_inner (e : ContactIndex) (q v : TangentCoordinates) :
    inner ℝ (contactM e q) (contactM e v)=∑k : Fin 4,contactMComponents e q k*contactMComponents e v k := by
  have hn : contactNext e≠e.1 := by
    rcases e with ⟨i,b⟩
    fin_cases i <;> fin_cases b <;> decide
  simp only [contactM,inner_add_left,inner_add_right,localEvaluation_pair_inner]
  norm_num [hn,hn.symm,Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat]
  simp only [add_assoc]
  rfl

theorem contactM_add (e : ContactIndex) (q v : TangentCoordinates) : contactM e (q+v)=contactM e q+contactM e v := by
  ext i
  simp [contactM,contactMComponents,localEvaluation,PiLp.add_apply]
  split_ifs <;> ring

theorem contactM_smul (e : ContactIndex) (c : ℝ) (q : TangentCoordinates) : contactM e (c • q)=c • contactM e q := by
  ext i
  simp [contactM,contactMComponents,localEvaluation,PiLp.smul_apply,smul_eq_mul]
  split_ifs <;> ring

def contactMLinear (e : ContactIndex) : TangentCoordinates →ₗ[ℝ] TangentCoordinates where
  toFun := contactM e
  map_add' := contactM_add e
  map_smul' := contactM_smul e

def stressMap (q : TangentCoordinates) : TangentCoordinates := ∑e : ContactIndex,contactWeight e • contactM e q

theorem stressMap_inner (q v : TangentCoordinates) : inner ℝ q (stressMap v)=stressH q v := by
  simp only [stressMap,inner_sum,real_inner_smul_right,contactM_inner]
  exact (stressH_coordinate_formula q v).symm

#print axioms contactM_quadratic
#print axioms contactM_pair_inner
#print axioms stressMap_inner
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_spectral_data =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanPartner : Fin 8 → Fin 8 := ![0,2,1,4,3,6,5,7]
def meanSinSign : Fin 8 → ℝ := ![0,1,-1,1,-1,1,-1,0]
def meanBetaFactor : Fin 8 → ℝ := ![0,3+√2,3+√2,√2,√2,-(1+√2),-(1+√2),0]
def meanPhiEigen : Fin 8 → ℝ := ![0,√2-1,√2-1,√2,√2,√2+1,√2+1,2*√2]
def meanMeridianEigen : Fin 8 → ℝ :=
  ![0,(-3+13*√2)/7,(-3+13*√2)/7,(12+11*√2)/7,(12+11*√2)/7,
    (3+√2)/7,(3+√2)/7,(-24+6*√2)/7]
def meanRadialFactor : Fin 8 → ℝ :=
  ![0,1+√2,1+√2,2+√2,2+√2,-(1+√2),-(1+√2),-2*(2+√2)]
def meanDEigen : Fin 8 → ℝ :=
  ![0,(-4+8*√2)/7,(-4+8*√2)/7,(2+10*√2)/7,(2+10*√2)/7,
    (4+6*√2)/7,(4+6*√2)/7,(-4+8*√2)/7]

def meanHEntry (j k : Fin 8 × Fin 2) : ℝ :=
  if j=k then meanScalarWeight j.1*(if j.2=0 then meanPhiEigen j.1 else meanMeridianEigen j.1)
  else if j.1=meanPartner k.1 ∧ j.2≠k.2 then
    meanScalarWeight j.1*packingZHeight*meanBetaFactor j.1*meanSinSign j.1*(if j.2=0 then 1 else -1)
  else 0

def meanBEntry (j : Fin 8 × Fin 2) (k : Fin 8) : ℝ :=
  if j.2=0 then
    if k=meanPartner j.1 then -meanScalarWeight j.1*packingRadius*meanBetaFactor j.1*meanSinSign j.1 else 0
  else if k=j.1 then meanScalarWeight j.1*packingZHeight*packingRadius*meanRadialFactor j.1 else 0

def meanDEntry (j k : Fin 8) : ℝ := if j=k then meanScalarWeight j*meanDEigen j else 0

end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== ThomsonCompact.TailC.Centered.MirrorBase =====================
section


/-!
# TailC.Centered: the integer mirror evaluates to the real quantities (the part that does not need the centred form)

`ι : AZ → ℝ`, `(u, v) ↦ κ u + κ v · packingZHeight`. Primitive mirrors (`fin_cases` over ≤ 8 values) and the generic
bilinear lemma `ι_gZ7` (for any coordinates). This part is used by the Gram matrices of the stress forms
(`N_signed_mean/N_gram_mirror.lean`) and by `Mirror.lean`.
-/

namespace ThomsonCompact.TailC.Centered
open ThomsonCompact.TailC Finset
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation

/-! ## Evaluation -/

noncomputable def ι (x : AZ) : ℝ := κ x.1 + κ x.2 * packingZHeight

theorem hH2 : packingZHeight ^ 2 = packingHeight := packing_parameters.2.2.1


theorem κ_mk (a b : ℤ) : κ ⟨a, b⟩ = a + b * Real.sqrt 2 := by rw [κ_apply]

theorem κ2 : κ 2 = 2 := by simpa using (map_ofNat κ 2)
theorem κ4 : κ 4 = 4 := by simpa using (map_ofNat κ 4)
theorem κ7 : κ 7 = 7 := by simpa using (map_ofNat κ 7)
theorem κ8 : κ 8 = 8 := by simpa using (map_ofNat κ 8)


theorem hs2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem ι_add (x y : AZ) : ι (x + y) = ι x + ι y := by
  simp only [ι, Prod.fst_add, Prod.snd_add, map_add]; ring
theorem ι_sub (x y : AZ) : ι (x - y) = ι x - ι y := by
  simp only [ι, Prod.fst_sub, Prod.snd_sub, map_sub]; ring
theorem ι_zero : ι 0 = 0 := by simp [ι]
theorem ι_zs (z : ℤ√2) (x : AZ) : ι (zs z x) = κ z * ι x := by
  simp only [ι, zs, map_mul]; ring
theorem ι_em (z : ℤ√2) : ι (em z) = κ z := by simp [ι, em]
theorem ι_hZ1 : ι hZ1 = packingZHeight := by simp [ι, hZ1]
theorem κ_aZ : κ aZ = 7 * packingHeight := by
  rw [aZ, κ_mk, packingHeight]; push_cast; ring
theorem ι_mul7 (x y : AZ) : ι (mul7 x y) = 7 * ι x * ι y := by
  have h : κ ⟨-1, 2⟩ = 7 * packingZHeight ^ 2 := by rw [κ_mk, hH2, packingHeight]; push_cast; ring
  simp only [ι, mul7, map_add, map_mul, κ7, h]
  ring

/-- `ι` as an additive map. -/
noncomputable def ιH : AZ →+ ℝ where
  toFun := ι
  map_zero' := ι_zero
  map_add' := ι_add

theorem ι_sum {α : Type*} (s : Finset α) (f : α → AZ) : ι (∑ a ∈ s, f a) = ∑ a ∈ s, ι (f a) :=
  map_sum ιH f s




/-! ## Primitive tables -/

theorem hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; rw [hs2']

theorem κ_acZ (i : Fin 8) : κ (acZ i) = 2 * angularCos i := by
  fin_cases i <;> simp [acZ, angularCos, κ_mk, hinv] <;> ring
theorem κ_asZ (i : Fin 8) : κ (asZ i) = 2 * angularSin i := by
  fin_cases i <;> simp [asZ, angularSin, κ_mk, hinv] <;> ring
theorem κ_lsZ (i : Fin 8) : κ (lsZ i) = layerSign i := by
  fin_cases i <;> simp [lsZ, layerSign]
theorem κ_c2Z (i : Fin 8) : κ (c2Z i) = boundaryCos2 i := by
  fin_cases i <;> simp [c2Z, boundaryCos2]
theorem κ_s2Z (i : Fin 8) : κ (s2Z i) = boundarySin2 i := by
  fin_cases i <;> simp [s2Z, boundarySin2]

theorem κ_msrZ (j i : Fin 8) : κ (msrZ j i) = 2 * meanScalarRaw j i := by
  fin_cases j <;> simp [msrZ, meanScalarRaw, κ_acZ, κ_asZ, κ_lsZ, κ_c2Z, κ_s2Z, boundaryCos3, boundarySin3, κ2] <;> ring

theorem mtr_apply (j : Fin 8 × Fin 2) (i : Fin 8) (b : Fin 2) :
    (meanTangentRaw j) (i, b) = if b = j.2 then meanScalarRaw j.1 i else 0 := rfl

theorem κ_qZ (j : Fin 8 × Fin 2) (i : Fin 8) (b : Fin 2) : κ (qZ j i b) = 2 * (meanTangentRaw j) (i, b) := by
  rw [mtr_apply, qZ]; split_ifs <;> simp [κ_msrZ]

theorem ι_qA (j : Fin 8 × Fin 2) (i : Fin 8) (b : Fin 2) : ι (qA j i b) = 2 * (meanTangentRaw j) (i, b) := by
  rw [qA, ι_em, κ_qZ]

theorem κ_ccZ (b : Fin 2) : κ (ccZ b) = 2 * contactCosine b := by
  fin_cases b <;> simp [ccZ, contactCosine, κ_mk, hinv] <;> ring
theorem κ_csZ (b : Fin 2) : κ (csZ b) = 2 * contactSine b := by
  fin_cases b <;> simp [csZ, contactSine, κ_mk, hinv] <;> ring
theorem κ_cpZ (b : Fin 2) : κ (cpZ b) = contactParity b := by
  fin_cases b <;> simp [cpZ, contactParity]
theorem κ_dZ (b : Fin 2) :
    κ (dZ b) = 14 * (packingHeight * contactCosine b + (1 - packingHeight) * contactParity b) := by
  simp only [dZ, map_add, map_mul, map_sub, κ_aZ, κ_ccZ, κ_cpZ]
  have h14 : κ 14 = 14 := by simpa using (map_ofNat κ 14)
  have h2 : κ 2 = 2 := by simpa using (map_ofNat κ 2)
  rw [h14, h2]; ring

theorem cnext_eq (e : ContactIndex) : cnext e = contactNext e := rfl

/-! ## Contact components -/

theorem ι_fZ (e : ContactIndex) (j : Fin 8 × Fin 2) (c : Fin 4) :
    ι (fZ e j c) = 28 * contactMComponents e (meanTangentRaw j) c := by
  have h2 : κ 2 = 2 := by simpa using (map_ofNat κ 2)
  have h7 : κ 7 = 7 := by simpa using (map_ofNat κ 7)
  fin_cases c <;>
    simp only [fZ, contactMComponents, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, κ2, κ7,
      ι_add, ι_sub, ι_em, ι_zs, ι_hZ1, map_add, map_sub, map_mul, h2, h7, κ_aZ, κ_ccZ, κ_csZ, κ_dZ, κ_qZ, cnext_eq] <;>
    ring

/-! ## Rotations and the bilinear form -/

theorem rot_apply (r : Fin 3) (i : Fin 8) (b : Fin 2) :
    (boundaryRotation r) (i, b) = boundaryRawPair (boundaryRotationIndex r) i b := rfl

theorem ι_rotZ (r : Fin 2) (i : Fin 8) (b : Fin 2) :
    ι (rotZ r i b) = 2 * (boundaryRotation (Fin.castSucc r)) (i, b) := by
  rw [rot_apply]
  fin_cases r <;> fin_cases b <;>
    simp [rotZ, boundaryRawPair, boundaryRotationIndex, boundaryCos3, boundarySin3, ι_zs, ι_em, ι_hZ1,
      map_mul, map_neg, κ_lsZ, κ_acZ, κ_asZ] <;> ring

theorem ι_fdZ (X V : Fin 8 → Fin 2 → AZ) (x v : TangentCoordinates)
    (hX : ∀ i b, ι (X i b) = 2 * x (i, b)) (hV : ∀ i b, ι (V i b) = 2 * v (i, b)) (e : ContactIndex) :
    ι (fdZ X V e) = 392 * contactFrameDot x v e := by
  have h7 : κ 7 = 7 := by simpa using (map_ofNat κ 7)
  simp only [fdZ, contactFrameDot, ι_add, ι_sub, ι_zs, ι_mul7, ι_hZ1, map_mul, h7, κ_ccZ, κ_csZ, κ_dZ, hX, hV,
    cnext_eq]
  ring

theorem ι_gZ7 (X V : Fin 8 → Fin 2 → AZ) (x v : TangentCoordinates)
    (hX : ∀ i b, ι (X i b) = 2 * x (i, b)) (hV : ∀ i b, ι (V i b) = 2 * v (i, b)) (e : ContactIndex) :
    ι (gZ7 X V e) = 392 * contactMBilinear e x v := by
  have h2 : κ 2 = 2 := by simpa using (map_ofNat κ 2)
  simp only [gZ7, contactMBilinear, ι_add, ι_sub, ι_zs, ι_mul7, map_mul, h2, κ_aZ, hX, hV, cnext_eq,
    ι_fdZ X V x v hX hV e, ι_fdZ V X v x hV hX e]
  ring

/-- The third rotation `(R, 0)`: `contactMBilinear e rot₂ q = R β`. -/
noncomputable def beta (e : ContactIndex) (q : TangentCoordinates) : ℝ :=
  packingHeight * (q (e.1, 0) + q (contactNext e, 0)) - contactCosine e.2 * q (contactNext e, 0) +
    packingZHeight * contactSine e.2 * q (contactNext e, 1) - contactCosine e.2 * q (e.1, 0) -
    packingZHeight * contactSine e.2 * q (e.1, 1)

theorem bil_rot2 (e : ContactIndex) (q : TangentCoordinates) :
    contactMBilinear e (boundaryRotation 2) q = packingRadius * beta e q := by
  simp [contactMBilinear, contactFrameDot, rot_apply, boundaryRotationIndex, boundaryRawPair, beta] <;> ring

theorem ι_bZ (e : ContactIndex) (j : Fin 8 × Fin 2) : ι (bZ e j) = 56 * beta e (meanTangentRaw j) := by
  have h4 : κ 4 = 4 := by simpa using (map_ofNat κ 4)
  have h14 : κ 14 = 14 := by simpa using (map_ofNat κ 14)
  simp only [bZ, beta, ι_add, ι_sub, ι_em, ι_zs, ι_hZ1, map_add, map_sub, map_mul, h4, h14, κ_aZ, κ_ccZ, κ_csZ,
    κ_qZ, cnext_eq]
  ring

/-! ## Spectral data -/

theorem mPartner_eq : mPartner = meanPartner := rfl

theorem κ_mswZ (j : Fin 8) : κ (mswZ j) = meanScalarWeight j := by
  unfold mswZ meanScalarWeight; split_ifs
  · exact κ8
  · exact κ4
theorem κ_mSinZ (j : Fin 8) : κ (mSinZ j) = meanSinSign j := by
  fin_cases j <;> simp [mSinZ, meanSinSign]
theorem κ_mPhiZ (j : Fin 8) : κ (mPhiZ j) = 7 * meanPhiEigen j := by
  fin_cases j <;> simp [mPhiZ, meanPhiEigen, κ_mk] <;> ring
theorem κ_mMerZ (j : Fin 8) : κ (mMerZ j) = 7 * meanMeridianEigen j := by
  fin_cases j <;> simp [mMerZ, meanMeridianEigen, κ_mk] <;> ring
theorem κ_mBetaZ (j : Fin 8) : κ (mBetaZ j) = 7 * meanBetaFactor j := by
  fin_cases j <;> simp [mBetaZ, meanBetaFactor, κ_mk] <;> ring
theorem ι_hZ (j k : Fin 8 × Fin 2) : ι (hZ j k) = 7 * meanHEntry j k := by
  rw [hZ, meanHEntry, mPartner_eq]
  split_ifs with h1 h2 h3
  · rw [ι_em, map_mul, κ_mswZ, κ_mPhiZ]; ring
  · rw [ι_em, map_mul, κ_mswZ, κ_mMerZ]; ring
  · rw [ι_zs, ι_hZ1]; simp [map_mul, κ_mswZ, κ_mBetaZ, κ_mSinZ, h3]; ring
  · rw [ι_zs, ι_hZ1]; simp [map_mul, κ_mswZ, κ_mBetaZ, κ_mSinZ, h3]; ring
  · rw [ι_zero]; ring

/-! ## Weights -/

theorem κ_kwZ (e : ContactIndex) : κ (kwZ e) = 2 * contactWeight e := by
  unfold kwZ contactWeight
  split_ifs
  · rw [κ2]; ring
  · rw [κ_mk, contactKappa, one_div, hinv]; push_cast; ring

theorem bw_rot01 (r : Fin 2) : boundaryWeight (boundaryRotationIndex (Fin.castSucc r)) = 4 * (1 + packingHeight) := by
  fin_cases r <;> simp [boundaryWeight, boundaryRotationIndex, hH2]

theorem bw_rot2 : boundaryWeight (boundaryRotationIndex 2) = 8 * packingRadius ^ 2 := by
  simp [boundaryWeight, boundaryRotationIndex]

theorem κ_wZ : κ wZ * (4 * (1 + packingHeight)) = 8 := by
  rw [show wZ = ⟨3, -1⟩ from rfl, κ_mk, packingHeight]; push_cast
  linear_combination (-8 / 7 : ℝ) * hs2'

theorem κ_tZ : κ tZ * contactTotalWeight = 56 := by
  rw [show tZ = ⟨4, -1⟩ from rfl, κ_mk, contactTotalWeight]; push_cast
  linear_combination (-4 : ℝ) * hs2'

theorem κ_mswN (j : Fin 8) : κ (mswN j) * meanScalarWeight j = 8 := by
  unfold mswN meanScalarWeight; split_ifs
  · simp
  · rw [κ2]; norm_num

end ThomsonCompact.TailC.Centered

end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_bilinear =====================
section


noncomputable section
namespace Blueprint.Thomson.Tail.Implementation

theorem stressH_symm (q v : TangentCoordinates) : stressH q v=stressH v q := by
  unfold stressH
  apply Finset.sum_congr rfl
  intro e _
  rw [real_inner_comm (tangentVector q e.1) (tangentVector v e.1),
    real_inner_comm (tangentVector q (contactNext e)) (tangentVector v (contactNext e)),
    real_inner_comm (tangentVector q e.1) (tangentVector v (contactNext e)),
    real_inner_comm (tangentVector q (contactNext e)) (tangentVector v e.1)]
  ring

theorem stressH_sum_left {ι : Type*} (s : Finset ι) (q : ι → TangentCoordinates) (v : TangentCoordinates) :
    stressH (∑i∈s,q i) v=∑i∈s,stressH (q i) v := by
  unfold stressH
  simp_rw [tangentVector_sum,sum_inner]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_comm

theorem stressH_smul_left (c : ℝ) (q v : TangentCoordinates) : stressH (c • q) v=c*stressH q v := by
  unfold stressH
  simp_rw [tangentVector_smul,real_inner_smul_left]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem stressB_sum_left {ι : Type*} (s : Finset ι) (q : ι → TangentCoordinates) (b : Fin 8 → ℝ) :
    stressB (∑i∈s,q i) b=∑i∈s,stressB (q i) b := by
  unfold stressB
  simp_rw [tangentVector_sum,sum_inner]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_comm

theorem stressB_smul_left (c : ℝ) (q : TangentCoordinates) (b : Fin 8 → ℝ) :
    stressB (c • q) b=c*stressB q b := by
  unfold stressB
  simp_rw [tangentVector_smul,real_inner_smul_left]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem stressB_sum_right {ι : Type*} (s : Finset ι) (q : TangentCoordinates) (b : ι → Fin 8 → ℝ) :
    stressB q (fun j=>∑i∈s,b i j)=∑i∈s,stressB q (b i) := by
  unfold stressB
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_comm

theorem stressB_smul_right (c : ℝ) (q : TangentCoordinates) (b : Fin 8 → ℝ) :
    stressB q (fun i=>c*b i)=c*stressB q b := by
  unfold stressB
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem stressD_symm (b c : Fin 8 → ℝ) : stressD b c=stressD c b := by
  unfold stressD
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem stressD_sum_left {ι : Type*} (s : Finset ι) (b : ι → Fin 8 → ℝ) (c : Fin 8 → ℝ) :
    stressD (fun j=>∑i∈s,b i j) c=∑i∈s,stressD (b i) c := by
  unfold stressD
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem stressD_smul_left (r : ℝ) (b c : Fin 8 → ℝ) :
    stressD (fun i=>r*b i) c=r*stressD b c := by
  unfold stressD
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

#print axioms stressH_sum_left
#print axioms stressB_sum_right
#print axioms stressD_sum_left
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_synthesis =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

def meanTangentSynthesis (x : Fin 8 × Fin 2 → ℝ) : TangentCoordinates := ∑j,x j • meanTangentRaw j

def meanScalarSynthesis (x : Fin 8 → ℝ) (i : Fin 8) : ℝ := ∑j,x j*meanScalarRaw j i

theorem meanTangentSynthesis_surjective (q : TangentCoordinates) :
    ∃ x,meanTangentSynthesis x=q := by
  refine ⟨fun j=>inner ℝ (meanTangentNormalized j) q*(√(meanScalarWeight j.1))⁻¹,?_⟩
  have he := meanTangentBasis.sum_repr' q
  simp only [meanTangentBasis_apply] at he
  refine Eq.trans (b := ∑j,inner ℝ (meanTangentNormalized j) q • meanTangentNormalized j) ?_ he
  unfold meanTangentSynthesis
  apply Finset.sum_congr rfl
  intro j _
  simp only [meanTangentNormalized,mul_smul]

theorem meanScalarSynthesis_surjective (b : Fin 8 → ℝ) : ∃x,meanScalarSynthesis x=b := by
  let z : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 b
  refine ⟨fun j=>inner ℝ (meanScalarNormalized j) z*(√(meanScalarWeight j))⁻¹,?_⟩
  have he := meanScalarBasis.sum_repr' z
  simp only [meanScalarBasis_apply,meanScalarNormalized] at he
  funext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 8)=>v i) he
  simpa [meanScalarSynthesis,meanScalarNormalized,meanScalarVector,PiLp.smul_apply,
    WithLp.ofLp_sum,Finset.sum_apply,smul_eq_mul,mul_assoc,z] using hi

theorem meanTangentSynthesis_norm_sq (x : Fin 8 × Fin 2 → ℝ) :
    ‖meanTangentSynthesis x‖^2=∑j,meanScalarWeight j.1*(x j)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [meanTangentSynthesis,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    meanTangentRaw_gram]
  simp [pow_two,mul_assoc,mul_comm,mul_left_comm]

theorem meanScalarSynthesis_norm_sq (x : Fin 8 → ℝ) :
    ‖(WithLp.toLp 2 (meanScalarSynthesis x) : EuclideanSpace ℝ (Fin 8))‖^2=
      ∑j,meanScalarWeight j*(x j)^2 := by
  have he : (WithLp.toLp 2 (meanScalarSynthesis x) : EuclideanSpace ℝ (Fin 8))=
      ∑j,x j • meanScalarVector j := by
    ext i
    simp [meanScalarSynthesis,meanScalarVector,PiLp.smul_apply,WithLp.ofLp_sum,Finset.sum_apply]
  rw [he,← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,meanScalarVector_gram]
  simp [pow_two,mul_assoc,mul_comm,mul_left_comm]

theorem stressH_synthesis (x y : Fin 8 × Fin 2 → ℝ) :
    stressH (meanTangentSynthesis x) (meanTangentSynthesis y)=
      ∑j,∑k,x j*y k*stressH (meanTangentRaw j) (meanTangentRaw k) := by
  unfold meanTangentSynthesis
  rw [stressH_sum_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [stressH_smul_left,stressH_symm,stressH_sum_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [stressH_smul_left,stressH_symm]
  ring

theorem stressB_synthesis (x : Fin 8 × Fin 2 → ℝ) (y : Fin 8 → ℝ) :
    stressB (meanTangentSynthesis x) (meanScalarSynthesis y)=
      ∑j,∑k,x j*y k*stressB (meanTangentRaw j) (meanScalarRaw k) := by
  unfold meanTangentSynthesis meanScalarSynthesis
  rw [stressB_sum_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [stressB_smul_left,stressB_sum_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [stressB_smul_right]
  ring

theorem stressD_synthesis (x y : Fin 8 → ℝ) :
    stressD (meanScalarSynthesis x) (meanScalarSynthesis y)=
      ∑j,∑k,x j*y k*stressD (meanScalarRaw j) (meanScalarRaw k) := by
  unfold meanScalarSynthesis
  rw [stressD_sum_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [stressD_smul_left,stressD_symm,stressD_sum_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [stressD_smul_left,stressD_symm]
  ring

#print axioms meanTangentSynthesis_surjective
#print axioms stressB_synthesis
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== AllS.Units.N_GI.N_signed_mean.N_spectral_inequalities =====================
section


noncomputable section
open Real
namespace Blueprint.Thomson.Tail.Implementation

/-- A strict margin below the manuscript's H bound, checked by its same
2-by-2 principal-minor calculation. -/
def meanHCeiling : ℝ := 412999/100000

theorem meanH_conditions (j : Fin 8) :
    0 < meanHCeiling-meanPhiEigen j ∧
    0 ≤ (meanHCeiling-meanPhiEigen j)*(meanHCeiling-meanMeridianEigen j)-
      (packingZHeight*meanBetaFactor j*meanSinSign j)^2 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hs3 : (√(2:ℝ))^3=2*√2 := by rw [pow_succ,hs]
  have hlo : (141421356:ℝ)/10^8 < √2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hup : √(2:ℝ) < (141421357:ℝ)/10^8 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hH := packing_parameters.2.2.1
  fin_cases j <;> constructor <;>
    norm_num [meanHCeiling,meanPhiEigen,meanMeridianEigen,meanBetaFactor,meanSinSign,mul_pow,hH,packingHeight] <;>
    ring_nf <;> norm_num [hs,hs3] <;> ring_nf <;> norm_num [hs,hs3] <;> nlinarith

theorem meanB_conditions (j : Fin 8) :
    packingRadius^2*((meanBetaFactor j*meanSinSign j)^2+
      (packingZHeight*meanRadialFactor j)^2) ≤ ((399:ℝ)/100)^2 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hs3 : (√(2:ℝ))^3=2*√2 := by rw [pow_succ,hs]
  have hlo : (141421356:ℝ)/10^8 < √2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hup : √(2:ℝ) < (141421357:ℝ)/10^8 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hH := packing_parameters.2.2.1
  have hR := packing_parameters.2.2.2
  fin_cases j <;>
    norm_num [meanBetaFactor,meanSinSign,meanRadialFactor,mul_pow,hH,hR,packingHeight] <;>
    ring_nf <;> norm_num [hs,hs3] <;> ring_nf <;> norm_num [hs,hs3] <;> nlinarith

theorem meanD_conditions (j : Fin 8) : 0 ≤ meanDEigen j ∧ meanDEigen j ≤ (2309:ℝ)/1000 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hlo : (141421356:ℝ)/10^8 < √2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hup : √(2:ℝ) < (141421357:ℝ)/10^8 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  fin_cases j <;> norm_num [meanDEigen] <;> constructor <;> linarith

theorem meanH_block_bound (j : Fin 8) (x y : ℝ) :
    meanPhiEigen j*x^2+2*packingZHeight*meanBetaFactor j*meanSinSign j*x*y+
      meanMeridianEigen j*y^2 ≤ meanHCeiling*(x^2+y^2) := by
  obtain ⟨ha,hd⟩ := meanH_conditions j
  have h := contactBlock_psd (meanHCeiling-meanPhiEigen j) (meanHCeiling-meanMeridianEigen j)
    (-(packingZHeight*meanBetaFactor j*meanSinSign j)) x y ha (by simpa using hd)
  linarith

theorem meanB_block_bound (j : Fin 8) (x y : ℝ) :
    (packingRadius*(meanBetaFactor j*meanSinSign j*x+packingZHeight*meanRadialFactor j*y))^2 ≤
      ((399:ℝ)/100)^2*(x^2+y^2) := by
  have hcs : (meanBetaFactor j*meanSinSign j*x+packingZHeight*meanRadialFactor j*y)^2 ≤
      ((meanBetaFactor j*meanSinSign j)^2+(packingZHeight*meanRadialFactor j)^2)*(x^2+y^2) := by
    nlinarith [sq_nonneg (meanBetaFactor j*meanSinSign j*y-packingZHeight*meanRadialFactor j*x)]
  have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg packingRadius)
  have h2 := mul_le_mul_of_nonneg_right (meanB_conditions j) (add_nonneg (sq_nonneg x) (sq_nonneg y))
  nlinarith

#print axioms meanH_conditions
#print axioms meanB_block_bound
#print axioms meanD_conditions
end Blueprint.Thomson.Tail.Implementation
end
end

-- ===================== ThomsonCompact.TailC.Centered.PackRows =====================
section


/-!
# TailC.Centered: the row checks by the packed arithmetic

Generated by `tools/pilot/gen_centered.py`. `vcKey_*`: for each mode `j` and all `k` the kernel computes the sum of
the 128 products on the packed tables and compares it with the right side. `azK_gramZ`: the image of `gramZ j k`
is this sum. Together: `rows : ∀ j, rowOk j` (before: 16 modules `Row*` on the mirror itself, 18 s each).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace ThomsonCompact.TailC.Centered
open ThomsonCompact.TailC.PK Finset
open Blueprint.Thomson.Tail.Implementation Blueprint.Thomson.Tail.Implementation.KQ

/-- the 128 products of `gramZ j k` (the modes by their numbers) -/
def fG (j k : ℕ) (l : ℕ) : PN × PN × PN := (scE l, uE j l, uE k l)

theorem vcKey_0_0 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 0 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 0 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_0_1 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 1 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 1 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_1_0 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 2 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 2 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_1_1 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 3 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 3 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_2_0 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 4 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 4 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_2_1 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 5 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 5 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_3_0 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 6 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 6 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_3_1 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 7 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 7 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_4_0 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 8 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 8 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_4_1 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 9 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 9 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_5_0 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 10 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 10 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_5_1 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 11 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 11 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_6_0 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 12 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 12 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_6_1 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 13 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 13 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_7_0 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 14 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 14 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey_7_1 : ∀ k : Fin 8 × Fin 2,
    eqK 1 (dot3F (fG 15 (k.2.val + 2 * k.1.val)) 128) (vcD * vcD) (ent (qeE 15 (k.2.val + 2 * k.1.val))) = true := by
  decide +kernel

theorem vcKey (j k : Fin 8 × Fin 2) :
    eqK 1 (dot3F (fG (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val)) 128) (vcD * vcD)
      (ent (qeE (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val))) = true := by
  rcases j with ⟨p, t⟩
  fin_cases p <;> fin_cases t
  exacts [vcKey_0_0 k, vcKey_0_1 k, vcKey_1_0 k, vcKey_1_1 k, vcKey_2_0 k, vcKey_2_1 k, vcKey_3_0 k, vcKey_3_1 k, vcKey_4_0 k, vcKey_4_1 k, vcKey_5_0 k, vcKey_5_1 k, vcKey_6_0 k, vcKey_6_1 k, vcKey_7_0 k, vcKey_7_1 k]

theorem azK_gramZ (j k : Fin 8 × Fin 2) :
    azK (gramZ j k) = ∑ l ∈ range 128, dec vcD (fG (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val) l).1 *
      dec vcD (fG (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val) l).2.1 *
      dec vcD (fG (j.2.val + 2 * j.1.val) (k.2.val + 2 * k.1.val) l).2.2 := by
  simp only [gramZ, azK_sub, azK_sum, azK_zs, azK_mul7, azK_add, Fintype.sum_prod_type, Fin.sum_univ_eight,
    Fin.sum_univ_two, Fin.sum_univ_four, vcF_dec, vcG_dec, vcB_dec, vcH_dec, decQ_eq, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fG, vcSc_0, vcSc_1, vcSc_2, vcSc_3, vcSc_4, vcSc_5, vcSc_6, vcSc_7, vcSc_8, vcSc_9, vcSc_10, vcSc_11, vcSc_12, vcSc_13, vcSc_14, vcSc_15, vcSc_16, vcSc_17, vcSc_18, vcSc_19, vcSc_20, vcSc_21, vcSc_22, vcSc_23, vcSc_24, vcSc_25, vcSc_26, vcSc_27, vcSc_28, vcSc_29, vcSc_30, vcSc_31, vcSc_32, vcSc_33, vcSc_34, vcSc_35, vcSc_36, vcSc_37, vcSc_38, vcSc_39, vcSc_40, vcSc_41, vcSc_42, vcSc_43, vcSc_44, vcSc_45, vcSc_46, vcSc_47, vcSc_48, vcSc_49, vcSc_50, vcSc_51, vcSc_52, vcSc_53, vcSc_54, vcSc_55, vcSc_56, vcSc_57, vcSc_58, vcSc_59, vcSc_60, vcSc_61, vcSc_62, vcSc_63, vcSc_64, vcSc_65, vcSc_66, vcSc_67, vcSc_68, vcSc_69, vcSc_70, vcSc_71, vcSc_72, vcSc_73, vcSc_74, vcSc_75, vcSc_76, vcSc_77, vcSc_78, vcSc_79, vcSc_80, vcSc_81, vcSc_82, vcSc_83, vcSc_84, vcSc_85, vcSc_86, vcSc_87, vcSc_88, vcSc_89, vcSc_90, vcSc_91, vcSc_92, vcSc_93, vcSc_94, vcSc_95, vcSc_96, vcSc_97, vcSc_98, vcSc_99, vcSc_100, vcSc_101, vcSc_102, vcSc_103, vcSc_104, vcSc_105, vcSc_106, vcSc_107, vcSc_108, vcSc_109, vcSc_110, vcSc_111, vcSc_112, vcSc_113, vcSc_114, vcSc_115, vcSc_116, vcSc_117, vcSc_118, vcSc_119, vcSc_120, vcSc_121, vcSc_122, vcSc_123, vcSc_124, vcSc_125, vcSc_126, vcSc_127]
  ring

theorem rows : ∀ j, rowOk j := by
  intro j k
  apply azK_injective
  rw [azK_gramZ, pk_close vcD_ne _ 128 (by norm_num) _ (vcKey j k), ← decQ_eq, ← vcQE_dec]

end ThomsonCompact.TailC.Centered
end
end
