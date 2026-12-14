import AllS.Units.N_GI.N_signed_mean.All2
import AllS.Units.N_GI.N_signed_mean.All1


/-!
# The Gram matrices of the stress forms in the Fourier basis

`stressH (meanTangentRaw j) (meanTangentRaw k) = meanHEntry j k`, `stressB (meanTangentRaw j) (meanScalarRaw k) =
meanBEntry j k` and `stressD (meanScalarRaw j) (meanScalarRaw k) = meanDEntry j k`: the entries are numbers of
`ℚ(√2)[packingZHeight]` (the second one times `packingRadius`). The identities hold in the integer mirror
`AZ = ℤ√2 × ℤ√2` of `ThomsonCompact/TailC/Centered` (`N_gram_pack.lean`: `hRowOk_all`, `bRowOk_all`, `dOk`, checked
by the kernel), and the evaluation `ι` of the mirror (`MirrorBase.lean`) gives the real statements. This replaces
33 modules that proved the 448 entries one at a time with `norm_num` and `ring` (1064 s).
-/

namespace ThomsonCompact.TailC.Centered
open ThomsonCompact.TailC Finset
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation

/-! ## The evaluation of the mirrors -/

theorem κ_cmZ (b : Fin 2) : κ (cmZ b) = 2 * contactMeridianFactor b := by
  fin_cases b <;> simp [cmZ, contactMeridianFactor, contactKappa_formula, κ_mk, κ2] <;> ring

theorem κ_mRadZ (j : Fin 8) : κ (mRadZ j) = 7 * meanRadialFactor j := by
  fin_cases j <;> simp [mRadZ, meanRadialFactor, κ_mk] <;> ring

theorem κ_mDZ (j : Fin 8) : κ (mDZ j) = 7 * meanDEigen j := by
  fin_cases j <;> simp [mDZ, meanDEigen, κ_mk] <;> ring

/-- The term of the contact `e` of `stressB q b / packingRadius`. -/
noncomputable def bTerm (e : ContactIndex) (q : TangentCoordinates) (b : Fin 8 → ℝ) : ℝ :=
  contactWeight e * (-b (contactNext e) *
      (contactSine e.2 * q (e.1, 0) + packingZHeight * contactMeridianFactor e.2 * q (e.1, 1)) -
    b e.1 * (-contactSine e.2 * q (contactNext e, 0) +
      packingZHeight * contactMeridianFactor e.2 * q (contactNext e, 1)))

theorem stressB_eq (q : TangentCoordinates) (b : Fin 8 → ℝ) :
    stressB q b = packingRadius * ∑ e : ContactIndex, bTerm e q b := by
  rw [stressB_coordinate_formula, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  unfold bTerm
  ring

theorem ι_bT (e : ContactIndex) (j : Fin 8 × Fin 2) (k : Fin 8) :
    ι (bT e j k) = 16 * bTerm e (meanTangentRaw j) (meanScalarRaw k) := by
  simp only [bT, bTerm, ι_zs, ι_sub, ι_add, ι_em, ι_hZ1, map_mul, map_neg, κ_kwZ, κ_msrZ, κ_csZ, κ_cmZ, κ_qZ,
    cnext_eq]
  ring

theorem ι_bEZ (j : Fin 8 × Fin 2) (k : Fin 8) : ι (bEZ j k) * packingRadius = 7 * meanBEntry j k := by
  rw [bEZ, meanBEntry, mPartner_eq]
  split_ifs with h1 h2 h3
  · rw [ι_em, map_neg, map_mul, map_mul, κ_mswZ, κ_mBetaZ, κ_mSinZ]; ring
  · rw [ι_zero]; ring
  · rw [ι_zs, ι_hZ1, map_mul, κ_mswZ, κ_mRadZ]; ring
  · rw [ι_zero]; ring

theorem κ_dT (e : ContactIndex) (j k : Fin 8) :
    κ (dT e j k) = 56 * (contactWeight e * packingHeight * (meanScalarRaw j e.1 - meanScalarRaw j (contactNext e)) *
      (meanScalarRaw k e.1 - meanScalarRaw k (contactNext e))) := by
  simp only [dT, map_mul, map_sub, κ_kwZ, κ_aZ, κ_msrZ, cnext_eq]
  ring

theorem κ_dEZ (j k : Fin 8) : κ (dEZ j k) = 7 * meanDEntry j k := by
  unfold dEZ meanDEntry
  split_ifs
  · rw [map_mul, κ_mswZ, κ_mDZ]; ring
  · rw [map_zero]; ring

end ThomsonCompact.TailC.Centered

namespace Blueprint.Thomson.Tail.Implementation
open ThomsonCompact.TailC ThomsonCompact.TailC.Centered Finset

theorem meanH_raw (j : Fin 8 × Fin 2) (k : Fin 8 × Fin 2) :
    stressH (meanTangentRaw j) (meanTangentRaw k) = meanHEntry j k := by
  have h := congrArg ι (hRowOk_all j k)
  rw [ι_sum] at h
  simp only [ι_zs, κ_kwZ, ι_gZ7 (qA j) (qA k) (meanTangentRaw j) (meanTangentRaw k) (ι_qA j) (ι_qA k), ι_hZ] at h
  have h112 : κ 112 = 112 := by simpa using (map_ofNat κ 112)
  have e1 : ∑ e : ContactIndex, 2 * contactWeight e * (392 * contactMBilinear e (meanTangentRaw j) (meanTangentRaw k)) =
      784 * ∑ e : ContactIndex, contactWeight e * contactMBilinear e (meanTangentRaw j) (meanTangentRaw k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  rw [h112, e1] at h
  have h2 : ∑ e : ContactIndex, contactWeight e * contactMBilinear e (meanTangentRaw j) (meanTangentRaw k) =
      meanHEntry j k := by linarith
  rw [stressH_coordinate_formula]
  simpa only [contactMBilinear] using h2

theorem meanB_raw (j : Fin 8 × Fin 2) (k : Fin 8) :
    stressB (meanTangentRaw j) (meanScalarRaw k) = meanBEntry j k := by
  have h := congrArg ι (bRowOk_all j k)
  rw [ι_zs, ι_zs, ι_sum] at h
  simp only [ι_bT] at h
  have h16 : κ 16 = 16 := by simpa using (map_ofNat κ 16)
  rw [κ7, h16, ← Finset.mul_sum] at h
  have hE := ι_bEZ j k
  rw [stressB_eq]
  linear_combination (packingRadius / 112) * h + (1 / 7 : ℝ) * hE

theorem meanD_raw (j k : Fin 8) :
    stressD (meanScalarRaw j) (meanScalarRaw k) = meanDEntry j k := by
  have h := congrArg κ (dOk j k)
  rw [map_sum, map_mul] at h
  simp only [κ_dT, κ_dEZ] at h
  rw [κ8, ← Finset.mul_sum] at h
  unfold stressD
  linarith

#print axioms meanH_raw
#print axioms meanB_raw
#print axioms meanD_raw
end Blueprint.Thomson.Tail.Implementation
