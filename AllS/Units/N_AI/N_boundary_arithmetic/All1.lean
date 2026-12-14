import AllS.Units.N_GI.N_variance_sharp.All1
import AllS.Units.N_FI.N_exclude_six.All

/-! Amalgamation (`tools/pilot/merge.py`) of 9 modules, in this order:
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck4_1
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck4_2
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck5_1
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck5_2
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck6_1
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck6_2
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck7_1
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck7_2
  AllS.Units.N_F.N_exclude_six
-/

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck4_1 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_4_1 : normalize (contactRaw (4,0)) = Generated.Contact_4_1.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_4_1 (y : Fin 13 → ℝ) : eval Generated.Contact_4_1.value y = boundaryContactPolynomial (4,0) y := by
  rw [←contact_arithmetic_4_1,eval_normalize,contactRaw_eval]
#print axioms contact_physical_4_1
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck4_2 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_4_2 : normalize (contactRaw (4,1)) = Generated.Contact_4_2.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_4_2 (y : Fin 13 → ℝ) : eval Generated.Contact_4_2.value y = boundaryContactPolynomial (4,1) y := by
  rw [←contact_arithmetic_4_2,eval_normalize,contactRaw_eval]
#print axioms contact_physical_4_2
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck5_1 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_5_1 : normalize (contactRaw (5,0)) = Generated.Contact_5_1.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_5_1 (y : Fin 13 → ℝ) : eval Generated.Contact_5_1.value y = boundaryContactPolynomial (5,0) y := by
  rw [←contact_arithmetic_5_1,eval_normalize,contactRaw_eval]
#print axioms contact_physical_5_1
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck5_2 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_5_2 : normalize (contactRaw (5,1)) = Generated.Contact_5_2.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_5_2 (y : Fin 13 → ℝ) : eval Generated.Contact_5_2.value y = boundaryContactPolynomial (5,1) y := by
  rw [←contact_arithmetic_5_2,eval_normalize,contactRaw_eval]
#print axioms contact_physical_5_2
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck6_1 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_6_1 : normalize (contactRaw (6,0)) = Generated.Contact_6_1.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_6_1 (y : Fin 13 → ℝ) : eval Generated.Contact_6_1.value y = boundaryContactPolynomial (6,0) y := by
  rw [←contact_arithmetic_6_1,eval_normalize,contactRaw_eval]
#print axioms contact_physical_6_1
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck6_2 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_6_2 : normalize (contactRaw (6,1)) = Generated.Contact_6_2.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_6_2 (y : Fin 13 → ℝ) : eval Generated.Contact_6_2.value y = boundaryContactPolynomial (6,1) y := by
  rw [←contact_arithmetic_6_2,eval_normalize,contactRaw_eval]
#print axioms contact_physical_6_2
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck7_1 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_7_1 : normalize (contactRaw (7,0)) = Generated.Contact_7_1.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_7_1 (y : Fin 13 → ℝ) : eval Generated.Contact_7_1.value y = boundaryContactPolynomial (7,0) y := by
  rw [←contact_arithmetic_7_1,eval_normalize,contactRaw_eval]
#print axioms contact_physical_7_1
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck7_2 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_7_2 : normalize (contactRaw (7,1)) = Generated.Contact_7_2.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_7_2 (y : Fin 13 → ℝ) : eval Generated.Contact_7_2.value y = boundaryContactPolynomial (7,1) y := by
  rw [←contact_arithmetic_7_2,eval_normalize,contactRaw_eval]
#print axioms contact_physical_7_2
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_F.N_exclude_six =====================
section


namespace Blueprint.Thomson.Finite

theorem exclude_six_contact_types {a : ℝ} {Y : Fin 8 → Point} (h : ContactCountData a Y)
    (h1 : (∑ i, Y i)=0) (h3 : oddMoment 3 Y=0) (r t : Fin 8) (hrt : r ≠ t)
    (hB : inner ℝ (Y r) (Y t)=contacts a 1) :
    bpairCounts a Y r t 0 1=0 ∧ bpairCounts a Y r t 0 2=0 ∧ bpairCounts a Y r t 1 2=2 := by
  rcases bpair_two_integer_patterns h h3 r t hrt hB with hg | ⟨h01,h02,h12⟩
  · exact hg
  · exact (exclude_six_counted h h1 h3 r t hrt hB h01 h02 h12).elim

#check exclude_six_contact_types
#print axioms exclude_six_contact_types
end Blueprint.Thomson.Finite

end
