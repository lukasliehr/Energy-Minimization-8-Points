import AllS.Units.N_GI.N_variance_sharp.All1
import AllS.Units.N_AI.N_boundary_arithmetic.All1

/-! Amalgamation (`tools/pilot/merge.py`) of 9 modules, in this order:
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck0_1
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck0_2
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck1_1
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck1_2
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck2_1
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck2_2
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck3_1
  AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck3_2
  AllS.Units.N_AI.N_boundary_arithmetic.ContactAggregate
-/

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck0_1 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_0_1 : normalize (contactRaw (0,0)) = Generated.Contact_0_1.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_0_1 (y : Fin 13 → ℝ) : eval Generated.Contact_0_1.value y = boundaryContactPolynomial (0,0) y := by
  rw [←contact_arithmetic_0_1,eval_normalize,contactRaw_eval]
#print axioms contact_physical_0_1
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck0_2 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_0_2 : normalize (contactRaw (0,1)) = Generated.Contact_0_2.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_0_2 (y : Fin 13 → ℝ) : eval Generated.Contact_0_2.value y = boundaryContactPolynomial (0,1) y := by
  rw [←contact_arithmetic_0_2,eval_normalize,contactRaw_eval]
#print axioms contact_physical_0_2
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck1_1 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_1_1 : normalize (contactRaw (1,0)) = Generated.Contact_1_1.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_1_1 (y : Fin 13 → ℝ) : eval Generated.Contact_1_1.value y = boundaryContactPolynomial (1,0) y := by
  rw [←contact_arithmetic_1_1,eval_normalize,contactRaw_eval]
#print axioms contact_physical_1_1
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck1_2 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_1_2 : normalize (contactRaw (1,1)) = Generated.Contact_1_2.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_1_2 (y : Fin 13 → ℝ) : eval Generated.Contact_1_2.value y = boundaryContactPolynomial (1,1) y := by
  rw [←contact_arithmetic_1_2,eval_normalize,contactRaw_eval]
#print axioms contact_physical_1_2
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck2_1 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_2_1 : normalize (contactRaw (2,0)) = Generated.Contact_2_1.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_2_1 (y : Fin 13 → ℝ) : eval Generated.Contact_2_1.value y = boundaryContactPolynomial (2,0) y := by
  rw [←contact_arithmetic_2_1,eval_normalize,contactRaw_eval]
#print axioms contact_physical_2_1
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck2_2 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_2_2 : normalize (contactRaw (2,1)) = Generated.Contact_2_2.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_2_2 (y : Fin 13 → ℝ) : eval Generated.Contact_2_2.value y = boundaryContactPolynomial (2,1) y := by
  rw [←contact_arithmetic_2_2,eval_normalize,contactRaw_eval]
#print axioms contact_physical_2_2
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck3_1 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_3_1 : normalize (contactRaw (3,0)) = Generated.Contact_3_1.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_3_1 (y : Fin 13 → ℝ) : eval Generated.Contact_3_1.value y = boundaryContactPolynomial (3,0) y := by
  rw [←contact_arithmetic_3_1,eval_normalize,contactRaw_eval]
#print axioms contact_physical_3_1
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactCheck3_2 =====================
section

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation
theorem contact_arithmetic_3_2 : normalize (contactRaw (3,1)) = Generated.Contact_3_2.value := by
  rw [contactRaw_eq_U]
  decide +kernel
theorem contact_physical_3_2 (y : Fin 13 → ℝ) : eval Generated.Contact_3_2.value y = boundaryContactPolynomial (3,1) y := by
  rw [←contact_arithmetic_3_2,eval_normalize,contactRaw_eval]
#print axioms contact_physical_3_2
end Blueprint.CAP.BoundaryDirect

end

-- ===================== AllS.Units.N_AI.N_boundary_arithmetic.ContactAggregate =====================
section


namespace Blueprint.CAP.BoundaryDirect
open Blueprint.Thomson.Tail Blueprint.Thomson.Tail.Implementation

def contactValue (e : ContactIndex) : Poly :=
  (![![Generated.Contact_0_1.value,Generated.Contact_0_2.value],
    ![Generated.Contact_1_1.value,Generated.Contact_1_2.value],
    ![Generated.Contact_2_1.value,Generated.Contact_2_2.value],
    ![Generated.Contact_3_1.value,Generated.Contact_3_2.value],
    ![Generated.Contact_4_1.value,Generated.Contact_4_2.value],
    ![Generated.Contact_5_1.value,Generated.Contact_5_2.value],
    ![Generated.Contact_6_1.value,Generated.Contact_6_2.value],
    ![Generated.Contact_7_1.value,Generated.Contact_7_2.value]]) e.1 e.2

theorem contactValue_eval (e : ContactIndex) (y : Fin 13 → ℝ) :
    eval (contactValue e) y = boundaryContactPolynomial e y := by
  rcases e with ⟨i,d⟩
  fin_cases i <;> fin_cases d
  · exact contact_physical_0_1 y
  · exact contact_physical_0_2 y
  · exact contact_physical_1_1 y
  · exact contact_physical_1_2 y
  · exact contact_physical_2_1 y
  · exact contact_physical_2_2 y
  · exact contact_physical_3_1 y
  · exact contact_physical_3_2 y
  · exact contact_physical_4_1 y
  · exact contact_physical_4_2 y
  · exact contact_physical_5_1 y
  · exact contact_physical_5_2 y
  · exact contact_physical_6_1 y
  · exact contact_physical_6_2 y
  · exact contact_physical_7_1 y
  · exact contact_physical_7_2 y

#print axioms contactValue_eval
end Blueprint.CAP.BoundaryDirect

end
