module

public import Mathlib.Algebra.Ring.Basic

import Mathlib.Tactic

/-! Base derivatives of coefficient families are commutators with the
coordinate derivative. A scalar principal coefficient removes the third
base derivative in the moving trace comparison. -/

public section

set_option autoImplicit false
namespace CalderonN

section
variable {R : Type*} [Ring R]

theorem commutator_base_one_one (P Q D E : R) (hDE : D*E = E*D) :
    (P*D)*(Q*E)-(Q*E)*(P*D) =
      (P*Q-Q*P)*D*E + P*(D*Q-Q*D)*E - Q*(E*P-P*E)*D := by
  noncomm_ring [hDE]

theorem commutator_base_zero_one (P Q D : R) :
    P*(Q*D)-(Q*D)*P = (P*Q-Q*P)*D-Q*(D*P-P*D) := by
  noncomm_ring

end

end CalderonN
