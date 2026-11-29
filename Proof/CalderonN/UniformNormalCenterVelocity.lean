module

public import Proof.CalderonN.NormalCenterHorizontalVelocity
public import Proof.CalderonN.EnlargedNormalInverse
public import Proof.CalderonN.NormalSecondVariationBounds

import Mathlib.Tactic
import Proof.CalderonN.AdmissibleRadius

/-! Adapted from the checked Proposition 5.3 release, Proof/UniformNormalCenterVelocity.lean. -/

public section

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 15
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped ContDiff
namespace CalderonN

variable {dim : ℕ} [NeZero dim]

lemma norm_inverse_comp_sub_id_le (J C : (X dim) →L[ℝ] (X dim)) (hJ : J.IsInvertible)
    (CI q : ℝ) (hCI : 0 ≤ CI) (hInv : ‖J.inverse‖ ≤ CI) (hDiff : ‖C-J‖ ≤ q) :
    ‖J.inverse.comp C-ContinuousLinearMap.id ℝ (X dim)‖ ≤ CI*q := by
  have hEq : J.inverse.comp C-ContinuousLinearMap.id ℝ (X dim) = J.inverse.comp (C-J) := by simp_all
  rw [hEq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hInv hDiff (norm_nonneg _) hCI)

end CalderonN
