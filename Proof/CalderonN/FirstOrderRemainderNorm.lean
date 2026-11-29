module

public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Tactic

public section

namespace CalderonN

/-- A quadratic remainder and a bound for the linear term give a linear
bound on the whole increment for radii at most one. -/
theorem norm_le_mul_of_norm_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e f : E} {r P Q : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hQ : 0 ≤ Q)
    (hf : ‖f‖ ≤ P) (hR : ‖e - r • f‖ ≤ Q * r ^ 2) :
    ‖e‖ ≤ (P + Q) * r := by
  have hLinear : ‖r • f‖ ≤ r * P := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hf hr
  calc
    ‖e‖ = ‖(e - r • f) + r • f‖ := by rw [sub_add_cancel]
    _ ≤ ‖e - r • f‖ + ‖r • f‖ := norm_add_le _ _
    _ ≤ Q * r ^ 2 + r * P := add_le_add hR hLinear
    _ ≤ (P + Q) * r := by
      nlinarith only [mul_le_mul_of_nonneg_left hr₁ (mul_nonneg hQ hr)]

end CalderonN
