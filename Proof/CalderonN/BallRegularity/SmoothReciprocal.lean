module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

public section

open scoped ContDiff

namespace CalderonN.BallRegularity

/-- A smooth reciprocal on the region where the argument is bounded away from zero. -/
theorem exists_smooth_reciprocal {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t, δ ≤ t → g t * t = 1 := by
  set h : ℝ → ℝ := fun t => δ / 2 + Real.smoothTransition ((t - δ / 2) / (δ / 2)) * (t - δ / 2)
    with hh
  have hpos : ∀ t, 0 < h t := by
    intro t
    simp only [hh]
    by_cases ht : t - δ / 2 ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht (by linarith))]
      linarith
    · have := Real.smoothTransition.nonneg ((t - δ / 2) / (δ / 2))
      have : 0 ≤ Real.smoothTransition ((t - δ / 2) / (δ / 2)) * (t - δ / 2) :=
        mul_nonneg this (by linarith)
      linarith
  have hcont : ContDiff ℝ ∞ h := by fun_prop
  refine ⟨fun t => (h t)⁻¹, hcont.inv fun t => (hpos t).ne', fun t ht => ?_⟩
  have : h t = t := by
    simp only [hh]
    rw [Real.smoothTransition.one_of_one_le]
    · ring
    · rw [le_div_iff₀ (by linarith)]; linarith
  simp only [this]
  exact inv_mul_cancel₀ (by linarith)
end CalderonN.BallRegularity
