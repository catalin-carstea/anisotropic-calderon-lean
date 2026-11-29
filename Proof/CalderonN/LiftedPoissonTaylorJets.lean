module

public import Proof.CalderonN.FactoredPoissonJetBounds

import Mathlib.Tactic

/-! The normalized Poisson remainder after inclusion of the
zero-boundary correction into the solution space. -/

public section

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 26
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

open ShrinkingSpheres
variable {P E F U H : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem exists_uniform_affine_operator_inverse_near
    (A₀ : E →L[ℝ] F) (hA₀ : A₀.IsInvertible) (D : ℝ) (hD : 0 ≤ D) :
    ∃ η I : ℝ, 0 < η ∧ 0 ≤ I ∧ η ≤ 1 ∧ ‖A₀.inverse‖ ≤ I ∧
      ∀ r ∈ Set.Icc (0:ℝ) η, ∀ A₁ A₂ : E →L[ℝ] F, ‖A₁‖ ≤ D → ‖A₂‖ ≤ D →
      (A₀+r • A₁+r^2 • A₂).IsInvertible ∧ ‖(A₀+r • A₁+r^2 • A₂).inverse‖ ≤ I := by
  obtain ⟨δ,I,hδ,hI,hI₀,hInverse⟩ := exists_uniform_operator_inverse_near A₀ hA₀
  let η := min 1 (δ/(4*D+1))
  refine ⟨η,I,lt_min zero_lt_one (by positivity),hI,min_le_left _ _,hI₀,?_⟩
  intro r hr A₁ A₂ h₁ h₂
  have hr₁ : r ≤ 1 := hr.2.trans (min_le_left _ _)
  have hrδ : r*(4*D+1) ≤ δ := (le_div_iff₀ (by positivity)).mp (hr.2.trans (min_le_right _ _))
  have hSq : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.1]
  apply hInverse
  have hEq : A₀+r • A₁+r^2 • A₂-A₀ = r • A₁+r^2 • A₂ := by abel
  rw [hEq]
  calc
    _ ≤ ‖r • A₁‖+‖r^2 • A₂‖ := norm_add_le _ _
    _ ≤ r*D+r*D := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr.1,abs_of_nonneg (sq_nonneg r)]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hr.1)
        (mul_le_mul hSq h₂ (norm_nonneg _) hr.1)
    _ < δ := by grind

end CalderonN
