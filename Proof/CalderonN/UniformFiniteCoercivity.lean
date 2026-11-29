module

public import Proof.CalderonN.BackgroundCurvature
public import Proof.CalderonN.PhysicalZonal

import Mathlib.Tactic

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MvPolynomial
open scoped ContDiff
namespace CalderonN
variable {n : ℕ} [NeZero n]
open OAI.AnisotropicCalderon.AngularPolynomial

def backgroundCoercivityFloor (n : ℕ) {m : ℕ} (hm : 2 ≤ m) (K : ℝ) (M : Fin (m+1) → ℝ) (c₀ : ℝ) : ℝ :=
  max 1 (10*((n:ℝ)+2)*(n:ℝ)^2*backgroundCurvatureBudget n hm K M / c₀)

def backgroundModeCoercivityConstant (c₀ : ℝ) : ℝ := profileCoercivityConstant (min (c₀/8) 1) c₀

lemma backgroundCoercivityFloor_ge_one (n : ℕ) {m : ℕ} (hm : 2 ≤ m) (K : ℝ) (M : Fin (m+1) → ℝ) (c₀ : ℝ) :
    1 ≤ backgroundCoercivityFloor n hm K M c₀ := le_max_left _ _

lemma backgroundModeCoercivityConstant_pos (c₀ : ℝ) (hc₀ : 0 < c₀) :
    0 < backgroundModeCoercivityConstant c₀ :=
  profileCoercivityConstant_pos _ c₀ (lt_min (by positivity) zero_lt_one) hc₀

variable {ι : Type*} [Fintype ι]

end CalderonN
