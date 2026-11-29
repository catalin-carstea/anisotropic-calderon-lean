module

public import Proof.CalderonN.SmoothTraceAngularOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic

/-! The form estimate after the one base integration by parts in
Proposition 5.3. The three coefficient orders use precisely the two
higher angular terms of the energy. -/

public section

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace
set_option autoImplicit false
namespace CalderonN

open BallDirichlet
variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

/-- Integration uses the same weight and the same half-order horizontal
and mass norms as the local form. -/
theorem abs_integral_weighted_trace_error_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {q energy : X → ℝ} (hq : Integrable q μ) (hE : Integrable energy μ)
    {C : ℝ} (hBound : ∀ᵐ x ∂μ, |q x| ≤ C*energy x) :
    |∫ x,q x ∂μ| ≤ C*∫ x,energy x ∂μ := by
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono_ae hq.abs (hE.const_mul C) hBound

end CalderonN
