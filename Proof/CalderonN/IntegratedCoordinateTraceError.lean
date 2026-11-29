module

public import Proof.CalderonN.WeightedTraceErrorForm
public import Proof.CalderonN.ActualTraceSections

import Mathlib.Tactic

/-! Integrate the three allowed coordinate forms against the actual base
measure, using an integrable majorant of the two weighted trace energies. -/

public section

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

open BallDirichlet
variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)] {Y : Set (X dim)}

theorem smoothSupportedTracePairing_eq_setIntegral (hn : 3 ≤ dim) (μ : X dim → ℝ)
    (u v : SmoothSupportedTraceSection Y) :
    smoothSupportedTracePairing hn μ u v =
      ∫ x in Y, μ x*⟪smoothSupportedTraceL2 hn u x,smoothSupportedTraceL2 hn v x⟫_ℝ := by
  unfold smoothSupportedTracePairing
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Y) (fun x hx => by
    rw [smoothSupportedTraceL2_eq_zero_off hn u hx,inner_zero_left,mul_zero])]

@[expose] def coordinateTraceEnergy (hn : 3 ≤ dim) (β : X dim → ℝ)
    (u : SmoothSupportedTraceSection Y) (x : X dim) : ℝ :=
  (β x)⁻¹*(∑ i : I dim,traceOrderNorm hn 2
    (smoothSupportedTraceFiberL x (smoothSupportedTraceBaseDiff (axis i) u))^2)+
      β x*traceOrderNorm hn 3 (smoothSupportedTraceFiberL x u)^2

end CalderonN
