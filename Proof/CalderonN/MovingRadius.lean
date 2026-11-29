module

public import Proof.CalderonN.NormalEndpointJets
public import Proof.CalderonN.MetricConnection
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set
namespace CalderonN

variable {dim : ℕ} [NeZero dim]

/-- The logarithmic derivative identity used in the supplied MovingRadiusChainRule proof,
    localized to the center where the radius is differentiable and positive. -/
theorem logRadius_derivative (r : (X dim) → ℝ) (y a : (X dim))
    (hr : DifferentiableAt ℝ r y) (hpos : r y ≠ 0) :
    fderiv ℝ (fun x => Real.log (r x)) y a = (r y)⁻¹ * fderiv ℝ r y a := by
  rw [(hr.hasFDerivAt.log hpos).fderiv]
  rfl

end CalderonN
