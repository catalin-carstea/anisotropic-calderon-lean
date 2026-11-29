module

public import Proof.CalderonN.ComplexZonalProjection
public import Proof.CalderonN.SmoothAngularCasimir
import Mathlib.Tactic

public section

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal

namespace CalderonN
open OAI.AnisotropicCalderon.SphereHarmonic

variable {n : ℕ} [NeZero n]

theorem smoothSphereLift_ae (F : X n → ℝ) (hF : ContDiff ℝ ∞ F) :
    smoothSphereLift F hF =ᵐ[unitSphereProbability n] fun w : UnitSphere n => F w.val := by
  exact (smoothSphereRestriction F hF).coeFn_toLp (p := 2) (𝕜 := ℝ) (unitSphereProbability n)

end CalderonN
