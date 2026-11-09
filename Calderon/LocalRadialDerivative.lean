import Calderon.ActualNativeTraceOperatorFamily
import Calderon.CompactRadialRemainder
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace OAI.AnisotropicCalderon.ConnectionError
variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contDiffAt_radialFirstDerivative (F : P × ℝ → V) (p : P × ℝ)
    (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (radialFirstDerivative F) p :=
  (hF.fderiv_right (by simp)).clm_apply contDiffAt_const


theorem deriv_radialSlice_of_differentiableAt (F : P × ℝ → V) (y : P) (r : ℝ)
    (hF : DifferentiableAt ℝ F (y,r)) :
    deriv (fun t : ℝ => F (y,t)) r = radialFirstDerivative F (y,r) := by
  have hc : HasDerivAt (fun t : ℝ => (y,t)) (0,1) r :=
    (hasDerivAt_const r y).prodMk (hasDerivAt_id r)
  simpa only [Function.comp_def,radialFirstDerivative] using
    (hF.hasFDerivAt.comp_hasDerivAt r hc).deriv


end OAI.AnisotropicCalderon.ConnectionError
