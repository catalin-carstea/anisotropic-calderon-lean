import Calderon.GeodesicFlow
import TauCeti.Analysis.ODE.InitialCondition
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped ContDiff Topology NNReal
namespace OAI.AnisotropicCalderon.ConnectionError

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem contDiff_infty_globalSolution (v : E → E) {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p : E × ℝ => ODE.globalSolution v hv p.1 p.2) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro n _
  exact (ODE.contDiff_globalSolution n v hv (hvs.of_le (by simp))).of_le
    (by exact_mod_cast Nat.le_succ n)

theorem globalSolution_stationary (v : E → E) {K : ℝ≥0}
    (hv : LipschitzWith K v) (a : E) (ha : v a = 0) (t : ℝ) :
    ODE.globalSolution v hv a t = a := by
  have hc : (fun _ : ℝ => a) = ODE.globalSolution v hv a := by
    apply ODE.eq_globalSolution
    intro s
    simpa only [ha] using
      (show HasDerivAt (fun _ : ℝ => a) 0 s from hasDerivAt_const _ _)
  exact (congrFun hc t).symm

end Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

theorem geodesicPhaseField_zero_velocity (Q M : E → E →L[ℝ] E) (y : E) :
    geodesicPhaseField Q M (y,0) = 0 := by
  simp [geodesicPhaseField]

variable [FiniteDimensional ℝ E]


end OAI.AnisotropicCalderon.ConnectionError
