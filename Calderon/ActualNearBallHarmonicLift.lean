import Calderon.LocalSmoothAmbientExtension
import Calderon.ActualPhysicalHarmonicCovariance
/-! Near-ball datum bridge: a local extension and the exact harmonic/value/radial
correspondence. No global smoothness premise is substituted into the target. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix.Norms.Elementwise Topology
namespace OAI.AnisotropicCalderon.ConnectionError
open EnergyBridge MetricVolume MetricOperator

theorem coordinateFluxDivergence_metricDivergenceFlux_congr_of_eventuallyEq
    (g : MatrixField) (u v : R3 → ℝ) (x : R3) (h : u =ᶠ[𝓝 x] v) :
    coordinateFluxDivergence (metricDivergenceFlux g u) x =
      coordinateFluxDivergence (metricDivergenceFlux g v) x := by
  have hFD : fderiv ℝ u =ᶠ[𝓝 x] fderiv ℝ v := h.fderiv
  have hGrad : gradient u =ᶠ[𝓝 x] gradient v := by
    filter_upwards [hFD] with y hy
    apply ext_inner_right ℝ
    intro W
    rw [inner_gradient_left,inner_gradient_left,hy]
  have hFlux : metricDivergenceFlux g u =ᶠ[𝓝 x] metricDivergenceFlux g v :=
    hGrad.mono (fun y hy => congrArg (matrixOperatorMap (principalCoefficient g y)) hy)
  unfold coordinateFluxDivergence
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun y => metricDivergenceFlux g u y i) =ᶠ[𝓝 x]
      (fun y => metricDivergenceFlux g v y i) :=
    hFlux.mono (fun y hy => congrArg (fun V : R3 => V i) hy)
  exact congrArg (fun F : R3 →L[ℝ] ℝ =>
    F (OAI.AnisotropicCalderon.NormalCoordinatesFrame.coordinateVector i)) hi.fderiv_eq

end OAI.AnisotropicCalderon.ConnectionError

namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge MetricVolume MetricOperator ConnectionError SphereHarmonic

variable (g : MatrixField) (hg : IsAdmissibleMetric g) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
include hg hData


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
