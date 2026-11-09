import Calderon.MixedKernelConstruction.MixedKernelCurrentCrossSeries
import Calderon.MixedKernelConstruction.MixedKernelLocalProductPhases
import Calderon.MixedKernelConstruction.MixedKernelPrescribedPhaseArms
import Calderon.MixedKernelConstruction.MixedKernelCurrentCrossGeometry
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
attribute [local instance] Classical.propDecidable
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology ENNReal Matrix.Norms.Elementwise
open EnergyBridge DirichletFamily DirichletFamily.DriftBootstrap
open ExteriorSource ConnectionError MetricOperator MetricVolume
open ActualNormalizedSecondMetricDrift NormalizedPrincipalMetric
open CoordinateBootstrapJets ActualHigherRadiusProfile ConformalDepth ReferenceWeightedApproximation
open Geometry

/-- Actual common-room geometry on the CURRENT positive side, with both source centers and
compact data buffers. No original-known-side membership is postulated. -/
def CurrentNativePairFacts (U : Set (R3 × R3)) (rho : R3 × R3 → ℝ) (p1 p2 : R3)
    (D1 O1 T D2 O2 S2 : Set R3) (K1i K2i γ1 γ2 : ℝ) : Prop :=
  IsOpen D1 ∧ IsConnected D1 ∧ IsOpen O1 ∧ p1 ∈ O1 ∧ O1 ⊆ D1 ∧
  IsOpen T ∧ T.Nonempty ∧ T ⊆ D1 ∧
  IsOpen D2 ∧ IsConnected D2 ∧ IsOpen O2 ∧ p2 ∈ O2 ∧ O2 ⊆ D2 ∧
  IsOpen S2 ∧ S2.Nonempty ∧ S2 ⊆ D2 ∧
  0 < K1i ∧ 0 < K2i ∧ 1 / 2 < γ1 ∧ γ1 < 1 ∧ 1 / 2 < γ2 ∧ γ2 < 1 ∧
  ∃ (K1 KT J2 JS : Set R3) (η : ℝ),
    IsCompact K1 ∧ IsCompact KT ∧ IsCompact J2 ∧ IsCompact JS ∧
    D1 ⊆ K1 ∧ T ⊆ KT ∧ KT ⊆ D1 ∧ D2 ⊆ J2 ∧ S2 ⊆ JS ∧ JS ⊆ D2 ∧
    K1 ×ˢ J2 ⊆ U ∧ 0 < η ∧ ∀ z ∈ K1 ×ˢ JS ∪ KT ×ˢ J2, η ≤ rho z


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
end
