import Calderon.ActualMixedKernelPhysicalDensityRepresentation

set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology Distributions InnerProductSpace Gradient
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open EnergyBridge ExteriorSource ConnectionError MetricVolume MetricOperator ReferenceWeightedApproximation ConformalDepth


/-- The actual framed endpoint puts the reference origin at the SAME physical center. -/
theorem packetEndpoint_zero_eq_center
    (S : KnownSideSourceData) (L : ℝ) (P : NativeNormalPacket S L)
    (lam : ℝ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (y : R3) (hy : y ∈ P.centers) (r : ℝ) :
    packetEndpoint S L P lam y r 0 = y := by
  unfold packetEndpoint referenceFramedPhysicalEndpoint
  simp only [map_zero,smul_zero]
  exact P.native_data.1.1.1.2.2.2.2.2.2.2.2.1 lam hlam y (P.centers_room y hy).2


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
