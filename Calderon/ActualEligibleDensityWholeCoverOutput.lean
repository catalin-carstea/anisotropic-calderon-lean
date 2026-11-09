import Calderon.ActualAnyEligiblePsiFiveHalf
import Calderon.ActualAnyEligiblePsiMeanZero
import Calderon.ActualPacketPhysicalOperatorCoherence
import Calderon.ActualSameCutoffNormalizedFiniteCore
import Calderon.ActualSameRoomFiniteDensityGraph
import Calderon.ActualSameSourcePhysicalHalfGraph
import Calderon.ActualNativeCutoffHalfLift
import Calderon.ActualNormalizedCutoffOperatorDictionary
import Calderon.SphereSobolevHalfWeightedGraphLowering
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open EnergyBridge DirichletFamily DirichletFamily.DriftBootstrap SphereHarmonic
  ConformalDepth ActualScalarPrincipalAdjoint ActualFiniteHarmonicCore WeightedBaseSpectral
attribute [local irreducible] sphereSobolevInclusionL referencePhysicalDensityOperator harmonicSphereSubspace
  nativeNormalizedCutoffPhysicalOperator nativePacketPhysicalDensityOperator sphereSobolevConstantOne

theorem nativePacketPhysicalDensityOperator_normalized_source
    (hcalc:FixedSobolevCalculus) (hF:SphereFischerInner) (hO:OrthogonalSphereHarmonics)
    (hD:DenseSphereHarmonics) (tau0:UnitBallValueTrace) (S:KnownSideSourceData) (L:ℝ)
    (cover:NativeNormalCover S L) (chi:R3→ℝ) (lambda delta Rstar:ℝ) (p:ℕ)
    (Psi:R3→SphereSobolev (3/2:ℝ)) (i:Fin cover.count) (y:R3):
    nativePacketPhysicalDensityOperator hcalc hF hO hD tau0 S L cover lambda delta Rstar p
      (normalizedThreeHalfSourceField chi Psi) i y=
      nativeNormalizedCutoffPhysicalOperator hcalc hF hO hD tau0 S L cover chi lambda delta Rstar p Psi i y := by
  unfold nativePacketPhysicalDensityOperator
  exact (nativeNormalizedCutoffPhysicalOperator_eq_original_normalizedSource
    hcalc hF hO hD tau0 S L cover chi lambda delta Rstar p Psi i y).symm


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
