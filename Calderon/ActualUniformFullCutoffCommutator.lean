import Calderon.ActualEligibleDensityRepresentationTransport
import Calderon.ActualNativeReachedSeedAgreement
import Calderon.ActualRadiusBootstrapSmallJets
import Calderon.ActualUniformAnnularEndpointSeparation
import Calderon.ActualUniformEligibleAnnularSeedJets
import Calderon.ActualUniformKernelDensityJetBudget
import Calderon.ActualUniformSmoothFixedSeparationKernel
import Calderon.ActualCenteredNativeCover
import Calderon.ActualUniformScalarCutoffCommutator
import Calderon.ActualEligibleKnownSideFirstJetUniform
import Calderon.ActualCutoffCommutatorSourceRoom
import Calderon.ActualSphereSobolevConstantOne
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open EnergyBridge DirichletFamily DirichletFamily.DriftBootstrap SphereHarmonic
open ConnectionError ConformalDepth ReferenceWeightedApproximation ActualScalarPrincipalAdjoint
attribute [local irreducible] referenceDensityScalarCutoffCommutator sphereSobolevConstantOne

def nativeDensityCutoffCommutator
    (hcalc:FixedSobolevCalculus) (hF:SphereFischerInner) (hO:OrthogonalSphereHarmonics)
    (hD:DenseSphereHarmonics) (tau0:UnitBallValueTrace) (S:KnownSideSourceData) (L:ℝ)
    (cover:NativeNormalCover S L) (chi:R3→ℝ) (lambda delta Rstar:ℝ) (p:ℕ)
    (Psi:R3→SphereSobolev (3/2:ℝ)) (i:Fin cover.count) (y:R3):SphereSobolev (1/2:ℝ) :=
  let P:=cover.packet i
  referenceDensityScalarCutoffCommutator S.g1 L P.y0 P.Phi P.B P.epsGeo P.Cgeo P.rho
    P.H P.a P.w P.native_data S.g1_admissible hcalc hF hO hD tau0 S.g2 lambda
    (referenceRadius delta Rstar p L) chi (fun z => Psi z-sphereSobolevConstantOne (3/2:ℝ)) y


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
