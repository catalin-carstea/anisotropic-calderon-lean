import Calderon.ActualNativeCurrentFrontKernelUniqueness
import Calderon.NativeMixedKernelBoundaryGermDensity
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open EnergyBridge DirichletFamily DirichletFamily.DriftBootstrap SphereHarmonic
  ConnectionError ConformalDepth
attribute [local irreducible] nativeMixedKernelDensityFunctional nativeMixedKernelWronskianFlux
  harmonicSphereSubspace

def RepresentsNativeMixedKernelDensity
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (S : KnownSideSourceData) (L lam delta Rstar bound separation : ℝ) (p : ℕ)
    (cover : NativeNormalCover S L)
    (K : ConstructedMixedKernel S L lam delta Rstar bound separation p cover)
    (Psi : R3 → SphereSobolev (3/2:ℝ)) : Prop :=
  ∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
    ∀ u : SmoothData,
    (∀ z ∈ (ballOpens : Set R3), coordinateFluxDivergence
      (metricDivergenceFlux (fun x => S.g1 (lam • x)) u.1)
        (packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) z) = 0) →
    nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i) lam delta Rstar p Psi u y =
      nativeMixedKernelWronskianFlux S L (cover.packet i) lam K.kernel u.1 y (referenceRadius delta Rstar p L y) y


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
