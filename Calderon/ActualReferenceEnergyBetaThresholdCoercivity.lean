import Calderon.FiniteProfileNormComparison
import Calderon.AmbientReferenceCoercivity
import Calderon.ActualFiniteHarmonicModelReferenceEnergyRepresentative

-- Exact original mathematical payload: ActualReferenceProjectedEnergies

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff Topology
namespace OAI.AnisotropicCalderon.ActualReferenceProjectedEnergies
open SphereHarmonic SpectralCoreRegularity SmoothSphereFields
  AmbientReferenceRaising HarmonicRaisingModel ReferenceDensityBounds

/-- The raising energy at the output degree corresponding to positive input `m+1`. -/
def referenceProjectedRaisingEnergy (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam : ℝ) (f : R3 → ℝ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (m : ℕ) : ℝ :=
  ∫ x : R3, referenceDensityFamily g L (lam,x) *
    ‖sphereHarmonicCoordinate hO hD ((m+1)+1)
      (referenceAllModeRaising hF hO hD g hg L lam f G hG x)‖^2

/-- The lowering energy retains output degree zero when the input degree is one. -/
def referenceProjectedLoweringEnergy (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam : ℝ) (f : R3 → ℝ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (m : ℕ) : ℝ :=
  ∫ x : R3, referenceDensityFamily g L (lam,x) *
    ‖sphereHarmonicCoordinate hO hD m
      (referenceAllModeLowering hF hO hD g hg L lam f G hG x)‖^2

theorem referenceProjectedRaisingEnergy_eq_harmonic (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam : ℝ) (f : R3 → ℝ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (m : ℕ) :
    referenceProjectedRaisingEnergy hF hO hD g hg L lam f G hG m =
      referenceHarmonicRaisingEnergy hF g L lam m
        (fun y => sphereHarmonicCoordinate hO hD (m+1) (ambientSphereL2 G hG y)) f := by
  unfold referenceProjectedRaisingEnergy referenceHarmonicRaisingEnergy
  simp_rw [referenceAllModeRaising_coordinate hF hO hD g hg L lam f G hG m]

theorem referenceProjectedLoweringEnergy_eq_harmonic (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam : ℝ) (f : R3 → ℝ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (m : ℕ) :
    referenceProjectedLoweringEnergy hF hO hD g hg L lam f G hG m =
      referenceHarmonicLoweringEnergy hF g L lam m
        (fun y => sphereHarmonicCoordinate hO hD (m+1) (ambientSphereL2 G hG y)) f := by
  unfold referenceProjectedLoweringEnergy referenceHarmonicLoweringEnergy
  simp_rw [referenceAllModeLowering_coordinate hF hO hD g hg L lam f G hG m]

end OAI.AnisotropicCalderon.ActualReferenceProjectedEnergies


-- Exact original mathematical payload: ActualReferenceCoercivityBetaThreshold

set_option autoImplicit false
universe u
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology ENNReal
namespace OAI.AnisotropicCalderon.ActualReferenceCoercivityBetaThreshold
open SphereHarmonic SphereHilbertDecomposition SpectralCoreRegularity SpectralWeightedGraph
  AngularShiftGraph BoundedAngularShift BoundedSpectralMultiplier SmoothSphereFields SmoothAngularApplication
  AmbientReferenceRaising SmoothMetricFrame MovingFrameConnection ActualReferenceParallelRaising
  ActualReferenceModelTrace ActualReferenceOrdinaryPrincipal ActualReferenceDDNormalizedCoefficient
  ActualReferenceDDSpectralTransport ActualReferenceDDHigherHCoframeJets
  ActualReferenceDDHigherGeometryJets
  ActualNormalizedSecondMetricDrift ActualNormalizedSecondDriftAngularAllocation
  ActualNormalizedSecondDriftNativeAdjunction ActualNormalizedSecondDriftWeightedCoefficients
  ActualNormalizedSecondDriftDefectWeightedJets ActualNormalizedSecondDriftDefectCoefficients
  ActualScalarPrincipalAdjoint ActualUnboundedFirstPrincipalFormBound ActualSupportLocalSecondForm
  ActualHorizontalNormBridge ReferenceDensityBounds PrincipalCommutator ConformalDepth RadiusProfile
  WeightedBaseSpectral SectionFiveErrorForms ReferenceWeightedApproximation

open FiniteProfileRaisingGain AngularPolynomial WeightedFischerSquare FischerConnectionTransport
  IntegratedFischerIdentities FiniteRaisingEnergy WeightedRaisingBounds ProfileHessianEnergy
  IntegratedProfileConvexity FullCovectorCurvature

open FiniteProfileNormComparison


end OAI.AnisotropicCalderon.ActualReferenceCoercivityBetaThreshold


-- Exact original mathematical payload: ActualReferenceProjectedCoercivityBetaThreshold

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace
namespace OAI.AnisotropicCalderon.ActualReferenceProjectedCoercivityBetaThreshold
open SphereHarmonic SpectralCoreRegularity SmoothSphereFields
  AmbientReferenceRaising HarmonicRaisingModel ReferenceDensityBounds
  CovariantHarmonicEnergy FischerConnectionTransport FiniteProfileNormComparison
  ActualReferenceProjectedEnergies
  ActualHorizontalNormBridge ReferenceWeightedApproximation
  ActualNormalizedSecondDriftNativeAdjunction SmoothMetricFrame RadiusProfile ConformalDepth


end OAI.AnisotropicCalderon.ActualReferenceProjectedCoercivityBetaThreshold


-- Exact original mathematical payload: ActualReferenceAllModeCoercivityBetaThreshold

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace OAI.AnisotropicCalderon.ActualReferenceAllModeCoercivityBetaThreshold
open SphereHarmonic SpectralCoreRegularity SmoothSphereFields
  AmbientReferenceRaising HarmonicRaisingModel ReferenceDensityBounds
  CovariantHarmonicEnergy ActualReferenceProjectedEnergies
   AmbientReferenceCoercivity
  AmbientReferenceProfileEnergy ActualHorizontalNormBridge
  ReferenceWeightedApproximation ActualNormalizedSecondDriftNativeAdjunction
  SmoothMetricFrame RadiusProfile ConformalDepth


end OAI.AnisotropicCalderon.ActualReferenceAllModeCoercivityBetaThreshold


-- Exact original mathematical payload: ActualFiniteHarmonicModelReferenceEnergyBetaThreshold

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology
namespace OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
open SphereHarmonic ActualFiniteHarmonicCore ActualFiniteHarmonicAmbient SpectralWeightedGraph
  SmoothSphereFields AmbientReferenceCoercivity AmbientReferenceProfileEnergy ReferenceDensityBounds
  ReferenceWeightedApproximation ConformalDepth
variable (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
private abbrev energyThresholdFunction :
    CoeFun (smoothCompactFiniteSphereCore hO hD) (fun _ => R3 → SphereL2) := ⟨fun F => F.val⟩
attribute [local instance] energyThresholdFunction


end OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
