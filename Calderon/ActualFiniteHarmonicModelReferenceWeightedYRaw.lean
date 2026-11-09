import Calderon.ActualFiniteHarmonicModelReferenceWeightedFirstRotation
import Calderon.ActualFiniteHarmonicModelReferenceWeights

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ContDiff Topology Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
open SphereHarmonic ActualFiniteHarmonicCore SpectralWeightedGraph BoundedAngularShift
  ActualReferenceDDNormalizedCoefficient AmbientReferenceRaising PrincipalCommutator
  ReferenceDensityBounds NaturalAngularAdjoint ConformalDepth
variable (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
private abbrev nativeReferenceWeightedYFunction :
    CoeFun (smoothCompactFiniteSphereCore hO hD) (fun _ => R3 → SphereL2) :=
  ⟨fun F => F.val⟩
attribute [local instance] nativeReferenceWeightedYFunction

def nativeReferenceWeightedAdjointDerivativeRawAction
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam δ R : ℝ) (p : ℕ)
    (h : MatrixField) (hh : ContDiff ℝ ∞ h) (hδ : 0 < δ) (hR : 0 < R) :
    Module.End ℝ (smoothCompactFiniteSphereCore hO hD) := by
  let mu := fun y : R3 => referenceDensityFamily g L (lam,y)
  have hmu : ContDiff ℝ ∞ mu :=
    (contDiff_referenceDensityFamily g hg L).comp (contDiff_const.prodMk contDiff_id)
  have hmui : ContDiff ℝ ∞ (fun y : R3 => (mu y)⁻¹) :=
    (contDiff_referenceDensityFamily_inv g hg L).comp (contDiff_const.prodMk contDiff_id)
  let sigma (j : Fin 3) := nativeReferenceWeightedFirstScalarCoefficient g L lam δ R p h j
  let d (j : Fin 3) := nativeReferenceWeightedFirstDegreeCoefficient g L lam δ R p h j
  let tau (j s t : Fin 3) := nativeReferenceWeightedFirstRotationCoefficient g L lam δ R p h j s t
  have hsigma (j : Fin 3) : ContDiff ℝ ∞ (sigma j) :=
    contDiff_nativeReferenceWeightedFirstScalarCoefficient g hg L lam δ R p h hh hδ hR j
  have hd (j : Fin 3) : ContDiff ℝ ∞ (d j) :=
    contDiff_nativeReferenceWeightedFirstDegreeCoefficient g hg L lam δ R p h hh hδ hR j
  have htau (j s t : Fin 3) : ContDiff ℝ ∞ (tau j s t) :=
    contDiff_nativeReferenceWeightedFirstRotationCoefficient g hg L lam δ R p h hh hδ hR j s t
  exact (-1 : ℝ) • (coreScalar hO hD (fun y => (mu y)⁻¹) hmui *
    (∑ j : Fin 3, (
      coreScalar hO hD
        (directionalFDeriv (coordinateDirection j) (fun y => mu y*sigma j y))
        (contDiff_directionalFDeriv (coordinateDirection j) _ (hmu.mul (hsigma j))) +
      coreScalar hO hD
        (directionalFDeriv (coordinateDirection j) (fun y => mu y*d j y))
        (contDiff_directionalFDeriv (coordinateDirection j) _ (hmu.mul (hd j))) * coreDegree hO hD -
      (∑ s : Fin 3, ∑ t : Fin 3,
        coreScalar hO hD
          (directionalFDeriv (coordinateDirection j) (fun y => mu y*tau j s t y))
          (contDiff_directionalFDeriv (coordinateDirection j) _ (hmu.mul (htau j s t))) *
          coreRotation hO hD s t))))



end OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
