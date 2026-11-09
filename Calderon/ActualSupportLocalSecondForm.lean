import Calderon.ActualBalancedFirstPrincipalError
import Calderon.ReferenceWeightedApproximation

noncomputable section
open MeasureTheory
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace OAI.AnisotropicCalderon.ActualSupportLocalSecondForm
open SphereHarmonic SpectralCoreRegularity SpectralWeightedGraph AngularShiftGraph
  BalancedAngularShift SmoothMetricFrame
  ReferenceDensityBounds PrincipalCommutator ActualScalarPrincipalAdjoint
  ActualPerturbedDefect PerturbedDensityAdjoint ConformalDepth RadiusProfile
  AmbientAngularShift SmoothSphereFields SmoothAngularApplication SectionFiveErrorForms
  BaseDensityAdjoint WeightedBaseSpectral ActualBalancedFirstPrincipalError

def firstPrincipalContribution (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (L lam δ R : ℝ) (p : ℕ) (h : MatrixField)
    (k i j : Fin 3) (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (x : R3) : ℝ :=
  ⟪directionalFDeriv (coordinateDirection k)
      (fun y => actualPrincipalMatrix g L lam δ R p h y i j) x •
    (-(∑ b, frameEntry g L b k (lam,x) •
      directionalFDeriv (coordinateDirection i) (directionalFDeriv (coordinateDirection j)
        (ambientDerivativeField hF hO hD b G hG)) x)),ambientSphereL2 G hG x⟫_ℝ

lemma directionalDeriv_eq_zero_off_support
    (phi : R3 → SphereL2) (K : Set R3) (hsupp : tsupport phi ⊆ K)
    (v x : R3) (hx : x ∉ K) : directionalDeriv v phi x = 0 := by
  by_contra hn
  have hxderiv : x ∈ tsupport (directionalDeriv v phi) :=
    subset_closure (show x ∈ Function.support (directionalDeriv v phi) from hn)
  exact hx (hsupp ((tsupport_fderiv_apply_subset ℝ v) hxderiv))






end OAI.AnisotropicCalderon.ActualSupportLocalSecondForm
