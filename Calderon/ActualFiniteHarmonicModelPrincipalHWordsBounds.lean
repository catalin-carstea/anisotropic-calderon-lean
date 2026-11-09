import Calderon.ActualFiniteHarmonicModelFirstAngularBounds
import Calderon.ActualFiniteHarmonicCoreLeibniz

set_option autoImplicit false
noncomputable section
open Set
open scoped InnerProductSpace ContDiff Topology Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
open SphereHarmonic ActualFiniteHarmonicCore ActualModelCommutatorWords
  SpectralWeightedGraph ActualScalarPrincipalAdjoint ActualNormalizedSecondModelErrorAssembly
  NormalizedPrincipalMetric NormalizedPrincipalMetricSmooth ReferenceDensityBounds
  ActualNormalizedPrincipalDensityCoefficientJets ActualReferenceDDHigherGeometryJets
  ActualMixedDensityScalarZeroForm CoordinateBootstrapJets PrincipalCommutator ConformalDepth
  SmoothSphereFields SmoothAngularApplication ReferenceWeightedApproximation
variable (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
private abbrev principalHWordFunction :
    CoeFun (smoothCompactFiniteSphereCore hO hD) (fun _ => R3 → SphereL2) :=
  ⟨fun F => F.val⟩
attribute [local instance] principalHWordFunction
lemma nativePrincipalCoefficient_apply_eq_actualPrincipal
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ) (hg2 : IsAdmissibleMetric g2)
    (hδ : 0 < δ) (hR : 0 < R) (i k : Fin 3)
    (F : smoothCompactFiniteSphereCore hO hD) (x : R3) :
    nativePrincipalCoefficient hO hD g1 g2 hg1 L lam δ R p hg2 hδ hR i k F x =
      actualPrincipalMatrix g1 L lam δ R p
        (referenceNormalizedPrincipalDifference g1 g2 L lam) x i k • F x := by
  change (referenceRadius δ R p L x * referenceNormalizedPrincipalMatrix g1 g2 L lam x i k) • F x = _
  rw [actualPrincipalMatrix_normalized_eq]
  rfl


lemma coefficientDerivative_nativePrincipalCoefficient_apply
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ) (hg2 : IsAdmissibleMetric g2)
    (hδ : 0 < δ) (hR : 0 < R) (i k : Fin 3)
    (v : R3) (F : smoothCompactFiniteSphereCore hO hD) (x : R3) :
    coefficientDerivative (coreDirectionalDerivative hO hD v)
      (nativePrincipalCoefficient hO hD g1 g2 hg1 L lam δ R p hg2 hδ hR i k) F x =
      directionalFDeriv v (fun y => actualPrincipalMatrix g1 L lam δ R p
        (referenceNormalizedPrincipalDifference g1 g2 L lam) y i k) x • F x := by
  unfold nativePrincipalCoefficient
  rw [coefficientDerivative_coreScalar]
  change directionalFDeriv v (fun y => referenceRadius δ R p L y *
    referenceNormalizedPrincipalMatrix g1 g2 L lam y i k) x • F x = _
  have he : (fun y => actualPrincipalMatrix g1 L lam δ R p
      (referenceNormalizedPrincipalDifference g1 g2 L lam) y i k) =
      fun y => referenceRadius δ R p L y * referenceNormalizedPrincipalMatrix g1 g2 L lam y i k := by
    funext y
    rw [actualPrincipalMatrix_normalized_eq]
    rfl
  rw [he]



end OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
