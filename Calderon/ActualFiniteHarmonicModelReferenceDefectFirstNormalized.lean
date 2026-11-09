import Calderon.ActualFiniteHarmonicModelDefect
import Calderon.ActualReferenceDDHigherLogFrameJets
import Calderon.ActualReferenceDDHigherCLMProducts

set_option autoImplicit false
noncomputable section
open Set
open scoped InnerProductSpace ContDiff Topology
namespace OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
open SphereHarmonic ActualFiniteHarmonicCore SpectralWeightedGraph
  ActualReferenceDDHigherGeometryJets ActualReferenceDDHigherLogFrameJets
  ActualReferenceDDHigherHCoframeJets
  ActualReferenceDDHigherCLMProducts AmbientReferenceRaising
  ConformalDepth SmoothMetricFrame MovingFrameConnection BoundedAngularShift
  ReferenceWeightedApproximation
variable (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
private abbrev nativeReferenceDefectFirstNormalizedFunction :
    CoeFun (smoothCompactFiniteSphereCore hO hD) (fun _ => R3 → SphereL2) :=
  ⟨fun F => F.val⟩
attribute [local instance] nativeReferenceDefectFirstNormalizedFunction

def nativeReferenceDefectFirstNormalizedCoefficient
    (hF : SphereFischerInner) (g : MatrixField) (L lam δ R : ℝ) (p : ℕ) :
    R3 → SphereL2 →L[ℝ] SphereL2 :=
  fun x => ∑ a : Fin 3,
    referenceFrameDerivative g L lam a
      (fun y => Real.log (referenceRadius δ R p L y)) x •
      normalizedDerivative hF hO hD a

lemma nativeZField_eq_referenceDefectFirstNormalizedCoefficient
    (hF : SphereFischerInner) (g : MatrixField) (hg : IsAdmissibleMetric g)
    (L lam δ R : ℝ) (p : ℕ) (hδ : 0 < δ) (hR : 0 < R)
    (F : smoothCompactFiniteSphereCore hO hD) (x : R3) :
    nativeZField hO hD hF g hg L lam δ R p F x =
      nativeReferenceDefectFirstNormalizedCoefficient hO hD hF g L lam δ R p x
        (coreWeightOperator hO hD (besselWeight 1) F x) := by
  rw [congrFun (nativeZField_eq_coreAction hO hD hF g hg L lam δ R p hδ hR F) x]
  simp only [coreDefectAction, nativeReferenceDefectFirstNormalizedCoefficient,
    LinearMap.sum_apply, Module.End.mul_apply, coreScalar, coreDerivative,
    coreNormalizedDerivative, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_mk, Submodule.coe_sum, Finset.sum_apply]


end OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
