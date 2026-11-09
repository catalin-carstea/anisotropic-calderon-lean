import Calderon.ActualReferenceParallelRaising
import Calderon.ActualPhysicalMixedReferenceCancellation

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology ENNReal
namespace OAI.AnisotropicCalderon.ActualReferenceModelTrace
open SphereHarmonic SphereHilbertDecomposition SpectralCoreRegularity SpectralWeightedGraph
  AngularShiftGraph BoundedAngularShift SmoothSphereFields SmoothAngularApplication
  SmoothAmbientAngularCasimir AmbientAngularShift SmoothMetricFrame MovingFrameConnection
  AmbientReferenceRaising AmbientReferenceCovariantCore ActualReferenceParallelRaising
   ActualPhysicalPureAngular ActualPhysicalPureReferenceCancellation
  ActualPhysicalMixedReferenceCancellation ActualPhysicalMixedNative ActualPhysicalMixedFirst
  ActualPhysicalMixedProfile ActualPhysicalMixedConnection ActualHorizontalNormBridge
  ActualNormalizedSphereRotation ActualUnboundedFirstPrincipalFormBound
  ReferenceDensityBounds PrincipalCommutator ConformalDepth RadiusProfile ActualScalarPrincipalAdjoint

/- Genuine native E/F-free, drift-free ordered reference model trace.
   Raw raising/connection/degree domains and covector Γ index are retained.
   This is not identified with fullphysicalP/U/J/E/F/H. -/


def referenceModelInputField
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam δ R : ℝ) (p : ℕ)
    (a : Fin 3)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  fun x => referenceWeightedInputField hO hD g hg L lam 1 a
    (fun y => Real.log (referenceRadius δ R p L y)) G hG x +
      ((referenceRadius δ R p L x)⁻¹ • ambientRaisingField hF hO hD a G hG x)

def referenceModelBesselField
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam δ R : ℝ) (p : ℕ)
    (a : Fin 3)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  fun x => referenceWeightedBesselField hO hD g hg L lam 1 a
    (fun y => Real.log (referenceRadius δ R p L y)) G hG x +
      (referenceRadius δ R p L x)⁻¹ • ambientRaisingBesselField hF hO hD a G hG x


def referenceWeightedCovectorSecondField
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam δ R : ℝ) (p : ℕ)
    (a b : Fin 3)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (x : R3) : SphereL2 :=
  directionalFDeriv (referenceMetricGramFrame g L (lam,x) a)
    (referenceWeightedInputField hO hD g hg L lam 1 b
      (fun y => Real.log (referenceRadius δ R p L y)) G hG) x +
    normalizedReferenceAngularConnection hO hD g L lam x (referenceMetricGramFrame g L (lam,x) a)
      (referenceWeightedBesselField hO hD g hg L lam 1 b
        (fun y => Real.log (referenceRadius δ R p L y)) G hG x) -
    ∑ c : Fin 3, referenceFrameConnectionCoefficient g L lam x (referenceMetricGramFrame g L (lam,x) a) c b •
      referenceWeightedInputField hO hD g hg L lam 1 c
        (fun y => Real.log (referenceRadius δ R p L y)) G hG x +
    referenceFrameDerivative g L lam a (fun y => Real.log (referenceRadius δ R p L y)) x •
      (referenceWeightedBesselField hO hD g hg L lam 1 b
        (fun y => Real.log (referenceRadius δ R p L y)) G hG x -
        referenceWeightedInputField hO hD g hg L lam 1 b
          (fun y => Real.log (referenceRadius δ R p L y)) G hG x)

def referenceModelCovectorSecondField
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam δ R : ℝ) (p : ℕ)
    (a b : Fin 3)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (x : R3) : SphereL2 :=
  directionalFDeriv (referenceMetricGramFrame g L (lam,x) a)
    (referenceModelInputField hF hO hD g hg L lam δ R p b G hG) x +
    normalizedReferenceAngularConnection hO hD g L lam x (referenceMetricGramFrame g L (lam,x) a)
      (referenceModelBesselField hF hO hD g hg L lam δ R p b G hG x) -
    ∑ c : Fin 3, referenceFrameConnectionCoefficient g L lam x (referenceMetricGramFrame g L (lam,x) a) c b •
      referenceModelInputField hF hO hD g hg L lam δ R p c G hG x +
    referenceFrameDerivative g L lam a (fun y => Real.log (referenceRadius δ R p L y)) x •
      (referenceModelBesselField hF hO hD g hg L lam δ R p b G hG x -
        referenceModelInputField hF hO hD g hg L lam δ R p b G hG x)



def referenceModelTrace
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam δ R : ℝ) (p : ℕ)
    (h : MatrixField)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (x : R3) : SphereL2 :=
  referenceRadius δ R p L x • ∑ a : Fin 3, ∑ b : Fin 3,
    physicalMixedQFrameCoefficient g L lam h a b x •
      (referenceModelCovectorSecondField hF hO hD g hg L lam δ R p a b G hG x +
        (referenceRadius δ R p L x)⁻¹ • normalizedRaising hF hO hD a
          (referenceModelBesselField hF hO hD g hg L lam δ R p b G hG x))

def referenceWeightedCovectorTrace
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam δ R : ℝ) (p : ℕ)
    (h : MatrixField)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (x : R3) : SphereL2 :=
  referenceRadius δ R p L x • ∑ a : Fin 3, ∑ b : Fin 3,
    physicalMixedQFrameCoefficient g L lam h a b x •
      referenceWeightedCovectorSecondField hO hD g hg L lam δ R p a b G hG x



lemma contDiff_normalizedReferenceAngularConnection_frame
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam : ℝ) (a : Fin 3) :
    ContDiff ℝ ∞ (fun x => normalizedReferenceAngularConnection hO hD g L lam x
      (referenceMetricGramFrame g L (lam,x) a)) := by
  unfold normalizedReferenceAngularConnection
  exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (contDiff_referenceFrameConnectionCoefficient_field g hg L lam _
      (contDiff_referenceMetricGramFrame_slice g hg L lam a) i j).smul contDiff_const).const_smul (1/2 : ℝ)



lemma referenceWeightedInputField_eq_zero_outside
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam δ R : ℝ) (p : ℕ)
    (a : Fin 3)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G)
    (K : Set R3) (hK : IsCompact K) (hz : ∀ x ∉ K, ∀ theta : UnitSphere, G (x,theta.val)=0)
    (x : R3) (hx : x ∉ K) :
    referenceWeightedInputField hO hD g hg L lam 1 a
      (fun y => Real.log (referenceRadius δ R p L y)) G hG x = 0 := by
  have he := (inverseDegreeMultiplier_of_besselGraph hO hD _ _
    (referenceWeightedBesselField_graph hO hD g hg L lam 1 a
      (fun y => Real.log (referenceRadius δ R p L y)) G hG x)).symm
  rw [he,referenceWeightedBesselField_eq_zero hO hD g hg L lam 1 a
    (fun y => Real.log (referenceRadius δ R p L y)) G hG K hK hz x hx,map_zero]




end OAI.AnisotropicCalderon.ActualReferenceModelTrace
