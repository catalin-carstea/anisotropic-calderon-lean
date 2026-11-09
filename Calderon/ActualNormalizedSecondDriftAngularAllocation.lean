import Calderon.ActualNormalizedSecondMetricDrift
import Calderon.ActualReferenceDDNormalizedCoefficient

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace OAI.AnisotropicCalderon.ActualNormalizedSecondDriftAngularAllocation
open SphereHarmonic SphereHilbertDecomposition SpectralCoreRegularity SpectralWeightedGraph
  AngularShiftGraph BoundedAngularShift BoundedSpectralMultiplier SmoothSphereFields SmoothAngularApplication
  AmbientAngularShift AmbientReferenceRaising SmoothMetricFrame MovingFrameConnection
   ActualReferenceModelTrace ActualReferenceDecomposition
  ActualReferenceOrdinaryPrincipal ActualReferenceDDNormalizedCoefficient
  ActualNormalizedSecondMetricDrift ReferenceDensityBounds PrincipalCommutator ConformalDepth RadiusProfile
  ActualPhysicalPureAngular HarmonicRaisingModel
  ActualScalarPrincipalAdjoint WeightedBaseSpectral

def normalizedSecondModelDriftField (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  fun x => referenceRadius δ R p L x • ∑ a : Fin 3,
    normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
      referenceModelInputField hF hO hD g1 hg1 L lam δ R p a G hG x

def normalizedSecondWeightedDriftField (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  fun x => referenceRadius δ R p L x • ∑ a : Fin 3,
    normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
      referenceWeightedInputField hO hD g1 hg1 L lam 1 a
        (fun y => Real.log (referenceRadius δ R p L y)) G hG x

def normalizedSecondRaisingDriftField (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  fun x => ∑ a : Fin 3, normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
    ambientRaisingField hF hO hD a G hG x

def normalizedSecondDriftFirstBaseField (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  fun x => referenceRadius δ R p L x • ∑ j : Fin 3,
    normalizedSecondDriftCoordinateJoint g1 g2 L j (lam,x) •
      directionalFDeriv (coordinateDirection j) (ambientSphereL2 G hG) x

def normalizedSecondDriftZeroBaseField (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  fun x => referenceRadius δ R p L x • ∑ a : Fin 3,
    normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
      referenceWeightedZeroBaseField hO hD g1 hg1 L lam δ R p a G hG x

def normalizedSecondWeightedDriftBesselField (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  fun x => referenceRadius δ R p L x • ∑ a : Fin 3,
    normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
      referenceWeightedBesselField hO hD g1 hg1 L lam 1 a
        (fun y => Real.log (referenceRadius δ R p L y)) G hG x

def normalizedSecondRaisingDriftBesselField (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  fun x => ∑ a : Fin 3, normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
    ambientRaisingBesselField hF hO hD a G hG x

def normalizedSecondDriftFirstNormalizedCoefficient (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (L lam δ R : ℝ) (p : ℕ)
    (j : Fin 3) (x : R3) : SphereL2 →L[ℝ] SphereL2 :=
  (referenceRadius δ R p L x * normalizedSecondDriftCoordinateJoint g1 g2 L j (lam,x)) •
    inverseDegreeMultiplier hO hD

def normalizedSecondDriftZeroNormalizedCoefficient (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ) (x : R3) : SphereL2 →L[ℝ] SphereL2 :=
  referenceRadius δ R p L x • ∑ a : Fin 3,
    normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
      (referenceWeightedZeroBaseNormalizedCoefficient hO hD g1 hg1 L lam δ R p a x).comp
        (inverseDegreeMultiplier hO hD)


theorem normalizedSecondWeightedDriftField_ordinary_split (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (x : R3) :
  normalizedSecondWeightedDriftField hO hD g1 g2 hg1 L lam δ R p G hG x = normalizedSecondDriftFirstBaseField hO hD g1 g2 hg1 L lam δ R p G hG x + normalizedSecondDriftZeroBaseField hO hD g1 g2 hg1 L lam δ R p G hG x :=
by
  have hphi (X : R3) : directionalFDeriv X (ambientSphereL2 G hG) x =
      ∑ j : Fin 3, X j • directionalFDeriv (coordinateDirection j) (ambientSphereL2 G hG) x := by
    simpa only [directionalFDeriv] using
      fderiv_apply_eq_coordinate_sum (ambientSphereL2 G hG) x X
  have hbase : (∑ a : Fin 3, normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
      directionalFDeriv (referenceMetricGramFrame g1 L (lam,x) a) (ambientSphereL2 G hG) x) =
      ∑ j : Fin 3, normalizedSecondDriftCoordinateJoint g1 g2 L j (lam,x) •
        directionalFDeriv (coordinateDirection j) (ambientSphereL2 G hG) x := by
    have hterm (a : Fin 3) :
        normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
          directionalFDeriv (referenceMetricGramFrame g1 L (lam,x) a) (ambientSphereL2 G hG) x =
        ∑ j : Fin 3, (normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) *
          referenceMetricGramFrame g1 L (lam,x) a j) •
          directionalFDeriv (coordinateDirection j) (ambientSphereL2 G hG) x := by
      rw [hphi,Finset.smul_sum]
      simp only [smul_smul]
    calc
      _ = ∑ a : Fin 3, ∑ j : Fin 3,
          (normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) *
            referenceMetricGramFrame g1 L (lam,x) a j) •
            directionalFDeriv (coordinateDirection j) (ambientSphereL2 G hG) x :=
        Finset.sum_congr rfl (fun a _ => hterm a)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_smul,normalizedSecondDriftFrame_coordinate_conversion g1 g2 hg1 L lam x j]
  calc
    normalizedSecondWeightedDriftField hO hD g1 g2 hg1 L lam δ R p G hG x =
        referenceRadius δ R p L x •
          ((∑ a : Fin 3, normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
            directionalFDeriv (referenceMetricGramFrame g1 L (lam,x) a) (ambientSphereL2 G hG) x) +
           (∑ a : Fin 3, normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
             referenceWeightedZeroBaseField hO hD g1 hg1 L lam δ R p a G hG x)) := by
      unfold normalizedSecondWeightedDriftField
      simp_rw [referenceWeightedInputField_ordinary_expansion hO hD g1 hg1 L lam δ R p]
      simp only [smul_add,Finset.sum_add_distrib]
    _ = normalizedSecondDriftFirstBaseField hO hD g1 g2 hg1 L lam δ R p G hG x +
        normalizedSecondDriftZeroBaseField hO hD g1 g2 hg1 L lam δ R p G hG x := by
      rw [hbase,smul_add]
      rfl









lemma contDiff_normalizedSecondWeightedDriftField (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (hg2 : IsAdmissibleMetric g2)
    (hδ : 0 < δ) (hR : 0 < R) : ContDiff ℝ ∞ (normalizedSecondWeightedDriftField hO hD g1 g2 hg1 L lam δ R p G hG) :=
by
  have hb (a : Fin 3) : ContDiff ℝ ∞
      (fun x : R3 => normalizedSecondDriftFrameJoint g1 g2 L a (lam,x)) := by
    simpa only [Function.comp_def, Function.id_def] using
      (contDiff_normalizedSecondDriftFrameJoint g1 g2 hg1 hg2 L a).comp
        (contDiff_const.prodMk contDiff_id)
  have hs : ContDiff ℝ ∞ (fun x : R3 => ∑ a : Fin 3,
      normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
        referenceWeightedInputField hO hD g1 hg1 L lam 1 a
          (fun y => Real.log (referenceRadius δ R p L y)) G hG x) :=
    ContDiff.sum (fun a _ => (hb a).smul (contDiff_referenceWeightedInputField hO hD g1 hg1 L lam 1 a
        (fun y => Real.log (referenceRadius δ R p L y))
        (contDiff_log_referenceRadius_profile δ R L p hδ hR) G hG))
  unfold normalizedSecondWeightedDriftField
  exact (contDiff_referenceRadius_actual δ R p L hδ hR).smul hs

lemma normalizedSecondWeightedDriftField_eq_zero_outside (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (K : Set R3) (hK : IsCompact K)
    (hz : ∀ x ∉ K, ∀ theta : UnitSphere, G (x,theta.val)=0) (x : R3) (hx : x ∉ K) :
  normalizedSecondWeightedDriftField hO hD g1 g2 hg1 L lam δ R p G hG x = 0 :=
by
  unfold normalizedSecondWeightedDriftField
  simp_rw [referenceWeightedInputField_eq_zero_outside hO hD g1 hg1 L lam δ R p _ G hG K hK hz x hx]
  simp only [smul_zero, Finset.sum_const_zero]

lemma hasCompactSupport_normalizedSecondWeightedDriftField (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (K : Set R3) (hK : IsCompact K)
    (hz : ∀ x ∉ K, ∀ theta : UnitSphere, G (x,theta.val)=0) :
  HasCompactSupport (normalizedSecondWeightedDriftField hO hD g1 g2 hg1 L lam δ R p G hG) :=
by
  exact HasCompactSupport.intro hK
    (fun x hx => normalizedSecondWeightedDriftField_eq_zero_outside hO hD g1 g2 hg1 L lam δ R p G hG K hK hz x hx)


lemma contDiff_normalizedSecondRaisingDriftField (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (hg2 : IsAdmissibleMetric g2)
    (hδ : 0 < δ) (hR : 0 < R) : ContDiff ℝ ∞ (normalizedSecondRaisingDriftField hF hO hD g1 g2 hg1 L lam δ R p G hG) :=
by
  have hb (a : Fin 3) : ContDiff ℝ ∞
      (fun x : R3 => normalizedSecondDriftFrameJoint g1 g2 L a (lam,x)) := by
    simpa only [Function.comp_def, Function.id_def] using
      (contDiff_normalizedSecondDriftFrameJoint g1 g2 hg1 hg2 L a).comp
        (contDiff_const.prodMk contDiff_id)
  have hs : ContDiff ℝ ∞ (fun x : R3 => ∑ a : Fin 3,
      normalizedSecondDriftFrameJoint g1 g2 L a (lam,x) •
        ambientRaisingField hF hO hD a G hG x) :=
    ContDiff.sum (fun a _ => (hb a).smul (contDiff_ambientRaisingField hF hO hD a G hG))
  unfold normalizedSecondRaisingDriftField
  exact hs

lemma normalizedSecondRaisingDriftField_eq_zero_outside (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (K : Set R3) (hK : IsCompact K)
    (hz : ∀ x ∉ K, ∀ theta : UnitSphere, G (x,theta.val)=0) (x : R3) (hx : x ∉ K) :
  normalizedSecondRaisingDriftField hF hO hD g1 g2 hg1 L lam δ R p G hG x = 0 :=
by
  unfold normalizedSecondRaisingDriftField
  simp_rw [ambientRaisingField_eq_zero hF hO hD _ G hG K hz x hx]
  simp only [smul_zero, Finset.sum_const_zero]

lemma hasCompactSupport_normalizedSecondRaisingDriftField (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (K : Set R3) (hK : IsCompact K)
    (hz : ∀ x ∉ K, ∀ theta : UnitSphere, G (x,theta.val)=0) :
  HasCompactSupport (normalizedSecondRaisingDriftField hF hO hD g1 g2 hg1 L lam δ R p G hG) :=
by
  exact HasCompactSupport.intro hK
    (fun x hx => normalizedSecondRaisingDriftField_eq_zero_outside hF hO hD g1 g2 hg1 L lam δ R p G hG K hK hz x hx)



end OAI.AnisotropicCalderon.ActualNormalizedSecondDriftAngularAllocation
