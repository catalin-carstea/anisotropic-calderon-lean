import Calderon.ActualSupportLocalSecondForm

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace OAI.AnisotropicCalderon.ActualUnboundedFirstPrincipalFormBound
open SphereHarmonic SpectralCoreRegularity SpectralWeightedGraph AngularShiftGraph
  ReferenceDensityBounds PrincipalCommutator ScalarBaseAdjoint NaturalAngularAdjoint
  ActualScalarPrincipalAdjoint ActualBalancedFirstPrincipalError ActualSupportLocalSecondForm
   AmbientAngularShift SmoothSphereFields
  SmoothAngularApplication BaseDensityAdjoint SectionFiveErrorForms
  PerturbedDensityAdjoint ConformalDepth RadiusProfile



lemma integrable_density_pair_of_contDiff (g : MatrixField) (hg : IsAdmissibleMetric g)
    (L lam : ℝ) (u w : R3 → SphereL2) (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    Integrable (fun x => referenceDensityFamily g L (lam,x) * ⟪u x,w x⟫_ℝ) := by
  have hm : ContDiff ℝ ∞ (fun x : R3 => referenceDensityFamily g L (lam,x)) :=
    (contDiff_referenceDensityFamily g hg L).comp (contDiff_const.prodMk contDiff_id)
  have hi := compact_inner_integrable
    (fun x => referenceDensityFamily g L (lam,x) • u x) w
    (hm.smul hu).continuous hw.continuous hc
  simpa only [real_inner_smul_left] using hi

lemma contDiff_firstPrincipalVector (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam δ R : ℝ) (p : ℕ)
    (h : MatrixField) (hδ : 0 < δ) (hR : 0 < R)
    (hh : ∀ i j, ContDiff ℝ ∞ (fun y => h y i j))
    (k i j : Fin 3) (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x => directionalFDeriv (coordinateDirection k)
      (fun y => actualPrincipalMatrix g L lam δ R p h y i j) x •
      (-(∑ b, frameEntry g L b k (lam,x) •
        directionalFDeriv (coordinateDirection i) (directionalFDeriv (coordinateDirection j)
          (ambientDerivativeField hF hO hD b G hG)) x))) := by
  have ha := OAI.AnisotropicCalderon.ActualPerturbedDefect.contDiff_actualPrincipalMatrix_entry g hg L lam δ R p h hδ hR hh i j
  apply (contDiff_directionalFDeriv (coordinateDirection k) _ ha).smul
  apply ContDiff.neg
  apply ContDiff.sum
  intro b _
  exact ((contDiff_frameEntry g hg L b k).comp (contDiff_const.prodMk contDiff_id)).smul
    (contDiff_directionalFDeriv (coordinateDirection i) _
      (contDiff_directionalFDeriv (coordinateDirection j) _
        (contDiff_ambientDerivativeField hF hO hD b G hG)))





end OAI.AnisotropicCalderon.ActualUnboundedFirstPrincipalFormBound
