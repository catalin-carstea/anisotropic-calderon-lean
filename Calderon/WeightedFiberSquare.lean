import Calderon.WeightedFischerSquare
import Calderon.AllDegreeCovectorTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open MeasureTheory MvPolynomial
open scoped ContDiff InnerProductSpace Gradient Topology
namespace OAI.AnisotropicCalderon.WeightedFiberSquare
open RadiusProfile ConformalDepth AngularPolynomial SphereHarmonic
  MovingFrameConnection FischerConnectionTransport FischerDensityIntegration
  WeightedFischerSquare AllDegreeCovectorTransport
  SmoothMetricFrame ReferenceDensityBounds

attribute [local irreducible] referenceMetricGramFrame referenceConnectionFamily
  MetricOperator.metricOperatorField referenceMetric dilatedMetric

variable {ι : Type*} [Fintype ι]

lemma referenceWeightedPolynomialDerivative_harmonicHomogeneous_all
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L lam : ℝ) (m : ℕ)
    (b : ι → MvPolynomial (Fin 3) ℝ) (hb : ∀ j, b j ∈ harmonicHomogeneous m)
    (c : R3 → ι → ℝ) (f : R3 → ℝ) (k s : ℝ) (x V : R3) :
    referenceWeightedPolynomialDerivative g L lam b c f k s x V ∈ harmonicHomogeneous m := by
  apply (harmonicHomogeneous m).add_mem
  · simpa only [smul_eq_C_mul] using (harmonicHomogeneous m).smul_mem s
      (referenceCovariantPolynomialDerivative_harmonicHomogeneous_all g hg L lam m b hb c x V)
  · simpa only [smul_eq_C_mul] using (harmonicHomogeneous m).smul_mem
      (k*fderiv ℝ f x V) (finitePolynomialField_harmonicHomogeneous m b hb c x)


end OAI.AnisotropicCalderon.WeightedFiberSquare
