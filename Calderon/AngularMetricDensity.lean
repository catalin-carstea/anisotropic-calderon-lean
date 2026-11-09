import Calderon.AngularEuclideanDensity
import Calderon.MetricOperator
import Calderon.MetricSmooth

set_option maxSynthPendingDepth 10
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace Gradient
namespace OAI.AnisotropicCalderon.AngularPolynomial

/-- Actual quadratic form of a variable real continuous linear operator. -/
def coefficientQuadratic (C : R3 → R3 →L[ℝ] R3) (x V : R3) : ℝ :=
  ⟪C x V, V⟫_ℝ




/-- The actual inverse endomorphism of the frozen metric. -/
def inverseMetricOperator (g : MatrixField) : R3 → R3 →L[ℝ] R3 :=
  ConnectionError.inverseMetricField (MetricOperator.metricOperatorField g)

lemma contDiff_inverseMetricOperator (g : MatrixField) (hg : IsAdmissibleMetric g) :
    ContDiff ℝ ∞ (inverseMetricOperator g) :=
  ConnectionError.contDiff_inverseMetricField _ (MetricOperator.contDiff_metricOperatorField g hg)
    (MetricOperator.isUnit_metricOperatorField g hg)

lemma inverseMetricOperator_symmetric (g : MatrixField) (hg : IsAdmissibleMetric g)
    (x V W : R3) : ⟪inverseMetricOperator g x V, W⟫_ℝ =
      ⟪inverseMetricOperator g x W, V⟫_ℝ := by
  have h := MetricOperator.metricOperatorField_symmetric g hg x
    (inverseMetricOperator g x V) (inverseMetricOperator g x W)
  change ⟪MetricOperator.metricOperatorField g x
    (ConnectionError.inverseMetricField (MetricOperator.metricOperatorField g) x V),
    inverseMetricOperator g x W⟫_ℝ =
    ⟪MetricOperator.metricOperatorField g x
      (ConnectionError.inverseMetricField (MetricOperator.metricOperatorField g) x W),
      inverseMetricOperator g x V⟫_ℝ at h
  rw [ConnectionError.metric_apply_inverseMetricField _
    (MetricOperator.isUnit_metricOperatorField g hg),
    ConnectionError.metric_apply_inverseMetricField _
      (MetricOperator.isUnit_metricOperatorField g hg)] at h
  simpa only [real_inner_comm] using h.symm

lemma inverseMetricOperator_eq_matrix_inverse (g : MatrixField) (hg : IsAdmissibleMetric g)
    (x : R3) : inverseMetricOperator g x = MetricOperator.matrixOperatorMap ((g x)⁻¹) :=
  MetricOperator.inverseMetricField_eq_matrix_inverse g hg x

lemma coefficientQuadratic_inverseMetricOperator (g : MatrixField)
    (hg : IsAdmissibleMetric g) (x V : R3) :
    coefficientQuadratic (inverseMetricOperator g) x V =
      TauCeti.PDE.matrixBilinearForm ((g x)⁻¹) V V := by
  unfold coefficientQuadratic
  rw [inverseMetricOperator_eq_matrix_inverse g hg]
  change ⟪(g x)⁻¹.toEuclideanLin V, V⟫_ℝ = _
  rw [TauCeti.PDE.matrixBilinearForm_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rfl

lemma coefficientQuadratic_inverseMetricOperator_nonneg (g : MatrixField)
    (hg : IsAdmissibleMetric g) (x V : R3) :
    0 ≤ coefficientQuadratic (inverseMetricOperator g) x V := by
  rw [coefficientQuadratic_inverseMetricOperator g hg, TauCeti.PDE.matrixBilinearForm_apply]
  exact (hg.posDef x).inv.posSemidef.dotProduct_mulVec_nonneg (V : Fin 3 → ℝ)




end OAI.AnisotropicCalderon.AngularPolynomial
#print axioms OAI.AnisotropicCalderon.AngularPolynomial.inverseMetricOperator_symmetric
