import Calderon.SectionFiveErrorForms

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace OAI.AnisotropicCalderon.SectionFiveErrorForms
open SphereHarmonic SphereHilbertDecomposition SpectralCoreRegularity
  SpectralWeightedGraph BoundedSpectralMultiplier WeightedBaseSpectral

lemma norm_sq_le_sum {ι : Type*} [Fintype ι] (U : ι → SphereL2) (i : ι) :
    ‖U i‖^2 ≤ ∑ j, ‖U j‖^2 := by
  classical
  exact Finset.single_le_sum (f := fun j : ι => (‖U j‖ : ℝ)^2)
    (fun j _ => sq_nonneg (‖U j‖ : ℝ)) (Finset.mem_univ i)

lemma norm_mul_norm_le_sum {ι : Type*} [Fintype ι] (U : ι → SphereL2) (i j : ι) :
    ‖U i‖ * ‖U j‖ ≤ ∑ k, ‖U k‖^2 := by
  have hi := norm_sq_le_sum U i
  have hj := norm_sq_le_sum U j
  nlinarith [sq_nonneg (‖U i‖-‖U j‖)]

lemma weighted_gradient_square_le_sourceNormSquareIntegrand
    {ι : Type*} [Fintype ι] (beta : ℝ) (hbeta : 0 ≤ beta)
    (G0 : ι → SphereL2) (U1 : SphereL2) (Ghalf : ι → SphereL2) (Uthree : SphereL2) :
    beta⁻¹ * (∑ i, ‖Ghalf i‖^2) ≤ sourceNormSquareIntegrand beta G0 U1 Ghalf Uthree := by
  have h := angular_error_terms_le_sourceNormSquareIntegrand beta G0 U1 Ghalf Uthree
  have hz := mul_nonneg hbeta (sq_nonneg ‖Uthree‖)
  linarith

lemma weighted_value_square_le_sourceNormSquareIntegrand
    {ι : Type*} [Fintype ι] (beta : ℝ) (hbeta : 0 ≤ beta)
    (G0 : ι → SphereL2) (U1 : SphereL2) (Ghalf : ι → SphereL2) (Uthree : SphereL2) :
    beta * ‖Uthree‖^2 ≤ sourceNormSquareIntegrand beta G0 U1 Ghalf Uthree := by
  have h := angular_error_terms_le_sourceNormSquareIntegrand beta G0 U1 Ghalf Uthree
  have hz : 0 ≤ beta⁻¹ * (∑ i, ‖Ghalf i‖^2) := by positivity
  linarith






end OAI.AnisotropicCalderon.SectionFiveErrorForms
