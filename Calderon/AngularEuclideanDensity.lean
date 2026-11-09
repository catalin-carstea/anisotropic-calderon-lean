import Calderon.SmoothSobolevBridge
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory
open scoped InnerProductSpace Gradient ContDiff
namespace OAI.AnisotropicCalderon.AngularPolynomial

lemma directional_fderiv_continuous (u : R3 → ℝ) (hu : ContDiff ℝ ∞ u) (v : R3) :
    Continuous (fun x => fderiv ℝ u x v) := by
  simpa only [inner_gradient_left] using
    ((hu.gradient_right (m := 0) (by simp)).continuous.inner continuous_const :
      Continuous (fun x => ⟪gradient u x, v⟫_ℝ))

lemma compact_scalar_product_integrable (f u v : R3 → ℝ)
    (hf : Continuous f) (hu : Continuous u) (hv : Continuous v)
    (hc : HasCompactSupport u) : Integrable (fun x => f x * (u x * v x)) :=
  (hf.mul (hu.mul hv)).integrable_of_hasCompactSupport (hc.mul_right.mul_left)

lemma compact_directional_cross_term (u a : R3 → ℝ) (hu : ContDiff ℝ ∞ u)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport u) (v : R3) :
    (∫ x : R3, a x * (2 * u x * fderiv ℝ u x v)) =
      -(∫ x : R3, fderiv ℝ a x v * u x ^ 2) := by
  have hu' : Differentiable ℝ u := hu.differentiable (by simp)
  have ha' : Differentiable ℝ a := ha.differentiable (by simp)
  have hd : ∀ x : R3, fderiv ℝ (fun y => u y * u y) x v =
      2 * u x * fderiv ℝ u x v := by
    intro x
    rw [fderiv_fun_mul (hu' x) (hu' x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have h0 := compact_scalar_product_integrable a u u ha.continuous hu.continuous hu.continuous hc
  have h1 := compact_scalar_product_integrable (fun x => fderiv ℝ a x v) u u
    (directional_fderiv_continuous a ha v) hu.continuous hu.continuous hc
  have h2 : Integrable (fun x : R3 => a x * fderiv ℝ (fun y => u y * u y) x v) := by
    simp only [hd]
    convert compact_scalar_product_integrable a u (fun x => 2 * fderiv ℝ u x v)
      ha.continuous hu.continuous
      (continuous_const.mul (directional_fderiv_continuous u hu v)) hc using 1
    funext x
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure R3)) (f := a) (g := fun x => u x * u x) (v := v)
    h1 h2 h0 (fun x _ => ha' x) (fun x _ => (hu' x).mul (hu' x))
  simpa only [hd, pow_two] using h

/-- Divergence of the actual density times the vector field, in a constant orthonormal basis. -/
def densityWeightedDivergence {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ R3)
    (rho : R3 → ℝ) (A : R3 → R3) (x : R3) : ℝ :=
  ∑ i, fderiv ℝ (fun y => rho y * ⟪A y, b i⟫_ℝ) x (b i)



end OAI.AnisotropicCalderon.AngularPolynomial
#print axioms OAI.AnisotropicCalderon.AngularPolynomial.compact_directional_cross_term
