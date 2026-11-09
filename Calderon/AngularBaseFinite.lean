import Calderon.AngularCoefficient
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace OAI.AnisotropicCalderon.AngularPolynomial
open MeasureTheory
open scoped BigOperators


def finiteWeightedSquare {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (u : ι → ℝ → ℝ) (x : ℝ) : ℝ := ∑ i ∈ s, w i * u i x ^ 2


def finiteCoefficientPolynomial {σ : Type*} (s : Finset (σ →₀ ℕ))
    (u : (σ →₀ ℕ) → ℝ → ℝ) (x : ℝ) : MvPolynomial σ ℝ :=
  ∑ α ∈ s, MvPolynomial.monomial α (u α x)

lemma coeff_finiteCoefficientPolynomial {σ : Type*} (s : Finset (σ →₀ ℕ))
    (u : (σ →₀ ℕ) → ℝ → ℝ) (x : ℝ) (α : σ →₀ ℕ) (hα : α ∈ s) :
    (finiteCoefficientPolynomial s u x).coeff α = u α x := by
  classical
  simp [finiteCoefficientPolynomial, MvPolynomial.coeff_monomial, hα]


lemma fischerInner_finset_sum_left {σ ι : Type*} [Fintype σ]
    (s : Finset ι) (p : ι → MvPolynomial σ ℝ) (q : MvPolynomial σ ℝ) :
    fischerInner (∑ i ∈ s, p i) q = ∑ i ∈ s, fischerInner (p i) q := by
  rw [fischerInner_symm, fischerInner_sum_right]
  apply Finset.sum_congr rfl
  intro i hi
  exact fischerInner_symm _ _

lemma fischerInner_finiteCoefficientPolynomial {σ : Type*} [Fintype σ]
    (s : Finset (σ →₀ ℕ)) (u : (σ →₀ ℕ) → ℝ → ℝ) (x : ℝ) :
    fischerInner (finiteCoefficientPolynomial s u x) (finiteCoefficientPolynomial s u x) =
      finiteWeightedSquare s fischerWeight u x := by
  classical
  have hsum := fischerInner_finset_sum_left s
    (fun α => MvPolynomial.monomial α (u α x)) (finiteCoefficientPolynomial s u x)
  change fischerInner (∑ α ∈ s, MvPolynomial.monomial α (u α x))
    (finiteCoefficientPolynomial s u x) = finiteWeightedSquare s fischerWeight u x
  rw [hsum]
  apply Finset.sum_congr rfl
  intro α hα
  rw [fischerInner_monomial_left, coeff_finiteCoefficientPolynomial s u x α hα]
  ring


lemma deriv_coeff_finiteCoefficientPolynomial {σ : Type*}
    (s : Finset (σ →₀ ℕ)) (u : (σ →₀ ℕ) → ℝ → ℝ) (α : σ →₀ ℕ) (hα : α ∈ s)
    (x : ℝ) :
    deriv (fun y : ℝ => (finiteCoefficientPolynomial s u y).coeff α) x = deriv (u α) x := by
  have heq : (fun y : ℝ => (finiteCoefficientPolynomial s u y).coeff α) = u α :=
    funext fun y => coeff_finiteCoefficientPolynomial s u y α hα
  rw [heq]



end OAI.AnisotropicCalderon.AngularPolynomial
#print axioms OAI.AnisotropicCalderon.AngularPolynomial.fischerInner_finiteCoefficientPolynomial
#print axioms OAI.AnisotropicCalderon.AngularPolynomial.deriv_coeff_finiteCoefficientPolynomial
