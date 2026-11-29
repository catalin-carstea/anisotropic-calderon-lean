module

public import Solution

public section

open scoped ContDiff

namespace OAI.AnisotropicCalderonN

/-- The Euclidean metric field. -/
def euclideanMetric (n : ℕ) : MatrixField n := fun _ => 1

theorem euclideanMetric_admissible (n : ℕ) : IsAdmissibleMetric (euclideanMetric n) where
  smooth _ _ := contDiff_const
  posDef _ := Matrix.PosDef.one
  euclidean_exterior _ _ := rfl

/-- Rigidity of the Euclidean ball: an admissible metric whose full-boundary data equal
the Euclidean data is the pullback of the Euclidean metric by a diffeomorphism fixing
the exterior. -/
theorem flat_of_euclidean_data {n : ℕ} (hn : 3 ≤ n) (g : MatrixField n)
    (hg : IsAdmissibleMetric g)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f →
      minimalEnergy (euclideanMetric n) f = minimalEnergy g f) :
    ∃ Φ : Rn n ≃ Rn n, IsIsometryFixingExterior Φ (euclideanMetric n) g :=
  main hn _ _ (euclideanMetric_admissible n) hg hΛ

end OAI.AnisotropicCalderonN
