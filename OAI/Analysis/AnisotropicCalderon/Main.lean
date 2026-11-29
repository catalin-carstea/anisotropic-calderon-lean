module

public import OAI.Analysis.AnisotropicCalderon.Defs
public import Solution

public section

/-!
# The three-dimensional theorem as the case `n = 3`

The comparator challenge of `l-oksanen/openai-calderon` asks for
`OAI.AnisotropicCalderon.main` in dimension three. Its ten definitions are the
dimension-`n` definitions of `Proof.AnisotropicCalderonN.Defs` with `n = 3`, so
the theorem follows from `OAI.AnisotropicCalderonN.main` by moving hypotheses and
conclusion across field by field.
-/

open scoped ContDiff

namespace OAI.AnisotropicCalderon

theorem main (g₁ g₂ : MatrixField)
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : R3 → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f) :
    ∃ Φ : R3 ≃ R3, IsIsometryFixingExterior Φ g₁ g₂ := by
  obtain ⟨Φ, hΦ⟩ := AnisotropicCalderonN.main (n := 3) le_rfl g₁ g₂
    ⟨hg₁.smooth, hg₁.posDef, hg₁.euclidean_exterior⟩
    ⟨hg₂.smooth, hg₂.posDef, hg₂.euclidean_exterior⟩ hΛ
  exact ⟨Φ, hΦ.smooth, hΦ.smooth_inv, hΦ.fixes_exterior, hΦ.isometry⟩

end OAI.AnisotropicCalderon
