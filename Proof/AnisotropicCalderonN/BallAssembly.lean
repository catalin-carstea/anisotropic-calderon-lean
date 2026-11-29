module

public import Proof.AnisotropicCalderonN.BallData

import Proof.AnisotropicCalderonN.ExtendIsometry

public section

open Metric Set
open scoped ContDiff

namespace OAI.AnisotropicCalderonN

/-- The map produced by continuation in the radius-two ball. Its direction
is from the second metric to the first, so the pullback is the second metric. -/
structure BallIsometry {n : ℕ} (g₁ g₂ : MatrixField n) where
  map : OpenPartialHomeomorph (Rn n) (Rn n)
  source : map.source = outerBall n
  target : map.target = outerBall n
  smooth : ContDiffOn ℝ ∞ map (outerBall n)
  smooth_inv : ContDiffOn ℝ ∞ map.symm (outerBall n)
  fixes_annulus : EqOn map id (exteriorAnnulus n)
  isometry : ∀ x ∈ outerBall n, g₂ x = (D map x).transpose * g₁ (map x) * D map x

theorem BallIsometry.extend {n : ℕ} {g₁ g₂ : MatrixField n}
    (e : BallIsometry g₁ g₂) (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂) :
    ∃ Φ : Rn n ≃ Rn n, IsIsometryFixingExterior Φ g₁ g₂ :=
  exists_isometryFixingExterior_of_ball hg₁ hg₂ (by norm_num : (1 : ℝ) < 2)
    e.map e.source e.target e.smooth e.smooth_inv
    (fun _ hx h₁ => e.fixes_annulus ⟨h₁, mem_ball_zero_iff.mp hx⟩) e.isometry

/-- The analytic premises consumed by the ball argument. Each field is
discharged by a distinct part of the proof with the same kernel and source
families carried from construction to continuation. -/
structure BallProofPremises (n : ℕ) : Prop where
  dirichlet : ∀ g : MatrixField n, IsAdmissibleMetric g → Nonempty (BallDirichlet g)
  commonExterior : ∀ {g₁ g₂ : MatrixField n},
    IsAdmissibleMetric g₁ → IsAdmissibleMetric g₂ →
    (∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f) →
    ∀ (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂), CommonExterior T₁ T₂
  sourceJets : ∀ {g : MatrixField n}, IsAdmissibleMetric g → ∀ T : BallDirichlet g, SourceJets T
  continuation : ∀ {g₁ g₂ : MatrixField n}, IsAdmissibleMetric g₁ → IsAdmissibleMetric g₂ →
    ∀ {T₁ : BallDirichlet g₁} {T₂ : BallDirichlet g₂},
    CommonExterior T₁ T₂ → SourceJets T₁ → SourceJets T₂ → Nonempty (BallIsometry g₁ g₂)

/-- Assemble the four radius-two results and extend the resulting isometry.
The dimension bound is used in constructing the analytic premises. -/
theorem main_of_ballPremises {n : ℕ} (h : BallProofPremises n)
    (g₁ g₂ : MatrixField n) (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f) :
    ∃ Φ : Rn n ≃ Rn n, IsIsometryFixingExterior Φ g₁ g₂ := by
  obtain ⟨T₁⟩ := h.dirichlet g₁ hg₁
  obtain ⟨T₂⟩ := h.dirichlet g₂ hg₂
  obtain ⟨e⟩ := h.continuation hg₁ hg₂ (h.commonExterior hg₁ hg₂ hΛ T₁ T₂)
    (h.sourceJets hg₁ T₁) (h.sourceJets hg₂ T₂)
  exact e.extend hg₁ hg₂

end OAI.AnisotropicCalderonN
