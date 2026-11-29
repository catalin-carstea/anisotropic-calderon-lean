module

public import Proof.AnisotropicCalderonN.Defs
import Proof.AnisotropicCalderonN.BallGreen
import Proof.AnisotropicCalderonN.GreenAgreement
import Proof.AnisotropicCalderonN.SourceJets
import Proof.AnisotropicCalderonN.BallContinuation

public section

open scoped ContDiff

namespace OAI.AnisotropicCalderonN

/-- Main theorem in dimension `n ≥ 3`: equal Dirichlet-to-Neumann data on the whole
boundary of the unit ball implies that the metrics agree up to a diffeomorphism of `ℝⁿ`
that fixes `‖x‖ ≥ 1` pointwise. -/
theorem main {n : ℕ} (hn : 3 ≤ n) (g₁ g₂ : MatrixField n)
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f) :
    ∃ Φ : Rn n ≃ Rn n, IsIsometryFixingExterior Φ g₁ g₂ := by
  let : NeZero n := ⟨by omega⟩
  have h : BallProofPremises n := {
    dirichlet := fun _ hg => BallDirichlet.exists_of_metric hn hg
    commonExterior := fun h₁ h₂ hΛ T₁ T₂ => commonExterior_of_minimalEnergy hn h₁ h₂ hΛ T₁ T₂
    sourceJets := fun hg T => T.sourceJets hn hg
    continuation := by
      intro g₁ g₂ h₁ h₂ T₁ T₂ hExt hJ₁ hJ₂
      exact exists_ballIsometry_of_sourceJets hn h₁ h₂ hExt hJ₁ hJ₂
  }
  exact main_of_ballPremises h g₁ g₂ hg₁ hg₂ hΛ

end OAI.AnisotropicCalderonN
