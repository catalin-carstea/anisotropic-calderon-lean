import Calderon.ActualAdjointRadialSmoothMultiplierSignedTaylorFactor
import Calderon.ActualReferenceExtendedCenterInverseRoom
import Calderon.ActualReferenceSmoothMultiplierSecondTaylorSmoothness
set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology ENNReal InnerProductSpace
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError SphereHarmonic NativeCoefficientBoundaryMultiplier
attribute [local irreducible] referenceSmoothMultiplierBoundaryCommutatorFamily
  referenceGaugeNormalHighInvertibleLocus referenceRadialEndpointInvertibleLocus
  secondTaylorRemainder realHalfOperatorAdjointL sphereSobolevInclusionL

/-- Two applications of the existing ambient all-order compact cap, with a positive
common cap. -/
lemma exists_pos_common_compact_iteratedFDeriv_bound
    {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → V) (h : E → W) (q : Set E) (hq : IsCompact q)
    (hf : ∀ x ∈ q, ContDiffAt ℝ ∞ f x) (hh : ∀ x ∈ q, ContDiffAt ℝ ∞ h x) (N : ℕ) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ n : ℕ, n ≤ N → ∀ x ∈ q,
      ‖iteratedFDeriv ℝ n f x‖ ≤ Cg ∧ ‖iteratedFDeriv ℝ n h x‖ ≤ Cg := by
  obtain ⟨C1, hC1, hb1⟩ :=
    OAI.AnisotropicCalderon.DirichletFamily.exists_compact_iteratedFDeriv_bound f q hq hf N
  obtain ⟨C2, _hC2, hb2⟩ :=
    OAI.AnisotropicCalderon.DirichletFamily.exists_compact_iteratedFDeriv_bound h q hq hh N
  have hle : max C1 C2 ≤ max C1 C2 + 1 := le_add_of_nonneg_right zero_le_one
  refine ⟨max C1 C2 + 1, add_pos_of_nonneg_of_pos (hC1.trans (le_max_left _ _)) one_pos, ?_⟩
  intro n hn x hx
  exact ⟨(hb1 n hn x hx).trans ((le_max_left C1 C2).trans hle),
    (hb2 n hn x hx).trans ((le_max_right C1 C2).trans hle)⟩

/-- Ambient smoothness transfers through the fixed bounded linear negative real Half
adjoint. Typed unapplied template: the Neg diamond stays on a closed term. -/
lemma contDiffAt_neg_realHalfOperatorAdjointL_comp
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : X → SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ)) (z : X)
    (hG : ContDiffAt ℝ ∞ G z) :
    ContDiffAt ℝ ∞ (fun x => -realHalfOperatorAdjointL (G x)) z := by
  have hAdj : ContDiff ℝ ∞
      (realHalfOperatorAdjointL :
        (SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ)) →
          (SphereSobolev (-(1/2 : ℝ)) →L[ℝ] SphereSobolev (-(1/2 : ℝ)))) := by
    have hTemplate := ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ))
      (F := SphereSobolev (-(1/2 : ℝ)) →L[ℝ] SphereSobolev (-(1/2 : ℝ))) (n := ∞)
    exact hTemplate realHalfOperatorAdjointL
  have hAdjNeg : ContDiff ℝ ∞
      (fun A : SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ) =>
        -realHalfOperatorAdjointL A) := hAdj.neg
  exact hAdjNeg.contDiffAt.comp z hG


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
