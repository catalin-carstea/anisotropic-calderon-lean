module

public import Proof.CalderonN.FixedBallWeakRotatedTaylor
public import Proof.CalderonN.WeakConormalRotatedTaylorJets

import Mathlib.Tactic

/-! Quadratic joint Taylor bounds for the weak form of the genuine
conormal rotation commutator. -/

public section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxSynthPendingDepth 29
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

open BallDirichlet TauCeti PDE
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

theorem exists_fixedBall_rotatedWeakConormal_family_jet_budget
    (N : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ r ∈ Icc (0:ℝ) δ, ∀ x : X dim × ℝ,
      ∀ E₁ E₂ T₁ T₂ : X dim × ℝ → FixedBallEnergyOperator dim,
      LocalSmoothJetBudget E₁ x N B → LocalSmoothJetBudget E₂ x N B →
      LocalSmoothJetBudget T₁ x N B → LocalSmoothJetBudget T₂ x N B →
      LocalSmoothJetBudget (fun p => fixedBallWeakConormalRotatedTaylor r
        (E₁ p) (E₂ p) (T₁ p) (T₂ p)) x N (C*r^2) := by
  obtain ⟨δ,C,hδ,hC,hBudget⟩ := exists_weakConormal_rotatedTaylor_jet_budget (P := X dim × ℝ)
    (fixedBallZeroInclusionL dim) (fixedBallFlatEnergyL dim) (harmonicFirstOrderLift dim)
    (fixedBallFlatWeakEnergy_isInvertible dim) fixedBallFlatEnergyL_harmonicFirstOrderLift_zero N B hB
  refine ⟨δ,C,hδ,hC,?_⟩
  intro r hr x E₁ E₂ T₁ T₂ hE₁ hE₂ hT₁ hT₂
  simpa only [fixedBallWeakConormalRotatedTaylor,fixedBallWeakRotatedSolution] using
    hBudget r hr x E₁ E₂ T₁ T₂ hE₁ hE₂ hT₁ hT₂

end CalderonN
