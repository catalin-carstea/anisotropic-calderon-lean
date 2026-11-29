module

public import Proof.CalderonN.BallRegularity.StrongSolutionLift
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Bounded

/-! From Proof/Archive/BanachInverseFamily.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

@[expose] public section

noncomputable section
open ContinuousLinearMap
namespace CalderonN.BallDirichlet

variable {X H V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [CompleteSpace X]

theorem contDiffOn_banachInverseFamily {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (A : E → X →L[ℝ] H) (s : Set E)
    (hA : ContDiffOn ℝ n A s) (hi : ∀ x ∈ s, (A x).IsInvertible) :
    ContDiffOn ℝ n (fun x => (A x).inverse) s := by
  intro x hx
  exact (hi x hx).contDiffAt_map_inverse.comp_contDiffWithinAt x (hA x hx)

end CalderonN.BallDirichlet
