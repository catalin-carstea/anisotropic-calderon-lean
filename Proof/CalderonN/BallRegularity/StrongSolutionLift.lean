module

public import Mathlib.Analysis.Normed.Operator.Banach

/-! From Proof/Archive/StrongSolutionLift.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

@[expose] public section

noncomputable section
open ContinuousLinearMap
namespace CalderonN.BallDirichlet

variable {X H V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

end CalderonN.BallDirichlet
