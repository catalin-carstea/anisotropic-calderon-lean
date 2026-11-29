module

public import Proof.CalderonN.ClosedLocalCoefficientJets

import Mathlib.Tactic

/-! Adapted from `Proof/CommonSupportMultiplierDerivative.lean` in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. -/

public section

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 30
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped ContDiff BoundedContinuousFunction Topology
namespace CalderonN

open BallDirichlet

variable {dim : ℕ} [NeZero dim]

/-- Evaluation of a genuine coefficient jet is a bounded linear functional,
    also on the closed coefficient space. -/
def closedCoefficientJetEvaluationL (r : ℕ) (j : Fin (r+1)) (x : (X dim)) :
    ClosedCoefficientJets dim r →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j.val => (X dim)) ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp
    ((ContinuousLinearMap.proj j).comp (smoothCoefficientJetSubmodule dim r).topologicalClosure.subtypeL)

theorem closedCoefficientJetEvaluationL_apply (r : ℕ) (j : Fin (r+1)) (x : X dim)
    (F : ClosedCoefficientJets dim r) : closedCoefficientJetEvaluationL r j x F = F.val j x := by intros; rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

end CalderonN
