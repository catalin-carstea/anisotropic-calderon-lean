module

public import Proof.CalderonN.SharpBallCoefficientOperator
public import Proof.CalderonN.BallRegularity.ClosedCoefficientMultiplier

import Mathlib.Tactic

/-! Adapted from `Proof/ClosedLocalCoefficientJets.lean` in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. -/

public section

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 20
open Set
open scoped ContDiff BoundedContinuousFunction
namespace CalderonN

open BallDirichlet

variable {dim : ℕ} [NeZero dim]

/-- Restrict one genuine closed coefficient jet to the physical open ball.
    Coefficient cutoffs outside the ball never enter this seminorm. -/
def closedCoefficientLocalJetL (r : ℕ) (j : Fin (r+1)) :
    ClosedCoefficientJets dim r →L[ℝ] ((fixedBallOpens dim) →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin j.val => (X dim)) ℝ) :=
  (BoundedContinuousFunction.compContinuousCLM _ ℝ
    ⟨Subtype.val,continuous_subtype_val⟩).comp
      ((ContinuousLinearMap.proj j).comp (smoothCoefficientJetSubmodule dim r).topologicalClosure.subtypeL)

theorem closedCoefficientLocalJetL_apply (r : ℕ) (j : Fin (r+1)) (F : ClosedCoefficientJets dim r)
    (x : fixedBallOpens dim) : closedCoefficientLocalJetL r j F x = F.val j x := by intros; rfl

end CalderonN
