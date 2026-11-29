module

public import Proof.CalderonN.CommonSupportMultiplierDerivative

/-! Adapted from CommonSupportMultiplierHigherJets in the checked Proposition 5.3 release f308cb9d. -/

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

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

lemma iteratedFDeriv_commonSupportClosedCoefficientFamily_jet_eval (r : ℕ)
    (g : P × (X dim) → ℝ) (hg : ContDiff ℝ ∞ g) (K : Set (X dim)) (hK : IsCompact K)
    (hz : ∀ p z,z ∉ K → g (p,z) = 0) (p : P) (n : ℕ) (v : Fin n → P)
    (j : Fin (r+1)) (x : (X dim)) :
    (iteratedFDeriv ℝ n (commonSupportClosedCoefficientFamily r g hg K hK hz) p v).val j x =
      iteratedFDeriv ℝ n (fun q => iteratedFDeriv ℝ j.val (fun z => g (q,z)) x) p v := by
  let F := commonSupportClosedCoefficientFamily r g hg K hK hz
  have hF : ContDiffAt ℝ ∞ F p := (contDiff_commonSupportClosedCoefficientFamily r g hg K hK hz).contDiffAt
  have hComp := (closedCoefficientJetEvaluationL r j x).iteratedFDeriv_comp_left hF (i:=n) (by simp)
  have hEq : (closedCoefficientJetEvaluationL r j x) ∘ F =
      (fun q => iteratedFDeriv ℝ j.val (fun z => g (q,z)) x) := by
    funext q
    rw [Function.comp_apply,closedCoefficientJetEvaluationL_apply]
    dsimp only [F]
    rw [commonSupportClosedCoefficientFamily_val]
    exact commonSupportCoefficientFamily_jet r g hg K hK hz q j x
  rw [hEq] at hComp
  have hEval := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin n => P)
      (ContinuousMultilinearMap ℝ (fun _ : Fin j.val => (X dim)) ℝ) => A v) hComp
  simpa only [ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,
    closedCoefficientJetEvaluationL_apply,F] using hEval.symm

end CalderonN
