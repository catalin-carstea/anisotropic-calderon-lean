module

public import Proof.CalderonN.PullbackCoefficientJetBounds
public import Proof.CalderonN.CompactLocalJetBounds

import Mathlib.Tactic

/-! Uniform higher jets of the pulled-back divergence coefficient on
the compact admissible input locus. -/

public section

noncomputable section
open Set Metric
open scoped ContDiff Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxSynthPendingDepth 28
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

variable {dim : ℕ} [NeZero dim]

theorem exists_pullbackDivergenceMatrix_finite_jet_bound (K L : ℝ) (hK : 0 < K) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ q : PullbackCoefficientData dim, ‖q‖ ≤ L → q.1.transpose = q.1 →
      (∀ u : X dim, K⁻¹*‖u‖^2 ≤ metricPair (fun _ => q.1) 0 u u) →
      (∀ u : X dim, ‖u‖ ≤ 2*K*‖q.2 u‖) →
      ContDiffAt ℝ ∞ pullbackDivergenceMatrix q ∧ ∀ n ≤ N, ‖iteratedFDeriv ℝ n pullbackDivergenceMatrix q‖ ≤ B :=
  exists_uniform_pullbackDivergenceMatrix_jet_bound K L hK N

end CalderonN
