module

public import Proof.CalderonN.UniformNormalMapHigherJets

import Mathlib.Tactic

/-! Uniform joint exponential jets, including mixed center and velocity
directions, read off from the all-order normal-map jet bounds. -/

public section

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 24
open Set
open scoped ContDiff
namespace CalderonN

variable {dim : ℕ} [NeZero dim]

theorem Background.exists_normal_exp_joint_jet_envelope (dim : ℕ) [NeZero dim]
    {K : ℝ} {m : ℕ} (M : Fin (m+1) → ℝ) (hK : 0 < K) (hm : 5 ≤ m) :
    ∃ V ≥ (1 : ℝ), ∀ {Y Ω : Set (X dim)}, IsOpen Y → IsOpen Ω →
      ∀ {g g₁ g₂ : MetricField dim} {e : Frame dim}, Background Ω K M g g₁ g₂ e →
      ∀ {expMap : (X dim) × (X dim) → X dim} {R : X dim → ℝ},
        NormalCoordinates Y Ω g expMap R → ContinuousOn R Y →
        ∀ {y : X dim}, y ∈ Y → ∀ v : X dim, metricPair g y v v < (R y)^2 → ‖v‖ ≤ 1 →
          ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j expMap (y,v)‖ ≤ V := by
  obtain ⟨V,hV,hJet⟩ := uniform_normalMap_higher_jet_bounds (dim:=dim) K hK M 4 hm
  refine ⟨V,hV,?_⟩
  intro Y Ω hY hΩ g g₁ g₂ e h E R hN hR y hy v hv hv1 j hj hj4
  exact (hJet hΩ g g₁ g₂ e h Y hY E R hN y hy ((hR y hy).continuousAt (hY.mem_nhds hy))
    v hv hv1 j hj hj4).2

end CalderonN
