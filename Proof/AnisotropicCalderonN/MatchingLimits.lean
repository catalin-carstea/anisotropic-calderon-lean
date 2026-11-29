module

public import Proof.AnisotropicCalderonN.BallData

import Proof.AnisotropicCalderonN.SourceSeparation

/- Adapted from Proof/CalderonPatch/EvaluationFrontier.lean at a4ac2651.
   The compactness argument uses the closed ball inside the ambient Euclidean space. -/

public section

open Filter Metric Set
open scoped Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} {g₁ g₂ : MatrixField n}

@[expose] def sourceEvaluation {g : MatrixField n} (T : BallDirichlet g) (p : Rn n) :
    AnnulusSource n → ℝ := fun f => T.solve f p

theorem continuousOn_sourceEvaluation {g : MatrixField n} (T : BallDirichlet g) :
    ContinuousOn (sourceEvaluation T) (closedBall 0 2) :=
  continuousOn_pi.mpr T.continuous

private theorem continuousAt_sourceEvaluation {g : MatrixField n} (T : BallDirichlet g)
    {p : Rn n} (hp : p ∈ outerBall n) : ContinuousAt (sourceEvaluation T) p :=
  (continuousOn_sourceEvaluation T).continuousAt <|
    mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall

theorem partner_mem_outerBall (hn : 3 ≤ n) (hg₂ : IsAdmissibleMetric g₂)
    (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂)
    {p q : Rn n} (hp : p ∈ outerBall n) (hq : q ∈ closedBall (0 : Rn n) 2)
    (heq : sourceEvaluation T₂ p = sourceEvaluation T₁ q) : q ∈ outerBall n := by
  by_contra hu
  have hSphere : q ∈ sphere (0 : Rn n) 2 := by
    rw [mem_sphere, dist_zero_right]
    exact le_antisymm (mem_closedBall_zero_iff.mp hq)
      (le_of_not_gt (fun h => hu (mem_ball_zero_iff.mpr h)))
  obtain ⟨f, hf⟩ := T₂.exists_nonzero_response hn hg₂ hp
  exact hf ((congrFun heq f).trans (T₁.zero_trace f hSphere))

/-- A limit of matched interior points still has a partner in the closed
ball. Nonvanishing excludes the outer sphere and source separation gives
uniqueness. -/
theorem existsUnique_partner_of_mem_closure (hn : 3 ≤ n)
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂) {W : Set (Rn n)} {p : Rn n}
    (hp : p ∈ outerBall n) (hpW : p ∈ closure W)
    (hW : ∀ x ∈ W, ∃ y ∈ closedBall (0 : Rn n) 2,
      sourceEvaluation T₂ x = sourceEvaluation T₁ y) :
    ∃! q, q ∈ closedBall (0 : Rn n) 2 ∧ sourceEvaluation T₂ p = sourceEvaluation T₁ q := by
  have hClosed : IsClosed (sourceEvaluation T₁ '' closedBall (0 : Rn n) 2) :=
    ((isCompact_closedBall (0 : Rn n) 2).image_of_continuousOn
      (continuousOn_sourceEvaluation T₁)).isClosed
  have hSub : sourceEvaluation T₂ '' W ⊆ sourceEvaluation T₁ '' closedBall (0 : Rn n) 2 := by grind
  obtain ⟨q, hq, heq⟩ := closure_minimal hSub hClosed
    (mem_closure_image (continuousAt_sourceEvaluation T₂ hp) hpW)
  have hqI := partner_mem_outerBall hn hg₂ T₁ T₂ hp hq heq.symm
  exact ⟨q, ⟨hq, heq.symm⟩, fun r hr =>
    (T₁.separates hn hg₁ hqI hr.1 (congrFun (heq.trans hr.2))).symm⟩

/-- Nearby source points can only have partners near the unique limiting
partner. The closed ball supplies compactness for all source labels at once. -/
theorem eventually_partners_mem
    (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂) {p q : Rn n}
    (hp : p ∈ outerBall n) {V : Set (Rn n)} (hV : V ∈ 𝓝 q)
    (hq : ∀ r ∈ closedBall (0 : Rn n) 2, sourceEvaluation T₂ p = sourceEvaluation T₁ r → r = q) :
    ∀ᶠ x in 𝓝 p, ∀ y ∈ closedBall (0 : Rn n) 2,
      sourceEvaluation T₂ x = sourceEvaluation T₁ y → y ∈ V := by
  obtain ⟨U, hUV, hU, hqU⟩ := _root_.mem_nhds_iff.mp hV
  let C := closedBall (0 : Rn n) 2 \ U
  have hC : IsCompact C := (isCompact_closedBall (0 : Rn n) 2).diff hU
  have hClosed : IsClosed (sourceEvaluation T₁ '' C) :=
    (hC.image_of_continuousOn ((continuousOn_sourceEvaluation T₁).mono sdiff_subset)).isClosed
  have hx : sourceEvaluation T₂ p ∉ sourceEvaluation T₁ '' C := by grind
  filter_upwards [(continuousAt_sourceEvaluation T₂ hp).preimage_mem_nhds
    (hClosed.isOpen_compl.mem_nhds hx)] with x hx y hy heq
  apply hUV
  by_contra hyU
  exact hx ⟨y, ⟨hy, hyU⟩, heq.symm⟩

end OAI.AnisotropicCalderonN
