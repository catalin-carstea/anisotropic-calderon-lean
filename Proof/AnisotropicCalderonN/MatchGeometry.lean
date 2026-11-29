module

public import Proof.AnisotropicCalderonN.LocalMatches
public import Proof.AnisotropicCalderonN.BallSourceCharts

import Proof.AnisotropicCalderonN.PuncturedDomains
import Proof.CalderonN.GreenWeak

public section

noncomputable section
open Filter Metric Set
open scoped ContDiff Topology

namespace OAI.AnisotropicCalderonN

open CalderonN (coordinateJacobian pullbackMetric)

variable {n : ℕ} {g₁ g₂ : MatrixField n} {T₁ : BallDirichlet g₁} {T₂ : BallDirichlet g₂}

theorem restrOpen_target_subset {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    {W : Set (Rn n)} (hW : IsOpen W) : (e.restrOpen W hW).target ⊆ e.target :=
  inter_subset_left

@[expose] def LocalBallMatch.restrict (E : LocalBallMatch T₁ T₂) (W : Set (Rn n)) (hW : IsOpen W) :
    LocalBallMatch T₁ T₂ where
  chart := E.chart.restrOpen W hW
  source_subset := inter_subset_left.trans E.source_subset
  target_subset := (restrOpen_target_subset hW).trans E.target_subset
  smooth := E.smooth.mono inter_subset_left
  smooth_inv := E.smooth_inv.mono (restrOpen_target_subset hW)
  evaluation := fun x hx => E.evaluation x hx.1
  isometry := fun x hx => E.isometry x hx.1

theorem LocalBallMatch.restrict_source (E : LocalBallMatch T₁ T₂)
    {W : Set (Rn n)} (hW : IsOpen W) (hWsub : W ⊆ E.chart.source) :
    (E.restrict W hW).chart.source = W := inter_eq_right.mpr hWsub

theorem LocalBallMatch.restrict_apply (E : LocalBallMatch T₁ T₂)
    {W : Set (Rn n)} (hW : IsOpen W) (x : Rn n) :
    (E.restrict W hW).chart x = E.chart x := rfl

private theorem exists_chart_restrict_target {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {V : Set (Rn n)} (hV : IsOpen V) (hVT : V ⊆ e.target) :
    ∃ f : OpenPartialHomeomorph (Rn n) (Rn n),
      f.source = e.source ∩ e ⁻¹' V ∧ f.target = V ∧ (f : Rn n → Rn n) = e ∧
      (f.symm : Rn n → Rn n) = e.symm ∧
      ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target := by
  let f := e.trans (OpenPartialHomeomorph.ofSet V hV)
  have hfS : f.source = e.source ∩ e ⁻¹' V := rfl
  have hfT : f.target = V := by aesop
  exact ⟨f, hfS, hfT, rfl, rfl, he.mono inter_subset_left, hes.mono (hfT ▸ hVT)⟩

structure PairedBallCharts (E : LocalBallMatch T₁ T₂) (a : Fin n → AnnulusSource n)
    (q p : Rn n) where
  first : OpenPartialHomeomorph (Rn n) (Rn n)
  second : OpenPartialHomeomorph (Rn n) (Rn n)
  target_eq : first.target = second.target
  first_center : q ∈ first.source
  second_center : p ∈ second.source
  first_inside : first.source ⊆ outerBall n \ sourceShell n
  second_inside : second.source ⊆ outerBall n \ sourceShell n
  first_smooth : ContDiffOn ℝ ∞ first first.source
  first_inverse : ContDiffOn ℝ ∞ first.symm first.target
  second_smooth : ContDiffOn ℝ ∞ second second.source
  second_inverse : ContDiffOn ℝ ∞ second.symm second.target
  first_coordinates : EqOn first (sourceTuple T₁ a) first.source
  second_coordinates : EqOn second (sourceTuple T₂ a) second.source
  inverse_match : ∀ z ∈ second.target, second.symm z ∈ E.chart.source →
    first.symm z = E.chart (second.symm z)

theorem LocalBallMatch.exists_pairedCharts [NeZero n] (E : LocalBallMatch T₁ T₂)
    (hJ₁ : SourceJets T₁) (hJ₂ : SourceJets T₂) {q p : Rn n}
    (hq : q ∈ outerBall n \ sourceShell n) (hp : p ∈ outerBall n \ sourceShell n)
    (hEval : sourceEvaluation T₂ p = sourceEvaluation T₁ q)
    (hUnique : ∀ r ∈ closedBall (0 : Rn n) 2, sourceEvaluation T₂ p = sourceEvaluation T₁ r → r = q) :
    ∃ a : Fin n → AnnulusSource n, Nonempty (PairedBallCharts E a q p) := by
  let U := outerBall n \ sourceShell n
  have hU : IsOpen U := isOpen_ball.sdiff (isClosed_sourceShell n)
  obtain ⟨a, hqD, hpD⟩ := exists_common_sourceTuple T₁ T₂ hJ₁ hJ₂ hq hp
  let f₁ := sourceTuple T₁ a
  let f₂ := sourceTuple T₂ a
  obtain ⟨e₁, hqS, he₁U, h₁, he₁, he₁i⟩ := exists_sourceTupleChart f₁ hU
    ((contDiffOn_sourceTuple T₁ a).mono sdiff_subset) hq hqD
  obtain ⟨e₂, hpS, he₂U, h₂, he₂, he₂i⟩ := exists_sourceTupleChart f₂ hU
    ((contDiffOn_sourceTuple T₂ a).mono sdiff_subset) hp hpD
  have hz : e₂ p = e₁ q := by
    rw [h₂, h₁]
    exact congrArg (fun ev : AnnulusSource n → ℝ => WithLp.toLp 2 (ev ∘ a)) hEval
  have hNear : ∀ᶠ x in 𝓝 p, x ∈ E.chart.source → E.chart x ∈ e₁.source := by
    filter_upwards [eventually_partners_mem T₁ T₂ hp.1 (e₁.open_source.mem_nhds hqS) hUnique] with x hx hxs
    exact hx _ (ball_subset_closedBall (E.target_subset (E.chart.map_source hxs))) (E.evaluation x hxs)
  obtain ⟨S, hSsub, hS, hpS'⟩ := _root_.mem_nhds_iff.mp hNear
  let V := (e₁.target ∩ e₂.target) ∩ e₂.symm ⁻¹' S
  have hV : IsOpen V := (e₂.continuousOn_symm.mono inter_subset_right).isOpen_inter_preimage
    (e₁.open_target.inter e₂.open_target) hS
  have hzV : e₂ p ∈ V := by
    refine ⟨⟨hz.symm ▸ e₁.map_source hqS, e₂.map_source hpS⟩, ?_⟩
    change e₂.symm (e₂ p) ∈ S
    rwa [e₂.left_inv hpS]
  obtain ⟨A, hAS, hAT, hA, hAi, hAD, hAiD⟩ := exists_chart_restrict_target he₁ he₁i hV
    (fun _ hx => hx.1.1)
  obtain ⟨B, hBS, hBT, hB, hBi, hBD, hBiD⟩ := exists_chart_restrict_target he₂ he₂i hV
    (fun _ hx => hx.1.2)
  have hqV : e₁ q ∈ V := hz ▸ hzV
  have hqA : q ∈ A.source := hAS.symm ▸ ⟨hqS, hqV⟩
  have hpB : p ∈ B.source := hBS.symm ▸ ⟨hpS, hzV⟩
  refine ⟨a, ⟨⟨A, B, hAT.trans hBT.symm, hqA, hpB,
    hAS.symm ▸ inter_subset_left.trans he₁U, hBS.symm ▸ inter_subset_left.trans he₂U,
    hAD, hAiD, hBD, hBiD, fun y _ => congrFun (hA.trans h₁) y,
    fun y _ => congrFun (hB.trans h₂) y, ?_⟩⟩⟩
  intro z hzB hzMatch
  rw [hBi] at hzMatch
  have hz' : z ∈ V := hBT ▸ hzB
  have hz₁ : E.chart (e₂.symm z) ∈ e₁.source := hSsub hz'.2 hzMatch
  have hCoord : e₁ (E.chart (e₂.symm z)) = z := by
    rw [h₁, ← show f₂ (e₂.symm z) = f₁ (E.chart (e₂.symm z)) from
      congrArg (fun ev : AnnulusSource n → ℝ => WithLp.toLp 2 (ev ∘ a)) (E.evaluation _ hzMatch),
      ← h₂, e₂.right_inv hz'.1.2]
  rw [hAi, hBi]
  exact (congrArg e₁.symm hCoord.symm).trans (e₁.left_inv hz₁)

end OAI.AnisotropicCalderonN
