module

public import Proof.AnisotropicCalderonN.BallData

import Proof.CalderonN.AffineChart
import Proof.CalderonN.ClassicalBallDirichlet
import Proof.CalderonN.MetricBallDirichlet

public section

noncomputable section
open Metric Set
open scoped ContDiff Matrix.Norms.Elementwise

namespace OAI.AnisotropicCalderonN

open CalderonN (SmoothMetric Mat laplace affineChartMap affineChartMetric chartVolume
  divergenceCoeff negativeBallDivergence)

variable {n : ℕ}

theorem IsAdmissibleMetric.smoothMetric {g : MatrixField n} (hg : IsAdmissibleMetric g) :
    SmoothMetric univ g :=
  ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩

/-- Reuse the checked strong unit-ball inverse by dilation. The cutoffs are
equal to one on a neighborhood of the closed unit ball, so the classical
equation there has the original coefficients and right-hand side. -/
theorem exists_classical_outerDirichlet (hn : 3 ≤ n)
    {g : MatrixField n} (hg : IsAdmissibleMetric g) {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ u : Rn n → ℝ, ContDiff ℝ ∞ u ∧ EqOn u 0 (sphere 0 2) ∧
      EqOn (fun x => -laplace g u x) f (outerBall n) := by
  let : NeZero n := ⟨by omega⟩
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let F := affineChartMap (0 : Rn n) 2
  let γ := affineChartMetric g (0, 2)
  have hγ : SmoothMetric univ γ :=
    CalderonN.smoothMetric_affineChartMetric hg.smoothMetric (0, 2)
  let A (z : Rn n) : Mat n := fun i j => divergenceCoeff γ z i j
  have hA : ContDiff ℝ ∞ A := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact contDiffOn_univ.mp (CalderonN.contDiffOn_divergenceCoeff hγ i j)
  have hVol : ContDiff ℝ ∞ (chartVolume γ) := by
    have hdet := CalderonN.contDiffOn_det_of_entries hγ.1
    exact (contDiffOn_univ.mp hdet).sqrt fun z => (hγ.2 z trivial).det_pos.ne'
  let q (z : Rn n) : ℝ := chartVolume γ z * ((2 : ℝ) ^ 2 * f (F z))
  have hq : ContDiff ℝ ∞ q :=
    hVol.mul (contDiff_const.mul (hf.comp (CalderonN.contDiff_affineChartMap 0 2)))
  let K := closedBall (0 : Rn n) 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  obtain ⟨a,ha,haK,V,hV,hKV,_,haV⟩ :=
    CalderonN.exists_contDiff_extension_near_compact isOpen_univ hK (subset_univ _) hA.contDiffOn
  obtain ⟨b,hb,hbK,W,_,hKW,_,hbW⟩ :=
    CalderonN.exists_contDiff_extension_near_compact isOpen_univ hK (subset_univ _) hq.contDiffOn
  obtain ⟨lo,hi,hEll⟩ := CalderonN.exists_uniformEllipticOn_fixedBall a ha.continuous (by
    intro z hz
    rw [haV (hKV hz)]
    exact CalderonN.divergenceMatrix_posDef γ z (hγ.2 z trivial))
  let aParam (q : ℝ × Rn n) := a q.2
  let bParam (q : ℝ × Rn n) := b q.2
  obtain ⟨v,hv,htrace,hEq⟩ :=
    CalderonN.exists_classical_zeroDirichlet_of_parametricStrongSolution
      (univ : Set ℝ) aParam (ha.comp contDiff_snd) (tsupport a) haK.isCompact
      (fun _ _ hz => image_eq_zero_of_notMem_tsupport (f := a) hz)
      bParam (hb.comp contDiff_snd) (tsupport b) hbK.isCompact
      (fun _ _ hz => image_eq_zero_of_notMem_tsupport (f := b) hz)
      (fun _ => lo) (fun _ => hi) (fun _ _ => hEll) 0 (mem_univ _)
  let u (x : Rn n) := v ((2 : ℝ)⁻¹ • x)
  have hScale : ContDiff ℝ ∞ (fun x : Rn n => (2 : ℝ)⁻¹ • x) :=
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Rn n)).contDiff
  have hu : ContDiff ℝ ∞ u := hv.comp hScale
  have hvu : u ∘ F = v := by
    funext z
    simp [u, F, affineChartMap, smul_smul]
  refine ⟨u,hu,?_,?_⟩
  · intro x hx
    apply htrace
    have hNorm : ‖x‖ = 2 := by simpa only [mem_sphere, dist_zero_right] using hx
    simp [CalderonN.standardSphere, norm_smul, hNorm]
  · intro x hx
    let z : Rn n := (2 : ℝ)⁻¹ • x
    have hzNorm : ‖z‖ = ‖x‖ / 2 := by
      simp [z, norm_smul, div_eq_inv_mul]
    have hFz : F z = x := by simp [F,z,affineChartMap,smul_smul]
    have hxNorm : ‖x‖ < 2 := mem_ball_zero_iff.mp hx
    have hz : z ∈ ball (0 : Rn n) 1 := by
      rw [mem_ball_zero_iff, hzNorm]
      linarith
    have hzK : z ∈ K := ball_subset_closedBall hz
    have hLocal := CalderonN.negativeBallDivergence_eq_neg_laplace hV
      ⟨fun i j => (hγ.1 i j).mono (subset_univ _), fun y _ => hγ.2 y trivial⟩
      (fun y hy i j => congrArg (fun M : Mat n => M i j) (haV hy))
      hv.contDiffOn (hKV hzK)
    have hSource : negativeBallDivergence a v z = q z :=
      (hEq hz).trans (hbW (hKW hzK))
    have hVolume : 0 < chartVolume γ z := Real.sqrt_pos.mpr (hγ.2 z trivial).det_pos
    have hScaled : -laplace γ v z = (2 : ℝ) ^ 2 * f x := by
      apply mul_left_cancel₀ hVolume.ne'
      rw [← neg_mul_eq_mul_neg, ← hLocal, hSource]
      simp only [q, hFz]
    have hChange := CalderonN.laplace_affineChart isOpen_univ hg.smoothMetric
      hu.contDiffOn 0 2 (x := z) (mem_univ _)
    change laplace γ (u ∘ F) z = (2 : ℝ) ^ 2 * laplace g u (F z) at hChange
    rw [hvu, hFz] at hChange
    change -laplace g u x = f x
    linarith

end OAI.AnisotropicCalderonN
