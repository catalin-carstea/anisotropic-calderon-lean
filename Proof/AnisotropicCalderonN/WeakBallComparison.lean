module

public import Proof.AnisotropicCalderonN.WeakBallInverse

import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.EnergyForm.Sobolev
import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.Truncation

public section

noncomputable section
open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ENNReal

namespace OAI.AnisotropicCalderonN

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {n : ℕ} [NeZero n] {g : MatrixField n}

set_option maxHeartbeats 1200000 in
/-- A continuous zero-trace representative admits compactly supported negative tests
at every strictly positive truncation level. -/
theorem WeakBallInverse.value_nonneg_of_classical (T : WeakBallInverse g)
    (hg : IsAdmissibleMetric g) {f : OuterBallL2 n} (hf : 0 ≤ f) {a : Rn n → ℝ}
    (ha : Continuous a) (htrace : EqOn a 0 (sphere 0 2))
    (hae : (T.value f : Rn n → ℝ) =ᵐ[volume.restrict (outerBall n)] a) :
    0 ≤ T.value f := by
  let O := outerBallOpens n
  let u : W1p volume O 2 := T.solution f
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have huAE : (W1p.value u : Rn n → ℝ) =ᵐ[volume.restrict O] a := hae
  have hThreshold (k : ℝ) (hk : 0 < k) :
      ∀ᵐ x ∂volume.restrict O, -W1p.value u x ≤ k := by
    let K : Set (Rn n) := closedBall 0 2 ∩ {x | k ≤ -a x}
    have hK : IsCompact K :=
      (isCompact_closedBall (0 : Rn n) 2).inter_right (isClosed_le continuous_const ha.neg)
    have hKO : K ⊆ (O : Set (Rn n)) := by
      intro x hx
      by_contra hOut
      have hLevel : k ≤ -a x := hx.2
      have hUnion : x ∈ ball (0 : Rn n) 2 ∪ sphere 0 2 := by aesop
      have hz : a x = 0 := htrace (hUnion.resolve_left hOut)
      rw [hz, neg_zero] at hLevel
      exact hk.not_ge hLevel
    let v : W1p volume O 2 := W1p.posPartAbove hp hk.le (-u)
    have hvx : ∀ᵐ x ∂volume.restrict O, W1p.value v x = max (-W1p.value u x - k) 0 := by
      filter_upwards [W1p.value_posPartAbove_ae hp hk.le (-u), W1p.value_neg_ae u] with x h₁ h₂
      change W1p.value v x = _ at h₁
      rw [h₁, h₂, Pi.neg_apply]
    have hSupport : ∀ᵐ x ∂volume.restrict O, x ∉ K → W1p.value v x = 0 := by
      filter_upwards [hvx, huAE, ae_restrict_mem (isOpen_ball.measurableSet :
        MeasurableSet (O : Set (Rn n)))] with x hv haX hx
      intro hOutside
      have hSmall : -a x < k :=
        lt_of_not_ge (fun hAbove => hOutside ⟨ball_subset_closedBall hx, hAbove⟩)
      rw [hv, haX, max_eq_right (sub_nonpos.mpr hSmall.le)]
    let w : OuterBallH10 n := ⟨v, W1p.mem_w1p0Submodule_of_isCompact hp hK hKO hSupport⟩
    have hgradNeg : (W1p.gradient (-u) : Rn n → Rn n) =ᵐ[volume.restrict O]
        -(W1p.gradient u : Rn n → Rn n) := by
      rw [← W1p.gradientL_apply, map_neg, W1p.gradientL_apply]
      exact Lp.coeFn_neg _
    have hForm : energyFormH1 (outerCoefficient g) 0 0 u v =
        -energyFormH1 (outerCoefficient g) 0 0 v v := by
      rw [energyFormH1_def, energyFormH1_def, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [W1p.gradient_posPartAbove_ae hp hk.le (-u), hgradNeg] with x hx hNeg
      change W1p.gradient v x = _ at hx
      simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
        Pi.zero_apply, inner_zero_left, zero_mul, add_zero]
      by_cases h : x ∈ {z | k < W1p.value (-u) z}
      · have hxv : W1p.gradient v x = -W1p.gradient u x :=
          (hx.trans (indicator_of_mem h _)).trans hNeg
        simp only [hxv, map_neg, neg_apply, neg_neg]
      · have hxv : W1p.gradient v x = 0 := hx.trans (indicator_of_notMem h _)
        simp [hxv]
    have hEnergyNonpos : energyFormH1 (outerCoefficient g) 0 0 v v ≤ 0 := by
      have hTest := (isWeakSolutionDirichlet_iff f (T.solution f)).mp (T.weak f) w
      change energyFormH1 (outerCoefficient g) 0 0 u v = ∫ x in O, f x * W1p.value v x at hTest
      rw [hForm] at hTest
      have hLoad : 0 ≤ ∫ x in O, f x * W1p.value v x := by
        apply integral_nonneg_of_ae
        filter_upwards [(Lp.coeFn_nonneg f).mpr hf, hvx] with x h₁ h₂
        exact mul_nonneg h₁ (h₂ ▸ le_max_right _ _)
      linarith
    obtain ⟨_, C, hC, hLower⟩ := outerEnergyBounds hg
    have hw : w = 0 := by
      have h := (hLower w).trans hEnergyNonpos
      by_contra hw
      exact (not_lt_of_ge h) (mul_pos hC (sq_pos_of_pos (norm_pos_iff.mpr hw)))
    have hvZero : W1p.value v = 0 := by
      change W1p0.valueL w = 0
      rw [hw, map_zero]
    have hZero := Lp.coeFn_zero ℝ 2 (volume.restrict (O : Set (Rn n)))
    filter_upwards [hvx, hZero] with x h₁ h₂
    rw [hvZero, h₂, Pi.zero_apply] at h₁
    exact sub_nonpos.mp ((le_max_left (-W1p.value u x - k) 0).trans_eq h₁.symm)
  have hPoint : ∀ x ∈ outerBall n, 0 ≤ a x := by
    intro x hx
    by_contra! hNeg
    let k := -a x / 2
    have hk : 0 < k := by dsimp [k]; linarith
    have hAE : (fun y => max (-a y) k) =ᵐ[volume.restrict (outerBall n)] (fun _ => k) := by
      filter_upwards [hThreshold k hk, huAE] with y hBound hRead
      rw [hRead] at hBound
      exact max_eq_right hBound
    have hBound := Measure.eqOn_open_of_ae_eq hAE isOpen_ball
      (ha.neg.max continuous_const).continuousOn continuousOn_const hx
    have hLe : -a x ≤ k := max_eq_right_iff.mp hBound
    dsimp [k] at hLe
    linarith
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [hae, ae_restrict_mem (isOpen_ball.measurableSet :
    MeasurableSet (outerBall n))] with x hx hxB
  rw [hx]
  exact hPoint x hxB

end OAI.AnisotropicCalderonN
