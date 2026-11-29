module

public import Proof.AnisotropicCalderonN.GreenColumn
public import Proof.AnisotropicCalderonN.OuterSmoothResponse

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

public section

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} [NeZero n] {g : MatrixField n}
variable (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T)
variable (hn : 3 ≤ n) (hg : IsAdmissibleMetric g)

include hT in
theorem offDiagonalKernel_pairing_of_off_pole {p : Rn n} (hp : p ∈ outerBall n)
    (f : OuterSmoothLoad n) (hpf : p ∉ tsupport f.val) :
    IntegrableOn (fun x => offDiagonalKernel T hg (x, p) * f.val x) (outerBall n) ∧
      (∫ x in outerBall n, offDiagonalKernel T hg (x, p) * f.val x) =
        T.smoothResponse hn hg f p := by
  obtain ⟨u, hu, hEq, _, heq, huAE⟩ := T.smoothResponse_spec hn hg f
  rw [← hEq (ball_subset_closedBall hp)]
  rw [outerSmoothLoadL_apply] at huAE
  exact offDiagonalKernel_off_pole_pairing T hT hg hp f.property hu heq huAE hpf

include hT in
theorem continuousOn_offDiagonalKernel_column {p : Rn n} (hp : p ∈ outerBall n) :
    ContinuousOn (fun x => offDiagonalKernel T hg (x, p)) (outerBall n \ {p}) :=
  (contDiffOn_offDiagonalKernel T hT hg).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx.1, hp, notMem_singleton_iff.mp hx.2⟩)

include hT hn in
theorem offDiagonalKernel_nonneg {p : Rn n} (hp : p ∈ outerBall n) (x : Rn n) :
    0 ≤ offDiagonalKernel T hg (x, p) := by
  by_cases hx : (x, p) ∈ CalderonN.OffDiagonal (outerBall n)
  · by_contra! hneg
    let G (y : Rn n) := offDiagonalKernel T hg (y, p)
    let U := {y | y ∈ outerBall n \ {p} ∧ G y < 0}
    have hU : IsOpen U :=
      (continuousOn_offDiagonalKernel_column T hT hg hp).isOpen_inter_preimage
        (isOpen_ball.sdiff isClosed_singleton) isOpen_Iio
    have hxU : x ∈ U := ⟨⟨hx.1, notMem_singleton_iff.mpr hx.2.2⟩, hneg⟩
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
    let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
    let f : OuterSmoothLoad n := ⟨b, show ContDiff ℝ ∞ (b : Rn n → ℝ) from b.contDiff⟩
    have hbU : tsupport f.val ⊆ U := by
      change tsupport (b : Rn n → ℝ) ⊆ U
      rw [b.tsupport_eq]
      exact (closedBall_subset_ball (half_lt_self hr)).trans hs
    have hF := offDiagonalKernel_pairing_of_off_pole T hT hn hg hp f
      (fun h => (hbU h).1.2 (mem_singleton _))
    have hPos : 0 ≤ T.smoothResponse hn hg f p := by
      simpa only [map_zero, Pi.zero_apply] using
        T.smoothResponse_mono hn hg (f := 0) (h := f) (fun y _ => b.nonneg' y) hp
    let W := ball x (r / 2)
    have hWU : W ⊆ U := (ball_subset_ball (half_le_self hr.le)).trans hs
    have hWB : W ⊆ outerBall n := fun y hy => (hWU hy).1.1
    have hMass : 0 < (volume.restrict (outerBall n)) W := by
      rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr hWB]
      exact isOpen_ball.measure_pos volume ⟨x, mem_ball_self (half_pos hr)⟩
    let F (y : Rn n) := -(G y * f.val y)
    have hSup : W ⊆ Function.support F := by
      intro y hy
      exact (neg_pos.mpr (mul_neg_of_neg_of_pos (hWU hy).2 (b.pos_of_mem_ball hy))).ne'
    have hNonneg (y : Rn n) : 0 ≤ F y := by
      by_cases hy : y ∈ tsupport f.val
      · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hbU hy).2.le (b.nonneg' y))
      · simp [F, image_eq_zero_of_notMem_tsupport hy]
    have hIntegral : 0 < ∫ y in outerBall n, F y :=
      (integral_pos_iff_support_of_nonneg hNonneg hF.1.neg).mpr (hMass.trans_le (measure_mono hSup))
    change 0 < ∫ y in outerBall n, -(offDiagonalKernel T hg (y, p) * f.val y) at hIntegral
    rw [integral_neg, hF.2] at hIntegral
    linarith
  · rw [offDiagonalKernel_eq_zero T hg hx]

@[expose] def cutoffRadius (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem cutoffRadius_pos (k : ℕ) : 0 < cutoffRadius k := by
  dsimp [cutoffRadius]
  positivity

theorem cutoffRadius_tendsto_zero : Tendsto cutoffRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def poleCutoff (p : Rn n) (k : ℕ) : ContDiffBump p where
  rIn := cutoffRadius k / 2
  rOut := cutoffRadius k
  rIn_pos := half_pos (cutoffRadius_pos k)
  rIn_lt_rOut := half_lt_self (cutoffRadius_pos k)

omit [NeZero n] in
theorem poleCutoff_eventually_zero {p x : Rn n} (hx : x ≠ p) :
    ∀ᶠ k in atTop, poleCutoff p k x = 0 := by
  filter_upwards [cutoffRadius_tendsto_zero.eventually (eventually_lt_nhds (dist_pos.mpr hx))] with k hk
  exact (poleCutoff p k).zero_of_le_dist hk.le

omit [NeZero n] in
theorem poleCutoff_eq_one_near (p : Rn n) (k : ℕ) : (poleCutoff p k : Rn n → ℝ) =ᶠ[𝓝 p] 1 :=
  (poleCutoff p k).eventuallyEq_one_of_mem_ball (mem_ball_self (half_pos (cutoffRadius_pos k)))

@[expose] def smoothConstant (n : ℕ) (a : ℝ) : OuterSmoothLoad n :=
  ⟨fun _ => a, show ContDiff ℝ ∞ (fun _ : Rn n => a) from contDiff_const⟩

include hT hn in
/-- Fatou's lemma bounds the whole column by the response to the constant
unit load. Each truncated column is integrated through the off-pole pairing. -/
theorem offDiagonalKernel_column_integrable {p : Rn n} (hp : p ∈ outerBall n) :
    IntegrableOn (fun x => offDiagonalKernel T hg (x, p)) (outerBall n) := by
  let μ := (volume : Measure (Rn n)).restrict (outerBall n)
  let G (x : Rn n) := offDiagonalKernel T hg (x, p)
  let f (k : ℕ) : OuterSmoothLoad n := ⟨fun x => 1 - poleCutoff p k x,
    contDiff_const.sub (poleCutoff p k).contDiff⟩
  let F (k : ℕ) (x : Rn n) := G x * (1 - poleCutoff p k x)
  have hG := offDiagonalKernel_column_measurable T hT hg hp
  have hN := offDiagonalKernel_nonneg T hT hn hg hp
  have hF (k : ℕ) : Measurable (F k) :=
    hG.mul (show ContDiff ℝ ∞ (f k).val from (f k).property).continuous.measurable
  have hPair (k : ℕ) := offDiagonalKernel_pairing_of_off_pole T hT hn hg hp (f k) (by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [poleCutoff_eq_one_near p k] with x hx
    change 1 - poleCutoff p k x = 0
    rw [show poleCutoff p k x = 1 from hx, sub_self])
  have hBound (k : ℕ) : (∫⁻ x, ENNReal.ofReal (F k x) ∂μ) ≤
      ENNReal.ofReal (T.smoothResponse hn hg (smoothConstant n 1) p) := by
    have hNonneg (x : Rn n) : 0 ≤ F k x := mul_nonneg (hN x) (sub_nonneg.mpr (poleCutoff p k).le_one)
    rw [← ofReal_integral_eq_lintegral_ofReal (hPair k).1 (Eventually.of_forall hNonneg), (hPair k).2]
    apply ENNReal.ofReal_le_ofReal (T.smoothResponse_mono hn hg ?_ hp)
    intro x _
    change 1 - poleCutoff p k x ≤ 1
    linarith [(poleCutoff p k).nonneg' x]
  have hLim (x : Rn n) : liminf (fun k => ENNReal.ofReal (F k x)) atTop = ENNReal.ofReal (G x) := by
    by_cases hx : x = p
    · subst x
      simp [F, G, offDiagonalKernel_diagonal, liminf_const]
    · have hEq : (fun k : ℕ => ENNReal.ofReal (F k x)) =ᶠ[atTop] fun _ => ENNReal.ofReal (G x) :=
        (poleCutoff_eventually_zero hx).mono fun k hk => by grind
      exact (liminf_congr hEq).trans (liminf_const _)
  refine ⟨hG.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  change (∫⁻ x, ENNReal.ofReal ‖G x‖ ∂μ) < (∞ : ℝ≥0∞)
  have hGN (x : Rn n) : ‖G x‖ = G x := Real.norm_of_nonneg (hN x)
  simp only [hGN]
  have hFatou := lintegral_liminf_le (μ := μ)
    (f := fun k x => ENNReal.ofReal (F k x)) (u := atTop) (fun k => (hF k).ennreal_ofReal)
  simpa only [hLim] using hFatou.trans_lt
    ((liminf_le_of_frequently_le' (Frequently.of_forall hBound)).trans_lt ENNReal.ofReal_lt_top)

end OAI.AnisotropicCalderonN
