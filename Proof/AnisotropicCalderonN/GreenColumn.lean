module

public import Proof.AnisotropicCalderonN.ClassicalWeakBall
public import Proof.AnisotropicCalderonN.GreenOffDiagonal

import Proof.AnisotropicCalderonN.WeakBallRegularity
import Proof.CalderonN.EllipticCalculus

public section

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} [NeZero n] {g : MatrixField n}

theorem offDiagonalKernel_ae_eq_column (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T)
    (hg : IsAdmissibleMetric g) {U : EvaluationDomain n} {p : Rn n} (hp : p ∈ U.set) :
    (fun x => offDiagonalKernel T hg (x, p)) =ᵐ[volume.restrict (outerBall n \ closure U.set)]
      T.value (U.source hg p) := by
  let V : EvaluationDomain n := ⟨outerBall n \ closure U.set,
    isOpen_ball.sdiff isClosed_closure, sdiff_subset⟩
  have hVU : Disjoint V.set U.set := disjoint_left.mpr fun x hx h => hx.2 (subset_closure h)
  obtain ⟨v, hv, hvAE⟩ := hT.harmonic V.isOpen V.subset (U.source hg p)
    (V.source_ae_zero_on_disjoint U hVU hg p)
  have hEq : (fun x => offDiagonalKernel T hg (x, p)) =ᵐ[volume.restrict V.set] v :=
    (ae_restrict_iff' V.isOpen.measurableSet).mpr (Eventually.of_forall fun x hx =>
      (offDiagonalKernel_eq_pair T hT hg hVU hx hp).trans (V.source_pair hg hx hv hvAE))
  exact hEq.trans hvAE.symm

theorem offDiagonalKernel_diagonal (T : WeakBallInverse g) (hg : IsAdmissibleMetric g) (p : Rn n) :
    offDiagonalKernel T hg (p, p) = 0 :=
  offDiagonalKernel_eq_zero T hg (fun h => h.2.2 rfl)

theorem offDiagonalKernel_column_measurable (T : WeakBallInverse g)
    (hT : WeakBallLocalRegularity T) (hg : IsAdmissibleMetric g) {p : Rn n} (hp : p ∈ outerBall n) :
    Measurable (fun x => offDiagonalKernel T hg (x, p)) := by
  classical
  let V := outerBall n \ {p}
  let G (x : Rn n) := offDiagonalKernel T hg (x, p)
  have hG : ContinuousOn G V :=
    (contDiffOn_offDiagonalKernel T hT hg).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx.1, hp, notMem_singleton_iff.mp hx.2⟩)
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have he : V.piecewise G 0 = G := by
    funext x
    by_cases hx : x ∈ V
    · exact piecewise_eq_of_mem _ _ _ hx
    · rw [piecewise_eq_of_notMem _ _ _ hx, Pi.zero_apply]
      have hx' : (x, p) ∉ CalderonN.OffDiagonal (outerBall n) := fun h =>
        hx ⟨h.1, notMem_singleton_iff.mpr h.2.2⟩
      exact (offDiagonalKernel_eq_zero T hg hx').symm
  change Measurable G
  rw [← he]
  exact hG.measurable_piecewise continuousOn_const hV.measurableSet

/-- Away from the pole, the kernel represents the smooth-data inverse.
The auxiliary harmonic read is chosen disjoint from the source support. -/
theorem offDiagonalKernel_off_pole_pairing (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T)
    (hg : IsAdmissibleMetric g) {p : Rn n} (hp : p ∈ outerBall n)
    {f u : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (heq : EqOn (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g u x)) f (outerBall n))
    (huAE : (T.value (outerSmoothLoad hf) : Rn n → ℝ) =ᵐ[volume.restrict (outerBall n)] u)
    (hpf : p ∉ tsupport f) :
    IntegrableOn (fun x => offDiagonalKernel T hg (x, p) * f x) (outerBall n) ∧
      (∫ x in outerBall n, offDiagonalKernel T hg (x, p) * f x) = u p := by
  let F := outerSmoothLoad hf
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.inter (isClosed_tsupport f).isOpen_compl).mem_nhds
      (show p ∈ outerBall n ∩ (tsupport f)ᶜ from ⟨hp, hpf⟩))
  let U : EvaluationDomain n := ⟨ball p (r / 2), isOpen_ball,
    (ball_subset_ball (half_le_self hr.le)).trans (hBall.trans inter_subset_left)⟩
  have hpU : p ∈ U.set := mem_ball_self (half_pos hr)
  have hClosure : closure U.set ⊆ ball p r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
      |>.trans (closedBall_subset_ball (half_lt_self hr))
  have hZ : ∀ x ∈ closure U.set, f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (hBall (hClosure hx)).2
  have huH : CalderonN.Harmonic U.set g u := by
    refine ⟨hu.contDiffOn, fun x hx => ?_⟩
    have h := heq (U.subset hx)
    change -(CalderonN.chartVolume g x * CalderonN.laplace g u x) = f x at h
    rw [hZ x (subset_closure hx), neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.mpr (hg.posDef x).det_pos).ne'
  have hPair := U.source_pair hg hpU huH (ae_restrict_of_ae_restrict_of_subset U.subset huAE)
  rw [← T.value_inner_symm hg, MeasureTheory.L2.inner_def] at hPair
  have hProd : Integrable (fun x => T.value (U.source hg p) x * F x)
      (volume.restrict (outerBall n)) := by
    simpa only [RCLike.inner_apply, conj_trivial, coe_outerBallOpens] using
      MeasureTheory.L2.integrable_inner (𝕜 := ℝ) F (T.value (U.source hg p))
  have hAE : (fun x => T.value (U.source hg p) x * F x) =ᵐ[volume.restrict (outerBall n)]
      (fun x => offDiagonalKernel T hg (x, p) * f x) := by
    have hOff := (offDiagonalKernel_ae_eq_column T hT hg hpU).symm
    have hRestrict : (volume.restrict (outerBall n)).restrict (closure U.set)ᶜ =
        volume.restrict (outerBall n \ closure U.set) := by
      rw [Measure.restrict_restrict isClosed_closure.measurableSet.compl, inter_comm]
      rfl
    rw [← hRestrict] at hOff
    have hAway := (ae_restrict_iff' isClosed_closure.measurableSet.compl).mp hOff
    filter_upwards [outerSmoothLoad_ae hf, hAway] with x hxF hxG
    change F x = f x at hxF
    rw [hxF]
    by_cases hx : x ∈ closure U.set
    · rw [hZ x hx, mul_zero, mul_zero]
    · rw [hxG hx]
  refine ⟨hProd.congr hAE, ?_⟩
  rw [← integral_congr_ae hAE]
  simpa [F, mul_comm] using hPair

end OAI.AnisotropicCalderonN
