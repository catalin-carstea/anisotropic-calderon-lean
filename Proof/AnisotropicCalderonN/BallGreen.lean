module

public import Proof.AnisotropicCalderonN.BallData
public import Proof.AnisotropicCalderonN.GreenOffDiagonal
public import Proof.AnisotropicCalderonN.OuterSmoothResponse
public import Proof.CalderonN.MetricVolumeDifferential

import Proof.AnisotropicCalderonN.GreenRepresentation
import Proof.AnisotropicCalderonN.WeakBallRegularity
import Proof.CalderonN.GreenWeak

public section

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} {g : MatrixField n}

@[expose] def sourceToSmoothLoad (n : ℕ) : AnnulusSource n →ₗ[ℝ] OuterSmoothLoad n where
  toFun f := ⟨f.val, f.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem source_mul_chartVolume (hg : IsAdmissibleMetric g)
    (f : AnnulusSource n) (x : Rn n) : f.val x * CalderonN.chartVolume g x = f.val x := by
  by_cases hx : x ∈ sourceShell n
  · have hNorm := (sourceShell_subset_exteriorAnnulus n hx).1.le
    simp [CalderonN.chartVolume, hg.euclidean_exterior x hNorm]
  · rw [show f.val x = 0 from f.property.2 hx, zero_mul]

theorem offDiagonalKernel_greenGerm [NeZero n] (T : WeakBallInverse g)
    (hT : WeakBallLocalRegularity T) (hn : 3 ≤ n) (hg : IsAdmissibleMetric g) :
    CalderonN.GreenGerm (outerBall n) g (offDiagonalKernel T hg) := by
  refine ⟨contDiffOn_offDiagonalKernel T hT hg, fun _ h => offDiagonalKernel_symmetric T hT hg h,
    fun p hp => ⟨(offDiagonalKernel_column_integrable T hT hn hg hp).locallyIntegrableOn, ?_⟩⟩
  intro u hu huC huB
  let f : OuterSmoothLoad n := ⟨fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g u x),
    (CalderonN.density_times_laplace_of_compact_test isOpen_ball
      ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩ hu huC huB).1.neg⟩
  have hTrace : EqOn u 0 (sphere 0 2) := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => Set.disjoint_left.mp sphere_disjoint_ball hx (huB h))
  have hRep := offDiagonalKernel_represents T hT hn hg hp f
  rw [T.smoothResponse_eq_classical hn hg f hu hTrace (fun _ _ => rfl) hp] at hRep
  convert hRep using 1
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro x _
  change offDiagonalKernel T hg (x, p) * (-CalderonN.laplace g u x) *
      CalderonN.chartVolume g x = offDiagonalKernel T hg (x, p) *
        (-(CalderonN.chartVolume g x * CalderonN.laplace g u x))
  ring

theorem BallDirichlet.eqOn_smoothResponse (D : BallDirichlet g) (T : WeakBallInverse g)
    (hn : 3 ≤ n) (hg : IsAdmissibleMetric g) (f : AnnulusSource n) :
    EqOn (D.solve f) (T.smoothResponse hn hg (sourceToSmoothLoad n f)) (outerBall n) := by
  obtain ⟨u, hu, he⟩ := D.smooth_extension f
  have hTrace : EqOn u 0 (sphere 0 2) :=
    (he.mono sphere_subset_closedBall).trans (D.zero_trace f)
  have hLap : EqOn (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g u x))
      (sourceToSmoothLoad n f).val (outerBall n) := by
    intro x hx
    have h := D.equation f hx
    change -CalderonN.laplace g (D.solve f) x = f.val x at h
    change -(CalderonN.chartVolume g x * CalderonN.laplace g u x) = f.val x
    rw [CalderonN.laplace_congrOn isOpen_ball (fun _ _ => rfl) (he.mono ball_subset_closedBall) hx,
      mul_comm, ← neg_mul, h, source_mul_chartVolume hg f x]
  exact (he.mono ball_subset_closedBall).symm.trans
    (T.smoothResponse_eq_classical hn hg (sourceToSmoothLoad n f) hu hTrace hLap).symm

/-- The genuine zero-Dirichlet inverse supplies the radius-two Green germ
and all the labelled exterior responses required by the fixed-ball route. -/
theorem BallDirichlet.exists_of_metric (hn : 3 ≤ n) (hg : IsAdmissibleMetric g) :
    Nonempty (BallDirichlet g) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨T⟩ := WeakBallInverse.exists_of_metric hn hg
  let hT := T.localRegularity hg
  let R := T.smoothResponse hn hg
  let solve := R.comp (sourceToSmoothLoad n)
  refine ⟨⟨offDiagonalKernel T hg, offDiagonalKernel_greenGerm T hT hn hg, solve, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    obtain ⟨u, hu, he, _⟩ := T.smoothResponse_spec hn hg (sourceToSmoothLoad n f)
    exact ⟨u, hu, he⟩
  · intro f x hx
    obtain ⟨u, _, he, hTrace, _⟩ := T.smoothResponse_spec hn hg (sourceToSmoothLoad n f)
    exact (he (sphere_subset_closedBall hx)).symm.trans (hTrace hx)
  · intro f x hx
    obtain ⟨u, _, he, _, hPDE, _⟩ := T.smoothResponse_spec hn hg (sourceToSmoothLoad n f)
    have heB : EqOn u (solve f) (outerBall n) := he.mono ball_subset_closedBall
    change -CalderonN.laplace g (solve f) x = f.val x
    rw [← CalderonN.laplace_congrOn isOpen_ball (g := g) (h := g) (fun _ _ => rfl) heB hx]
    have h := hPDE hx
    change -(CalderonN.chartVolume g x * CalderonN.laplace g u x) = f.val x at h
    apply mul_right_cancel₀ (Real.sqrt_pos.mpr (hg.posDef x).det_pos).ne'
    change -CalderonN.laplace g u x * CalderonN.chartVolume g x =
      f.val x * CalderonN.chartVolume g x
    rw [source_mul_chartVolume hg f x]
    calc
      _ = -(CalderonN.chartVolume g x * CalderonN.laplace g u x) := by ring
      _ = _ := h
  · intro f p hp
    have h := offDiagonalKernel_represents T hT hn hg hp (sourceToSmoothLoad n f)
    change solve f p = _
    rw [← show (∫ x in outerBall n, offDiagonalKernel T hg (x, p) * f.val x) = solve f p from h]
    apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro x _
    change offDiagonalKernel T hg (x, p) * f.val x =
      offDiagonalKernel T hg (x, p) * f.val x * CalderonN.chartVolume g x
    rw [mul_assoc, source_mul_chartVolume hg f x]

end OAI.AnisotropicCalderonN
