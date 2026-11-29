module

public import Proof.AnisotropicCalderonN.ClassicalWeakBall

public section

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} {g : MatrixField n}

@[expose] def outerSmoothLoads (n : ℕ) : Submodule ℝ (Rn n → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Rn n => (0 : ℝ))
    exact contDiff_const
  add_mem' := by
    intro f h hf hh
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ h from hh)
  smul_mem' := by
    intro a f hf
    exact contDiff_const.smul (show ContDiff ℝ ∞ f from hf)

abbrev OuterSmoothLoad (n : ℕ) := ↥(outerSmoothLoads n)

@[expose] def outerSmoothLoadL (n : ℕ) : OuterSmoothLoad n →ₗ[ℝ] OuterBallL2 n where
  toFun f := outerSmoothLoad f.property
  map_add' f h := by
    apply Lp.ext
    filter_upwards [outerSmoothLoad_ae (f + h).property, outerSmoothLoad_ae f.property,
      outerSmoothLoad_ae h.property, Lp.coeFn_add (outerSmoothLoad f.property)
        (outerSmoothLoad h.property)] with x hAdd hf hh hLp
    rw [hAdd, hLp, Pi.add_apply, hf, hh]
    rfl
  map_smul' a f := by
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [outerSmoothLoad_ae (a • f).property, outerSmoothLoad_ae f.property,
      Lp.coeFn_smul a (outerSmoothLoad f.property)] with x hSmul hf hLp
    rw [hSmul, hLp, Pi.smul_apply, hf]
    rfl

theorem outerSmoothLoadL_ae (f : OuterSmoothLoad n) :
    (outerSmoothLoadL n f : Rn n → ℝ) =ᵐ[volume.restrict (outerBall n)] f.val :=
  outerSmoothLoad_ae f.property

theorem outerSmoothLoadL_apply (f : OuterSmoothLoad n) :
    outerSmoothLoadL n f = outerSmoothLoad f.property := rfl

theorem outerSmoothLoadL_mono {f h : OuterSmoothLoad n} (hfh : ∀ x ∈ outerBall n, f.val x ≤ h.val x) :
    outerSmoothLoadL n f ≤ outerSmoothLoadL n h := by
  rw [← Lp.coeFn_le]
  filter_upwards [outerSmoothLoadL_ae f, outerSmoothLoadL_ae h,
    ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet (outerBall n))] with x hf hh hx
  exact hf ▸ hh ▸ hfh x hx

variable (T : WeakBallInverse g) (hn : 3 ≤ n) (hg : IsAdmissibleMetric g)

private def globalRepresentative (f : OuterSmoothLoad n) : Rn n → ℝ :=
  (T.exists_classical_load hn hg f.property).choose

private theorem globalRepresentative_spec (f : OuterSmoothLoad n) :
    let u := globalRepresentative T hn hg f
    ContDiff ℝ ∞ u ∧ EqOn u 0 (sphere 0 2) ∧
      EqOn (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g u x)) f.val (outerBall n) ∧
      (T.value (outerSmoothLoadL n f) : Rn n → ℝ) =ᵐ[volume.restrict (outerBall n)] u :=
  (T.exists_classical_load hn hg f.property).choose_spec

private def response (f : OuterSmoothLoad n) : Rn n → ℝ :=
  (outerBall n).indicator (globalRepresentative T hn hg f)

private theorem response_ae (f : OuterSmoothLoad n) :
    (T.value (outerSmoothLoadL n f) : Rn n → ℝ) =ᵐ[volume.restrict (outerBall n)]
      response T hn hg f := by
  refine (globalRepresentative_spec T hn hg f).2.2.2.trans ?_
  filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet (outerBall n))] with x hx
  exact (indicator_of_mem hx _).symm

private theorem response_smooth (f : OuterSmoothLoad n) :
    ContDiffOn ℝ ∞ (response T hn hg f) (outerBall n) :=
  (globalRepresentative_spec T hn hg f).1.contDiffOn.congr fun _ hx => indicator_of_mem hx _

/-- Use the canonical classical representative on the ball and extend
by zero outside. Equality in L² makes this assignment linear. -/
def WeakBallInverse.smoothResponse : OuterSmoothLoad n →ₗ[ℝ] (Rn n → ℝ) where
  toFun := response T hn hg
  map_add' f h := by
    funext x
    by_cases hx : x ∈ outerBall n
    · have he := response_ae T hn hg (f + h)
      rw [map_add, map_add] at he
      have hAE := he.symm.trans ((Lp.coeFn_add _ _).trans
        ((response_ae T hn hg f).add (response_ae T hn hg h)))
      exact Measure.eqOn_open_of_ae_eq hAE isOpen_ball (response_smooth T hn hg _).continuousOn
        ((response_smooth T hn hg f).continuousOn.add (response_smooth T hn hg h).continuousOn) hx
    · simp [response, indicator_of_notMem hx]
  map_smul' a f := by
    funext x
    rw [RingHom.id_apply]
    by_cases hx : x ∈ outerBall n
    · have he := response_ae T hn hg (a • f)
      rw [map_smul, map_smul] at he
      have hAE := he.symm.trans ((Lp.coeFn_smul a _).trans ((EventuallyEq.rfl : (fun _ : Rn n => a)
        =ᵐ[volume.restrict (outerBall n)] (fun _ => a)).smul (response_ae T hn hg f)))
      exact Measure.eqOn_open_of_ae_eq hAE isOpen_ball (response_smooth T hn hg _).continuousOn
        ((response_smooth T hn hg f).continuousOn.const_smul a) hx
    · simp [response, indicator_of_notMem hx]

theorem WeakBallInverse.smoothResponse_ae (f : OuterSmoothLoad n) :
    (T.value (outerSmoothLoadL n f) : Rn n → ℝ) =ᵐ[volume.restrict (outerBall n)]
      T.smoothResponse hn hg f := response_ae T hn hg f

theorem WeakBallInverse.smoothResponse_smooth (f : OuterSmoothLoad n) :
    ContDiffOn ℝ ∞ (T.smoothResponse hn hg f) (outerBall n) := response_smooth T hn hg f

theorem WeakBallInverse.smoothResponse_spec (f : OuterSmoothLoad n) :
    ∃ u, ContDiff ℝ ∞ u ∧ EqOn u (T.smoothResponse hn hg f) (closedBall 0 2) ∧
      EqOn u 0 (sphere 0 2) ∧
      EqOn (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g u x)) f.val (outerBall n) ∧
      (T.value (outerSmoothLoadL n f) : Rn n → ℝ) =ᵐ[volume.restrict (outerBall n)] u := by
  obtain ⟨hu, hzero, hEq, hAE⟩ := globalRepresentative_spec T hn hg f
  refine ⟨globalRepresentative T hn hg f, hu, ?_, hzero, hEq, hAE⟩
  intro x hx
  change globalRepresentative T hn hg f x = (outerBall n).indicator _ x
  by_cases hb : x ∈ outerBall n
  · rw [indicator_of_mem hb]
  · rw [indicator_of_notMem hb]
    rw [← ball_union_sphere] at hx
    exact hzero (hx.resolve_left hb)

theorem WeakBallInverse.smoothResponse_eq_classical (f : OuterSmoothLoad n)
    {u : Rn n → ℝ} (hu : ContDiff ℝ ∞ u) (htrace : EqOn u 0 (sphere 0 2))
    (hEq : EqOn (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g u x))
        f.val (outerBall n)) :
    EqOn (T.smoothResponse hn hg f) u (outerBall n) :=
  Measure.eqOn_open_of_ae_eq ((T.smoothResponse_ae hn hg f).symm.trans
    (T.ae_eq_classical hn hg f.property hu htrace hEq)) isOpen_ball
    (response_smooth T hn hg f).continuousOn hu.continuous.continuousOn

theorem WeakBallInverse.smoothResponse_mono {f h : OuterSmoothLoad n}
    (hfh : ∀ x ∈ outerBall n, f.val x ≤ h.val x) {p : Rn n} (hp : p ∈ outerBall n) :
    T.smoothResponse hn hg f p ≤ T.smoothResponse hn hg h p := by
  let : NeZero n := ⟨by omega⟩
  let load := h - f
  obtain ⟨u, hu, _, hTrace, _, hAE⟩ := T.smoothResponse_spec hn hg load
  have hLoad : 0 ≤ outerSmoothLoadL n load := by
    change 0 ≤ outerSmoothLoadL n (h-f)
    rw [map_sub]
    exact sub_nonneg.mpr (outerSmoothLoadL_mono hfh)
  have hWeak := (Lp.coeFn_nonneg _).mpr
    (T.value_nonneg_of_classical hg hLoad hu.continuous hTrace hAE)
  have hMax : (fun x => max 0 (T.smoothResponse hn hg load x)) =ᵐ[volume.restrict (outerBall n)]
      T.smoothResponse hn hg load := by
    filter_upwards [hWeak, T.smoothResponse_ae hn hg load] with x hx hRead
    rw [hRead, Pi.zero_apply] at hx
    exact max_eq_right hx
  have hc := (response_smooth T hn hg load).continuousOn
  have hPoint := max_eq_right_iff.mp
    (Measure.eqOn_open_of_ae_eq hMax isOpen_ball (continuousOn_const.sup hc) hc hp)
  change 0 ≤ T.smoothResponse hn hg (h-f) p at hPoint
  rw [map_sub, Pi.sub_apply] at hPoint
  exact sub_nonneg.mp hPoint

end OAI.AnisotropicCalderonN
