module

public import Proof.AnisotropicCalderonN.GreenColumnMass

import Proof.AnisotropicCalderonN.DirichletResponse
import Proof.AnisotropicCalderonN.WeakBallRegularity
import Proof.CalderonN.GreenWeak
import Proof.CalderonPatch.GreenPoleScaledJet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- Adapted from Proof/CalderonPatch/NativeCapGreenKernel.lean at a4ac2651.
   Here the smooth loads, shrinking tests and Lebesgue pairing all live
   in one Euclidean ball. -/

public section

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} [NeZero n] {g : MatrixField n}
variable (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T)
variable (hn : 3 ≤ n) (hg : IsAdmissibleMetric g)
variable {p : Rn n} (hp : p ∈ outerBall n)

include hT hn hp in
private theorem integrable_column_mul (f : OuterSmoothLoad n) :
    IntegrableOn (fun x => offDiagonalKernel T hg (x, p) * f.val x) (outerBall n) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Rn n) 2).exists_bound_of_continuousOn
    (show ContDiff ℝ ∞ f.val from f.property).continuous.continuousOn
  exact (offDiagonalKernel_column_integrable T hT hn hg hp).mul_bdd
    (show ContDiff ℝ ∞ f.val from f.property).continuous.aestronglyMeasurable
    ((ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet (outerBall n))).mono
      fun _ hx => hC _ (ball_subset_closedBall hx))

private def columnIntegral : OuterSmoothLoad n →ₗ[ℝ] ℝ where
  toFun f := ∫ x in outerBall n, offDiagonalKernel T hg (x, p) * f.val x
  map_add' f h := by
    change (∫ x in outerBall n, offDiagonalKernel T hg (x, p) * (f.val x + h.val x)) = _
    simp only [mul_add, integral_add (integrable_column_mul T hT hn hg hp f)
      (integrable_column_mul T hT hn hg hp h)]
  map_smul' a f := by
    change (∫ x in outerBall n, offDiagonalKernel T hg (x, p) * (a * f.val x)) = _
    simp only [mul_left_comm (offDiagonalKernel T hg _), integral_const_mul, RingHom.id_apply, smul_eq_mul]

private def residual : OuterSmoothLoad n →ₗ[ℝ] ℝ :=
  (LinearMap.proj p).comp (T.smoothResponse hn hg) - columnIntegral T hT hn hg hp

private theorem residual_apply (f : OuterSmoothLoad n) :
    residual T hT hn hg hp f = T.smoothResponse hn hg f p -
      ∫ x in outerBall n, offDiagonalKernel T hg (x, p) * f.val x := rfl

private theorem residual_bound (f : OuterSmoothLoad n) {ε : ℝ}
    (hf : ∀ x ∈ outerBall n, |f.val x| ≤ ε) :
    |residual T hT hn hg hp f| ≤
      (T.smoothResponse hn hg (smoothConstant n 1) p +
        ∫ x in outerBall n, offDiagonalKernel T hg (x, p)) * ε := by
  let one := smoothConstant n 1
  have hUpper := T.smoothResponse_mono hn hg (f := f) (h := ε • one) (fun x hx => by
    change f.val x ≤ ε * 1
    rw [mul_one]
    exact (le_abs_self _).trans (hf x hx)) hp
  have hLower := T.smoothResponse_mono hn hg (f := (-ε) • one) (h := f) (fun x hx => by
    change -ε * 1 ≤ f.val x
    rw [mul_one]
    exact (abs_le.mp (hf x hx)).1) hp
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, neg_mul] at hUpper hLower
  have hValue : |T.smoothResponse hn hg f p| ≤ ε * T.smoothResponse hn hg one p :=
    abs_le.mpr ⟨hLower, hUpper⟩
  have hIntegral : |∫ x in outerBall n, offDiagonalKernel T hg (x, p) * f.val x| ≤
      ε * ∫ x in outerBall n, offDiagonalKernel T hg (x, p) := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((offDiagonalKernel_column_integrable T hT hn hg hp).const_mul ε)
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet (outerBall n))] with x hx
    have hG := offDiagonalKernel_nonneg T hT hn hg hp x
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hG, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hf x hx) hG
  rw [residual_apply, sub_eq_add_neg]
  calc
    _ ≤ |T.smoothResponse hn hg f p| +
        |∫ x in outerBall n, offDiagonalKernel T hg (x, p) * f.val x| := by
      simpa only [abs_neg] using abs_add_le (T.smoothResponse hn hg f p)
        (-(∫ x in outerBall n, offDiagonalKernel T hg (x, p) * f.val x))
    _ ≤ _ := (add_le_add hValue hIntegral).trans_eq (by dsimp [one]; ring)

private theorem residual_eq_zero_of_value_zero (f : OuterSmoothLoad n) (hf : f.val p = 0) :
    residual T hT hn hg hp f = 0 := by
  let c := T.smoothResponse hn hg (smoothConstant n 1) p +
    ∫ x in outerBall n, offDiagonalKernel T hg (x, p)
  have hc : 0 ≤ c := by
    apply add_nonneg _ (integral_nonneg (offDiagonalKernel_nonneg T hT hn hg hp))
    simpa only [map_zero, Pi.zero_apply] using
      T.smoothResponse_mono hn hg (f := 0) (h := smoothConstant n 1) (fun _ _ => zero_le_one) hp
  by_contra h
  let R := residual T hT hn hg hp
  have hPos : 0 < |R f| := abs_pos.mpr h
  let ε := |R f| / (c + 1)
  have hε : 0 < ε := div_pos hPos (by positivity)
  have hCont : Continuous (fun x => |f.val x|) :=
    (show ContDiff ℝ ∞ f.val from f.property).continuous.abs
  have hN : {x | |f.val x| < ε} ∈ 𝓝 p :=
    (hCont.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp [hf, hε])
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp hN
  let χ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let a : OuterSmoothLoad n := ⟨fun x => f.val x * (1 - χ x),
    (show ContDiff ℝ ∞ f.val from f.property).mul (contDiff_const.sub χ.contDiff)⟩
  let b : OuterSmoothLoad n := ⟨fun x => f.val x * χ x,
    (show ContDiff ℝ ∞ f.val from f.property).mul χ.contDiff⟩
  have hOff : p ∉ tsupport a.val := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (mem_ball_self (by positivity : 0 < r / 4))] with x hx
    change f.val x * (1 - χ x) = 0
    rw [show χ x = 1 from hx, sub_self, mul_zero]
  have hZero : R a = 0 := by
    change residual T hT hn hg hp a = 0
    rw [residual_apply, (offDiagonalKernel_pairing_of_off_pole T hT hn hg hp a hOff).2, sub_self]
  have hSplit : f = a + b := by
    apply Subtype.ext
    funext x
    change f.val x = f.val x * (1 - χ x) + f.val x * χ x
    ring
  have hR' : R f = R b := by
    conv_lhs => rw [hSplit, map_add, hZero, zero_add]
  have hSmall (x : Rn n) : |b.val x| ≤ ε := by
    change |f.val x * χ x| ≤ ε
    by_cases hx : x ∈ tsupport (χ : Rn n → ℝ)
    · rw [χ.tsupport_eq] at hx
      have hb : |f.val x| < ε := hR (closedBall_subset_ball (half_lt_self hr) hx)
      rw [abs_mul, abs_of_nonneg (χ.nonneg' x)]
      exact (mul_le_mul_of_nonneg_left χ.le_one (abs_nonneg _)).trans (by simpa only [mul_one] using hb.le)
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, abs_zero]
      exact hε.le
  have hBd := residual_bound T hT hn hg hp b (fun x _ => hSmall x)
  change |R b| ≤ c * ε at hBd
  rw [← hR'] at hBd
  have he : ε * (c + 1) = |R f| := div_mul_cancel₀ _ (by positivity)
  linarith [show ε * (c + 1) = c * ε + ε by ring]

private theorem residual_eq_mul_value (f : OuterSmoothLoad n) :
    residual T hT hn hg hp f = f.val p * residual T hT hn hg hp (smoothConstant n 1) := by
  have h := residual_eq_zero_of_value_zero T hT hn hg hp
    (f - f.val p • smoothConstant n 1) (by
      change f.val p - f.val p * 1 = 0
      ring)
  rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h

include hg hp in
/-- Compact tests with quadratic scaling have uniformly bounded weighted
Laplacians and retain a nonzero load value at the pole. -/
private theorem exists_shrinking_laplace_tests :
    ∃ (v : ℕ → Rn n → ℝ) (f : ℕ → OuterSmoothLoad n) (B : ℝ), 0 ≤ B ∧
      (∀ k, ContDiff ℝ ∞ (v k) ∧ EqOn (v k) 0 (sphere 0 2) ∧ v k p = 0 ∧
        (f k).val = (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g (v k) x))) ∧
      (∀ k, (f k).val p = -(CalderonN.chartVolume g p * (n : ℝ))) ∧
      (∀ k x, |(f k).val x| ≤ B) ∧
      (∀ x ≠ p, ∀ᶠ k : ℕ in atTop, (f k).val x = 0) := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hp)
  let ρ := min (r / 2) 1
  have hρ : 0 < ρ := lt_min (half_pos hr) zero_lt_one
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let s (k : ℕ) := ρ * cutoffRadius k
  have hs (k : ℕ) : 0 < s k := mul_pos hρ (cutoffRadius_pos k)
  have hsρ (k : ℕ) : s k ≤ ρ := by
    apply mul_le_of_le_one_right hρ.le
    unfold cutoffRadius
    exact (div_le_one (by positivity : 0 < (k : ℝ) + 1)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hs1 (k : ℕ) : s k ≤ 1 := (hsρ k).trans (min_le_right _ _)
  have hsLim : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (tendsto_const_nhds (x := ρ)).mul cutoffRadius_tendsto_zero
  let K := closedBall p ρ
  have hKB : K ⊆ outerBall n := (closedBall_subset_ball hρr).trans hBall
  obtain ⟨φ, hφ, hφc, hφS, hφ0, hφLap⟩ :=
    CalderonPatch.GreenPole.exists_compact_laplace_test (hg.posDef p)
  obtain ⟨M, hM, hJet⟩ := CalderonPatch.GreenPole.scaledTest_uniform_jets hφ hφc
  obtain ⟨A, hA, hLap⟩ := CalderonPatch.GreenPole.exists_laplace_bound_of_uniform_jets isOpen_univ
    (isCompact_closedBall p ρ) (subset_univ _) hg.smoothMetric hM
  obtain ⟨D, hD⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn
    (contDiff_chartVolume hg).continuous.continuousOn
  let v (k : ℕ) := CalderonPatch.GreenPole.scaledTest φ p (s k)
  have hv (k : ℕ) : ContDiff ℝ ∞ (v k) := CalderonPatch.GreenPole.scaledTest_contDiff hφ p (s k)
  have hSupport (k : ℕ) : tsupport (v k) ⊆ closedBall p (s k) :=
    CalderonPatch.GreenPole.scaledTest_tsupport hφS p (hs k)
  have hSupportK (k : ℕ) : tsupport (v k) ⊆ K :=
    (hSupport k).trans (closedBall_subset_closedBall (hsρ k))
  have hVc (k : ℕ) : HasCompactSupport (v k) :=
    (isCompact_closedBall p ρ).of_isClosed_subset (isClosed_tsupport _) (hSupportK k)
  have hLoad (k : ℕ) := CalderonN.density_times_laplace_of_compact_test isOpen_univ
    hg.smoothMetric (hv k) (hVc k) (subset_univ _)
  let f (k : ℕ) : OuterSmoothLoad n :=
    ⟨fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g (v k) x), (hLoad k).1.neg⟩
  refine ⟨v, f, max D 0 * A, mul_nonneg (le_max_right _ _) hA, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨hv k, ?_, ?_, rfl⟩
    · intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun h => Set.disjoint_left.mp sphere_disjoint_ball
        hx (hKB (hSupportK k h)))
    · simp [v, CalderonPatch.GreenPole.scaledTest, hφ0]
  · intro k
    change -(CalderonN.chartVolume g p * CalderonN.laplace g (v k) p) = _
    rw [hφLap (s k) (hs k)]
  · intro k x
    change |-(CalderonN.chartVolume g x * CalderonN.laplace g (v k) x)| ≤ _
    rw [abs_neg, abs_mul]
    by_cases hx : x ∈ K
    · exact mul_le_mul ((hD x hx).trans (le_max_left _ _))
        (hLap (v k) (hv k) (hJet p (s k) (hs k) (hs1 k)) x hx) (abs_nonneg _) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hSupportK k (CalderonN.tsupport_laplace_subset g _ h))),
        abs_zero, mul_zero]
      exact mul_nonneg (le_max_right _ _) hA
  · intro x hx
    filter_upwards [hsLim.eventually (eventually_lt_nhds (dist_pos.mpr hx))] with k hk
    change -(CalderonN.chartVolume g x * CalderonN.laplace g (v k) x) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h =>
      hk.not_ge (mem_closedBall.mp (hSupport k (CalderonN.tsupport_laplace_subset g _ h)))),
      mul_zero, neg_zero]

private theorem residual_const_eq_zero :
    residual T hT hn hg hp (smoothConstant n 1) = 0 := by
  obtain ⟨v, f, B, _, hv, hfp, hB, hOff⟩ := exists_shrinking_laplace_tests hg hp
  let a := residual T hT hn hg hp (smoothConstant n 1)
  let G (x : Rn n) := offDiagonalKernel T hg (x, p)
  have hEq (k : ℕ) : (∫ x in outerBall n, G x * (f k).val x) =
      (CalderonN.chartVolume g p * (n : ℝ)) * a := by
    obtain ⟨hSmooth, htrace, hvp, hf⟩ := hv k
    have hSol := T.smoothResponse_eq_classical hn hg (f k) hSmooth htrace
      (fun x _ => (congrFun hf x).symm) hp
    have hR := residual_eq_mul_value T hT hn hg hp (f k)
    rw [residual_apply, hSol, hvp, hfp k] at hR
    change 0 - (∫ x in outerBall n, G x * (f k).val x) =
      -(CalderonN.chartVolume g p * (n : ℝ)) * a at hR
    linarith
  have hPoint : ∀ᵐ x ∂(volume : Measure (Rn n)), x ≠ p := by
    let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [ae_iff]
    simp
  have hae : ∀ᵐ x ∂volume.restrict (outerBall n), x ≠ p := ae_restrict_of_ae hPoint
  have hLim : Tendsto (fun k => ∫ x in outerBall n, G x * (f k).val x) atTop (𝓝 0) := by
    rw [← integral_zero (μ := volume.restrict (outerBall n)) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun x => B * |G x|)
    · exact fun k => (integrable_column_mul T hT hn hg hp (f k)).aestronglyMeasurable
    · exact (offDiagonalKernel_column_integrable T hT hn hg hp).abs.const_mul B
    · intro k
      filter_upwards with x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB k x) (abs_nonneg _)
    · filter_upwards [hae] with x hx
      exact tendsto_const_nhds.congr' ((hOff x hx).mono fun k hk => by simp [hk])
  have hZero := tendsto_nhds_unique (tendsto_const_nhds.congr (fun k => (hEq k).symm)) hLim
  have hVol : 0 < CalderonN.chartVolume g p := Real.sqrt_pos.mpr (hg.posDef p).det_pos
  exact (mul_eq_zero.mp hZero).resolve_left (mul_pos hVol (by exact_mod_cast NeZero.pos n)).ne'

include hT hp in
theorem offDiagonalKernel_represents (f : OuterSmoothLoad n) :
    (∫ x in outerBall n, offDiagonalKernel T hg (x, p) * f.val x) =
      T.smoothResponse hn hg f p := by
  have h := residual_eq_mul_value T hT hn hg hp f
  rw [residual_const_eq_zero T hT hn hg hp, mul_zero, residual_apply, sub_eq_zero] at h
  exact h.symm

end OAI.AnisotropicCalderonN
