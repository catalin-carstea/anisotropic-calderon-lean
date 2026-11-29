module

public import Proof.AnisotropicCalderonN.GreenOffDiagonal
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.Restriction

import Proof.AnisotropicCalderonN.DirichletResponse
import Proof.CalderonN.EllipticCalculus
import Proof.CalderonN.GreenWeak
import Proof.CalderonN.SobolevInteriorRepresentative
import Proof.CalderonN.UniformEllipticExtension
import Proof.CalderonN.WholeSpaceRegularity
import Proof.CalderonPatch.LocalizedSobolevReadings
import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.CompactSupport
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/- The interior Sobolev argument adapts Proof/CalderonPatch/InteriorChartHigher.lean
   at a4ac2651. There is no change of coordinates or of the underlying measure. -/

public section

noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient Matrix.Norms.Elementwise Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} {g : MatrixField n}

theorem outerCoefficient_eq_one (hg : IsAdmissibleMetric g) {x : Rn n} (hx : 1 ≤ ‖x‖) :
    outerCoefficient g x = 1 := by
  ext i j
  simp only [outerCoefficient, CalderonN.divergenceCoeff, CalderonN.chartVolume,
    hg.euclidean_exterior x hx, Matrix.det_one, Real.sqrt_one, inv_one, one_mul]

private theorem outerCoefficient_sub_one_hasCompactSupport (hg : IsAdmissibleMetric g) :
    HasCompactSupport (fun x => outerCoefficient g x - 1) := by
  apply (isCompact_closedBall (0 : Rn n) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra h
  have h₁ : 1 ≤ ‖x‖ := (lt_of_not_ge (fun hle => h (mem_closedBall_zero_iff.mpr hle))).le
  exact hx (by simp [outerCoefficient_eq_one hg h₁])

private theorem exists_globalCoefficientBounds [NeZero n] (hg : IsAdmissibleMetric g) :
    ∃ lo hi K, UniformlyEllipticOn univ (outerCoefficient g) lo hi ∧
      ∀ i j, LipschitzWith K (fun x => outerCoefficient g x i j) := by
  obtain ⟨lo, hi, hE⟩ := exists_uniformEllipticOn_outerBall hg
  obtain ⟨K, hK⟩ := CalderonN.exists_lipschitz_entries ((contDiff_outerCoefficient hg).sub
    (contDiff_const (c := (1 : CalderonN.Mat n)))) (outerCoefficient_sub_one_hasCompactSupport hg)
  refine ⟨min lo 1, max hi 1, K, ?_, ?_⟩
  · refine ⟨lt_min hE.pos zero_lt_one, (min_le_left _ _).trans (hE.le.trans (le_max_left _ _)), ?_⟩
    intro x _
    by_cases hx : x ∈ outerBall n
    · exact ⟨fun ξ => (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (hE.lower_bound hx ξ), fun η ξ => (hE.upper_bound hx η ξ).trans
          (by gcongr; exact le_max_left _ _)⟩
    · have hnorm : 2 ≤ ‖x‖ := le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)
      rw [outerCoefficient_eq_one hg (le_trans (by norm_num) hnorm)]
      have hId : UniformlyEllipticOn (univ : Set (Rn n)) (fun _ => (1 : CalderonN.Mat n)) 1 1 :=
        uniformlyEllipticOn_const_one_one _
      exact ⟨fun ξ => (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (hId.lower_bound (mem_univ x) ξ), fun η ξ => (hId.upper_bound (mem_univ x) η ξ).trans
          (by gcongr; exact le_max_right _ _)⟩
  · intro i j
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (hK i j).dist_le_mul x y
    simpa only [Matrix.sub_apply, Real.dist_eq, sub_sub_sub_cancel_right] using h

theorem WeakBallInverse.test (T : WeakBallInverse g) (f : OuterBallL2 n)
    (ψ : 𝓓(outerBallOpens n, ℝ)) :
    (∫ x in outerBall n, matrixBilinearForm (outerCoefficient g x) (∇ (ψ : Rn n → ℝ) x)
      (W1p.gradient ((T.solution f : OuterBallH10 n) :
        W1p volume (outerBallOpens n) 2) x)) =
      ∫ x in outerBall n, f x * ψ x := by
  let v : OuterBallH10 n := ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have hv := (isWeakSolutionDirichlet_iff f (T.solution f)).mp (T.weak f) v
  rw [energyFormH1_def] at hv
  simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
    Pi.zero_apply, inner_zero_left, zero_mul, add_zero] at hv
  refine (integral_congr_ae ?_).trans (hv.trans (integral_congr_ae ?_))
  · filter_upwards [gradientTestFunctionLp_apply_ae (mu := (volume : Measure (Rn n))) 2 ψ] with x hx
    have hGradient : W1p.gradient (v : W1p volume (outerBallOpens n) 2) x =
        ∇ (ψ : Rn n → ℝ) x := by
      change W1p.gradient (W1p.ofTestFunctionₗ volume (outerBallOpens n) 2 ψ) x = _
      rw [W1p.gradient_ofTestFunctionₗ, hx]
    exact congrArg (fun ξ : Rn n => matrixBilinearForm (outerCoefficient g x) ξ
      (W1p.gradient (T.solution f : W1p volume (outerBallOpens n) 2) x)) hGradient.symm
  · filter_upwards [testFunctionLp_apply_ae (mu := (volume : Measure (Rn n))) 2 ψ] with x hx
    change f x * W1p.value (W1p.ofTestFunctionₗ volume (outerBallOpens n) 2 ψ) x = _
    rw [W1p.value_ofTestFunctionₗ, hx]

theorem WeakBallInverse.restrict_test_zero (T : WeakBallInverse g) {U : Opens (Rn n)}
    (hUB : U ≤ outerBallOpens n) (f : OuterBallL2 n) (hf : (f : Rn n → ℝ) =ᵐ[volume.restrict U] 0)
    (φ : 𝓓(U, ℝ)) :
    energyFormH1 (outerCoefficient g) 0 0
      (W1p.restrictL hUB (T.solution f : W1p volume (outerBallOpens n) 2))
      (W1p.ofTestFunctionₗ volume U 2 φ) = 0 := by
  let ψ : 𝓓(outerBallOpens n, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUB⟩
  let u : W1p volume (outerBallOpens n) 2 := T.solution f
  have hEq := T.test f ψ
  have hOff (x : Rn n) (hx : x ∉ (U : Set (Rn n))) :
      ψ x = 0 ∧ ∇ (ψ : Rn n → ℝ) x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)),
      gradient_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))⟩
  have hMeas : MeasurableSet (outerBall n) := isOpen_ball.measurableSet
  have hSub : (U : Set (Rn n)) ⊆ outerBall n := hUB
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hMeas hSub
      (fun x hx => by rw [(hOff x hx.2).2]; exact (matrixBilinearForm _).map_zero₂ _),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hMeas hSub
      (fun x hx => by rw [(hOff x hx.2).1, mul_zero])] at hEq
  have hFzero : (∫ x in (U : Set (Rn n)), f x * ψ x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with x hx
    simpa only [Pi.zero_apply, zero_mul] using congrArg (fun a : ℝ => a * ψ x) hx
  rw [hFzero] at hEq
  have hRead : energyFormH1 (outerCoefficient g) 0 0 (W1p.restrictL hUB u)
      (W1p.ofTestFunctionₗ volume U 2 φ) =
      ∫ x in (U : Set (Rn n)), matrixBilinearForm (outerCoefficient g x) (∇ (ψ : Rn n → ℝ) x)
        (W1p.gradient u x) := by
    rw [energyFormH1_def]
    apply integral_congr_ae
    filter_upwards [W1p.gradient_restrictL_ae hUB u,
      gradientTestFunctionLp_apply_ae (mu := (volume : Measure (Rn n))) 2 φ] with x hr hφ
    simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
      Pi.zero_apply, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply,
      W1p.gradient_ofTestFunctionₗ, hr, hφ]
    rfl
  exact hRead.trans hEq

/-- The actual weak inverse is locally smooth wherever its forcing
vanishes. The cutoffs read the same Sobolev class at every order. -/
theorem WeakBallInverse.exists_smooth_representative_of_zero_source [NeZero n]
    (T : WeakBallInverse g) (hg : IsAdmissibleMetric g) {U : Set (Rn n)}
    (hU : IsOpen U) (hUB : U ⊆ outerBall n)
    (f : OuterBallL2 n) (hf : (f : Rn n → ℝ) =ᵐ[volume.restrict U] 0) :
    ∃ u, ContDiffOn ℝ ∞ u U ∧ (T.value f : Rn n → ℝ) =ᵐ[volume.restrict U] u := by
  let O : Opens (Rn n) := ⟨U, hU⟩
  let H : Opens (Rn n) := ⊤
  let μ : Measure (Rn n) := volume
  let w := W1p.restrictL (show O ≤ outerBallOpens n from hUB)
    (T.solution f : W1p μ (outerBallOpens n) 2)
  have hw : (W1p.value w : Rn n → ℝ) =ᵐ[volume.restrict U] T.value f :=
    W1p.value_restrictL_ae hUB _
  have hWeak (φ : 𝓓(O, ℝ)) :
      energyFormH1 (outerCoefficient g) 0 0 w (W1p.ofTestFunctionₗ μ O 2 φ) =
        ∫ z in O, (0 : Lp ℝ 2 (μ.restrict O)) z * φ z := by
    rw [T.restrict_test_zero hUB f hf φ]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ.restrict O)] with z hz
    rw [hz, Pi.zero_apply, zero_mul]
  obtain ⟨lo, hi, K, hEll, hLip⟩ := exists_globalCoefficientBounds hg
  have hCoeff : MemLp (fun x => energyIntegrand (outerCoefficient g x) 0 0)
      ⊤ (μ.restrict H) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hEll.upper_nonneg
      (contDiff_outerCoefficient hg).continuous.aestronglyMeasurable aestronglyMeasurable_const
      aestronglyMeasurable_const (fun x _ => hEll.upper_bound (mem_univ x)) (by simp) (by simp)
  have hLocal (k : ℕ) {ψ : Rn n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
      (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :=
    CalderonPatch.exists_localized_sobolev_order hU (le_top : O ≤ H)
      (isBounded_ball.subset hUB) inter_subset_left (contDiff_outerCoefficient hg) hCoeff
      (CalderonN.exists_wholeSpace_higher_solution (contDiff_outerCoefficient hg)
        (outerCoefficient_sub_one_hasCompactSupport hg) hEll hLip)
      (contDiff_const (c := (0 : ℝ))) (Lp.coeFn_zero _ _ _) w hWeak
      (fun ζ hζ hζc hζs B hB hv hg =>
        W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by norm_num) hζ hB hv hg hζc hζs w)
      k hψ hψc hψU
  have hSmooth : ∃ u : Rn n → ℝ, ContDiffOn ℝ ∞ u U ∧
      u =ᵐ[volume.restrict U] (W1p.value w : Rn n → ℝ) := by
    apply CalderonN.exists_contDiffOn_ae_eq hU
    intro x hx
    obtain ⟨r, hr, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    let ρ := r / 2
    have hρ : 0 < ρ := half_pos hr
    have hK : closedBall x ρ ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hRU
    refine ⟨ρ, hρ, ball_subset_closedBall.trans hK, fun k => ?_⟩
    obtain ⟨ψ, hψ, hψc, hψU, hψOne⟩ :=
      CalderonN.Elliptic.exists_plateau_cutoff hU (isCompact_closedBall x ρ) hK
    obtain ⟨Z, _, hZ, _⟩ := hLocal k hψ hψc hψU
    let V : Opens (Rn n) := ⟨ball x ρ, isOpen_ball⟩
    let Z₀ := Wkp.lowerOrder k Z
    refine ⟨Wkp.restrictL (le_top : V ≤ H) k Z₀,
      (Wkp.value_restrictL_ae (le_top : V ≤ H) k Z₀).trans ?_⟩
    filter_upwards [hZ.filter_mono (ae_mono (Measure.restrict_mono_set _ (subset_univ (V : Set (Rn n))))),
      ae_restrict_mem V.isOpen.measurableSet] with z hz hzV
    change Wkp.value k (Wkp.lowerOrder k Z) z = _
    rw [← Wkp.value_succ, ← Wkp.value_firstOrder, hz,
      indicator_of_mem (show z ∈ (O : Set (Rn n)) from hK (ball_subset_closedBall hzV)),
      (hψOne z (ball_subset_closedBall hzV)).eq_of_nhds, one_mul]
  obtain ⟨u, hu, huEq⟩ := hSmooth
  exact ⟨u, hu, (huEq.trans hw).symm⟩

open OAI.AnisotropicCalderon.Regularity (divCoeffGradient
  divCoeffGradient_eq_zero_of_notMem_tsupport setIntegral_value_mul_eq_neg_var
  contDiff_coeff_gradient)

private theorem divCoeffGradient_metric {φ : Rn n → ℝ} (hg : IsAdmissibleMetric g)
    (hφ : ContDiff ℝ ∞ φ) (x : Rn n) :
    divCoeffGradient (outerCoefficient g) φ x = CalderonN.chartVolume g x * CalderonN.laplace g φ x := by
  rw [CalderonN.chartVolume_mul_laplace_eq_divergence isOpen_univ hg.smoothMetric
    hφ.contDiffOn (y := x) (mem_univ _)]
  unfold divCoeffGradient
  apply Finset.sum_congr rfl
  intro i _
  have hF : (fun y => matrixBilinearForm (outerCoefficient g y)
      (EuclideanSpace.basisFun (Fin n) ℝ i) (∇ φ y)) =
      fun y => CalderonN.divergenceFlux g φ y i := by
    funext y
    have hGrad (j : Fin n) : (∇ φ y) j = CalderonN.coordDeriv j φ y := by
      rw [CalderonN.coordDeriv, ← inner_gradient_left (𝕜 := ℝ)]
      simp only [CalderonN.axis, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    simp [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
      PiLp.single_apply, dotProduct, Matrix.mulVec, CalderonN.divergenceFlux,
      outerCoefficient, hGrad, ite_mul]
  rw [hF, ((contDiffOn_univ.mp (CalderonN.contDiffOn_divergenceFlux isOpen_univ
    hg.smoothMetric hφ.contDiffOn i)).differentiable (by simp) x).lineDeriv_eq_fderiv,
    EuclideanSpace.basisFun_apply]
  rfl

private theorem WeakBallInverse.integral_value_mul_laplace_zero
    (T : WeakBallInverse g) (hg : IsAdmissibleMetric g) {U : Set (Rn n)}
    (hUB : U ⊆ outerBall n) (f : OuterBallL2 n) (hf : (f : Rn n → ℝ) =ᵐ[volume.restrict U] 0)
    {φ : Rn n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x in U, T.value f x * (CalderonN.chartVolume g x * CalderonN.laplace g φ x) = 0 := by
  let a := outerCoefficient g
  let u : W1p volume (outerBallOpens n) 2 := T.solution f
  have ha := contDiff_outerCoefficient hg
  have hφB := hφU.trans hUB
  let ψ : 𝓓(outerBallOpens n, ℝ) := ⟨φ, hφ, hφc, hφB⟩
  obtain ⟨χ, hχ, hχc, hχB, hχOne⟩ :=
    CalderonN.Elliptic.exists_plateau_cutoff isOpen_ball hφc.isCompact hφB
  let χtest : 𝓓(outerBallOpens n, ℝ) := ⟨χ, hχ, hχc, hχB⟩
  have hVar := setIntegral_value_mul_eq_neg_var ha u hφ χtest
  have hLeft (x : Rn n) :
      W1p.value u x * (matrixBilinearForm (a x) (∇ χ x) (∇ φ x) +
        χ x * divCoeffGradient a φ x) = W1p.value u x * divCoeffGradient a φ x := by
    by_cases hx : x ∈ tsupport φ
    · have hχx := hχOne x hx
      have hGrad : ∇ χ x = 0 := by
        have hD : fderiv ℝ (fun _ : Rn n => (1 : ℝ)) x = 0 :=
          (hasFDerivAt_const (1 : ℝ) x).fderiv
        rw [gradient, hχx.fderiv_eq, hD, map_zero]
      have hOne : χ x = 1 := hχx.self_of_nhds
      simp [hOne, hGrad]
    · have hDiv : divCoeffGradient a φ x = 0 :=
        divCoeffGradient_eq_zero_of_notMem_tsupport ha hφ hx
      simp [gradient_of_notMem_tsupport hx, hDiv]
  have hRight (x : Rn n) :
      χ x * matrixBilinearForm (a x) (W1p.gradient u x) (∇ φ x) =
        matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) := by
    by_cases hx : x ∈ tsupport φ
    · have hOne : χ x = 1 := (hχOne x hx).self_of_nhds
      have hSym : (a x).IsSymm :=
        (CalderonN.divergenceMatrix_posDef g x (hg.posDef x)).isHermitian.isSymm
      rw [hOne, one_mul]
      conv_lhs => rw [← hSym.eq]
      exact matrixBilinearForm_transpose_apply _ _ _
    · simp [gradient_of_notMem_tsupport hx]
  have hR := T.test f ψ
  change (∫ x in outerBall n, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x)) =
    ∫ x in outerBall n, f x * φ x at hR
  have hMeas : MeasurableSet (outerBall n) := isOpen_ball.measurableSet
  have hZero : (∫ x in outerBall n, f x * φ x) = 0 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hMeas hUB
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hφU h)), mul_zero])]
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with x hx
    simp only [hx, Pi.zero_apply, zero_mul]
  change (∫ x in outerBall n, W1p.value u x *
      (matrixBilinearForm (a x) (∇ χ x) (∇ φ x) + χ x * divCoeffGradient a φ x)) =
        - ∫ x in outerBall n, χ x * matrixBilinearForm (a x) (W1p.gradient u x) (∇ φ x) at hVar
  simp_rw [hLeft, hRight, hR, hZero, neg_zero] at hVar
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hMeas hUB
    (fun x hx => by
      have hDiv : divCoeffGradient a φ x = 0 :=
        divCoeffGradient_eq_zero_of_notMem_tsupport ha hφ (fun h => hx.2 (hφU h))
      rw [hDiv, mul_zero])] at hVar
  simpa only [a, divCoeffGradient_metric hg hφ, WeakBallInverse.value, ContinuousLinearMap.comp_apply,
    W1p0.valueL_apply, u] using hVar

theorem WeakBallInverse.localRegularity [NeZero n] (T : WeakBallInverse g)
    (hg : IsAdmissibleMetric g) : WeakBallLocalRegularity T := by
  constructor
  intro U hU hUB f hf
  obtain ⟨u, hu, heq⟩ := T.exists_smooth_representative_of_zero_source hg hU hUB f hf
  refine ⟨u, ⟨hu, ?_⟩, heq⟩
  have hgU : CalderonN.SmoothMetric U g :=
    ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩
  let b (x : Rn n) := CalderonN.chartVolume g x * CalderonN.laplace g u x
  have hC : ContinuousOn b U := by
    refine (continuousOn_congr (fun x hx => CalderonN.chartVolume_mul_laplace_eq_divergence hU hgU hu hx)).mpr ?_
    exact (ContDiffOn.sum fun i _ => CalderonN.contDiffOn_coordDeriv
      (CalderonN.contDiffOn_divergenceFlux hU hgU hu i) hU i).continuousOn
  have hTest (φ : Rn n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφU : tsupport φ ⊆ U) : ∫ x, φ x • b x = 0 := by
    simp only [smul_eq_mul, b]
    rw [← CalderonN.integral_laplace_symmetric_of_compact_test hU hgU hu hφ hφc hφU]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU (CalderonN.tsupport_laplace_subset g φ h))),
        mul_zero, zero_mul])]
    calc
      _ = ∫ x in U, T.value f x * (CalderonN.chartVolume g x * CalderonN.laplace g φ x) := by
        apply integral_congr_ae
        filter_upwards [heq] with x hx
        rw [hx]
        ring
      _ = _ := T.integral_value_mul_laplace_zero hg hUB f hf hφ hφc hφU
  have hAE : b =ᵐ[volume.restrict U] 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr
      (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hC.locallyIntegrableOn hU.measurableSet) hTest)
  have hz := Measure.eqOn_open_of_ae_eq hAE hU hC continuousOn_const
  intro x hx
  exact (mul_eq_zero.mp (hz hx)).resolve_left (Real.sqrt_pos.mpr (hg.posDef x).det_pos).ne'

end OAI.AnisotropicCalderonN
