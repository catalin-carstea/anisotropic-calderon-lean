module

public import Proof.AnisotropicCalderonN.WeakBallComparison

import Proof.AnisotropicCalderonN.DirichletResponse
import Proof.AnisotropicCalderonN.OuterBallCalculus
import Proof.AnisotropicCalderonN.WeakBallRegularity
import Proof.CalderonN.EllipticCalculus
import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

public section

noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} {g : MatrixField n}

private def outerCutoff (n : ℕ) : ContDiffBump (0 : Rn n) where
  rIn := 3
  rOut := 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def outerSmoothTest {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) :
    𝓓((⊤ : Opens (Rn n)), ℝ) where
  toFun := fun x => outerCutoff n x * f x
  contDiff' := (outerCutoff n).contDiff.mul hf
  hasCompactSupport' := (outerCutoff n).hasCompactSupport.mul_right
  tsupport_subset' := subset_univ _

private def outerSmoothSobolev {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) :
    W1p volume (outerBallOpens n) 2 :=
  W1p.restrictL (le_top : outerBallOpens n ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ 2 (outerSmoothTest hf))

private theorem outerSmoothTest_eq_near {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Rn n} (hx : x ∈ outerBall n) :
    (outerSmoothTest hf : Rn n → ℝ) =ᶠ[𝓝 x] f := by
  have hx' : x ∈ ball (0 : Rn n) (outerCutoff n).rIn :=
    ball_subset_ball (by norm_num [outerCutoff] : (2 : ℝ) ≤ (outerCutoff n).rIn) hx
  filter_upwards [(outerCutoff n).eventuallyEq_one_of_mem_ball hx'] with y hy
  change outerCutoff n y * f y = f y
  rw [show outerCutoff n y = 1 from hy, one_mul]

def outerSmoothLoad {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) : OuterBallL2 n :=
  W1p.value (outerSmoothSobolev hf)

theorem outerSmoothLoad_ae {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (outerSmoothLoad hf : Rn n → ℝ) =ᵐ[volume.restrict (outerBall n)] f := by
  let ψ := outerSmoothTest hf
  let w := W1p.ofTestFunctionₗ volume (⊤ : Opens (Rn n)) 2 ψ
  have h := W1p.value_restrictL_ae (le_top : outerBallOpens n ≤ ⊤) w
  rw [W1p.value_ofTestFunctionₗ] at h
  have hψ := (testFunctionLp_apply_ae (mu := (volume : Measure (Rn n))) 2 ψ).filter_mono
    (ae_mono (Measure.restrict_mono_set _ (subset_univ (outerBall n))))
  filter_upwards [h, hψ, ae_restrict_mem (outerBallOpens n).isOpen.measurableSet] with x hx hxψ hxO
  exact hx.trans (hxψ.trans (outerSmoothTest_eq_near hf hxO).self_of_nhds)

private theorem outerSmoothSobolev_gradient {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (W1p.gradient (outerSmoothSobolev hf) : Rn n → Rn n) =ᵐ[volume.restrict (outerBall n)] ∇ f := by
  let ψ := outerSmoothTest hf
  let w := W1p.ofTestFunctionₗ volume (⊤ : Opens (Rn n)) 2 ψ
  have h := W1p.gradient_restrictL_ae (le_top : outerBallOpens n ≤ ⊤) w
  rw [W1p.gradient_ofTestFunctionₗ] at h
  have hψ := (gradientTestFunctionLp_apply_ae (mu := (volume : Measure (Rn n))) 2 ψ).filter_mono
    (ae_mono (Measure.restrict_mono_set _ (subset_univ (outerBall n))))
  filter_upwards [h, hψ, ae_restrict_mem (outerBallOpens n).isOpen.measurableSet] with x hx hxψ hxO
  exact hx.trans (hxψ.trans (by rw [gradient, gradient, (outerSmoothTest_eq_near hf hxO).fderiv_eq]))

private theorem matrixBilinearForm_gradient {v u : Rn n → ℝ} (x : Rn n) :
    matrixBilinearForm (outerCoefficient g x) (∇ v x) (∇ u x) = energyPairDensity g v u x := by
  have hGrad (f : Rn n → ℝ) (j : Fin n) : (∇ f x) j = CalderonN.coordDeriv j f x := by
    rw [CalderonN.coordDeriv, ← inner_gradient_left (𝕜 := ℝ)]
    simp only [CalderonN.axis, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, hGrad, outerCoefficient,
    energyPairDensity, CalderonN.divergenceFlux]
  rfl

theorem contDiff_chartVolume (hg : IsAdmissibleMetric g) :
    ContDiff ℝ ∞ (CalderonN.chartVolume g) :=
  (contDiffOn_univ.mp (CalderonN.contDiffOn_det_of_entries hg.smoothMetric.1)).sqrt
    fun x => (hg.posDef x).det_pos.ne'

set_option maxHeartbeats 1000000 in
/-- The classical solution and the weak inverse give the same Lebesgue L²
class on the outer ball, including for loads whose support meets the sphere. -/
theorem WeakBallInverse.ae_eq_classical (T : WeakBallInverse g) (hn : 3 ≤ n)
    (hg : IsAdmissibleMetric g) {f u : Rn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hu : ContDiff ℝ ∞ u) (htrace : EqOn u 0 (sphere 0 2))
    (heq : EqOn (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g u x)) f (outerBall n)) :
    (T.value (outerSmoothLoad hf) : Rn n → ℝ) =ᵐ[volume.restrict (outerBall n)] u := by
  let : NeZero n := ⟨by omega⟩
  let O := outerBallOpens n
  let w := outerSmoothSobolev hu
  have hzero : ∀ x ∈ frontier (O : Set (Rn n)), u x = 0 := by
    intro x hx
    apply htrace
    exact frontier_ball_subset_sphere hx
  let w₀ : OuterBallH10 n := ⟨w, W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
    (isBounded_ball (x := (0 : Rn n)) (r := 2)) hu.continuous.continuousOn hzero
    (outerSmoothLoad_ae hu)⟩
  obtain ⟨hCoeff, C, hC, hLower⟩ := outerEnergyBounds hg
  have hSolved : IsWeakSolutionDirichlet (outerCoefficient g) 0 0 (outerSmoothLoad hf) w₀ := by
    change IsWeakSolutionDirichlet (outerCoefficient g) (fun _ => 0) (fun _ => 0)
      (outerSmoothLoad hf) w₀
    apply (isWeakSolutionDirichlet_iff_forall_testFunction hCoeff _ _).mpr
    intro φ
    have hφzero : EqOn (φ : Rn n → ℝ) 0 (sphere 0 2) := by
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun h => Set.disjoint_left.mp sphere_disjoint_ball
        hx (φ.tsupport_subset h))
    have hEnergy := integral_energyPairDensity_eq_load hn hg hf.continuous hu φ.contDiff hφzero heq
    rw [energyFormH1_def]
    refine (integral_congr_ae ?_).trans (hEnergy.trans (integral_congr_ae ?_))
    · filter_upwards [outerSmoothSobolev_gradient hu,
        gradientTestFunctionLp_apply_ae (mu := (volume : Measure (Rn n))) 2 φ] with x hw hφ
      simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
        inner_zero_left, zero_mul, add_zero, W1p.gradient_ofTestFunctionₗ, hφ,
        show (w₀ : W1p volume O 2) = outerSmoothSobolev hu from rfl, hw]
      exact matrixBilinearForm_gradient x
    · filter_upwards [outerSmoothLoad_ae hf] with x hx
      rw [hx]
  have hCoercive := isCoercive_energyFormH1L0 hCoeff hC hLower
  have hSame := (eq_weakSolutionDirichlet hCoeff hCoercive (T.weak (outerSmoothLoad hf))).trans
    (eq_weakSolutionDirichlet hCoeff hCoercive hSolved).symm
  change (W1p0.valueL (T.solution (outerSmoothLoad hf)) : Rn n → ℝ) =ᵐ[_] u
  rw [hSame, W1p0.valueL_apply]
  exact outerSmoothLoad_ae hu

theorem WeakBallInverse.exists_classical_load (T : WeakBallInverse g) (hn : 3 ≤ n)
    (hg : IsAdmissibleMetric g) {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ u : Rn n → ℝ, ContDiff ℝ ∞ u ∧ EqOn u 0 (sphere 0 2) ∧
      EqOn (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g u x)) f (outerBall n) ∧
      (T.value (outerSmoothLoad hf) : Rn n → ℝ) =ᵐ[volume.restrict (outerBall n)] u := by
  have hVol : ∀ x, 0 < CalderonN.chartVolume g x :=
    fun x => Real.sqrt_pos.mpr (hg.posDef x).det_pos
  obtain ⟨u, hu, htrace, heq⟩ := exists_classical_outerDirichlet hn hg
    (hf.div (contDiff_chartVolume hg) fun x => (hVol x).ne')
  have hEq : EqOn (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g u x)) f (outerBall n) := by
    intro x hx
    change -(CalderonN.chartVolume g x * CalderonN.laplace g u x) = f x
    have h := heq hx
    change -CalderonN.laplace g u x = f x / CalderonN.chartVolume g x at h
    rw [neg_mul_eq_mul_neg, h, mul_comm, div_mul_cancel₀ _ (hVol x).ne']
  exact ⟨u, hu, htrace, hEq, T.ae_eq_classical hn hg hf hu htrace hEq⟩

end OAI.AnisotropicCalderonN
