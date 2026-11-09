import Calderon.CollaboratorInteriorSmoothOct17
import Calderon.CollaboratorRegularityBaseCaseOct17

/-! Weak equations: from the classical equation, pushed forward from the unit ball, and the
uniform `H¹` energy estimate (helpers for `DilationCorrection`). -/

set_option maxSynthPendingDepth 10
noncomputable section
open MeasureTheory TopologicalSpace Metric Filter Topology
open scoped ContDiff Distributions Gradient Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.Regularity.DC
open TauCeti TauCeti.PDE EnergyBridge _root_.OAI.AnisotropicCalderon.Affine

/-! ### The weak equation from the classical one -/

/-- A `W^{1,2}(ball c r)` function with a smooth representative solving `div(A ∇f) = 0`
classically solves the equation weakly. -/
theorem weak_of_classical (c : R3) {r : ℝ} (hr : 0 < r) {A : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ContDiff ℝ ∞ A) (w : W1p (volume : Measure R3) (ballO c r) 2) {f : R3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball c r))
    (hwf : ⇑(W1p.value w) =ᵐ[(volume : Measure R3).restrict (ball c r)] f)
    (heq : ∀ x ∈ ball c r, divCoeffGrad A f x = 0) (φ : 𝓓(ballO c r, ℝ)) :
    ∫ x in ball c r, matrixBilinearForm (A x) (gradient (φ : R3 → ℝ) x) (W1p.gradient w x) = 0 := by
  have hgrad := IS.gradient_ae_eq w hf hwf
  have hK : tsupport (φ : R3 → ℝ) ⊆ ball c r := φ.tsupport_subset
  obtain ⟨r0, hr0, hK0⟩ := exists_lt_subset_ball (isClosed_tsupport _) hK
  set r1 : ℝ := max r0 (r / 2) with hr1
  have hr1r : r1 < r := max_lt hr0 (by linarith)
  have hr1p : 0 < r1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hK1 : tsupport (φ : R3 → ℝ) ⊆ ball c r1 := hK0.trans (ball_subset_ball (le_max_left _ _))
  let χ : ContDiffBump c := ⟨(r1 + r) / 2, (r1 + 3 * r) / 4, by linarith, by linarith⟩
  let ψ : R3 → ℝ := fun z => χ z * f z
  have hχts : tsupport (χ : R3 → ℝ) ⊆ ball c r := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by simp [χ]; linarith)
  have hψ : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ ball c r
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds hy))
    · have hy' : y ∉ tsupport (χ : R3 → ℝ) := fun h => hy (hχts h)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy'] with z hz
      simp [ψ, image_eq_zero_of_notMem_tsupport hz]
  have hψf : ∀ y ∈ ball c r1, ψ =ᶠ[𝓝 y] f := by
    intro y hy
    have hy' : ball c r1 ∈ 𝓝 y := isOpen_ball.mem_nhds hy
    filter_upwards [hy'] with z hz
    have hz' : z ∈ closedBall c ((r1 + r) / 2) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hz)
    simp [ψ, χ.one_of_mem_closedBall (by simpa [χ] using hz')]
  have hzero : ∀ z, (φ : R3 → ℝ) z * divCoeffGrad A ψ z = 0 := by
    intro z
    by_cases hz : z ∈ tsupport (φ : R3 → ℝ)
    · have hz1 := hK1 hz
      have hev := hψf z hz1
      have e : divCoeffGrad A ψ z = divCoeffGrad A f z := by
        rw [IS.divCoeffGrad_eq, IS.divCoeffGrad_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hev.fderiv (𝕜 := ℝ)] with z' hz'
        simp only [IS.cf, hz']
      rw [e, heq z (hK hz), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have h2 : ∫ z in ball c r, matrixBilinearForm (A z) (gradient (φ : R3 → ℝ) z)
      (W1p.gradient w z) = ∫ z in ball c r, matrixBilinearForm (A z) (∇ (φ : R3 → ℝ) z) (∇ ψ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad] with z hz
    by_cases hzg : z ∈ tsupport (φ : R3 → ℝ)
    · have e : ∇ f z = ∇ ψ z := by
        simp only [gradient, (hψf z (hK1 hzg)).fderiv_eq (𝕜 := ℝ)]
      rw [hz, e]
    · rw [HO.gradient_eq_zero_of_notMem_tsupport hzg]; simp
  have h3 : ∫ z in ball c r, matrixBilinearForm (A z) (∇ (φ : R3 → ℝ) z) (∇ ψ z) =
      ∫ z, matrixBilinearForm (A z) (∇ (φ : R3 → ℝ) z) (∇ ψ z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [HO.gradient_eq_zero_of_notMem_tsupport (fun h => hz (hK h))]; simp
  rw [h2, h3, IS.integral_mbf_eq hA hψ φ.contDiff φ.hasCompactSupport]
  simp [hzero]

/-! ### Pushing an equation forward from the unit ball -/


/-! ### Uniform ellipticity of the dilated coefficients -/


/-! ### Solving the Dirichlet problem with an `H¹` bound (generic instance path) -/

section GenI

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

theorem energyFormH1_zero_eq (u v : W1p mu Omega 2) :
    energyFormH1 a 0 0 u v = ∫ x in Omega,
      matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu := by
  rw [energyFormH1_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [energyIntegrand_apply]

theorem weak_of_isWeak {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (φ : W1p mu Omega 2)
    (hφ : φ ∈ w1p0Submodule mu Omega 2) :
    ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient φ x)
        (W1p.gradient (u : W1p mu Omega 2) x) ∂mu =
      ∫ x in Omega, f x * W1p.value φ x ∂mu := by
  have := hu ⟨φ, hφ⟩
  rw [energyFormH1_zero_eq, dirichletForcing_apply_eq_setIntegral] at this
  exact this

end GenI

section Gen

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}

theorem gen_exists (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 ≤ R)
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃ u : W1p0 volume Omega 2, IsWeakSolutionDirichlet a 0 0 f u := by
  have key := UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (b := 0) (c := 0) (beta := 0) (gamma := 0) h ha aestronglyMeasurable_const
    aestronglyMeasurable_const le_rfl (by simp) (by simp) (by simp) hR hball
    (by simpa using h.pos) f
  exact key.exists



end Gen

end OAI.AnisotropicCalderon.Regularity.DC
