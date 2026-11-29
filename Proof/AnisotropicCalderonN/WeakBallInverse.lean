module

public import Proof.AnisotropicCalderonN.BallData
public import Proof.CalderonN.MetricDivergence
public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.DirichletProblem

import Proof.AnisotropicCalderonN.DirichletResponse
import Proof.CalderonN.FixedBallMetricEllipticity
import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.EnergyForm.Sobolev

public section

noncomputable section
open MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Elementwise RealInnerProductSpace

namespace OAI.AnisotropicCalderonN

open CalderonN (Mat divergenceCoeff)
open TauCeti TauCeti.PDE

@[expose] def outerBallOpens (n : ℕ) : Opens (Rn n) := ⟨outerBall n, isOpen_ball⟩

@[simp] theorem coe_outerBallOpens (n : ℕ) : (outerBallOpens n : Set (Rn n)) = outerBall n := rfl

abbrev OuterBallL2 (n : ℕ) : Type :=
  ↥(Lp ℝ 2 ((volume : Measure (Rn n)).restrict (outerBallOpens n)))

abbrev OuterBallH10 (n : ℕ) : Type :=
  ↥(W1p0 (volume : Measure (Rn n)) (outerBallOpens n) 2)

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

@[expose] def outerCoefficient {n : ℕ} (g : MatrixField n) (x : Rn n) : Mat n :=
  fun i j => divergenceCoeff g x i j

theorem contDiff_outerCoefficient {n : ℕ} {g : MatrixField n} (hg : IsAdmissibleMetric g) :
    ContDiff ℝ ∞ (outerCoefficient g) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    contDiffOn_univ.mp (CalderonN.contDiffOn_divergenceCoeff hg.smoothMetric i j)

theorem exists_uniformEllipticOn_outerBall {n : ℕ} [NeZero n] {g : MatrixField n}
    (hg : IsAdmissibleMetric g) :
    ∃ lo hi, UniformlyEllipticOn (outerBall n) (outerCoefficient g) lo hi := by
  let a (y : Rn n) := outerCoefficient g ((2 : ℝ) • y)
  have hScale : Continuous (fun y : Rn n => (2 : ℝ) • y) :=
    ((2 : ℝ) • ContinuousLinearMap.id ℝ (Rn n)).continuous
  have ha : Continuous a :=
    (contDiff_outerCoefficient hg).continuous.comp hScale
  obtain ⟨lo, hi, h⟩ := CalderonN.exists_uniformEllipticOn_fixedBall a ha
    (fun y _ => CalderonN.divergenceMatrix_posDef g _ (hg.posDef ((2 : ℝ) • y)))
  refine ⟨lo, hi, h.1, h.2.1, fun x hx => ?_⟩
  let y : Rn n := (2 : ℝ)⁻¹ • x
  have hy : y ∈ (CalderonN.fixedBallOpens n : Set (Rn n)) := by
    change y ∈ ball (0 : Rn n) 1
    have hNorm : ‖x‖ < 2 := mem_ball_zero_iff.mp hx
    rw [mem_ball_zero_iff]
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
    norm_num at *
    linarith
  have hxy : a y = outerCoefficient g x := by simp [a, y, smul_smul]
  simpa only [hxy] using h.2.2 hy

set_option maxHeartbeats 800000 in
theorem outerEnergyBounds {n : ℕ} [NeZero n] {g : MatrixField n} (hg : IsAdmissibleMetric g) :
    MemLp (fun x => energyIntegrand (outerCoefficient g x) 0 0) ⊤
      ((volume : Measure (Rn n)).restrict (outerBallOpens n)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ w : OuterBallH10 n,
      C * ‖w‖ ^ 2 ≤ energyFormH1 (outerCoefficient g) 0 0
        (w : W1p volume (outerBallOpens n) 2) (w : W1p volume (outerBallOpens n) 2) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      let O := outerBallOpens (n + 1)
      let μ := (volume : Measure (Rn (n + 1))).restrict O
      let b : Rn (n + 1) → Rn (n + 1) := 0
      let c : Rn (n + 1) → ℝ := 0
      have ha : AEStronglyMeasurable (outerCoefficient g) μ :=
        (contDiff_outerCoefficient hg).continuous.aestronglyMeasurable
      have hb : AEStronglyMeasurable b μ := aestronglyMeasurable_const
      have hc : AEStronglyMeasurable c μ := aestronglyMeasurable_const
      obtain ⟨lo, hi, hEll⟩ := exists_uniformEllipticOn_outerBall hg
      have hlo : 0 < lo := hEll.pos
      have hBoundB : ∀ x ∈ (O : Set (Rn (n + 1))), ‖b x‖ ≤ (0 : ℝ) := by simp [b]
      have hBoundC : ∀ x ∈ (O : Set (Rn (n + 1))), ‖c x‖ ≤ (0 : ℝ) := by simp [c]
      have hNonC : ∀ x ∈ (O : Set (Rn (n + 1))), 0 ≤ c x := by simp [c]
      refine ⟨memLp_energyIntegrand_of_bounds hEll.upper_nonneg ha hb hc
        (fun _ hx η ξ => hEll.upper_bound hx η ξ) hBoundB hBoundC, ?_⟩
      let C : ℝ := (lo ^ 2 - (0 : ℝ) ^ 2 * (2 * 2) ^ 2) / (2 * lo * ((2 * 2) ^ 2 + 1))
      have hC : 0 < C := by dsimp [C]; norm_num; positivity
      have hBall : (O : Set (Rn (n + 1))) ⊆ ball (0 : Rn (n + 1)) 2 := Subset.rfl
      have hLower (w : OuterBallH10 (n + 1)) :
          C * ‖w‖ ^ 2 ≤ energyFormH1 (outerCoefficient g) b c
            (w : W1p volume O 2) (w : W1p volume O 2) :=
        hEll.mul_norm_sq_le_energyFormH1_self_of_subset_ball ha hb hc hBoundB hBoundC
          hNonC hBall w.2
      exact ⟨C, hC, hLower⟩

/-- The Dirichlet inverse of the divergence-form operator on the fixed
ball. Use Lebesgue `L²`, so the divergence coefficient contains the whole
metric density and the inverse is symmetric in the ordinary `L²` pairing. -/
structure WeakBallInverse {n : ℕ} (g : MatrixField n) where
  solution : OuterBallL2 n →L[ℝ] OuterBallH10 n
  weak : ∀ f, IsWeakSolutionDirichlet (outerCoefficient g) 0 0 f (solution f)

@[expose] def WeakBallInverse.value {n : ℕ} {g : MatrixField n} (T : WeakBallInverse g) :
    OuterBallL2 n →L[ℝ] OuterBallL2 n :=
  W1p0.valueL.comp T.solution

set_option maxHeartbeats 800000 in
theorem WeakBallInverse.exists_of_metric {n : ℕ} (hn : 3 ≤ n) {g : MatrixField n}
    (hg : IsAdmissibleMetric g) : Nonempty (WeakBallInverse g) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨hCoeff, C, hC, hLower⟩ := outerEnergyBounds hg
  have hCoercive := isCoercive_energyFormH1L0 hCoeff hC hLower
  let P : OuterBallH10 n →L[ℝ] OuterBallL2 n := W1p0.valueL
  let J : OuterBallH10 n ≃L[ℝ] OuterBallH10 n :=
    hCoercive.continuousLinearEquivOfBilin.symm
  let T := J.toContinuousLinearMap.comp P.adjoint
  refine ⟨⟨T, ?_⟩⟩
  intro f v
  change energyFormH1 (outerCoefficient g) (fun _ => 0) (fun _ => 0)
    (T f : W1p volume (outerBallOpens n) 2) (v : W1p volume (outerBallOpens n) 2) = _
  rw [← energyFormH1L0_apply hCoeff]
  change energyFormH1L0 hCoeff (hCoercive.solutionOfInner (P.adjoint f)) v = _
  rw [hCoercive.apply_solutionOfInner_eq_inner, P.adjoint_inner_left,
    dirichletForcing_apply, W1p0.valueL_apply]

theorem WeakBallInverse.value_inner_symm {n : ℕ} {g : MatrixField n}
    (T : WeakBallInverse g) (hg : IsAdmissibleMetric g) (f h : OuterBallL2 n) :
    ⟪T.value f, h⟫_ℝ = ⟪f, T.value h⟫_ℝ := by
  have hs : ∀ᵐ x ∂((volume : Measure (Rn n)).restrict (outerBallOpens n)),
      (outerCoefficient g x).IsSymm :=
    Filter.Eventually.of_forall fun x =>
      (CalderonN.divergenceMatrix_posDef g x (hg.posDef x)).isHermitian.isSymm
  have hf := T.weak f (T.solution h)
  have hh := T.weak h (T.solution f)
  rw [dirichletForcing_apply] at hf hh
  rw [← real_inner_comm (T.value f) h]
  exact hh.symm.trans ((energyFormH1_comm_of_isSymm_ae hs _ _).trans hf)

end OAI.AnisotropicCalderonN
