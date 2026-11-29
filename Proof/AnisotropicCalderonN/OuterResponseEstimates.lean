module

public import Proof.AnisotropicCalderonN.ClassicalWeakBall

import Proof.AnisotropicCalderonN.DirichletResponse
import Proof.CalderonN.AffineChart
import Proof.CalderonN.BallForcingJetBounds
import Proof.CalderonN.BallRegularity.CommonSupportMatrix
import Proof.CalderonN.ClosedBallJetEvaluation
import Proof.CalderonN.MetricBallDirichlet
import Proof.Manuscript.LowerGreen.StrongBallSmoothInverse

public section

noncomputable section
open MeasureTheory Metric Set CalderonN.BallDirichlet
open scoped ContDiff Matrix.Norms.Elementwise

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} {g : MatrixField n}

private theorem norm_iteratedFDeriv_dilate {u : Rn n → ℝ} (hu : ContDiff ℝ ∞ u)
    (j : ℕ) (a : ℝ) (x : Rn n) :
    ‖iteratedFDeriv ℝ j (fun y => u (a • y)) x‖ =
      |a| ^ j * ‖iteratedFDeriv ℝ j u (a • x)‖ := by
  rw [congrFun (iteratedFDeriv_comp_const_smul (f := u) (i := j) a (hu.of_le (by simp))) x,
    norm_smul, Real.norm_eq_abs, abs_pow]

private theorem norm_fixed_smooth_load [NeZero n] [Nontrivial (Fin n)] (s : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (f : SmoothData n), HasCompactSupport f.val →
      ∀ B ≥ (0 : ℝ), (∀ j ≤ s + 1, ∀ x, ‖iteratedFDeriv ℝ j f.val x‖ ≤ B) →
        ‖smoothBallSobolev s f‖ ≤ C * B := by
  obtain ⟨C, hC, hBound⟩ := CalderonN.exists_ballForcingFamily_jet_bounds (P := ℝ) (dim := n) s
  refine ⟨C, hC, fun f hf B hB hF => ?_⟩
  let F (q : ℝ × Rn n) := f.val q.2
  have hFD : ContDiff ℝ ∞ F := f.property.comp contDiff_snd
  have hS : ∀ t z, z ∉ tsupport f.val → F (t, z) = 0 :=
    fun _ _ h => image_eq_zero_of_notMem_tsupport (f := f.val) h
  have h := (hBound F hFD (tsupport f.val) hf.isCompact hS 0 0 B 0 hB le_rfl hF
    (fun j _ z => by
      change ‖fderiv ℝ (fun _ : ℝ => iteratedFDeriv ℝ j f.val z) 0 0‖ ≤ 0
      simp)).1
  have hVal : CalderonN.ballForcingFamily s F hFD (tsupport f.val) hf.isCompact hS 0 =
      smoothBallSobolev s f := by
    apply TauCeti.Wkp.ext s
    exact Lp.ext ((CalderonN.ballForcingFamily_value s F hFD (tsupport f.val) hf.isCompact hS 0).trans
      (value_smoothBallSobolev_ae s f).symm)
  rwa [hVal] at h

/-- A finite-order bound on the load controls the classical two-jet at
every point of the outer ball. Dilation lets the fixed strong inverse
and fixed unit-ball jet evaluation give the same constant for all loads. -/
theorem exists_outer_response_twoJet_bound (hn : 3 ≤ n) (hg : IsAdmissibleMetric g) :
    ∃ C ≥ (0 : ℝ), ∀ (f u : Rn n → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ u → EqOn u 0 (sphere 0 2) →
      EqOn (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g u x)) f (outerBall n) →
      ∀ B ≥ (0 : ℝ), (∀ j ≤ n + 2, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      ∀ j ≤ 2, ∀ x ∈ outerBall n, ‖iteratedFDeriv ℝ j u x‖ ≤ C * B := by
  let : NeZero n := ⟨by omega⟩
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let s := n + 1
  let F (z : Rn n) := (2 : ℝ) • z
  let γ := CalderonN.affineChartMetric g (0, 2)
  have hγ : CalderonN.SmoothMetric univ γ :=
    CalderonN.smoothMetric_affineChartMetric hg.smoothMetric (0, 2)
  let A (z : Rn n) := outerCoefficient g (F z)
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_outerCoefficient hg).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ (Rn n)).contDiff
  have hγF : ∀ z, γ z = g (F z) := by simp [γ, F, CalderonN.affineChartMetric, CalderonN.affineChartMap]
  have hAγ (z : Rn n) (i j : Fin n) : A z i j = CalderonN.divergenceCoeff γ z i j := by
    change CalderonN.divergenceCoeff g (F z) i j = CalderonN.divergenceCoeff γ z i j
    unfold CalderonN.divergenceCoeff CalderonN.chartVolume
    rw [hγF z]
  obtain ⟨a, ha, haC, V, hV, hKV, _, haV⟩ :=
    CalderonN.exists_contDiff_extension_near_compact isOpen_univ (isCompact_closedBall (0 : Rn n) 1)
      (subset_univ _) hA.contDiffOn
  obtain ⟨lo, hi, hEll⟩ := CalderonN.exists_uniformEllipticOn_fixedBall a ha.continuous (by
    intro z hz
    rw [haV (hKV hz)]
    exact CalderonN.divergenceMatrix_posDef g _ (hg.posDef (F z)))
  let a' (q : ℝ × Rn n) := a q.2
  have ha' : ContDiff ℝ ∞ a' := ha.comp contDiff_snd
  have haS : ∀ t z, z ∉ tsupport a → a' (t, z) = 0 :=
    fun _ _ h => image_eq_zero_of_notMem_tsupport (f := a) h
  let C := commonSupportMatrixFamily (s + 2) a' ha' (tsupport a) haC.isCompact haS 0
  let L := CalderonPaper.LowerGreen.fullStrongBallInverseL s C
  obtain ⟨C₁, hC₁, hLoad⟩ := norm_fixed_smooth_load (n := n) s
  let C₂ := (4 : ℝ) * (2 : ℝ) ^ (s + 1)
  let C₃ := CalderonN.ballJetEmbeddingConstant n
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := CalderonN.ballJetEmbeddingConstant_nonneg n
  refine ⟨C₃ * ‖L‖ * C₁ * C₂, by positivity, ?_⟩
  intro f u hf hfC hu hTrace hEq B hB hBd
  let u' (z : Rn n) := u (F z)
  let f' (z : Rn n) := (4 : ℝ) * f (F z)
  have hF : ContDiff ℝ ∞ F := ((2 : ℝ) • ContinuousLinearMap.id ℝ (Rn n)).contDiff
  have hu' : ContDiff ℝ ∞ u' := hu.comp hF
  have hf' : ContDiff ℝ ∞ f' := contDiff_const.mul (hf.comp hF)
  have hf'C : HasCompactSupport f' :=
    (hfC.comp_homeomorph (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num))).mul_left
  have hDilateNorm (z : Rn n) : ‖F z‖ = 2 * ‖z‖ := by simp [F, norm_smul]
  have huTrace : EqOn u' 0 (CalderonN.standardSphere n) := by
    intro z hz
    apply hTrace
    have h : ‖z‖ = 1 := by simpa [CalderonN.standardSphere, mem_sphere] using hz
    simp [hDilateNorm, h]
  have huEq : EqOn (CalderonN.negativeBallDivergence a u') f' (ball (0 : Rn n) 1) := by
    intro z hz
    have hzV : z ∈ V := hKV (ball_subset_closedBall hz)
    have hzB : F z ∈ outerBall n := by
      have h := mem_ball_zero_iff.mp hz
      rw [outerBall, mem_ball_zero_iff, hDilateNorm]
      linarith
    have hDiv := CalderonN.negativeBallDivergence_eq_neg_laplace hV
      ⟨fun i j => (hγ.1 i j).mono (subset_univ _), fun y _ => hγ.2 y trivial⟩
      (fun y hy i j => (congrArg (fun M : CalderonN.Mat n => M i j) (haV hy)).trans (hAγ y i j))
      hu'.contDiffOn hzV
    have hScale := CalderonN.laplace_affineChart isOpen_univ hg.smoothMetric hu.contDiffOn
      0 2 (x := z) (mem_univ _)
    have hMap : CalderonN.affineChartMap (0 : Rn n) 2 = F := by
      funext y
      simp [F, CalderonN.affineChartMap]
    rw [hMap] at hScale
    change CalderonN.laplace γ u' z = (2 : ℝ) ^ 2 * CalderonN.laplace g u (F z) at hScale
    have h := hEq hzB
    change -(CalderonN.chartVolume g (F z) * CalderonN.laplace g u (F z)) = f (F z) at h
    rw [hDiv, hScale]
    change -(CalderonN.chartVolume γ z * ((2 : ℝ) ^ 2 * CalderonN.laplace g u (F z))) = _
    simp only [CalderonN.chartVolume, hγF] at h ⊢
    dsimp [f']
    linarith [congrArg (fun t : ℝ => 4 * t) h]
  have hStrong := CalderonPaper.LowerGreen.fullStrongBallInverseL_of_classical a' ha' _
    haC.isCompact haS 0 hEll ⟨f', hf'⟩ ⟨u', hu'⟩ huTrace huEq s
  have hStrongNorm : ‖smoothBallSobolev (s + 2) ⟨u', hu'⟩‖ ≤ ‖L‖ * ‖smoothBallSobolev s ⟨f', hf'⟩‖ := by
    rw [← hStrong]
    exact L.le_opNorm _
  have hFBd (j : ℕ) (hj : j ≤ s + 1) (z : Rn n) : ‖iteratedFDeriv ℝ j f' z‖ ≤ C₂ * B := by
    rw [show f' = (4 : ℝ) • (f ∘ F) from rfl,
      iteratedFDeriv_const_smul_apply (a := (4 : ℝ)) ((hf.comp hF).of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    change 4 * ‖iteratedFDeriv ℝ j (fun y => f ((2 : ℝ) • y)) z‖ ≤ _
    rw [norm_iteratedFDeriv_dilate hf, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by norm_num))
      (hBd j hj _) (norm_nonneg _) hC₂
  have hNorm := hLoad ⟨f', hf'⟩ hf'C (C₂ * B) (mul_nonneg hC₂ hB) hFBd
  intro j hj x hx
  let z := (2 : ℝ)⁻¹ • x
  have hZx : F z = x := by simp [F, z, smul_smul]
  have hz : z ∈ closedBall (0 : Rn n) 1 := by
    have hx' := mem_ball_zero_iff.mp hx
    rw [mem_closedBall_zero_iff, show ‖z‖ = (2 : ℝ)⁻¹ * ‖x‖ by simp [z, norm_smul]]
    linarith
  let U : ↥(CalderonN.smoothBallDataSubmodule n) := ⟨u', hu'⟩
  have hJet := ((CalderonN.smoothBallJetLinear n j U).norm_coe_le_norm ⟨z, hz⟩).trans
    (CalderonN.norm_smoothBallJetLinear_le j (s + 2) (by dsimp [s]; omega) U)
  change ‖iteratedFDeriv ℝ j u' z‖ ≤ C₃ * ‖smoothBallSobolev (s + 2) ⟨u', hu'⟩‖ at hJet
  have hRaw : ‖iteratedFDeriv ℝ j u x‖ ≤ ‖iteratedFDeriv ℝ j u' z‖ := by
    rw [norm_iteratedFDeriv_dilate hu, show (2 : ℝ) • z = x from hZx,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  calc
    _ ≤ C₃ * ‖smoothBallSobolev (s + 2) ⟨u', hu'⟩‖ := hRaw.trans hJet
    _ ≤ C₃ * (‖L‖ * (C₁ * (C₂ * B))) :=
      mul_le_mul_of_nonneg_left (hStrongNorm.trans (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))) hC₃
    _ = _ := by ring

end OAI.AnisotropicCalderonN
