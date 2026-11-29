module

public import Proof.CalderonN.FirstMetricNormalJets
public import Proof.CalderonN.MatrixFieldJetNorms

import Proof.CalderonN.SecondDerivativeCompositionBounds
import Proof.CalderonN.MetricCalculus
public import Proof.CalderonN.LinearMetric
import Proof.CalderonN.MetricConnection
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Matrix.Normed
import Proof.CalderonN.CompactLocalJetBounds
import Proof.CalderonN.UniformCanonicalFrameJets
import Mathlib.Tactic

/-! Uniform bounds for the smooth coefficient map used in the actual
normal pullback, on elliptic matrix and frame data. -/

public section

noncomputable section
open Set Metric Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CalderonN

variable {dim : ℕ} [NeZero dim]

abbrev PullbackCoefficientData (dim : ℕ) := Mat dim × (X dim →L[ℝ] X dim)

@[expose] def pullbackMetricMatrix (q : PullbackCoefficientData dim) : Mat dim :=
  (coordinateMatrix q.2)ᵀ * q.1 * coordinateMatrix q.2

@[expose] def pullbackDivergenceMatrix (q : PullbackCoefficientData dim) : Mat dim :=
  Real.sqrt (pullbackMetricMatrix q).det • (pullbackMetricMatrix q)⁻¹

theorem contDiff_pullbackMetricMatrix : ContDiff ℝ ∞ (pullbackMetricMatrix (dim := dim)) := by
  have hL (i j : I dim) : ContDiff ℝ ∞ (fun q : PullbackCoefficientData dim => coordinateMatrix q.2 i j) := by
    simp only [coordinateMatrix_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (contDiff_snd.clm_apply (contDiff_const (c := axis j)))
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [pullbackMetricMatrix,Matrix.mul_apply,Matrix.transpose_apply]
  have hA (a b : I dim) : ContDiff ℝ ∞ (fun q : PullbackCoefficientData dim => q.1 a b) :=
    contDiff_pi.mp (contDiff_pi.mp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : PullbackCoefficientData dim → Mat dim)) a) b
  exact ContDiff.sum fun a _ =>
    (ContDiff.sum fun b _ => (hL b i).mul (hA b a)).mul (hL a j)

theorem pullbackMetricMatrix_posDef {q : PullbackCoefficientData dim}
    (hA : q.1.PosDef) (hT : Function.Injective q.2) : (pullbackMetricMatrix q).PosDef := by
  have hM : Function.Injective ((coordinateMatrix q.2).mulVec) := by
    intro u v h
    let U : X dim := WithLp.toLp 2 u
    let V : X dim := WithLp.toLp 2 v
    have he : q.2 U = q.2 V := by
      ext i
      have he := congrFun h i
      simpa only [U,V,← coordinateMatrix_mulVec q.2] using he
    exact congrArg WithLp.ofLp (hT he)
  have hEq : (coordinateMatrix q.2)ᴴ = (coordinateMatrix q.2)ᵀ := by rfl
  rw [pullbackMetricMatrix,← hEq]
  exact hA.conjTranspose_mul_mul_same hM

private theorem contDiffOn_pullbackDivergenceMatrix :
    ContDiffOn ℝ ∞ (pullbackDivergenceMatrix (dim := dim))
      {q | 0 < (pullbackMetricMatrix q).det} := by
  let U := {q : PullbackCoefficientData dim | 0 < (pullbackMetricMatrix q).det}
  have hM (i j : I dim) : ContDiffOn ℝ ∞ (fun q => pullbackMetricMatrix q i j) U :=
    (contDiff_pi.mp (contDiff_pi.mp (contDiff_pullbackMetricMatrix (dim := dim)) i) j).contDiffOn
  have hDet : ContDiffOn ℝ ∞ (fun q => (pullbackMetricMatrix q).det) U :=
    contDiffOn_det_of_entries hM
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ ∞ (fun q => Real.sqrt (pullbackMetricMatrix q).det * (pullbackMetricMatrix q)⁻¹ i j) U
  exact (hDet.sqrt (fun q hq => (show 0 < (pullbackMetricMatrix q).det from hq).ne')).mul
    (contDiffOn_inv_entry_of_entries hM (fun q hq => (show 0 < (pullbackMetricMatrix q).det from hq).ne') i j)

theorem contDiffAt_pullbackDivergenceMatrix_of_posDef (q : PullbackCoefficientData dim)
    (h : (pullbackMetricMatrix q).PosDef) :
    ContDiffAt ℝ ∞ pullbackDivergenceMatrix q := by
  let U := {p : PullbackCoefficientData dim | 0 < (pullbackMetricMatrix p).det}
  have hU : IsOpen U := isOpen_lt continuous_const
    (contDiffOn_univ.mp (contDiffOn_det_of_entries (fun i j =>
      ((contDiff_pi.mp (contDiff_pi.mp (contDiff_pullbackMetricMatrix (dim := dim)) i)) j).contDiffOn))).continuous
  exact contDiffOn_pullbackDivergenceMatrix.contDiffAt (hU.mem_nhds h.det_pos)

/-- Uniformly elliptic metric and frame data give a common finite jet bound. -/
theorem exists_uniform_pullbackDivergenceMatrix_jet_bound (K L : ℝ) (hK : 0 < K) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ q : PullbackCoefficientData dim, ‖q‖ ≤ L → q.1.transpose = q.1 →
      (∀ u : X dim, K⁻¹*‖u‖^2 ≤ metricPair (fun _ => q.1) 0 u u) →
      (∀ u : X dim, ‖u‖ ≤ 2*K*‖q.2 u‖) →
      ContDiffAt ℝ ∞ pullbackDivergenceMatrix q ∧ ∀ n ≤ N, ‖iteratedFDeriv ℝ n pullbackDivergenceMatrix q‖ ≤ B := by
  let P := PullbackCoefficientData dim
  let C : Set P := {q | q.1.transpose = q.1 ∧
      (∀ u, K⁻¹*‖u‖^2 ≤ metricPair (fun _ => q.1) 0 u u) ∧
      (∀ u, ‖u‖ ≤ 2*K*‖q.2 u‖)}
  have hC : IsClosed C := by
    unfold C
    apply IsClosed.inter
    · exact isClosed_eq (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp ((continuous_apply j).comp continuous_fst)) continuous_fst
    · apply IsClosed.inter
      · change IsClosed {q : P | ∀ u, K⁻¹*‖u‖^2 ≤ metricPair (fun _ => q.1) 0 u u}
        rw [show {q : P | ∀ u, K⁻¹*‖u‖^2 ≤ metricPair (fun _ => q.1) 0 u u} =
            ⋂ u : X dim, {q : P | K⁻¹*‖u‖^2 ≤ metricPair (fun _ => q.1) 0 u u} by ext; simp]
        apply isClosed_iInter
        intro u
        exact isClosed_le continuous_const (by
          unfold metricPair
          exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            (((matrixEntryL i j).continuous.comp (continuous_fst : Continuous (Prod.fst : P → Mat dim))).mul
              (continuous_const (y := u i))).mul (continuous_const (y := u j)))
      · change IsClosed {q : P | ∀ u, ‖u‖ ≤ 2*K*‖q.2 u‖}
        rw [show {q : P | ∀ u, ‖u‖ ≤ 2*K*‖q.2 u‖} =
            ⋂ u : X dim, {q : P | ‖u‖ ≤ 2*K*‖q.2 u‖} by ext; simp]
        apply isClosed_iInter
        intro u
        exact isClosed_le continuous_const
          (continuous_const.mul (((ContinuousLinearMap.apply ℝ (X dim) u).continuous.comp continuous_snd).norm))
  let J := closedBall (0 : P) L ∩ C
  have hJ : IsCompact J := (isCompact_closedBall _ _).inter_right hC
  have hAt (q : P) (hq : q ∈ J) : ContDiffAt ℝ ∞ pullbackDivergenceMatrix q := by
    have hA := ellipticMatrixLocus_posDef hK (R:=L) (A:=q.1)
      (⟨by
        have hqL : ‖q‖ ≤ L := by simpa only [mem_closedBall,dist_zero_right] using hq.1
        simpa only [mem_closedBall,dist_zero_right] using (norm_fst_le q).trans hqL, hq.2.1, hq.2.2.1⟩)
    have hT : Function.Injective q.2 := by
      intro a b h
      have hN := hq.2.2.2 (a-b)
      rw [map_sub,h,sub_self,norm_zero,mul_zero] at hN
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hN)
    exact contDiffAt_pullbackDivergenceMatrix_of_posDef q (pullbackMetricMatrix_posDef hA hT)
  obtain ⟨B,hB,hJet⟩ := exists_uniform_local_finite_jet_bound hJ hAt N
  refine ⟨B,hB,fun q hq hSym hLow hInv => ?_⟩
  have hqJ : q ∈ J := ⟨by simpa only [mem_closedBall,dist_zero_right] using hq,⟨hSym,hLow,hInv⟩⟩
  exact ⟨hAt q hqJ,hJet q hqJ⟩

/-- The pointwise coefficient map has common bounds for three jets over a
closed family of uniformly elliptic matrices and uniformly invertible frames. -/
theorem exists_pullbackDivergenceMatrix_third_jet_bound (dim : ℕ) [NeZero dim] (K L : ℝ) (hK : 0 < K) :
    ∃ B ≥ (0 : ℝ), ∀ q : PullbackCoefficientData dim,
      ‖q‖ ≤ L → q.1.transpose = q.1 →
      (∀ u, K⁻¹*‖u‖^2 ≤ metricPair (fun _ => q.1) 0 u u) →
      (∀ u, ‖u‖ ≤ 2*K*‖q.2 u‖) →
      ContDiffAt ℝ ∞ pullbackDivergenceMatrix q ∧
      ‖fderiv ℝ pullbackDivergenceMatrix q‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ pullbackDivergenceMatrix) q‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ pullbackDivergenceMatrix)) q‖ ≤ B ∧
      ‖pullbackDivergenceMatrix q‖ ≤ B := by
  obtain ⟨B,hB,hJets⟩ := exists_uniform_pullbackDivergenceMatrix_jet_bound (dim := dim) K L hK 3
  refine ⟨B,zero_le_one.trans hB,fun q hq hSym hLow hInv => ?_⟩
  obtain ⟨hs,hJet⟩ := hJets q hq hSym hLow hInv
  refine ⟨hs,?_,?_,?_,?_⟩
  · rw [← norm_iteratedFDeriv_one]
    exact hJet 1 (by decide)
  · have hTwo := hJet 2 (by decide)
    rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hTwo
  · have hThree := hJet 3 le_rfl
    rwa [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] at hThree
  · rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact hJet 0 (by decide)

theorem exists_pullbackDivergenceMatrix_jet_bound (dim : ℕ) [NeZero dim] (K L : ℝ) (hK : 0 < K) :
    ∃ B ≥ (0 : ℝ), ∀ q : PullbackCoefficientData dim,
      ‖q‖ ≤ L → q.1.transpose = q.1 →
      (∀ u, K⁻¹*‖u‖^2 ≤ metricPair (fun _ => q.1) 0 u u) →
      (∀ u, ‖u‖ ≤ 2*K*‖q.2 u‖) →
      ContDiffAt ℝ ∞ pullbackDivergenceMatrix q ∧
      ‖fderiv ℝ pullbackDivergenceMatrix q‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ pullbackDivergenceMatrix) q‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := exists_pullbackDivergenceMatrix_third_jet_bound dim K L hK
  refine ⟨B,hB,fun q hq hSym hLow hInv => ?_⟩
  obtain ⟨hs,h1,h2,_⟩ := h q hq hSym hLow hInv
  exact ⟨hs,h1,h2⟩

end CalderonN
