module

public import Proof.CalderonN.HarmonicHilbertDecomposition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

/- Finite harmonic cutoffs and dominated convergence from the three-dimensional
   Proposition 5.3 proof, with the shared Hilbert decomposition in dimension n. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ENNReal
namespace CalderonN
open OAI.AnisotropicCalderon.SphereHarmonic

variable {n : ℕ} [NeZero n]

lemma norm_sum_harmonicProjection_le (s : Finset ℕ) (u : SphereL2 n) :
    ‖∑ k ∈ s, (harmonicProjection k u : SphereL2 n)‖ ≤ ‖u‖ := by
  have hs : HasSum (fun k : ℕ => ‖harmonicProjection k u‖ ^ 2) (‖u‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      sphereHarmonicDecomposition_apply] using
      lp.hasSum_norm (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
        (sphereHarmonicDecomposition u)
  have hsum := isHilbertSum_harmonicSphereSubspaces.OrthogonalFamily.norm_sum
    (fun k => harmonicProjection k u) s
  have he : ‖∑ k ∈ s, (harmonicProjection k u : SphereL2 n)‖ ^ 2 =
      ∑ k ∈ s, ‖harmonicProjection k u‖ ^ 2 := hsum
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [he]
  exact sum_le_hasSum s (fun _ _ => sq_nonneg _) hs

def harmonicPartialSum (N : ℕ) : SphereL2 n →L[ℝ] SphereL2 n :=
  ∑ k ∈ Finset.range N, (harmonicSphereSubspace n k).subtypeL.comp (harmonicProjection k)

lemma harmonicPartialSum_apply (N : ℕ) (u : SphereL2 n) :
    harmonicPartialSum N u = ∑ k ∈ Finset.range N, (harmonicProjection k u : SphereL2 n) := by
  simp [harmonicPartialSum]

lemma norm_harmonicPartialSum_le (N : ℕ) (u : SphereL2 n) : ‖harmonicPartialSum N u‖ ≤ ‖u‖ := by
  rw [harmonicPartialSum_apply]
  exact norm_sum_harmonicProjection_le (Finset.range N) u

lemma tendsto_harmonicPartialSum (u : SphereL2 n) :
    Tendsto (fun N => harmonicPartialSum N u) atTop (𝓝 u) := by
  simpa only [harmonicPartialSum_apply] using (hasSum_harmonicProjection u).tendsto_sum_nat

end CalderonN
