import Calderon.DilatedProfileUniform
import Calderon.ProfileSecondBounds

set_option maxSynthPendingDepth 10
noncomputable section
open scoped ContDiff InnerProductSpace Gradient Topology
namespace OAI.AnisotropicCalderon.ConformalDepth
open AngularPolynomial MetricOperator ConnectionError RadiusProfile

lemma exists_referenceDepth_frechet_bounds_on_compact (L : ℝ)
    (K : Set R3) (hK : IsCompact K) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x ∈ K,
      ‖fderiv ℝ (referenceDepth L) x‖ ≤ A ∧
      ‖fderiv ℝ (fderiv ℝ (referenceDepth L)) x‖ ≤ B := by
  have hD := (contDiff_infty_iff_fderiv.mp (contDiff_referenceDepth L)).2
  have hDD := (contDiff_infty_iff_fderiv.mp hD).2
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hD.continuous.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hDD.continuous.continuousOn
  exact ⟨max A 0, max B 0, le_max_right _ _, le_max_right _ _,
    fun x hx => ⟨(hA x hx).trans (le_max_left _ _), (hB x hx).trans (le_max_left _ _)⟩⟩

lemma profile_second_norm_le_beta_square (P a a0 m A B beta n : ℝ)
    (hP : 1 ≤ P) (ha0 : 0 < a0) (ha : a0 ≤ a) (hm : 0 < m)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hbeta : P * a * m ≤ beta)
    (hn : n ≤ P * a * B + P * a ^ 2 * A ^ 2) :
    n ≤ ((B / a0 + A ^ 2) / m ^ 2) * beta ^ 2 := by
  have hapos : 0 < a := ha0.trans_le ha
  have hpa : a0 ≤ P * a := by nlinarith
  have halpha : 0 ≤ P * a := mul_nonneg (by linarith) hapos.le
  have hfirst : P * a * B ≤ (B / a0) * (P * a) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hpa (mul_nonneg halpha hB)
    have hr : P * a * B ≤ ((P * a) ^ 2 * B) / a0 :=
      (le_div_iff₀ ha0).mpr (by nlinarith [h])
    convert hr using 1 <;> ring
  have hp2 : P ≤ P ^ 2 := by nlinarith
  have hsecond : P * a ^ 2 * A ^ 2 ≤ (P * a) ^ 2 * A ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hp2 (show 0 ≤ a ^ 2 * A ^ 2 by positivity)
    convert h using 1 <;> ring
  have hsq := pow_le_pow_left₀ (show 0 ≤ P * a * m by positivity) hbeta 2
  have halphaSq : (P * a) ^ 2 ≤ beta ^ 2 / m ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hm)).mpr (by nlinarith [hsq])
  calc
    n ≤ P * a * B + P * a ^ 2 * A ^ 2 := hn
    _ ≤ (B / a0) * (P * a) ^ 2 + (P * a) ^ 2 * A ^ 2 := add_le_add hfirst hsecond
    _ = (B / a0 + A ^ 2) * (P * a) ^ 2 := by ring
    _ ≤ (B / a0 + A ^ 2) * (beta ^ 2 / m ^ 2) :=
      mul_le_mul_of_nonneg_left halphaSq (by positivity)
    _ = ((B / a0 + A ^ 2) / m ^ 2) * beta ^ 2 := by ring


end OAI.AnisotropicCalderon.ConformalDepth
