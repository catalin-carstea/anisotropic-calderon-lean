import Calderon.SectionFiveCoefficientDerivative
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace OAI.AnisotropicCalderon.SectionFiveErrorForms
open SphereHarmonic SphereHilbertDecomposition SpectralCoreRegularity
  SpectralWeightedGraph SpectralWeightComparison BaseDensityAdjoint
  WeightedBaseSpectral ReferenceDensityBounds

lemma directionalDeriv_besselGraph
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (s : ℝ) (i : R3) (U V : R3 → SphereL2)
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hgraph : ∀ x, (U x,V x) ∈ sphereBesselGraph hO hD s) (x : R3) :
    (directionalDeriv i U x,directionalDeriv i V x) ∈ sphereBesselGraph hO hD s := by
  intro k
  have h := directionalDeriv_spectral_family hO hD (fun _ k => besselWeight s k)
    i U V hU hV (fun _ => contDiff_const) hgraph x k
  simpa only [directionalDeriv,fderiv_const_apply,ContinuousLinearMap.zero_apply,zero_smul,zero_add] using h

lemma directionalDeriv_clm_apply (i : R3) (K : R3 → SphereL2 →L[ℝ] SphereL2)
    (U : R3 → SphereL2) (hK : ContDiff ℝ ∞ K) (hU : ContDiff ℝ ∞ U) (x : R3) :
    directionalDeriv i (fun y => K y (U y)) x =
      K x (directionalDeriv i U x) + (fderiv ℝ K x i) (U x) := by
  unfold directionalDeriv
  rw [fderiv_clm_apply (hK.differentiable (by simp) x) (hU.differentiable (by simp) x)]
  rfl

lemma norm_bessel_half_le_threehalf
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (u uh ut : SphereL2)
    (hh : (u,uh) ∈ sphereBesselGraph hO hD (1/2))
    (ht : (u,ut) ∈ sphereBesselGraph hO hD (3/2)) : ‖uh‖ ≤ ‖ut‖ := by
  have h := norm_spectralGraph_output_le hO hD (besselWeight (1/2)) (besselWeight (3/2))
    1 (by norm_num) (fun k => by
      rw [abs_of_pos (besselWeight_pos (1/2) k),abs_of_pos (besselWeight_pos (3/2) k),one_mul]
      exact besselWeight_mono (1/2) (3/2) (by norm_num) k) u uh ut hh ht
  simpa only [one_mul] using h

lemma abs_scaled_clm_inner_le (K : SphereL2 →L[ℝ] SphereL2) (d C : ℝ)
    (hK : ‖K‖ ≤ C) (u v : SphereL2) :
    |⟪d • K u,v⟫_ℝ| ≤ (|d| * C) * (‖u‖*‖v‖) := by
  rw [real_inner_smul_left,abs_mul]
  calc
    _ ≤ |d| * (‖K u‖*‖v‖) := mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ |d| * ((C*‖u‖)*‖v‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((K.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) (norm_nonneg _)) (abs_nonneg _)
    _ = _ := by ring


end OAI.AnisotropicCalderon.SectionFiveErrorForms
