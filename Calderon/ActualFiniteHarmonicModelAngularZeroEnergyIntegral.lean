import Calderon.ActualFiniteHarmonicModelAngularFirstEnergyIntegral

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace ContDiff Topology
namespace OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
open SphereHarmonic ActualFiniteHarmonicCore SpectralWeightedGraph
  SectionFiveErrorForms ReferenceDensityBounds BaseDensityAdjoint
variable (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
private abbrev angularZeroEnergyFunction :
    CoeFun (smoothCompactFiniteSphereCore hO hD) (fun _ => R3 → SphereL2) :=
  ⟨fun F => F.val⟩
attribute [local instance] angularZeroEnergyFunction

lemma beta_mul_half_norm_sq_le_finiteCoreSourceEnergy
    (beta : ℝ) (hb : 0 ≤ beta) (F : smoothCompactFiniteSphereCore hO hD) (x : R3) :
    beta * ‖coreWeightOperator hO hD (besselWeight (1/2 : ℝ)) F x‖^2 ≤
      finiteCoreSourceEnergy hO hD beta F x := by
  let H (k : Fin 3) := coreWeightOperator hO hD (besselWeight (1/2 : ℝ))
    (coreDirectionalDerivative hO hD (coordinateDirection k) F) x
  let V := coreWeightOperator hO hD (besselWeight (3/2 : ℝ)) F x
  have hh := norm_bessel_half_le_threehalf hO hD (F x)
    (coreWeightOperator hO hD (besselWeight (1/2 : ℝ)) F x) V
    (coreWeightOperator_graph hO hD (besselWeight (1/2 : ℝ)) F x)
    (coreWeightOperator_graph hO hD (besselWeight (3/2 : ℝ)) F x)
  have he : beta⁻¹*(∑ k, ‖H k‖^2)+beta*‖V‖^2 ≤
      finiteCoreSourceEnergy hO hD beta F x :=
    angular_error_terms_le_sourceNormSquareIntegrand beta _ _ _ _
  have hn : 0 ≤ beta⁻¹*(∑ k, ‖H k‖^2) :=
    mul_nonneg (inv_nonneg.mpr hb) (Finset.sum_nonneg (fun k _ => sq_nonneg ‖H k‖))
  calc
    _ ≤ beta*‖V‖^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hb
    _ ≤ _ := by linarith

lemma angular_zero_scalar_le_sourceEnergy
    (hF : SphereFischerInner) (a : Fin 3) (beta C eps c : ℝ)
    (hb : 0 < beta) (hC : 0 ≤ C) (heps : 0 ≤ eps) (hc : |c| ≤ C*eps*beta)
    (F : smoothCompactFiniteSphereCore hO hD) (x : R3) :
    |c * ⟪coreDerivative hO hD hF a F x,F x⟫_ℝ| ≤
      (4*C*eps)*finiteCoreSourceEnergy hO hD beta F x := by
  rw [abs_mul]
  have hp := abs_inner_coreDerivative_le_half hO hD hF a F F x
  have he := beta_mul_half_norm_sq_le_finiteCoreSourceEnergy hO hD beta hb.le F x
  calc
    _ ≤ (C*eps*beta)*(4*‖coreWeightOperator hO hD (besselWeight (1/2 : ℝ)) F x‖ *
      ‖coreWeightOperator hO hD (besselWeight (1/2 : ℝ)) F x‖) :=
      mul_le_mul hc hp (abs_nonneg _) (by positivity)
    _ = (4*C*eps)*(beta*‖coreWeightOperator hO hD (besselWeight (1/2 : ℝ)) F x‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)


end OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
