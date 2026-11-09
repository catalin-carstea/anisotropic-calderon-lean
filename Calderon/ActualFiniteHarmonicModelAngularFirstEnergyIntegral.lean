import Calderon.ActualFiniteHarmonicModelAngularSecondEnergyIntegral

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace ContDiff Topology
namespace OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
open SphereHarmonic ActualFiniteHarmonicCore SpectralWeightedGraph
  SectionFiveErrorForms ReferenceDensityBounds BaseDensityAdjoint
variable (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
private abbrev angularFirstEnergyFunction :
    CoeFun (smoothCompactFiniteSphereCore hO hD) (fun _ => R3 → SphereL2) :=
  ⟨fun F => F.val⟩
attribute [local instance] angularFirstEnergyFunction

lemma angular_first_scalar_le_sourceEnergy
    (hF : SphereFischerInner) (a j : Fin 3) (beta C eps c : ℝ)
    (hb : 0 < beta) (hC : 0 ≤ C) (heps : 0 ≤ eps) (hc : |c| ≤ C*eps)
    (F : smoothCompactFiniteSphereCore hO hD) (x : R3) :
    |c * ⟪coreDerivative hO hD hF a
      (coreDirectionalDerivative hO hD (coordinateDirection j) F) x,F x⟫_ℝ| ≤
      (4*C*eps)*finiteCoreSourceEnergy hO hD beta F x := by
  rw [abs_mul]
  have hp := abs_inner_coreDerivative_le_half hO hD hF a
    (coreDirectionalDerivative hO hD (coordinateDirection j) F) F x
  have he := norm_half_mul_gradient_half_le_finiteCoreSourceEnergy hO hD beta hb F x j
  calc
    _ ≤ (C*eps)*(4*‖coreWeightOperator hO hD (besselWeight (1/2 : ℝ))
      (coreDirectionalDerivative hO hD (coordinateDirection j) F) x‖ *
      ‖coreWeightOperator hO hD (besselWeight (1/2 : ℝ)) F x‖) :=
      mul_le_mul hc hp (abs_nonneg _) (by positivity)
    _ = (4*C*eps)*(‖coreWeightOperator hO hD (besselWeight (1/2 : ℝ)) F x‖ *
      ‖coreWeightOperator hO hD (besselWeight (1/2 : ℝ))
        (coreDirectionalDerivative hO hD (coordinateDirection j) F) x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)


end OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
