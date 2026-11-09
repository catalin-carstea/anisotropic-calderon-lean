import Calderon.ActualReferenceDegreeCommutatorHighBlock
import Calderon.ActualReferenceRadialEndpointInvertibleTopology
set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal ContDiff InnerProductSpace Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge SphereHarmonic
/-! The raw actual degree graph, differentiated from the original compatibility
rather than assumed as a jet identity. -/
variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
  (hcalc : FixedSobolevCalculus) (hF : SphereFischerInner)
  (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)


attribute [local irreducible] referenceSharpRadialTraceFamily referenceLowerRadialEndpointFamily
  sphereSobolevShiftedDegreeL sphereSobolevSingleL sphereSobolevCoefficientL

lemma contDiffAt_referenceRadialDegreeCommutatorHighL
    (p : ℝ × (R3 × ℝ)) (hp : p ∈ referenceRadialEndpointInvertibleLocus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0) :
    ContDiffAt ℝ ∞ (referenceRadialDegreeCommutatorHighL g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0) p := by
  have hSharp := contDiffAt_referenceSharpRadialTraceFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p hp.1
  have hLower := contDiffAt_referenceLowerRadialEndpointFamily_of_isInvertible g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p hp.2.2 hp.2.1
  unfold referenceRadialDegreeCommutatorHighL
  exact (contDiffAt_const.clm_comp hSharp).sub (hLower.clm_comp contDiffAt_const)

#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.contDiffAt_referenceRadialDegreeCommutatorHighL
end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
