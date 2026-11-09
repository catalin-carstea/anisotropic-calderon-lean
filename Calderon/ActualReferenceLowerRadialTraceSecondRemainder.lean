import Calderon.ActualReferenceEndpointFirstRadialJetMatching
import Calderon.ActualReferenceLowerRadialTraceRawTaylor

/-! Literal signed integral remainder of SAME actual lower DN curve; native true firstjet
is proved. -/
set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff ENNReal Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError SphereHarmonic

variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)

local instance : CompleteSpace (SphereSobolev (-(1/2 : ℝ))) := by
  letI : ∀ k : ℕ, CompleteSpace (harmonicSphereSubspace k) := instCompleteSpaceHarmonicSphereSubspace
  exact lp.completeSpace

local instance : CompleteSpace
    (SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ))) := by infer_instance

def referenceLowerRadialTraceSecondRemainder
    (hcalc : FixedSobolevCalculus) (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (s : ℝ) (y : R3) (r : ℝ) :
    SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) :=
  secondTaylorRemainder (fun z : ℝ => referenceLowerRadialEndpointFamily
    g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (s,(y,z))) r

attribute [local irreducible] referenceLowerRadialEndpointFamily referenceLowerRadialTraceSecondRemainder
  referenceRadialEndpointInvertibleLocus referenceStrongDriftFamily
  referenceWeakDirichletEnergyFamily referenceNormalBoundaryMultiplierFamily
  sphereSobolevRadialDriftL sphereSobolevInclusionL referenceCenterDrift


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap

#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.referenceLowerRadialTraceSecondRemainder
