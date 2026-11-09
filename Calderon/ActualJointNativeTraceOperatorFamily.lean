import Calderon.ActualJointOrdinaryStrongDrift

set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError SphereHarmonic
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
include hData

theorem contDiffAt_joint_referenceHarmonicLiftFamily
    (hcalc : FixedSobolevCalculus) (s : ℕ) (p : ℝ × (R3 × ℝ))
    (hi : (referenceStrongDriftFamily g L y0 Φ B ε C ρ H a w hData hcalc s p.1 p.2).IsInvertible) :
    ContDiffAt ℝ ∞ (fun t : ℝ × (R3 × ℝ) =>
      referenceHarmonicLiftFamily g L y0 Φ B ε C ρ H a w hData hcalc s t.1 t.2) p := by
  letI : CompleteSpace (StrongDirichletSpace s) := instCompleteSpaceStrongDirichletSpace s
  exact contDiffAt_guardedHarmonicLiftFamily
    (strongDirichletSubmodule s).toSubmodule.subtypeL
    (fun t : ℝ × (R3 × ℝ) => referenceStrongDriftFamily g L y0 Φ B ε C ρ H a w hData hcalc s t.1 t.2)
    (contDiff_joint_referenceStrongDriftFamily g L y0 Φ B ε C ρ H a w hData hcalc s)
    (fun t : ℝ × (R3 × ℝ) => referenceOrdinaryStrongDriftFamily g L y0 Φ B ε C ρ H a w hData hcalc s t.1 t.2)
    (contDiff_joint_referenceOrdinaryStrongDriftFamily g L y0 Φ B ε C ρ H a w hData hcalc s) p hi

theorem contDiffAt_joint_referenceNativeRadialTraceOperatorFamily
    (hcalc : FixedSobolevCalculus) (τ0 : UnitBallValueTrace) (p : ℝ × (R3 × ℝ))
    (hi : (referenceStrongDriftFamily g L y0 Φ B ε C ρ H a w hData hcalc 0 p.1 p.2).IsInvertible) :
    ContDiffAt ℝ ∞ (fun t : ℝ × (R3 × ℝ) =>
      referenceNativeRadialTraceOperatorFamily g L y0 Φ B ε C ρ H a w hData hcalc τ0 t.1 t.2) p := by
  exact contDiffAt_const.clm_comp
    (contDiffAt_joint_referenceHarmonicLiftFamily g L y0 Φ B ε C ρ H a w hData hcalc 0 p hi)

theorem contDiffAt_joint_referenceNativeCoordinateTraceOperatorFamily
    (hcalc : FixedSobolevCalculus) (τ0 : UnitBallValueTrace) (i : Fin 3) (p : ℝ × (R3 × ℝ))
    (hi : (referenceStrongDriftFamily g L y0 Φ B ε C ρ H a w hData hcalc 0 p.1 p.2).IsInvertible) :
    ContDiffAt ℝ ∞ (fun t : ℝ × (R3 × ℝ) =>
      referenceNativeCoordinateTraceOperatorFamily g L y0 Φ B ε C ρ H a w hData hcalc τ0 t.1 i t.2) p := by
  exact contDiffAt_const.clm_comp
    (contDiffAt_joint_referenceHarmonicLiftFamily g L y0 Φ B ε C ρ H a w hData hcalc 0 p hi)


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
