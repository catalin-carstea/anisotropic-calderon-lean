import Calderon.ActualHarmonicLiftZeroDerivative
import Calderon.NativeValueRadialTrace

/-! The full actual joint witness is retained. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric MeasureTheory MvPolynomial
open scoped ContDiff ENNReal Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError SphereHarmonic


variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)

theorem hasDerivAt_referenceOutwardRadialHarmonicLiftFamily_polynomial_zero
    (hcalc : FixedSobolevCalculus) (hreg : FixedDirichletRegularity)
    (τ0 : UnitBallValueTrace)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (y : R3) (hy : ‖y-y0‖ ≤ ρ)
    (p : MvPolynomial (Fin 3) ℝ) (hΔ : AngularPolynomial.laplacian p = 0) :
    HasDerivAt
      (fun r : ℝ => outwardRadialTraceL hcalc τ0
        (referenceHarmonicLiftFamily g L y0 Φ B ε C ρ H a w hData hcalc 0 q (y,r)
          (polynomialBallSobolev 2 p)))
      (outwardRadialTraceL hcalc τ0
        ((strongDirichletSubmodule 0).toSubmodule.subtypeL
          ((referenceStrongDriftFamily g L y0 Φ B ε C ρ H a w hData hcalc 0 q (y,0)).inverse
            (polynomialBallSobolev 0 (GreenRadialTrace.driftDerivative
              (polynomialCoordinateMap (referenceCenterDrift g L q y)) p))))) 0 := by
  have hd := hasDerivAt_referenceHarmonicLiftFamily_polynomial_zero
    g L y0 Φ B ε C ρ H a w hData hcalc hreg 0 q hq y hy p hΔ
  simpa only [Function.comp_def] using
    (outwardRadialTraceL hcalc τ0).hasFDerivAt.comp_hasDerivAt 0 hd


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
