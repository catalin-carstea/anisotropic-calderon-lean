import Calderon.ActualNativeTraceFirstOperatorDerivative
import Calderon.NativeReferenceHarmonicBoundary

/-! Actual SAME coarse native trace Taylor identities on harmonic polynomial
data. Second remainders retain their genuine CLM integral definitions and
uniform bulk-H2 to sphere-L2 bounds. No boundary order or Psi claim. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric MeasureTheory Filter MvPolynomial
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError SphereHarmonic

theorem smoothRadialSphere_smoothPolynomialData_of_isHomogeneous
    (k : ℕ) (p : MvPolynomial (Fin 3) ℝ) (hp : p.IsHomogeneous k) :
    smoothRadialSphere (smoothPolynomialData p) = (k : ℝ) • polynomialSphere p := by
  ext x
  change fderiv ℝ (fun z : R3 => eval (polynomialCoordinateMap z) p) x.val x.val =
    (k : ℝ) * eval (fun i => x.val i) p
  rw [fderiv_polynomialEval_apply]
  have hEuler := congrArg (eval (fun i => x.val i)) hp.sum_X_mul_pderiv
  simpa only [map_sum,map_mul,eval_X,map_natCast,map_nsmul,nsmul_eq_mul] using hEuler

variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)

theorem referenceNativeRadialTraceOperatorFamily_harmonic_polynomial_zero
    (hcalc : FixedSobolevCalculus) (hreg : FixedDirichletRegularity) (τ0 : UnitBallValueTrace)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (y : R3) (hy : ‖y-y0‖ ≤ ρ)
    (k : ℕ) (p : harmonicHomogeneous k) :
    referenceNativeRadialTraceOperatorFamily g L y0 Φ B ε C ρ H a w hData hcalc τ0 q (y,0)
      (polynomialBallSobolev 2 p) = (k : ℝ) • polynomialSphereL2 p := by
  rw [referenceNativeRadialTraceOperatorFamily,ContinuousLinearMap.comp_apply,
    referenceHarmonicLiftFamily_polynomial_zero_eq
      g L y0 Φ B ε C ρ H a w hData hcalc hreg 0 q hq y hy p p.property.2,
    outwardRadialTraceL_polynomialBallSobolev,
    smoothRadialSphere_smoothPolynomialData_of_isHomogeneous k p p.property.1]
  exact map_smul (ContinuousMap.toLp 2 sphereProbability ℝ) (k : ℝ) (polynomialSphere p)

theorem referenceNativeCoordinateTraceOperatorFamily_harmonic_polynomial_zero
    (hcalc : FixedSobolevCalculus) (hreg : FixedDirichletRegularity) (τ0 : UnitBallValueTrace)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (y : R3) (hy : ‖y-y0‖ ≤ ρ)
    (k : ℕ) (p : harmonicHomogeneous k) (i : Fin 3) :
    referenceNativeCoordinateTraceOperatorFamily g L y0 Φ B ε C ρ H a w hData hcalc τ0 q i (y,0)
      (polynomialBallSobolev 2 p) = polynomialSphereL2 (pderiv i p) := by
  rw [referenceNativeCoordinateTraceOperatorFamily,ContinuousLinearMap.comp_apply,
    referenceHarmonicLiftFamily_polynomial_zero_eq
      g L y0 Φ B ε C ρ H a w hData hcalc hreg 0 q hq y hy p p.property.2]
  change strongCoordinateTraceL hcalc τ0 i (smoothBallSobolev 2 (smoothPolynomialData p)) = _
  rw [strongCoordinateTraceL_smooth,smoothCoordinateDerivative_smoothPolynomialData]
  rfl


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap

#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.smoothRadialSphere_smoothPolynomialData_of_isHomogeneous
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.referenceNativeRadialTraceOperatorFamily_harmonic_polynomial_zero
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.referenceNativeCoordinateTraceOperatorFamily_harmonic_polynomial_zero
