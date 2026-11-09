import Calderon.ActualJacobiNativeCenterTrace
import Calderon.ActualMovingPhysicalRadius

/-! The SAME actual center trace plus the genuine logarithmic-radius term.
Only the native coarse bulk-H2 to sphere-L2 topology is asserted. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError SphereHarmonic MetricOperator NormalCoordinatesFrame

def referenceRadiusHorizontalLogDerivative (g : MatrixField) (L q : ℝ)
    (R : R3 → ℝ) (y : R3) (i : Fin 3) : ℝ :=
  fderiv ℝ (fun x => Real.log (R x)) y
    (conformalReferenceGramFrameOperatorJoint g L (q,y) (coordinateVector i))

variable (g : MatrixField) (hg : IsAdmissibleMetric g) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)

def referenceNativeMovingRadiusTraceOperator
    (hcalc : FixedSobolevCalculus) (τ0 : UnitBallValueTrace) (q : ℝ)
    (R : R3 → ℝ) (y : R3) (i : Fin 3)
    (hInv : ∀ x : UnitSphere,
      (referenceFramedNormalizedJacobian g L Φ (q,((y,R y),x.val))).IsInvertible) :
    BallSobolev 2 →L[ℝ] SphereL2 :=
  referenceNativeCenterTraceOperator g hg L y0 Φ B ε C ρ H a w hData hcalc τ0 q y (R y) i hInv +
  referenceRadiusHorizontalLogDerivative g L q R y i •
    referenceNativeRadialTraceOperatorFamily g L y0 Φ B ε C ρ H a w hData hcalc τ0 q (y,R y)

def referencePhysicalMovingHorizontalSphere (q : ℝ) (R : R3 → ℝ) (y : R3)
    (i : Fin 3) (v : SmoothData) : C(UnitSphere, ℝ) :=
  referencePhysicalCenterHorizontalSphere g hg L y0 Φ B ε C ρ H a w hData q y (R y) i v +
  referenceRadiusHorizontalLogDerivative g L q R y i •
    smoothRadialSphere (referencePhysicalPullbackData g hg L y0 Φ B hData.1.1.1 q y (R y) v)

theorem referencePhysicalMovingHorizontalSphere_source_derivative
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (R : R3 → ℝ) (hR : ContDiff ℝ ∞ R)
    (y : R3) (hy : (y,0) ∈ B) (hr : R y ≠ 0) (i : Fin 3)
    (hInv : ∀ x : UnitSphere,
      (referenceFramedNormalizedJacobian g L Φ (q,((y,R y),x.val))).IsInvertible)
    (v : SmoothData) (x : UnitSphere) :
    let F : R3 → R3 →L[ℝ] R3 := fun z => conformalReferenceGramFrameOperatorJoint g L (q,z)
    let Γ := coordinateConnectionField
      (inverseMetricField (metricOperatorField (conformalReferenceMatrix g L q)))
      (metricOperatorField (conformalReferenceMatrix g L q))
    fderiv ℝ (fun p : R3 × R3 => v.1
      (referenceFramedPhysicalEndpoint g L Φ (q,((p.1,R p.1),p.2)))) (y,x.val)
      (F y (coordinateVector i),framedParallelAngularVelocity F Γ y (F y (coordinateVector i)) x.val) =
      referencePhysicalMovingHorizontalSphere g hg L y0 Φ B ε C ρ H a w hData q R y i v x := by
  dsimp only
  rw [fderiv_referencePhysicalSphereValue_moving_radius_horizontal
    g hg L y0 Φ B hData.1.1.1 q hq y x.val hy R hR hr i v (hInv x)]
  have hCenter := fderiv_referencePhysicalSphereValue_center_horizontal_decomposition
    g hg L y0 Φ B hData.1.1.1 q hq y x.val hy (R y) hr i v (hInv x)
  dsimp only at hCenter
  rw [fderiv_referencePhysicalSphereValue_center_horizontal
    g hg L y0 Φ B hData.1.1.1 q y x.val (R y) i v] at hCenter
  change _ =
    fderiv ℝ v.1 (referenceFramedPhysicalEndpoint g L Φ (q,((y,R y),x.val)))
      (referenceFramedCenterHorizontalVelocity g L Φ i (q,((y,R y),x.val))) +
    referenceRadiusHorizontalLogDerivative g L q R y i *
      fderiv ℝ (referencePhysicalPullbackData g hg L y0 Φ B hData.1.1.1 q y (R y) v).1 x.val x.val
  rw [hCenter]
  rfl

theorem referenceNativeMovingRadiusTraceOperator_physical_smooth
    (hcalc : FixedSobolevCalculus) (τ0 : UnitBallValueTrace)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (R : R3 → ℝ)
    (y : R3) (hy : (y,0) ∈ B) (hr : R y ≠ 0) (i : Fin 3)
    (hInv : ∀ x : UnitSphere,
      (referenceFramedNormalizedJacobian g L Φ (q,((y,R y),x.val))).IsInvertible)
    (v : SmoothData)
    (hLift : referenceHarmonicLiftFamily g L y0 Φ B ε C ρ H a w hData hcalc 0 q (y,R y)
      (smoothBallSobolev 2 (referencePhysicalPullbackData g hg L y0 Φ B hData.1.1.1 q y (R y) v)) =
      smoothBallSobolev 2 (referencePhysicalPullbackData g hg L y0 Φ B hData.1.1.1 q y (R y) v)) :
    referenceNativeMovingRadiusTraceOperator g hg L y0 Φ B ε C ρ H a w hData hcalc τ0 q R y i hInv
      (smoothBallSobolev 2 (referencePhysicalPullbackData g hg L y0 Φ B hData.1.1.1 q y (R y) v)) =
        (ContinuousMap.toLp 2 sphereProbability ℝ)
          (referencePhysicalMovingHorizontalSphere g hg L y0 Φ B ε C ρ H a w hData q R y i v) := by
  have hCenter := referenceNativeCenterTraceOperator_physical_smooth
    g hg L y0 Φ B ε C ρ H a w hData hcalc τ0 q hq y hy (R y) hr i hInv v hLift
  have hRadial : referenceNativeRadialTraceOperatorFamily
      g L y0 Φ B ε C ρ H a w hData hcalc τ0 q (y,R y)
      (smoothBallSobolev 2 (referencePhysicalPullbackData g hg L y0 Φ B hData.1.1.1 q y (R y) v)) =
      (ContinuousMap.toLp 2 sphereProbability ℝ)
        (smoothRadialSphere (referencePhysicalPullbackData g hg L y0 Φ B hData.1.1.1 q y (R y) v)) := by
    rw [referenceNativeRadialTraceOperatorFamily,ContinuousLinearMap.comp_apply,hLift,
      outwardRadialTraceL_smoothBallSobolev]
  rw [referenceNativeMovingRadiusTraceOperator,add_apply,smul_apply,hCenter,hRadial,
    ← map_smul,← map_add]
  rfl


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
