import Calderon.ActualBoundedNativeRadialCorrection
import Calderon.NativeCoordinateTraceVariation
import Calderon.ActualFramedJacobiVelocityRemainder

/-! Operator-norm jets in q and the center of the completed first radial and
coordinate corrections. All coefficients are the actual reference drift. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge SphereHarmonic ConnectionError

private instance instCompleteFirstCorrectionJetR3 : CompleteSpace R3 :=
  FiniteDimensional.complete ℝ R3

theorem contDiff_referenceCenterDrift_joint
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × R3 => referenceCenterDrift g L p.1 p.2) := by
  have hA : ContDiff ℝ ∞ (fun A : R3 →L[ℝ] R3 => A.adjoint) :=
    (ContinuousLinearMap.adjoint : (R3 →L[ℝ] R3) ≃ₗᵢ[ℝ] (R3 →L[ℝ] R3)).contDiff
  unfold referenceCenterDrift
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × R3 => L)).smul
    ((hA.comp (contDiff_conformalReferenceGramFrameOperatorJoint g hg L)).clm_apply
      (contDiff_conformalReferenceDepthGradient.comp contDiff_snd))

theorem contDiff_radialDriftTraceL {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (d : P → R3) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun p => radialDriftTraceL hF hO hD (d p)) := by
  unfold radialDriftTraceL
  apply ContDiff.neg
  apply ContDiff.sum
  intro i hi
  exact ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.comp hd).smul contDiff_const



end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
