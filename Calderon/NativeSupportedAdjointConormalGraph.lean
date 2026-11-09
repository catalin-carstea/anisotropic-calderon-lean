import Calderon.NativeSmoothSharpTraceCompletion
import Calderon.NativeCoefficientWeakHalfLiftUniqueness
import Calderon.NativeH2HarmonicAffineBoundary
import Calderon.NativeCoefficientWeakConormalEndpoint
import Calderon.NativeScalarMassFullGreen
import Calderon.NativeHalfCoefficientConormalTrace
import Calderon.NativeHarmonicHalfCoarseDualPairing

set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge SphereHarmonic NativeHarmonicH1LiftCompletion
  NativeHalfCoefficientConormalTrace NativeHarmonicHalfCoarseDualPairing
  NativePolynomialBulkMoments NativeSmoothSharpTraceCompletion
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

lemma nativeNormalizedGreenPairing (sigma e t : ℝ) (hSigma : 0 < sigma)
    (hGreen : e = sigma*t) : sigma⁻¹*e = t := by
  rw [hGreen, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hSigma), one_mul]

def nativeSupportedAdjointWeakConormalEndpoint (a : MatrixField)
    (hp : MemLp (fun x => TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤
      ((volume : Measure R3).restrict ballOpens))
    (C : SmoothCoefficientJets 1) (beta : R3 → R3) (hbeta : ContDiff ℝ ∞ beta)
    (hF : SphereFischerInner) :
    SphereSobolev (1/2:ℝ) →L[ℝ] SphereSobolev (-(1/2:ℝ)) :=
  nativeWeakConormalEndpoint (fun x => (a x)ᵀ) (-beta)
    (fun x => coefficientValue 1 C x-nativeSupportedDriftDivergence beta x)
    (nativeSupportedAdjointEnergyMemLp a hp C beta hbeta) hF

attribute [local irreducible] nativeWeakHalfLift nativeWeakConormalEndpoint
  nativeSupportedAdjointWeakConormalEndpoint nativeHalfCoefficientConormalTraceL


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap

#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.nativeNormalizedGreenPairing
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.nativeSupportedAdjointWeakConormalEndpoint
