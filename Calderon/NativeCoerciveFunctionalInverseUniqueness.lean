import Calderon.NativeCoefficientWeakInverse
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

theorem eq_nativeZeroFunctionalInverse_of_coercive
    (B : BallH1Zero →L[ℝ] StrongDual ℝ BallH1Zero) (hB : IsCoercive B)
    (ell : StrongDual ℝ BallH1Zero) (z : BallH1Zero)
    (hz : ∀ v : BallH1Zero, B z v = ell v) :
    z = nativeZeroFunctionalInverse B ell := by
  have hg := eq_functionalInverse (V := BallH1Zero)
  exact (hg B hB ell z hz).trans (nativeZeroFunctionalInverse_apply B ell).symm

end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.eq_nativeZeroFunctionalInverse_of_coercive
