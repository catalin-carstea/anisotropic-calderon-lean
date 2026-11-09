import Calderon.NativeCoefficientWeakEnergy
import Calderon.ActualReferenceRotationWeakEnergy
import Calderon.NativeParameterWeakLiftTopology

set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

lemma contDiff_nativeTwoAngle_dual_test_postcomposition
    (Q : StrongDual ℝ BallH1 →L[ℝ] StrongDual ℝ BallH1Zero)
    (E : (ℝ × (ℝ × (ℝ × (R3 × ℝ)))) → BallH1 →L[ℝ] StrongDual ℝ BallH1)
    (hE : ContDiff ℝ ∞ E) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × (ℝ × (R3 × ℝ))) => Q.comp (E p)) := by
  have hGeneric := contDiff_fixed_postcomposition
    (P := ℝ × (ℝ × (ℝ × (R3 × ℝ)))) (U := BallH1)
    (V := StrongDual ℝ BallH1) (W := StrongDual ℝ BallH1Zero)
  exact hGeneric Q E hE

end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.contDiff_nativeTwoAngle_dual_test_postcomposition
