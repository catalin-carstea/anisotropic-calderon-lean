import Calderon.ActualJointReferenceCoefficientData
import Calderon.ActualReferenceInverseConsistency
import Calderon.SmoothCommonSupportStrongOperator
import Calderon.CompactInverseDerivativeBounds

/-! Exact joint actual inverse topology on the same common weak room. Joint
coefficient maps are the native maps of the identical evaluated spatial functions.
No new operator or uniform inverse premise is introduced. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
include hData

theorem referenceStrongDriftFamily_joint_eq
    (hcalc : FixedSobolevCalculus) (s : ℕ) :
    (fun p : ℝ × (R3 × ℝ) =>
      referenceStrongDriftFamily g L y0 Φ B ε C ρ H a w hData hcalc s p.1 p.2) =
      let h := jointReferenceStrongCoefficient_data g L y0 Φ B ε C ρ H a w hData
      fun p : ℝ × (R3 × ℝ) =>
        strongDirichletOperator hcalc s
          (commonSupportMatrixFamily (s+2) a h.1
            (closedBall (0 : R3) 3) (isCompact_closedBall _ _) h.2.2.2.1 p) +
        (-L*p.2.2) • commonSupportWeightedDriftBaseOperator hcalc s w h.2.1
          (conformalReferenceFramedDriftBase g L Φ H) h.2.2.1
          (closedBall (0 : R3) 3) (isCompact_closedBall _ _) h.2.2.2.2 p := by
  funext p
  rw [referenceStrongDriftFamily_eq_commonSupport
    g L y0 Φ B ε C ρ H a w hData hcalc s p.1]
  rfl

theorem contDiff_joint_referenceStrongDriftFamily
    (hcalc : FixedSobolevCalculus) (s : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × (R3 × ℝ) =>
      referenceStrongDriftFamily g L y0 Φ B ε C ρ H a w hData hcalc s p.1 p.2) := by
  rw [referenceStrongDriftFamily_joint_eq g L y0 Φ B ε C ρ H a w hData hcalc s]
  let h := jointReferenceStrongCoefficient_data g L y0 Φ B ε C ρ H a w hData
  change ContDiff ℝ ∞ (fun p : ℝ × (R3 × ℝ) =>
    strongDirichletOperator hcalc s
      (commonSupportMatrixFamily (s+2) a h.1
        (closedBall (0 : R3) 3) (isCompact_closedBall _ _) h.2.2.2.1 p) +
    (-L*p.2.2) • commonSupportWeightedDriftBaseOperator hcalc s w h.2.1
      (conformalReferenceFramedDriftBase g L Φ H) h.2.2.1
      (closedBall (0 : R3) 3) (isCompact_closedBall _ _) h.2.2.2.2 p)
  have hA := contDiff_commonSupport_actual_strongDirichletOperator hcalc s a h.1
    (closedBall (0 : R3) 3) (isCompact_closedBall _ _) h.2.2.2.1
  have hD := contDiff_commonSupportWeightedDriftBaseOperator hcalc s w h.2.1
    (conformalReferenceFramedDriftBase g L Φ H) h.2.2.1
    (closedBall (0 : R3) 3) (isCompact_closedBall _ _) h.2.2.2.2
  exact hA.add ((contDiff_const.mul contDiff_snd.snd).smul hD)


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
