import Calderon.NativeCoordinateForcingEnergy
import Calderon.ActualReferenceNativeWeakHalfLift

set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace Gradient Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError

variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)

def referenceCoordinateForcingPrincipalJets (p : ℝ × (R3 × ℝ)) : SmoothCoefficientMatrix 2 :=
  commonSupportMatrixFamily 2 a
    (jointReferenceStrongCoefficient_data g L y0 Φ B ε C ρ H a w hData).1
    (closedBall (0 : R3) 3) (isCompact_closedBall _ _)
    (jointReferenceStrongCoefficient_data g L y0 Φ B ε C ρ H a w hData).2.2.2.1 p

def referenceCoordinateForcingDriftJets (p : ℝ × (R3 × ℝ)) (i : Fin 3) : SmoothCoefficientJets 1 :=
  let hc := jointReferenceWeightedDrift_data g L y0 Φ B ε C ρ H a w hData
  commonSupportCoefficientFamily 1 (fun t => conformalReferenceWeightedFramedDrift g L Φ H w t i)
    (((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff).comp hc.1)
    (closedBall (0 : R3) 3) (isCompact_closedBall _ _)
    (fun p x hx => by rw [hc.2 p x hx]; rfl) p

theorem coefficientMatrixField_referenceCoordinateForcingPrincipalJets (p : ℝ × (R3 × ℝ)) :
    coefficientMatrixField 2 (referenceCoordinateForcingPrincipalJets g L y0 Φ B ε C ρ H a w hData p) =
      fun x => a (p,x) :=
  coefficientMatrixField_commonSupportMatrixFamily 2 a
    (jointReferenceStrongCoefficient_data g L y0 Φ B ε C ρ H a w hData).1
    (closedBall (0 : R3) 3) (isCompact_closedBall _ _)
    (jointReferenceStrongCoefficient_data g L y0 Φ B ε C ρ H a w hData).2.2.2.1 p

theorem nativeSmoothDriftField_referenceCoordinateForcingDriftJets (p : ℝ × (R3 × ℝ)) :
    nativeSmoothDriftField (referenceCoordinateForcingDriftJets g L y0 Φ B ε C ρ H a w hData p) =
      fun x => conformalReferenceWeightedFramedDrift g L Φ H w (p,x) := by
  funext x
  apply PiLp.ext
  intro i
  rw [nativeSmoothDriftField_coordinate]
  dsimp only [referenceCoordinateForcingDriftJets]
  let hc := jointReferenceWeightedDrift_data g L y0 Φ B ε C ρ H a w hData
  exact coefficientValue_commonSupportCoefficientFamily 1
    (fun t => conformalReferenceWeightedFramedDrift g L Φ H w t i)
    (((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff).comp hc.1)
    (closedBall (0 : R3) 3) (isCompact_closedBall _ _)
    (fun p x hx => by rw [hc.2 p x hx]; rfl) p x


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
