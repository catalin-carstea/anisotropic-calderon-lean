import Calderon.NativeOrderOneCoefficientMultiplierTopology
import Calderon.ActualNormalizedSphereRotation
import Calderon.ActualJointReferenceCoefficientData
import Calderon.NativeBoundaryCoefficientFamilies

set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge SphereHarmonic NativeBoundaryCoefficientFamilies
  NativeOrderOneCoefficientMultiplier

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tangentRotationCoefficientFunction
    (a : E × R3 → Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : E × R3 → ℝ :=
  fun p => tangentCoefficientFunction a i p * p.2 j

lemma contDiff_tangentRotationCoefficientFunction
    (a : E × R3 → Matrix (Fin 3) (Fin 3) ℝ) (ha : ContDiff ℝ ∞ a) (i j : Fin 3) :
    ContDiff ℝ ∞ (tangentRotationCoefficientFunction a i j) := by
  have hX (k : Fin 3) : ContDiff ℝ ∞ (fun p : E × R3 => p.2 k) :=
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hNormal : ContDiff ℝ ∞ (normalCoefficientFunction a) := by
    unfold normalCoefficientFunction
    exact ContDiff.sum fun k hk => ContDiff.sum fun l hl =>
      ((hX k).mul (contDiff_pi.mp (contDiff_pi.mp ha k) l)).mul (hX l)
  have hTangent : ContDiff ℝ ∞ (tangentCoefficientFunction a i) := by
    unfold tangentCoefficientFunction
    exact (ContDiff.sum fun k hk =>
      (hX k).mul (contDiff_pi.mp (contDiff_pi.mp ha k) i)).sub (hNormal.mul (hX i))
  exact hTangent.mul (hX j)

lemma tangentRotationCoefficientFunction_support
    (a : E × R3 → Matrix (Fin 3) (Fin 3) ℝ) (K : Set R3)
    (hz : ∀ p x, x ∉ K → a (p,x) = 0) (i j : Fin 3) (p : E) (x : R3) (hx : x ∉ K) :
    tangentRotationCoefficientFunction a i j (p,x) = 0 := by
  unfold tangentRotationCoefficientFunction tangentCoefficientFunction normalCoefficientFunction
  rw [hz p x hx]
  simp

variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3)
  (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.tangentRotationCoefficientFunction
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.contDiff_tangentRotationCoefficientFunction
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.tangentRotationCoefficientFunction_support
