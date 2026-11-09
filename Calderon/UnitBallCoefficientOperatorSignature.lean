import Calderon.ParametricSobolevForm

/-! EXPANSION.json precedes this single actual bounded-operator signature diagnostic.
All inherited dictionary identities are already checked; no norm is changed. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

def unitBallCoefficientEnergyL :
    Lp ((ℝ × R3) →L[ℝ] (ℝ × R3) →L[ℝ] ℝ) ⊤
      ((volume : Measure R3).restrict ballOpens) →L[ℝ]
      BallH1Zero →L[ℝ] BallH1Zero →L[ℝ] ℝ := by
  have hForm := unitBallCoefficientFormL
  exact hForm

end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.unitBallCoefficientEnergyL
