import Calderon.SourceResponseEuclideanChart
import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace OAI.AnisotropicCalderon.ExteriorSource.FixedSourceJetFrame
open EnergyBridge MetricVolume

theorem sum_projection_smulRight_coordinateVector :
    (∑ i : Fin 3, (EuclideanSpace.proj i).smulRight (coordinateVector i)) =
      ContinuousLinearMap.id ℝ R3 := by
  apply ContinuousLinearMap.ext
  intro v
  ext k
  fin_cases k <;> simp [Fin.sum_univ_three, coordinateVector, PiLp.single_apply]



end OAI.AnisotropicCalderon.ExteriorSource.FixedSourceJetFrame
