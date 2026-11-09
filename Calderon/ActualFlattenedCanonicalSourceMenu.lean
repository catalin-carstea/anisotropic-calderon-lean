import Calderon.ActualNineSourceJetFrame
import Calderon.ActualSourceChartNativeFirstDerivative
import Calderon.NativeCoordinateOperatorAlgebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false
noncomputable section
open Set Metric TopologicalSpace
open scoped BigOperators ContDiff Distributions
namespace OAI.AnisotropicCalderon.ExteriorSource.FixedSourceJetFrame
open EnergyBridge DirichletFamily


lemma radiusTwoSourceEuclideanCoordinates_normalized_of_gradient_jets
    (g : MatrixField) (hg : IsAdmissibleMetric g)
    (f : Fin 3 → 𝓓(fixedExteriorSourceOpens, ℝ))
    (q : R3) (hq : q ∈ (radiusTwoOpens : Set R3))
    (hJet : ∀ i : Fin 3,
      radiusTwoSmoothSourceJet fixedDirichletRegularity fixedSobolevCalculus g hg q (f i) =
        compatibleSourceJetBasis g q (Sum.inr (Sum.inl i))) :
    radiusTwoSourceEuclideanCoordinates fixedDirichletRegularity fixedSobolevCalculus g hg f q = 0 ∧
    HasFDerivAt (radiusTwoSourceEuclideanCoordinates
      fixedDirichletRegularity fixedSobolevCalculus g hg f) (ContinuousLinearMap.id ℝ R3) q := by
  have hValue (i : Fin 3) :
      radiusTwoSmoothSourceResponse fixedDirichletRegularity fixedSobolevCalculus g hg (f i) q = 0 :=
    congrArg (fun J : RadiusTwoRawTwoJet => J.1) (hJet i)
  have hGradient (i : Fin 3) :
      fderiv ℝ (radiusTwoSmoothSourceResponse fixedDirichletRegularity fixedSobolevCalculus
        g hg (f i)) q = EuclideanSpace.proj i :=
    congrArg (fun J : RadiusTwoRawTwoJet => J.2.1) (hJet i)
  constructor
  · rw [radiusTwoSourceEuclideanCoordinates_eq_sum_smul]
    simp only [hValue, zero_smul, Finset.sum_const_zero]
  · have h := hasFDerivAt_radiusTwoSourceEuclideanCoordinates_sum_smulRight g hg f q hq
    simp only [hGradient, sum_projection_smulRight_coordinateVector] at h
    exact h


end OAI.AnisotropicCalderon.ExteriorSource.FixedSourceJetFrame
