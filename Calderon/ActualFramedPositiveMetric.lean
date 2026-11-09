import Calderon.CompactRadialRemainder
import Calderon.CoordinateMetricCompatibility
import Calderon.FramedNormalizedEndpoint
import Calderon.NearIdentityEllipticity
import Calderon.NilpotentSecondVariation
import Calderon.NormalMetricOperatorFirstJet
import Calderon.NormalizedMetricMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.MetricOperator
open ConnectionError NormalCoordinatesFrame

def framedNormalizedEndpointMetricMatrix (Theta : R3 × R3 → R3) (M F : R3 → R3 →L[ℝ] R3)
    (p : (R3 × ℝ) × R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  operatorMatrixMap (framedNormalizedEndpointMetric Theta M F p)


theorem framedNormalizedEndpointMetric_symmetric (Theta : R3 × R3 → R3)
    (M F : R3 → R3 →L[ℝ] R3)
    (hsym : ∀ x u v, inner ℝ (M x u) v = inner ℝ (M x v) u)
    (p : (R3 × ℝ) × R3) (u v : R3) :
    inner ℝ (framedNormalizedEndpointMetric Theta M F p u) v =
      inner ℝ (framedNormalizedEndpointMetric Theta M F p v) u := by
  rw [framedNormalizedEndpointMetric_inner,framedNormalizedEndpointMetric_inner]
  exact hsym _ _ _

theorem operatorMatrixMap_id : operatorMatrixMap (ContinuousLinearMap.id ℝ R3) = 1 := by
  change matrixOperatorAlgEquiv.symm (1 : R3 →L[ℝ] R3) = 1
  exact map_one matrixOperatorAlgEquiv.symm

end OAI.AnisotropicCalderon.MetricOperator
