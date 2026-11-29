module

public import Proof.CalderonPatch.MatchedCoordinates

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Tactic.Ring
import Proof.CalderonN.LinearMetric
import Proof.CalderonN.MetricPair

@[expose] public section

noncomputable section
open Bundle Matrix Set
open scoped ContDiff Manifold

namespace CalderonPatch

open CalderonN (I X axis MetricField metricPair vector_eq_sum_axis metricPair_eq_dotProduct)

variable {n : ℕ} [NeZero n] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) 1 M]

local notation "J" => (𝓡∂ n)
local notation "K" => 𝓘(ℝ, X n)

end CalderonPatch
