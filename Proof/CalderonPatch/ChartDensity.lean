module

public import Proof.CalderonPatch.NativeLaplace

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.Lindelof
import Proof.CalderonN.LinearMetric

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace CalderonPatch

open CalderonN (X chartVolume chartVolumeMeasure coordinateJacobian_det_ne_zero
  coordinateMatrix_det_eq chartVolume_pullbackMetric pullbackMetric)

variable {n : ℕ} [NeZero n]

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "K" => 𝓘(ℝ, X n)

end Manifold

end CalderonPatch
