module

public import Proof.CalderonPatch.Energy
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Connected.Clopen
public import Proof.CalderonN.GreenRestriction

import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Manifold

namespace CalderonPatch

open CalderonN (MetricField X metricPair InteriorMetricChart)

variable {n : ℕ} [NeZero n] {M₁ M₂ F : Type*}
  [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace n) M₁] [IsManifold (𝓡∂ n) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace n) M₂] [IsManifold (𝓡∂ n) ∞ M₂]

variable [MeasurableSpace M₁] [MeasurableSpace M₂]

end CalderonPatch
