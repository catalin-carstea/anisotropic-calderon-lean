module

public import Proof.CalderonN.Coordinates
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

public section

open Filter Metric Set
open scoped ContDiff Manifold Topology

namespace CalderonPatch

section ManifoldInterior

open CalderonN (X)

variable {n : ℕ} [NeZero n] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

end ManifoldInterior

end CalderonPatch
