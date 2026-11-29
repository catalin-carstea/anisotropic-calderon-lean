module

public import Proof.CalderonPatch.CoordinateMetric
public import Proof.CalderonN.MetricPullback

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Proof.CalderonN.GreenWeak
import Proof.CalderonN.LinearMetric
import Proof.CalderonN.MetricPair

@[expose] public section

noncomputable section
open Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

namespace CalderonPatch

open CalderonN (I X axis chartVolume coordDeriv coordinateJacobian coordinateJacobian_det_ne_zero
  coordinateMatrix coordinateMatrix_mulVec laplace laplace_congrOn laplace_pullbackMetric
  metricPair metricPair_eq_dotProduct pullbackMetric)

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "K" => 𝓘(ℝ, X n)

end CalderonPatch
