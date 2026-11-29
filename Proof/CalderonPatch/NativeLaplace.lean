module

public import Proof.CalderonPatch.ChartChange
public import Proof.CalderonPatch.InteriorChartBasis

import Proof.CalderonN.ChartGeometry
import Proof.CalderonN.GreenWeak
import Proof.CalderonN.MetricCalculus

@[expose] public section

noncomputable section
open Set
open scoped ContDiff Manifold

namespace CalderonPatch

open CalderonN (I X laplace chartVolume divergenceFlux coordDeriv laplace_congrOn
  contDiffOn_coordDeriv contDiffOn_divergenceFlux chartVolume_mul_laplace_eq_divergence)

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "K" => 𝓘(ℝ, X n)
local notation "R" => 𝓘(ℝ, ℝ)

omit [NeZero n] in
/-- Smoothness of the scalar coordinate Laplacian on an open set. -/
theorem contDiffOn_coordinateLaplace {U : Set (X n)} (hU : IsOpen U)
    {γ : CalderonN.MetricField n} (hγ : CalderonN.SmoothMetric U γ)
    {u : X n → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (laplace γ u) U := by
  have hFlux : ContDiffOn ℝ ∞
      (fun x => ∑ i : I n, coordDeriv i (fun z => divergenceFlux γ u z i) x) U :=
    ContDiffOn.sum fun i _ => contDiffOn_coordDeriv (contDiffOn_divergenceFlux hU hγ hu i) hU i
  have hD := CalderonN.contDiffOn_metric_volume hγ
  have hpos (x : X n) (hx : x ∈ U) : chartVolume γ x ≠ 0 :=
    (Real.sqrt_pos.mpr (hγ.2 x hx).det_pos).ne'
  refine (hFlux.div hD hpos).congr ?_
  intro x hx
  change laplace γ u x = (∑ i : I n, coordDeriv i (fun z => divergenceFlux γ u z i) x) / chartVolume γ x
  rw [← chartVolume_mul_laplace_eq_divergence hU hγ hu hx, mul_comm, mul_div_cancel_right₀ _ (hpos x hx)]

end CalderonPatch
