module

public import Proof.CalderonN.Chart
public import Proof.CalderonN.Moments
public import Proof.CalderonN.SphereFrame

import Proof.CalderonN.ChartUniqueContinuation
import Mathlib.Tactic

public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace CalderonN

variable {dim : ℕ} [NeZero dim]

/-- The same real transfer functional tested against a fixed harmonic
function; the sphere argument uses the protected exponential map and radius. -/
@[expose] def transferValue (d : (Data dim)) (ψ : (Field dim)) (u : (X dim) → ℝ) (y : (X dim)) : ℝ :=
  ∫ w : ↥(standardSphere dim), (ψ (y,frameVector d.frame y w)).re *
    u (endpoint d.expMap d.radius (y,frameVector d.frame y w)) ∂(sphereProbability dim)

theorem harmonic_one (Y : Set (X dim)) (g : (MetricField dim)) :
    Harmonic Y g (fun _ => (1 : ℝ)) := by
  refine ⟨contDiffOn_const, fun x _ => ?_⟩
  have hz (i : (I dim)) : coordDeriv i (fun _ : (X dim) => (1 : ℝ)) = 0 := by
    funext y
    simp [coordDeriv]
  simp [laplace, hz, coordDeriv]

end CalderonN
