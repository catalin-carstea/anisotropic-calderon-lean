module

public import Proof.CalderonN.FiniteModeCoercivity
public import Proof.CalderonN.ComplexZonalProjection
public import Proof.CalderonN.GaussianSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section

/- Port of FiberFischer.lean from the checked Proposition 5.3 release f308cb9d. -/
noncomputable section
open Set Filter MeasureTheory MvPolynomial
open scoped ContDiff Topology
namespace CalderonN
variable {n : ℕ}

variable [NeZero n]

open OAI.AnisotropicCalderon.AngularPolynomial
open OAI.AnisotropicCalderon.SphereHarmonic

lemma fiberSq_ofReal (e : (Frame n)) (y : (X n)) (u : (X n) → ℝ) :
    fiberSq e y (fun w => (u w : ℂ)) = ∫ w : UnitSphere n, (u (frameVector e y w))^2 ∂(sphereProbability n) := by
  rw [fiberSq_eq_integral_norm_sq]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, unitSphereProbability] <;> rfl

lemma movingFramePolynomial_frameVector (g : (MetricField n)) (e : (Frame n)) (y : (X n))
    (hframe : ∀ i j, metricPair g y (e y i) (e y j) = if i = j then 1 else 0) (p : MvPolynomial (I n) ℝ) (w : (X n)) :
    movingFramePolynomial g e p (y, frameVector e y w) = eval (fun i => w i) p := by
  have hh (i : (I n)) : movingFrameCoordinate g e i (y, frameVector e y w) = w i :=
    movingFrameCoordinate_frameVector g e y hframe (fun i => w i) i
  simp only [movingFramePolynomial, hh]

variable {ι : Type*} [Fintype ι]

end CalderonN
