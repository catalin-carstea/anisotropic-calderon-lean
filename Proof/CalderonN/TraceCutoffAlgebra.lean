module

public import Proof.CalderonN.Density

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! Adapted from `TraceCutoffAlgebra` in the checked Theorem 3.1 release. -/

public section

noncomputable section
open Set
open scoped ContDiff

namespace CalderonN

variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

/-- Multiplication of an angular field by a scalar on the center chart. -/
@[expose] def baseMul (χ : (X dim) → ℝ) (φ : (Field dim)) (p : (X dim) × (X dim)) : ℂ :=
  (χ p.1 : ℂ) * φ p

theorem horizontal_baseMul_at (γ : (MetricField dim)) {χ : (X dim) → ℝ} {φ : (Field dim)}
    {y w : (X dim)} (hχ : DifferentiableAt ℝ χ y) (hφ : DifferentiableAt ℝ φ (y,w)) (i : (I dim)) :
    horizontal γ (baseMul χ φ) y w (axis i) =
      (χ y : ℂ) * horizontal γ φ y w (axis i) + ((coordDeriv i χ y : ℝ) : ℂ) * φ (y,w) := by
  let C := (Complex.ofRealCLM.comp ((fderiv ℝ χ y).comp (ContinuousLinearMap.fst ℝ (X dim) (X dim))))
  have hC : HasFDerivAt (fun p : (X dim) × (X dim) => (χ p.1 : ℂ)) C (y,w) :=
    Complex.ofRealCLM.hasFDerivAt.comp (y,w)
      (hχ.hasFDerivAt.comp (y,w) (ContinuousLinearMap.fst ℝ (X dim) (X dim)).hasFDerivAt)
  have h := (hC.mul hφ.hasFDerivAt).fderiv
  unfold horizontal
  rw [show fderiv ℝ (baseMul χ φ) (y,w) = _ from h]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,C,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',Complex.ofRealCLM_apply,coordDeriv]
  ring

/-- The actual commutator with a fixed center cutoff. Its second order
term differentiates only the scalar cutoff. -/
@[expose] def traceCutoffResidual (γ g₂ : (MetricField dim)) (r : (X dim) → ℝ) (A : (TraceAdjoint dim))
    (χ : (X dim) → ℝ) (φ : (Field dim)) (p : (X dim) × (X dim)) : ℂ :=
  (r p.1 : ℂ) * (
    (∑ i, ∑ j, (principal γ g₂ p.1 i j : ℂ) *
      (((coordDeriv i (coordDeriv j χ) p.1 : ℝ) : ℂ) * φ p +
        ((coordDeriv i χ p.1 : ℝ) : ℂ) * traceDerivative γ A j φ p +
        ((coordDeriv j χ p.1 : ℝ) : ℂ) * traceDerivative γ A i φ p -
        ∑ k, (christoffel γ p.1 k i j : ℂ) * (((coordDeriv k χ p.1 : ℝ) : ℂ) * φ p))) +
    ∑ k, (drift γ g₂ p.1 k : ℂ) * (((coordDeriv k χ p.1 : ℝ) : ℂ) * φ p))

end CalderonN
