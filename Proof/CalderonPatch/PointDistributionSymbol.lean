module

public import Proof.CalderonN.Coordinates
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

noncomputable section
open Matrix MvPolynomial

namespace CalderonPatch

open CalderonN (I Mat)

variable {n : ℕ}

/-- The degree-two symbol of a scalar elliptic operator at a point. -/
def ellipticQuadraticSymbol (A : Mat n) : MvPolynomial (I n) ℝ :=
  ∑ i : I n, ∑ j : I n, C (A i j) * X i * X j

theorem ellipticQuadraticSymbol_homogeneous (A : Mat n) :
    MvPolynomial.IsHomogeneous (ellipticQuadraticSymbol A) 2 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  exact ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)

theorem ellipticQuadraticSymbol_ne_zero [NeZero n] {A : Mat n} (hA : Matrix.PosDef A) :
    ellipticQuadraticSymbol A ≠ 0 := by
  let i : I n := 0
  have he : MvPolynomial.eval (Pi.single i (1 : ℝ)) (ellipticQuadraticSymbol A) = A i i := by
    simp [ellipticQuadraticSymbol, Pi.single_apply, mul_ite]
  intro h
  rw [h, map_zero] at he
  exact (hA.diag_pos (i := i)).ne' he.symm

end CalderonPatch
