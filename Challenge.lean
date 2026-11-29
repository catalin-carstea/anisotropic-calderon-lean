module

public import Mathlib

/-!
Smooth anisotropic Calderón uniqueness, specialized to `M` the closed unit ball `B̄`,
where `B ⊆ ℝⁿ` is the open unit ball, `Γ = ∂B`, and metrics that are Euclidean outside
`B`. This is the dimension-`n` form of the ten definitions of the three-dimensional
comparator challenge (`l-oksanen/openai-calderon` at `d1205fb`), with `Fin 3`
replaced by `Fin n`. The dimension restriction `3 ≤ n` is a hypothesis of the theorem,
not of these definitions.

A metric is a smooth matrix-valued function `g : ℝⁿ → ℝⁿˣⁿ` in Cartesian
coordinates, equal to the identity on `ℝⁿ ∖ B`. Its restriction to the closed
ball is a smooth metric on `M`.

The full-boundary Dirichlet-to-Neumann data is encoded by the minimal Dirichlet
energy `E_g(f) = inf { ∫_B g^{ij} ∂ᵢu ∂ⱼu √(det g) dx : u smooth, u = f on ℝⁿ ∖ B }`
of each smooth boundary value `f|_{∂B}`.
-/

@[expose] public section

namespace OAI

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace AnisotropicCalderonN

/-- The Euclidean space `ℝⁿ`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Fields of `n × n` matrices on `ℝⁿ`, such as metrics and Jacobians. -/
abbrev MatrixField (n : ℕ) := Rn n → Matrix (Fin n) (Fin n) ℝ

/-- The open unit ball. -/
def B (n : ℕ) : Set (Rn n) := Metric.ball 0 1

/-- Differential `du(x)` in Cartesian coordinates, `d u x i = ∂ᵢu(x)`. -/
def d {n : ℕ} (u : Rn n → ℝ) (x : Rn n) : Fin n → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Jacobian matrix, `D Φ x i j = ∂ⱼΦⁱ(x)`. -/
def D {n : ℕ} (Φ : Rn n → Rn n) : MatrixField n :=
  fun x => Matrix.of fun i j => fderiv ℝ Φ x (EuclideanSpace.single j 1) i

/-- Riemannian volume density `V = √(det g)`. -/
def vol {n : ℕ} (g : MatrixField n) (x : Rn n) : ℝ :=
  Real.sqrt (g x).det

/-- Dirichlet energy `∫_B |du|²_g dV = ∫_B g^{ij} ∂ᵢu ∂ⱼu dV`. -/
def energy {n : ℕ} (g : MatrixField n) (u : Rn n → ℝ) : ℝ :=
  ∫ x in B n, (∑ i, ∑ j, (g x)⁻¹ i j * d u x i * d u x j) * vol g x

/-- Minimal Dirichlet energy with boundary value `f|_{∂B}`, i.e. `⟨Λ_g f, f⟩`. -/
def minimalEnergy {n : ℕ} (g : MatrixField n) (f : Rn n → ℝ) : ℝ :=
  sInf (energy g '' { u | ContDiff ℝ ∞ u ∧ ∀ x : Rn n, 1 ≤ ‖x‖ → u x = f x })

/-- `g` is a smooth Riemannian metric on `ℝⁿ` equal to the Euclidean metric
outside the open unit ball. -/
structure IsAdmissibleMetric {n : ℕ} (g : MatrixField n) : Prop where
  smooth : ∀ i j, ContDiff ℝ ∞ fun x => g x i j
  posDef : ∀ x, (g x).PosDef
  euclidean_exterior : ∀ x : Rn n, 1 ≤ ‖x‖ → g x = 1

/-- `Φ` is a diffeomorphism of `ℝⁿ` that is the identity outside the open unit ball
and pulls `g₁` back to `g₂`, i.e. `g₂ = Φ^* g₁`. -/
structure IsIsometryFixingExterior {n : ℕ} (Φ : Rn n ≃ Rn n) (g₁ g₂ : MatrixField n) :
    Prop where
  smooth : ContDiff ℝ ∞ Φ
  smooth_inv : ContDiff ℝ ∞ Φ.symm
  fixes_exterior : ∀ x : Rn n, 1 ≤ ‖x‖ → Φ x = x
  isometry : ∀ x : Rn n, g₂ x = (D Φ x).transpose * g₁ (Φ x) * D Φ x

/-- Main theorem in dimension `n ≥ 3`: equal Dirichlet-to-Neumann data on the whole
boundary of the unit ball implies that the metrics agree up to a diffeomorphism of `ℝⁿ`
that fixes `‖x‖ ≥ 1` pointwise. -/
theorem main {n : ℕ} (hn : 3 ≤ n) (g₁ g₂ : MatrixField n)
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f) :
    ∃ Φ : Rn n ≃ Rn n, IsIsometryFixingExterior Φ g₁ g₂ := by
  sorry


end AnisotropicCalderonN
end

end OAI
