module

public import Proof.CalderonN.Curvature
public import Proof.CalderonN.PolynomialConnection
import Mathlib.Tactic

@[expose] public section

/- Port of CurvatureSkew.lean from the checked Proposition 5.3 release f308cb9d. -/
noncomputable section
open Set Filter MeasureTheory MvPolynomial
open scoped ContDiff Topology
namespace CalderonN
variable {n : ℕ}

open Set MvPolynomial

open OAI.AnisotropicCalderon.AngularPolynomial

def curvatureLinear (Γ : (X n) → (X n) →L[ℝ] (X n) →L[ℝ] (X n)) (y a b : (X n)) : (X n) →L[ℝ] (X n) :=
  (fderiv ℝ Γ y a) b - (fderiv ℝ Γ y b) a + (Γ y a).comp (Γ y b) - (Γ y b).comp (Γ y a)

lemma curvatureLinear_apply (Γ : (X n) → (X n) →L[ℝ] (X n) →L[ℝ] (X n)) (y a b w : (X n)) :
    curvatureLinear Γ y a b w = coordinateCurvature Γ y a b w := by
  simp [curvatureLinear, coordinateCurvature]

def frameCurvatureCoefficient (g : (MetricField n)) (e : (Frame n)) (y a b : (X n)) (i j : (I n)) : ℝ :=
  metricPair g y (metricCurvature g y a b (e y i)) (e y j)

def curvaturePolynomialAction (g : (MetricField n)) (e : (Frame n)) (y a b : (X n)) (p : MvPolynomial (I n) ℝ) :
    MvPolynomial (I n) ℝ := polynomialConnectionAction (frameCurvatureCoefficient g e y a b) p

end CalderonN
