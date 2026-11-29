module

public import Proof.CalderonN.SphereModeEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section

/- Port of SphereRaisingEnergy.lean from the checked Proposition 5.3 release f308cb9d. -/
noncomputable section
open Set Filter MeasureTheory MvPolynomial
open scoped ContDiff Topology
namespace CalderonN
variable {n : ℕ}

variable [NeZero n]

open OAI.AnisotropicCalderon.AngularPolynomial

variable {ι : Type*} [Fintype ι]

lemma raisedPolynomialField_homogeneous (g : (MetricField n)) (e : (Frame n)) (m : ℕ)
    (b : ι → MvPolynomial (I n) ℝ) (hb : ∀ a, (b a).IsHomogeneous (m+1))
    (c : (X n) → ι → ℝ) (f : (X n) → ℝ) (y : (X n)) :
    (raisedPolynomialField g e b c f m y).IsHomogeneous (m+2) := by
  have hq (i : (I n)) : (weightedFramePolynomialField g e b c f (m+1) 1 y i).IsHomogeneous (m+1) := by
    simpa only [weightedFramePolynomialField, Nat.cast_add, Nat.cast_one] using
      weightedPolynomialDerivative_homogeneous (by omega) g e b hb c f 1 y (e y i)
  simpa only [raisedPolynomialField, polynomialSphereRaising, Nat.add_sub_cancel, Nat.add_assoc] using
    (harmonicRaising_isHomogeneous (k:=m+1) (by omega) _ hq).C_mul ((n:ℝ)+2*((m:ℝ)+1))

lemma loweredPolynomialField_homogeneous (g : (MetricField n)) (e : (Frame n)) (m : ℕ)
    (b : ι → MvPolynomial (I n) ℝ) (hb : ∀ a, (b a).IsHomogeneous (m+1))
    (c : (X n) → ι → ℝ) (f : (X n) → ℝ) (y : (X n)) :
    (loweredPolynomialField g e b c f m y).IsHomogeneous m := by
  apply polynomialDivergence_isHomogeneous (k:=m+1) _
  intro i
  simpa only [weightedFramePolynomialField, Nat.cast_add, Nat.cast_one] using
    weightedPolynomialDerivative_homogeneous (by omega) g e b hb c f (-1) y (e y i)

lemma raisedPolynomialField_harmonic {Y : Set (X n)} (hY : IsOpen Y) {K : ℝ} {g : (MetricField n)}
    (h : Elliptic Y K g) (hK : 0 < K) (e : (Frame n))
    (he : ∀ i, ContDiffOn ℝ ∞ (fun x => e x i) Y)
    (hframe : ∀ y ∈ Y, ∀ i j, metricPair g y (e y i) (e y j) = if i = j then 1 else 0)
    (m : ℕ) (b : ι → MvPolynomial (I n) ℝ) (hb : ∀ a, (b a).IsHomogeneous (m+1))
    (hΔ : ∀ a, laplacian (b a) = 0) (c : (X n) → ι → ℝ) (f : (X n) → ℝ) {y : (X n)} (hy : y ∈ Y) :
    laplacian (raisedPolynomialField g e b c f m y) = 0 := by
  have hq (i : (I n)) : (weightedFramePolynomialField g e b c f (m+1) 1 y i).IsHomogeneous (m+1) := by
    simpa only [weightedFramePolynomialField, Nat.cast_add, Nat.cast_one] using
      weightedPolynomialDerivative_homogeneous (by omega) g e b hb c f 1 y (e y i)
  have hh := laplacian_harmonicRaising (k:=m+1) _ hq
    (fun i => weightedFramePolynomialField_harmonic hY h hK e he hframe b hΔ c f (m+1) 1 hy i)
    (ne_of_gt (radiusSq_laplacian_coefficient_pos (σ:=(I n)) m))
  simp only [Nat.add_sub_cancel] at hh
  simp only [raisedPolynomialField, polynomialSphereRaising, laplacian_C_mul, hh, mul_zero]

lemma loweredPolynomialField_harmonic {Y : Set (X n)} (hY : IsOpen Y) {K : ℝ} {g : (MetricField n)}
    (h : Elliptic Y K g) (hK : 0 < K) (e : (Frame n))
    (he : ∀ i, ContDiffOn ℝ ∞ (fun x => e x i) Y)
    (hframe : ∀ y ∈ Y, ∀ i j, metricPair g y (e y i) (e y j) = if i = j then 1 else 0)
    (m : ℕ) (b : ι → MvPolynomial (I n) ℝ) (hΔ : ∀ a, laplacian (b a) = 0)
    (c : (X n) → ι → ℝ) (f : (X n) → ℝ) {y : (X n)} (hy : y ∈ Y) :
    laplacian (loweredPolynomialField g e b c f m y) = 0 :=
  laplacian_polynomialDivergence _
    (fun i => weightedFramePolynomialField_harmonic hY h hK e he hframe b hΔ c f (m+1) (-1) hy i)

lemma raisedPolynomialField_zero_outside (g : (MetricField n)) (e : (Frame n)) (m : ℕ)
    (b : ι → MvPolynomial (I n) ℝ) (c : (X n) → ι → ℝ) (f : (X n) → ℝ) {y : (X n)} (hy : y ∉ tsupport c) :
    raisedPolynomialField g e b c f m y = 0 := by
  have hq : weightedFramePolynomialField g e b c f (m+1) 1 y = 0 := by
    funext i
    exact weightedPolynomialDerivative_zero_outside g e b c f (m+1) 1 hy (e y i)
  simp [raisedPolynomialField, hq, polynomialSphereRaising, harmonicRaising, polynomialRaising, polynomialDivergence]

lemma loweredPolynomialField_zero_outside (g : (MetricField n)) (e : (Frame n)) (m : ℕ)
    (b : ι → MvPolynomial (I n) ℝ) (c : (X n) → ι → ℝ) (f : (X n) → ℝ) {y : (X n)} (hy : y ∉ tsupport c) :
    loweredPolynomialField g e b c f m y = 0 := by
  have hq : weightedFramePolynomialField g e b c f (m+1) (-1) y = 0 := by
    funext i
    exact weightedPolynomialDerivative_zero_outside g e b c f (m+1) (-1) hy (e y i)
  simp [loweredPolynomialField, hq, polynomialDivergence]

end CalderonN
