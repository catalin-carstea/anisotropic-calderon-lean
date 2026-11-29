module

public import Proof.CalderonN.SphereRaisingEnergy
public import Proof.CalderonN.ComplexZonalProjection

import Mathlib.Tactic

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MvPolynomial MeasureTheory
namespace CalderonN
variable {n : ℕ} [NeZero n]
open OAI.AnisotropicCalderon.AngularPolynomial
open OAI.AnisotropicCalderon.SphereHarmonic

lemma sphereAverage_congr_frameVector (e : (Frame n)) (y : (X n)) (u v : (X n) → ℂ)
    (h : ∀ w : (UnitSphere n), u (frameVector e y w.val) = v (frameVector e y w.val)) :
    sphereAverage e y u = sphereAverage e y v := by
  unfold sphereAverage
  apply integral_congr_ae
  filter_upwards [] with w
  exact h w

lemma fiberSq_congr_frameVector (e : (Frame n)) (y : (X n)) (u v : (X n) → ℂ)
    (h : ∀ w : (UnitSphere n), u (frameVector e y w.val) = v (frameVector e y w.val)) :
    fiberSq e y u = fiberSq e y v := by
  unfold fiberSq
  congr 1
  apply sphereAverage_congr_frameVector
  intro w
  rw [h w]

lemma fiberSq_zero (e : (Frame n)) (y : (X n)) : fiberSq e y (fun _ => (0 : ℂ)) = 0 := by
  simp only [fiberSq, norm_zero, zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero]
  change (∫ w : (UnitSphere n), (0 : ℂ) ∂(unitSphereProbability n)).re = 0
  simp

/-- The exact sphere kernel selects the matching harmonic degree. -/
theorem sphere_zonal_projection_polynomial (hn : 3 ≤ n) (v : UnitSphere n)
    (m k : ℕ) (p : MvPolynomial (I n) ℝ) (hp : p.IsHomogeneous k) (hΔ : laplacian p = 0) :
    (harmonicMultiplicity n m : ℝ) * (∫ z : UnitSphere n,
      zonal n (∑ i, v.val i * z.val i) m * eval (z.val : I n → ℝ) p ∂unitSphereProbability n) =
      if m = k then eval (v.val : I n → ℝ) p else 0 := by
  have hAE := (polynomialSphere p).coeFn_toLp (p := 2) (𝕜 := ℝ) (unitSphereProbability n)
  have hIntegral := sphere_zonal_integral_eq_inner v m (polynomialSphereL2 p)
  have hEq : (∫ z : UnitSphere n, zonal n (∑ i, v.val i * z.val i) m *
      eval (z.val : I n → ℝ) p ∂unitSphereProbability n) =
      ∫ z : UnitSphere n, zonal n (∑ i, v.val i * z.val i) m * (polynomialSphereL2 p) z
        ∂unitSphereProbability n := by
    apply integral_congr_ae
    filter_upwards [hAE] with z hz
    exact congrArg (fun w => zonal n (∑ i, v.val i * z.val i) m * w) hz.symm
  rw [hEq, hIntegral]
  have hZ : zonalPolynomial (v.val : I n → ℝ) m ∈ harmonicHomogeneous n m :=
    ⟨zonalPolynomial_homogeneous _ m, zonalPolynomial_harmonic hn _ (unitSphere_sum_sq v) m⟩
  by_cases he : m = k
  · subst m
    rw [if_pos rfl, sphereFischerInner n k _ _ hZ ⟨hp,hΔ⟩]
    exact weighted_normalizedFischer_zonalPolynomial hn _ _ _ hp hΔ
  · rw [if_neg he, orthogonalSphereHarmonics n m k he _ (polynomialSphereL2_mem _ _ hZ)
      _ (polynomialSphereL2_mem _ _ ⟨hp,hΔ⟩), mul_zero]

variable {ι : Type*} [Fintype ι]

end CalderonN
