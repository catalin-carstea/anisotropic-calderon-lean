module

public import Proof.CalderonN.PolynomialHessianGraph
public import Proof.CalderonN.PolynomialBallSobolev

import Proof.CalderonN.BallRegularity.Multiplier
import Proof.CalderonN.FiniteHarmonicH1Bound
import Proof.CalderonN.HarmonicDecomposition
import Mathlib.Tactic

/-! The high-degree finite harmonic lift estimate from the Proposition
5.3 release, in the native Sobolev graph norm in arbitrary dimension. -/

public section

noncomputable section
open Set MeasureTheory Metric MvPolynomial
open scoped ContDiff Gradient InnerProductSpace
set_option maxSynthPendingDepth 25
set_option backward.isDefEq.respectTransparency false

namespace CalderonN

open OAI.AnisotropicCalderon SphereHarmonic AngularPolynomial GreenRadialTrace BallDirichlet

variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

private theorem integral_polynomialEvaluation_sum_sq
    (s : Finset ℕ) (p : ℕ → MvPolynomial (Fin dim) ℝ)
    (hOrth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (∫ z in ball (0 : X dim) 1, polynomialEvaluation (p i) z * polynomialEvaluation (p j) z) = 0) :
    (∫ z in ball (0 : X dim) 1, polynomialEvaluation (∑ i ∈ s, p i) z ^ 2) =
      ∑ i ∈ s, ∫ z in ball (0 : X dim) 1, polynomialEvaluation (p i) z ^ 2 := by
  classical
  have hInt (i j : ℕ) : IntegrableOn
      (fun z => polynomialEvaluation (p i) z * polynomialEvaluation (p j) z) (ball (0 : X dim) 1) :=
    (((contDiff_polynomialEvaluation (p i)).continuous.mul
      (contDiff_polynomialEvaluation (p j)).continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : X dim) 1)).mono_set ball_subset_closedBall
  have hFun (z : X dim) : polynomialEvaluation (∑ i ∈ s, p i) z ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, polynomialEvaluation (p i) z * polynomialEvaluation (p j) z := by
    simp only [polynomialEvaluation,map_sum,pow_two,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [hFun]
  rw [integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hInt i j))]
  simp_rw [integral_finsetSum s (fun j _ => hInt _ j)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => hOrth i hi j hj hji.symm)]
  simp only [pow_two]

omit [NeZero dim] [Nontrivial (Fin dim)] in
private theorem harmonicHomogeneous_pderiv {k : ℕ} {p : MvPolynomial (Fin dim) ℝ}
    (hp : p ∈ harmonicHomogeneous dim (k+1)) (i : Fin dim) :
    pderiv i p ∈ harmonicHomogeneous dim k := by
  refine ⟨?_,?_⟩
  · simpa only [Nat.add_sub_cancel] using hp.1.pderiv (i := i)
  · rw [laplacian_pderiv,hp.2,map_zero]

private theorem polynomial_harmonic_hessian_zero_of_degree_lt_two {k : ℕ}
    (hk : k < 2) {p : MvPolynomial (Fin dim) ℝ} (hp : p ∈ harmonicHomogeneous dim k)
    (i j : Fin dim) : pderiv j (pderiv i p) = 0 := by
  rcases k with _ | _ | k
  · rw [pderiv_eq_zero_of_isHomogeneous_zero hp.1 i,map_zero]
  · exact pderiv_eq_zero_of_isHomogeneous_zero (harmonicHomogeneous_pderiv (k := 0) hp i).1 j
  · omega

private theorem harmonicHomogeneous_second_pderiv {k : ℕ}
    (hk : 2 ≤ k) {p : MvPolynomial (Fin dim) ℝ} (hp : p ∈ harmonicHomogeneous dim k) (i j : Fin dim) :
    pderiv j (pderiv i p) ∈ harmonicHomogeneous dim (k-2) := by
  have h : k - 2 + 1 + 1 = k := by omega
  exact harmonicHomogeneous_pderiv (harmonicHomogeneous_pderiv (h ▸ hp) i) j

private theorem integral_finite_harmonic_second_pderiv_sum_sq
    (s : Finset ℕ) (p : ℕ → MvPolynomial (Fin dim) ℝ)
    (hp : ∀ k ∈ s, p k ∈ harmonicHomogeneous dim k) (i j : Fin dim) :
    (∫ z in ball (0 : X dim) 1, polynomialEvaluation (pderiv j (pderiv i (∑ k ∈ s, p k))) z ^ 2) =
      ∑ k ∈ s, ∫ z in ball (0 : X dim) 1, polynomialEvaluation (pderiv j (pderiv i (p k))) z ^ 2 := by
  rw [map_sum,map_sum]
  apply integral_polynomialEvaluation_sum_sq
  intro k hk l hl hkl
  by_cases hK : k < 2
  · rw [polynomial_harmonic_hessian_zero_of_degree_lt_two hK (hp k hk) i j]
    simp [polynomialEvaluation]
  by_cases hL : l < 2
  · rw [polynomial_harmonic_hessian_zero_of_degree_lt_two hL (hp l hl) i j]
    simp [polynomialEvaluation]
  have hK' := harmonicHomogeneous_second_pderiv (by omega : 2 ≤ k) (hp k hk) i j
  have hL' := harmonicHomogeneous_second_pderiv (by omega : 2 ≤ l) (hp l hl) i j
  rw [integral_ball_polynomialEvaluation_mul hK'.1 hL'.1]
  rw [orthogonalSphereHarmonics dim (k-2) (l-2) (by omega)
    _ (polynomialSphereL2_mem _ _ hK') _ (polynomialSphereL2_mem _ _ hL'),mul_zero]

/-- The same native lift bound on all degrees, including the constant
and linear modes where the second derivative vanishes. -/
theorem norm_sq_all_finite_harmonic_H2_lift_le (s : Finset ℕ)
    (p : ℕ → MvPolynomial (Fin dim) ℝ)
    (hp : ∀ k ∈ s, p k ∈ harmonicHomogeneous dim k) :
    ‖polynomialBallSobolevL 2 (∑ k ∈ s, p k)‖^2 ≤
      ((dim : ℝ)+3)*unitSphereArea dim *
        ∑ k ∈ s, (1+(k : ℝ))^3*‖polynomialSphereL2 (p k)‖^2 := by
  let q := ∑ k ∈ s, p k
  let u : SmoothData dim := ⟨polynomialEvaluation q,contDiff_polynomialEvaluation q⟩
  let U := smoothSobolev u
  let A := unitSphereArea dim
  let H := ∑ k ∈ s, (1+(k : ℝ))^3*‖polynomialSphereL2 (p k)‖^2
  have hA : 0 ≤ A := (unitSphereArea_pos (dim := dim)).le
  have hVal : ‖TauCeti.W1p.value U‖^2 = ∫ z in ball (0 : X dim) 1, polynomialEvaluation q z ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    apply integral_congr_ae
    filter_upwards [value_smoothSobolev_ae u] with z hz
    rw [show TauCeti.W1p.value U z = polynomialEvaluation q z from hz]
  have hGrad : ‖TauCeti.W1p.gradient U‖^2 = ∫ z in ball (0 : X dim) 1, ‖gradient (polynomialEvaluation q) z‖^2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    apply integral_congr_ae
    filter_upwards [gradient_smoothSobolev_ae u] with z hz
    rw [show TauCeti.W1p.gradient U z = gradient (polynomialEvaluation q) z from hz]
  have h₁ : ‖U‖^2 ≤ A*H := by
    change ‖smoothSobolev u‖^2 ≤ _
    rw [← polynomialBallH1L_apply q]
    refine (norm_sq_finite_harmonic_polynomialBallH1_le s p hp).trans ?_
    apply mul_le_mul_of_nonneg_left _ hA
    apply Finset.sum_le_sum
    intro k hk
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h := one_le_pow₀ (show (1 : ℝ) ≤ 1+(k : ℝ) from by linarith [Nat.cast_nonneg (α := ℝ) k]) (n := 2)
    nlinarith only [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 1+k from by positivity)]
  have h₂ : (∑ i : Fin dim, ∑ j : Fin dim,
        ∫ z in ball (0 : X dim) 1, polynomialEvaluation (pderiv j (pderiv i q)) z ^ 2) ≤
      ((dim : ℝ)+2)*A*H := by
    have he (i j : Fin dim) : (∫ z in ball (0 : X dim) 1,
        polynomialEvaluation (pderiv j (pderiv i q)) z ^ 2) =
        ∑ k ∈ s, ∫ z in ball (0 : X dim) 1, polynomialEvaluation (pderiv j (pderiv i (p k))) z ^ 2 :=
      integral_finite_harmonic_second_pderiv_sum_sq s p hp i j
    simp_rw [he]
    rw [Finset.sum_comm (f := fun (i j : Fin dim) => ∑ k ∈ s,
      ∫ z in ball (0 : X dim) 1, polynomialEvaluation (pderiv j (pderiv i (p k))) z ^ 2)]
    conv_lhs =>
      enter [2,j]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    change _ ≤ ((dim : ℝ)+2)*A* ∑ k ∈ s, (1+(k : ℝ))^3*‖polynomialSphereL2 (p k)‖^2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    by_cases hK : k < 2
    · simp_rw [polynomial_harmonic_hessian_zero_of_degree_lt_two hK (hp k hk)]
      simp only [polynomialEvaluation,map_zero,zero_pow (by norm_num : 2 ≠ 0),integral_zero,Finset.sum_const_zero]
      positivity
    · obtain ⟨l,rfl⟩ : ∃ l : ℕ, k = l+2 := ⟨k-2,by omega⟩
      rw [Finset.sum_comm, sum_integral_ball_harmonic_second_pderiv_sq (l+1) (p (l+2)) (hp (l+2) hk)]
      let x : ℝ := l
      let d : ℝ := dim
      have hx : 0 ≤ x := Nat.cast_nonneg l
      have hd : 0 ≤ d := Nat.cast_nonneg dim
      have h : (x+1)*((x+2)*(2*(x+1)+d)) ≤ (d+2)*(x+3)^3 := by
        calc
          _ ≤ (x+3)*((x+3)*((d+2)*(x+3))) := by
            apply mul_le_mul (by linarith)
            · apply mul_le_mul (by linarith)
              · nlinarith only [mul_nonneg hd hx,hd]
              · positivity
              · positivity
            · positivity
            · positivity
          _ = _ := by ring
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hA)
        (sq_nonneg ‖polynomialSphereL2 (p (l+2))‖)
      push_cast
      convert h' using 1 <;> dsimp only [x,d,A] <;> ring
  rw [polynomialBallSobolevL_apply]
  refine (norm_sq_smoothBallSobolev_polynomialEvaluation_le q).trans ?_
  rw [← hVal,← hGrad,← TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  exact (add_le_add h₁ h₂).trans_eq (by dsimp only [A,H]; ring)

end CalderonN
