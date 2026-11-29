module

public import Proof.CalderonN.NormalizedCoefficientLifts
public import Proof.CalderonN.BallPoissonOperator

import Proof.CalderonN.FixedBallMetricEllipticity
import Proof.PoissonFirstVariationBound
import Mathlib.Tactic
import Proof.CalderonN.NormalizedStrongBallTaylorPoint

/-! The affine perturbation argument from Proposition 5.3 on the actual,
dimension-general fixed-ball coefficient and strong Dirichlet spaces. -/

public section

noncomputable section
open Set Metric
open scoped ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 3200000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

namespace CalderonN

open BallDirichlet

variable {dim : ℕ} [NeZero dim]

/-- The full fixed-ball divergence operator as a continuous linear function
of the coefficient jet. Its domain includes smooth boundary lifts. -/
@[expose] def fullBallCoefficientOperatorL (dim : ℕ) [NeZero dim] (s : ℕ) :
    SmoothCoefficientMatrix dim (s+2) →L[ℝ]
      (BallSobolev dim (s+2) →L[ℝ] BallSobolev dim s) :=
  (coefficientDivergenceL (unitBallCoordinateDerivativeL fixedSobolevCalculus s)
      (unitBallCoordinateDerivativeL fixedSobolevCalculus (s+1))).comp
    (coefficientMatrixMultiplierL fixedSobolevCalculus s)

theorem fullBallCoefficientOperatorL_apply (s : ℕ) (F : SmoothCoefficientMatrix dim (s+2)) :
    fullBallCoefficientOperatorL dim s F = fullBallDivergenceL s F := rfl

/-- On the fixed ball the normalized coefficient yields a uniform
second-order error for harmonic replacement of any flat harmonic lift. -/
theorem uniform_normalized_fixedBall_poisson_first_variation (hn : 2 ≤ dim)
    {Y Ω : Set (X dim)} (hΩ : IsOpen Ω) {m : ℕ} (hm : 4 ≤ m)
    (K ρ c₀ : ℝ) (M : Fin (m+1) → ℝ) (Cj : Fin 9 → ℝ)
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ F0 : SmoothCoefficientMatrix dim 2,
      (∀ z ∈ closedBall (0 : X dim) 2, coefficientMatrixField 2 F0 z = 1) ∧
      ∃ η B : ℝ, 0 < η ∧ 0 ≤ B ∧ ∀ floor ≥ 1, ∀ ε, 0 ≤ ε → ε ≤ η → ∀ d,
      Admissible Y Ω K ρ c₀ M Cj floor ε d → ∀ y ∈ Y,
      ∃ F F1 : SmoothCoefficientMatrix dim 2,
        EqOn (coefficientMatrixField 2 F)
          (fun z => firstNormalVelocityCoefficient d y (d.radius y • frameVector d.frame y z))
          (ball (0 : X dim) (5/4)) ∧
        EqOn (coefficientMatrixField 2 F1) (fun z => firstDensityCenterLinear d y z • (1 : Mat dim))
          (ball (0 : X dim) (5/4)) ∧
        (∃ lo hi, TauCeti.PDE.UniformlyEllipticOn (fixedBallOpens dim : Set (X dim))
          (coefficientMatrixField 2 F) lo hi) ∧
        ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
          (P0 : H →L[ℝ] BallSobolev dim 2),
          (fullBallDivergenceL 0 F0).comp P0 = 0 →
          let j := (strongDirichletSubmodule dim 0).toSubmodule.subtypeL
          let I₀ := (strongDirichletOperator fixedSobolevCalculus 0 F0).inverse
          let P1 := -(j.comp (I₀.comp ((fullBallDivergenceL 0 F1).comp P0)))
          ‖(ballPoissonOperatorL 0 F).comp P0-P0-(d.radius y) • P1‖ ≤
            B*‖P0‖*(d.radius y)^2 := by
  obtain ⟨F0, η, P, Q, C, hF0, hη, hP, hQ, hC, hAI₀, hData⟩ :=
    uniform_normalized_strongBallTaylor_point_data (Y := Y) hn hΩ hm K ρ c₀ M Cj hK hρ
  let S := strongCoefficientOperatorL (dim := dim) fixedSobolevCalculus 0
  let T := fullBallCoefficientOperatorL dim 0
  let D := ‖S‖*(P+Q)
  let L := ‖T‖*P
  let R := ‖T‖*Q
  let B := C*(R+C*D*L)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let A0 := strongDirichletOperator fixedSobolevCalculus 0 F0
  have hUE0 := uniformlyEllipticOn_fixedBall_of_eq_one hF0
  have hA0 : A0.IsInvertible := strongDirichletOperator_isInvertible_of_elliptic
    fixedSobolevCalculus fixedDirichletRegularity 0 F0 hUE0
  refine ⟨F0, hF0, η, B, hη, hB, ?_⟩
  intro floor hf ε hε hεη d hd y hy
  obtain ⟨point⟩ := hData floor hf ε hε hεη d hd y hy
  let F := point.coefficient
  let F1 := point.first
  let r := d.radius y
  have hr : 0 < r := (hd.2.2.2.2.1.2 y hy).1
  have hF1n := point.first_norm
  have hErr := point.coefficient_remainder
  have hNear := point.coefficient_difference
  have hUE := point.elliptic
  let A := strongDirichletOperator fixedSobolevCalculus 0 F
  have hA : A.IsInvertible := strongDirichletOperator_isInvertible_of_elliptic
    fixedSobolevCalculus fixedDirichletRegularity 0 F hUE
  have hAI : ‖A.inverse‖ ≤ C := point.inverse_norm
  have hAD : ‖A-A0‖ ≤ D*r := by
    change ‖S F - S F0‖ ≤ D * r
    rw [← map_sub]
    calc
      _ ≤ ‖S‖ * ‖F - F0‖ := S.le_opNorm _
      _ ≤ ‖S‖ * ((P + Q) * r) := mul_le_mul_of_nonneg_left hNear (norm_nonneg S)
      _ = D * r := (mul_assoc _ _ _).symm
  have hTL : ‖T F1‖ ≤ L := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hF1n (norm_nonneg _))
  have hTR : ‖T F-T F0-r • T F1‖ ≤ R*r^2 := by
    rw [← map_smul T,← map_sub T,← map_sub T]
    exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hErr (norm_nonneg _)).trans_eq (by dsimp [R];ring))
  refine ⟨F, F1, point.coefficient_eq, point.first_eq, ⟨point.lo, point.hi, hUE⟩, ?_⟩
  intro H _ _ P0 hFlat
  let j := (strongDirichletSubmodule dim 0).toSubmodule.subtypeL
  have hj : ‖j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact le_rfl
  have h := ShrinkingSpheres.norm_poisson_first_variation_remainder_le
    j A A0 (T F) (T F0) (T F1) P0 hA hA0 hFlat hj r C C D L R hr.le hC hC hD hL hR
    hAI hAI₀ hAD hTL hTR
  have hEq : (ballPoissonOperatorL 0 F).comp P0 =
      P0-j.comp (A.inverse.comp ((T F).comp P0)) := by
    ext u
    simp only [ballPoissonOperatorL,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    rfl
  rw [hEq]
  exact h

end CalderonN
