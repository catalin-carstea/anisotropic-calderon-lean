module

public import Proof.CalderonN.NormalizedCoefficientLifts

import Proof.CalderonN.AdmissibleRadius
import Proof.CalderonN.FirstOrderRemainderNorm
import Proof.CalderonN.FixedBallMetricEllipticity
import Mathlib.Tactic

public section

noncomputable section
open Set Metric
open scoped ContDiff Matrix.Norms.Elementwise

namespace CalderonN

open BallDirichlet TauCeti PDE
variable {dim : ℕ} [NeZero dim]

/-- The compact coefficient and its first variation, with control in the
norm of the coefficient space and a uniform strong inverse bound. -/
structure NormalizedStrongBallTaylorPoint (d : Data dim) (y : X dim)
    (F₀ : SmoothCoefficientMatrix dim 2) (P Q Inv : ℝ) where
  coefficient : SmoothCoefficientMatrix dim 2
  first : SmoothCoefficientMatrix dim 2
  lo : ℝ
  hi : ℝ
  coefficient_eq : EqOn (coefficientMatrixField 2 coefficient)
    (fun z => firstNormalVelocityCoefficient d y (d.radius y • frameVector d.frame y z))
    (ball (0 : X dim) (5/4))
  first_eq : EqOn (coefficientMatrixField 2 first)
    (fun z => firstDensityCenterLinear d y z • (1 : Mat dim)) (ball (0 : X dim) (5/4))
  elliptic : UniformlyEllipticOn (fixedBallOpens dim : Set (X dim))
    (coefficientMatrixField 2 coefficient) lo hi
  first_norm : ‖first‖ ≤ P
  coefficient_difference : ‖coefficient - F₀‖ ≤ (P + Q) * d.radius y
  coefficient_remainder : ‖coefficient - F₀ - d.radius y • first‖ ≤ Q * (d.radius y)^2
  inverse_norm : ‖(strongDirichletOperator fixedSobolevCalculus 0 coefficient).inverse‖ ≤ Inv

theorem uniform_normalized_strongBallTaylor_point_data (hn : 2 ≤ dim)
    {Y Ω : Set (X dim)} (hΩ : IsOpen Ω) {m : ℕ} (hm : 4 ≤ m)
    (K ρ c₀ : ℝ) (M : Fin (m+1) → ℝ) (Cj : Fin 9 → ℝ)
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ (F₀ : SmoothCoefficientMatrix dim 2) (η P Q Inv : ℝ),
      (∀ z ∈ closedBall (0 : X dim) 2, coefficientMatrixField 2 F₀ z = 1) ∧
      0 < η ∧ 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ Inv ∧
      ‖(strongDirichletOperator fixedSobolevCalculus 0 F₀).inverse‖ ≤ Inv ∧
      (∀ floor ≥ 1, ∀ ε, 0 ≤ ε → ε ≤ η → ∀ d,
        Admissible Y Ω K ρ c₀ M Cj floor ε d → ∀ y ∈ Y,
        Nonempty (NormalizedStrongBallTaylorPoint d y F₀ P Q Inv)) := by
  obtain ⟨η, P, Q, hη, hP, hQ, hLift⟩ :=
    uniform_normalized_coefficient_lifts (Y := Y) hn hΩ hm K ρ c₀ M Cj hK hρ
  obtain ⟨F₀, hF₀, δ, Inv, hδ, hInv, hInverse⟩ :=
    exists_uniform_strongDirichlet_neighborhood dim 0
  let θ := δ / (P + Q + 1)
  have hθ : 0 < θ := div_pos hδ (by positivity)
  have hEll₀ := uniformlyEllipticOn_fixedBall_of_eq_one hF₀
  refine ⟨F₀, min η (min 1 θ), P, Q, Inv, hF₀, lt_min hη (lt_min zero_lt_one hθ),
    hP, hQ, hInv, hInverse F₀ 1 1 (by simpa using hδ.le) hEll₀, ?_⟩
  intro floor hf ε he hs d hd y hy
  obtain ⟨F, F₁, hF, hF₁, hFirst, hRem, lo, hi, hEll⟩ :=
    hLift F₀ hF₀ floor hf ε he (hs.trans (min_le_left _ _)) d hd y hy
  have hr := hd.radius_mem_Icc hf hy
  have hTail := hr.2.trans (hs.trans (min_le_right _ _))
  have hNear : ‖F - F₀‖ ≤ (P + Q) * d.radius y :=
    norm_le_mul_of_norm_sub_smul_le hr.1 (hTail.trans (min_le_left _ _)) hQ hFirst hRem
  have hrδ := (le_div_iff₀ (show 0 < P + Q + 1 by positivity)).mp
    (hTail.trans (min_le_right _ _))
  have hInvF := hInverse F lo hi (hNear.trans (by linarith [hr.1])) hEll
  exact ⟨⟨F, F₁, lo, hi, hF, hF₁, hEll, hFirst, hNear, hRem, hInvF⟩⟩

end CalderonN
