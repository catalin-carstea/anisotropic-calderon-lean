module

public import Proof.CalderonN.NativeCoefficientSmoothBounds
public import Proof.CalderonN.NormalizedCoefficientLifts
public import Proof.CalderonN.NormalizedStrongBallTaylorPoint

import Mathlib.Tactic
import Proof.CalderonN.AdmissibleRadius

/-! Uniform weak coercivity and strong inverses for the same
normalized compact coefficient Taylor family. -/

public section

noncomputable section
open Set Metric
open scoped ENNReal ContDiff Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxSynthPendingDepth 26
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

open BallDirichlet TauCeti PDE
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

/-- One choice of the actual and affine coefficients carries both the
strong inverse bounds and the weak energy bounds. -/
structure NormalizedBallTaylorPointData (d : Data dim) (y : X dim)
    (F₀ : SmoothCoefficientMatrix dim 2) (P Q Inv : ℝ)
    extends NormalizedStrongBallTaylorPoint d y F₀ P Q Inv where
  weak_first_norm :
    ‖fixedBallSmoothEnergyL ((firstDensityCenterLinear d y).continuous.smul
      (show Continuous (fun _ : X dim => (1 : Mat dim)) from continuous_const))‖ ≤ (dim : ℝ)^2 * P
  weak_difference :
    ‖fixedBallSmoothEnergyL (contDiff_coefficientMatrixField 2 coefficient).continuous -
      fixedBallFlatEnergyL dim‖ ≤ (dim : ℝ)^2 * (P + Q) * d.radius y
  weak_remainder :
    ‖fixedBallSmoothEnergyL (contDiff_coefficientMatrixField 2 coefficient).continuous -
      fixedBallFlatEnergyL dim - d.radius y • fixedBallSmoothEnergyL
        ((firstDensityCenterLinear d y).continuous.smul
          (show Continuous (fun _ : X dim => (1 : Mat dim)) from continuous_const))‖ ≤
      (dim : ℝ)^2 * Q * (d.radius y)^2
  weak_coercivity : ∀ v : FixedBallH1Zero dim, (1 / 10 : ℝ) * ‖v‖^2 ≤
    fixedBallSmoothEnergyL (contDiff_coefficientMatrixField 2 coefficient).continuous
      (v : FixedBallH1 dim) (v : FixedBallH1 dim)

theorem uniform_normalized_ballTaylor_point_data (hn : 2 ≤ dim)
    {Y Ω : Set (X dim)} (hΩ : IsOpen Ω) {m : ℕ} (hm : 4 ≤ m)
    (K ρ c₀ : ℝ) (M : Fin (m+1) → ℝ) (Cj : Fin 9 → ℝ)
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ (F₀ : SmoothCoefficientMatrix dim 2) (η P Q Inv : ℝ),
      (∀ z ∈ closedBall (0 : X dim) 2, coefficientMatrixField 2 F₀ z = 1) ∧
      0 < η ∧ 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ Inv ∧
      ‖(strongDirichletOperator fixedSobolevCalculus 0 F₀).inverse‖ ≤ Inv ∧
      (∀ floor ≥ 1, ∀ ε, 0 ≤ ε → ε ≤ η → ∀ d,
        Admissible Y Ω K ρ c₀ M Cj floor ε d → ∀ y ∈ Y,
        Nonempty (NormalizedBallTaylorPointData d y F₀ P Q Inv)) := by
  obtain ⟨F₀, η, P, Q, Inv, hF₀, hη, hP, hQ, hInv, hInv₀, hData⟩ :=
    uniform_normalized_strongBallTaylor_point_data (Y := Y) hn hΩ hm K ρ c₀ M Cj hK hρ
  let G := (dim : ℝ)^2 * (P + Q)
  let κ := (1 / 10 : ℝ) / (G + 1)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨F₀, min η κ, P, Q, Inv, hF₀, lt_min hη (by dsimp [κ]; positivity),
    hP, hQ, hInv, hInv₀, ?_⟩
  intro floor hf ε he hs d hd y hy
  obtain ⟨point⟩ := hData floor hf ε he (hs.trans (min_le_left _ _)) d hd y hy
  let r := d.radius y
  let ell := firstDensityCenterLinear d y
  let F := point.coefficient
  let F₁ := point.first
  have hF₁ := point.first_eq
  have hF₁N := point.first_norm
  have hFRN := point.coefficient_remainder
  have hNear := point.coefficient_difference
  have hrε : r ≤ ε := (hd.radius_mem_Icc hf hy).2
  have hrκ := (le_div_iff₀ (show 0 < G+1 by positivity)).mp
    (hrε.trans (hs.trans (min_le_right _ _)))
  let A := coefficientMatrixField 2 F
  let A₀ : X dim → Mat dim := fun _ => 1
  let A₁ : X dim → Mat dim := fun z => ell z • 1
  have hA : ContDiff ℝ ∞ A := contDiff_coefficientMatrixField 2 F
  have hA₀ : Continuous A₀ := continuous_const
  have hA₁ : ContDiff ℝ ∞ A₁ := ell.contDiff.smul contDiff_const
  let E := fixedBallSmoothEnergyL hA.continuous
  let E₀ := fixedBallFlatEnergyL dim
  let E₁ := fixedBallSmoothEnergyL hA₁.continuous
  have hBall : ball (0 : X dim) 1 ⊆ ball (0 : X dim) (5/4) := ball_subset_ball (by norm_num)
  have hF₀eq (z : X dim) (hz : z ∈ ball (0 : X dim) 1) : coefficientMatrixField 2 F₀ z = A₀ z :=
    hF₀ z (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) (ball_subset_closedBall hz))
  have hFeq (z : X dim) (hz : z ∈ ball (0 : X dim) 1) :
      coefficientMatrixField 2 (F-F₀) z = (A-A₀) z := by
    rw [coefficientMatrixField_two_sub]
    change A z-coefficientMatrixField 2 F₀ z = A z-A₀ z
    rw [hF₀eq z hz]
  have hReq (z : X dim) (hz : z ∈ ball (0 : X dim) 1) :
      coefficientMatrixField 2 (F-F₀-r • F₁) z = (A-A₀-r • A₁) z := by
    rw [coefficientMatrixField_two_sub,coefficientMatrixField_two_smul]
    change coefficientMatrixField 2 (F-F₀) z-r • coefficientMatrixField 2 F₁ z =
      (A-A₀) z-r • A₁ z
    rw [hFeq z hz,hF₁ (hBall hz)]
  have hN₁ : ‖E₁‖ ≤ (dim:ℝ)^2*P :=
    norm_fixedBallSmoothEnergy_of_native_bound F₁ hA₁.continuous P hF₁N (hF₁.mono hBall)
  have hNE : ‖E-E₀‖ ≤ G*r := by
    have h := norm_fixedBallSmoothEnergy_of_native_bound (F-F₀)
      (hA.continuous.sub (continuous_const (y:=(1:Mat dim)))) _ hNear hFeq
    rw [fixedBallSmoothEnergyL_sub hA.continuous hA₀,← fixedBallFlatEnergyL] at h
    exact h.trans_eq (by dsimp [G]; ring)
  have hNR : ‖E-E₀-r • E₁‖ ≤ (dim:ℝ)^2*Q*r^2 := by
    have h := norm_fixedBallSmoothEnergy_of_native_bound (F-F₀-r • F₁)
      ((hA.continuous.sub (continuous_const (y:=(1:Mat dim)))).sub (hA₁.continuous.const_smul r))
      _ hFRN hReq
    rw [fixedBallSmoothEnergyL_sub (hA.continuous.sub hA₀) (hA₁.continuous.const_smul r),
      fixedBallSmoothEnergyL_sub hA.continuous hA₀,← fixedBallFlatEnergyL,fixedBallSmoothEnergyL_smul hA₁.continuous r] at h
    exact h.trans_eq (by ring)
  refine ⟨{ toNormalizedStrongBallTaylorPoint := point
            weak_first_norm := hN₁
            weak_difference := hNE
            weak_remainder := hNR
            weak_coercivity := fun v => ?_ }⟩
  let j := fixedBallZeroInclusionL dim
  have hFlat : (1/5:ℝ)*‖v‖*‖v‖ ≤ E₀ (j v) (j v) :=
    fixedBallSmoothEnergy_zero_coercive continuous_const
      (uniformlyEllipticOn_const_one_one (n:=Fin dim) (fixedBallOpens dim : Set (X dim))) v
  have hJ : ‖j v‖ = ‖v‖ := rfl
  have hDiff : ‖(E-E₀) (j v) (j v)‖ ≤ (1/10:ℝ)*‖v‖*‖v‖ := by
    rw [← hJ]
    exact ((E-E₀).le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hNE.trans (by nlinarith)) (norm_nonneg _))
        (norm_nonneg _))
  simp only [sub_apply,Real.norm_eq_abs] at hDiff
  change (1/10:ℝ)*‖v‖^2 ≤ E (j v) (j v)
  nlinarith only [hFlat,(abs_le.mp hDiff).1]

theorem uniform_normalized_ballTaylor_budgets (hn : 2 ≤ dim)
    {Y Ω : Set (X dim)} (hΩ : IsOpen Ω) {m : ℕ} (hm : 4 ≤ m)
    (K ρ c₀ : ℝ) (M : Fin (m+1) → ℝ) (Cj : Fin 9 → ℝ)
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ (F₀ : SmoothCoefficientMatrix dim 2) (η P Q Inv : ℝ),
      (∀ z ∈ closedBall (0 : X dim) 2, coefficientMatrixField 2 F₀ z = 1) ∧
      0 < η ∧ 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ Inv ∧
      ‖(strongDirichletOperator fixedSobolevCalculus 0 F₀).inverse‖ ≤ Inv ∧
      (∀ floor ≥ 1, ∀ ε, 0 ≤ ε → ε ≤ η → ∀ d,
        Admissible Y Ω K ρ c₀ M Cj floor ε d → ∀ y ∈ Y,
        let r := d.radius y
        let a (z : X dim) := firstNormalVelocityCoefficient d y (r • frameVector d.frame y z)
        let ell := firstDensityCenterLinear d y
        ∃ (F F₁ : SmoothCoefficientMatrix dim 2) (lo hi : ℝ),
          EqOn (coefficientMatrixField 2 F) a (ball (0 : X dim) (5/4)) ∧
          EqOn (coefficientMatrixField 2 F₁) (fun z => ell z • (1 : Mat dim)) (ball (0 : X dim) (5/4)) ∧
          UniformlyEllipticOn (fixedBallOpens dim : Set (X dim)) (coefficientMatrixField 2 F) lo hi ∧
          ‖F₁‖ ≤ P ∧ ‖F-F₀‖ ≤ (P+Q)*r ∧ ‖F-F₀-r • F₁‖ ≤ Q*r^2 ∧
          ‖(strongDirichletOperator fixedSobolevCalculus 0 F).inverse‖ ≤ Inv ∧
          let E := fixedBallSmoothEnergyL (contDiff_coefficientMatrixField 2 F).continuous
          let E₁ := fixedBallSmoothEnergyL (ell.continuous.smul
            (show Continuous (fun _ : X dim => (1 : Mat dim)) from continuous_const))
          ‖E₁‖ ≤ (dim:ℝ)^2*P ∧
          ‖E-fixedBallFlatEnergyL dim‖ ≤ (dim:ℝ)^2*(P+Q)*r ∧
          ‖E-fixedBallFlatEnergyL dim-r • E₁‖ ≤ (dim:ℝ)^2*Q*r^2 ∧
          ∀ v : FixedBallH1Zero dim,
            (1/10:ℝ)*‖v‖^2 ≤ E (v : FixedBallH1 dim) (v : FixedBallH1 dim)) := by
  obtain ⟨F₀, η, P, Q, Inv, hF₀, hη, hP, hQ, hInv, hInv₀, hData⟩ :=
    uniform_normalized_ballTaylor_point_data (Y := Y) hn hΩ hm K ρ c₀ M Cj hK hρ
  refine ⟨F₀, η, P, Q, Inv, hF₀, hη, hP, hQ, hInv, hInv₀, ?_⟩
  intro floor hf ε hε hs d hd y hy
  obtain ⟨b⟩ := hData floor hf ε hε hs d hd y hy
  exact ⟨b.coefficient, b.first, b.lo, b.hi, b.coefficient_eq, b.first_eq, b.elliptic,
    b.first_norm, b.coefficient_difference, b.coefficient_remainder, b.inverse_norm,
    b.weak_first_norm, b.weak_difference, b.weak_remainder, b.weak_coercivity⟩

end CalderonN
