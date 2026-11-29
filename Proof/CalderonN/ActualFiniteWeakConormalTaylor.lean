module

public import Proof.CalderonN.NativeWeakHarmonicResponse
public import Proof.CalderonN.NormalizedCoefficientLifts
public import Proof.CalderonN.WeakConormalTaylorBound

import Proof.CalderonN.NormalizedBallTaylorBudgets
import Proof.CalderonN.AdmissibleRadius
import Mathlib.Tactic

/-! Weak endpoint of the actual first-metric conormal Taylor estimate,
using the same coefficient and flat finite harmonic lifts as the strong
radial endpoint. -/

public section

noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff Matrix.Norms.Elementwise Topology
set_option maxHeartbeats 3600000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

namespace CalderonN

open BallDirichlet TauCeti PDE
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

/-- Weak testing with finite harmonic data bounds the actual flux Taylor
remainder at (H^{1/2}	o H^{-1/2}), uniformly in the two truncations. -/
theorem uniform_actual_finite_weak_conormal_taylor (hn : 2 ≤ dim)
    {Y Ω : Set (X dim)} (hΩ : IsOpen Ω) {m : ℕ} (hm : 4 ≤ m)
    (K ρ c₀ : ℝ) (M : Fin (m+1) → ℝ) (Cj : Fin 9 → ℝ)
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ η B : ℝ, 0 < η ∧ 0 ≤ B ∧ ∀ floor ≥ 1, ∀ ε, 0 ≤ ε → ε ≤ η → ∀ d,
      Admissible Y Ω K ρ c₀ M Cj floor ε d → ∀ y ∈ Y,
      let r := d.radius y
      let a (z : X dim) := firstNormalVelocityCoefficient d y (r • frameVector d.frame y z)
      let a1 (z : X dim) := firstDensityCenterLinear d y z • (1 : Mat dim)
      ∃ aExt : X dim → Mat dim, ContDiff ℝ ∞ aExt ∧ EqOn aExt a (ball (0 : X dim) (5/4)) ∧
      ∀ f : HarmonicFiniteCoefficients dim, ∃ b : SmoothData dim,
        EqOn b.1 (harmonicFiniteSmooth f).1 (standardSphere dim) ∧
        EqOn (negativeBallDivergence a b.1) 0 (ball (0 : X dim) 1) ∧
        ‖smoothSobolev b-smoothSobolev (harmonicFiniteSmooth f)‖ ≤
          B*r*‖harmonicBoundaryFiniteL (1/2 : ℝ) f‖ ∧
        ∀ g : HarmonicFiniteCoefficients dim,
          let u := harmonicFiniteSmooth f
          let v := harmonicFiniteSmooth g
          let L := harmonicBoundaryFiniteL (dim := dim) (1/2 : ℝ)
          |(unitSphereArea dim * ∫ w : ↥(standardSphere dim), v.1 w *
              ⟪(w : X dim), smoothBallFlux a b.1 w⟫_ℝ ∂(sphereProbability dim)) -
            energyFormH1 (fun _ => (1 : Mat dim)) 0 0 (smoothSobolev u) (smoothSobolev v) -
            r*energyFormH1 a1 0 0 (smoothSobolev u) (smoothSobolev v)| ≤
            B*r^2*‖L f‖*‖L g‖ := by
  obtain ⟨F₀, η, P, Q, Inv, _, hη, hP, hQ, _, _, hData⟩ :=
    uniform_normalized_ballTaylor_point_data (Y := Y) hn hΩ hm K ρ c₀ M Cj hK hρ
  let G := (dim : ℝ)^2*(P+Q)
  let D := (dim : ℝ)^2*Q
  let B₀ := (G*(10*G)+D)*unitSphereArea dim
  let B₁ := (10*G)*Real.sqrt (unitSphereArea dim)
  let B := B₀+B₁
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB₀ : 0 ≤ B₀ := mul_nonneg (by positivity)
    (unitSphereArea_pos (dim := dim)).le
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  refine ⟨η,B,hη,add_nonneg hB₀ hB₁,?_⟩
  intro floor hf ε hε hετ d hd y hy
  dsimp only
  obtain ⟨budget⟩ := hData floor hf ε hε hετ d hd y hy
  let F := budget.coefficient
  have hF := budget.coefficient_eq
  have hEll := budget.elliptic
  let r := d.radius y
  let a := coefficientMatrixField 2 F
  let A : X dim → Mat dim := fun z => firstNormalVelocityCoefficient d y (r • frameVector d.frame y z)
  let A1 : X dim → Mat dim := fun z => firstDensityCenterLinear d y z • 1
  let ha := (contDiff_coefficientMatrixField 2 F).continuous
  have ha1 : Continuous A1 :=
    (firstDensityCenterLinear d y).continuous.smul continuous_const
  let E := fixedBallSmoothEnergyL ha
  let E0 := fixedBallFlatEnergyL dim
  let E1 := fixedBallSmoothEnergyL ha1
  let j := fixedBallZeroInclusionL dim
  let P0 := harmonicFirstOrderLift dim
  let P' := weakDirichletPoissonL j E (isCoercive_fixedBallSmoothEnergy ha hEll) P0
  have hr : 0 < r := (hd.radius_pos hy)
  have hE : ‖E-E0‖ ≤ G*r := budget.weak_difference
  have hR : ‖E-E0-r • E1‖ ≤ D*r^2 := budget.weak_remainder
  have hCoer (v : FixedBallH1Zero dim) : (1/10 : ℝ)*‖v‖*‖v‖ ≤ E (j v) (j v) := by
    rw [show j v = (v : FixedBallH1 dim) from rfl, mul_assoc, ← pow_two]
    exact budget.weak_coercivity v
  have hW := norm_weakDirichletPoissonL_sub_le j (norm_fixedBallZeroInclusionL_le dim) E E0
    (isCoercive_fixedBallSmoothEnergy ha hEll) P0 fixedBallFlatEnergyL_harmonicFirstOrderLift_zero
    (1/10 : ℝ) (by norm_num) hCoer
  have hP' : ‖P'-P0‖ ≤ (10*G)*‖P0‖*r := by
    norm_num at hW
    exact hW.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 10))
      (norm_nonneg P0)).trans_eq (by ring))
  have hP0 : ‖P0‖ ≤ Real.sqrt (unitSphereArea dim) :=
    ContinuousLinearMap.opNorm_le_bound P0 (Real.sqrt_nonneg _) norm_harmonicFirstOrderLift_le
  have hFlat : E0.bilinearComp (P'-P0) P0 = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply ContinuousLinearMap.ext
    intro g
    rw [ContinuousLinearMap.bilinearComp_apply, zero_apply, zero_apply]
    change E0 ((weakDirichletPoissonL j E (isCoercive_fixedBallSmoothEnergy ha hEll) P0-P0) f) (P0 g) = 0
    rw [weakDirichletPoissonL_sub,ContinuousLinearMap.comp_apply]
    exact fixedBallFlatEnergyL_harmonicFirstOrderLift_zero_left _ _
  let R := E.bilinearComp P' P0-E0.bilinearComp P0 P0-r • E1.bilinearComp P0 P0
  have hR' : ‖R‖ ≤ B*r^2 := by
    have h := norm_weakConormal_energy_remainder_le E E0 E1 P' P0 hFlat r G (10*G) D
      hr.le hG (by positivity) hD hE hP' hR
    apply h.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (show B₀ ≤ B from le_add_of_nonneg_right hB₁) (sq_nonneg _))
    dsimp only [B₀]
    have hM : ‖P0‖^2 ≤ unitSphereArea dim :=
      (pow_le_pow_left₀ (norm_nonneg _) hP0 2).trans_eq (Real.sq_sqrt (unitSphereArea_pos (dim := dim)).le)
    gcongr
  refine ⟨a,contDiff_coefficientMatrixField 2 F,hF,?_⟩
  intro f
  obtain ⟨b,hbT,hbH,hbP⟩ := weakPoissonL_eq_native_classical_finite F hEll f
  have hAB : EqOn a A (ball (0 : X dim) (5/4)) := hF
  have hBV : EqOn (negativeBallDivergence A b.1) 0 (ball (0 : X dim) 1) := by
    intro z hz
    have hGerm : a =ᶠ[𝓝 z] A := by
      filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 5/4) hz)]
        with w hw using hAB hw
    rw [← negativeBallDivergence_congr_germ hGerm (EventuallyEq.rfl (f := b.1))]
    exact hbH hz
  refine ⟨b,hbT,hBV,?_,?_⟩
  · let L := harmonicBoundaryFiniteL (dim := dim) (1/2 : ℝ)
    rw [← hbP,← harmonicFirstOrderLift_finite_smooth f]
    change ‖(P'-P0) (L f)‖ ≤ B*r*‖L f‖
    apply ((P'-P0).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply hP'.trans
    calc
      _ ≤ B₁*r := by
        dsimp only [B₁]
        gcongr
      _ ≤ B*r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₀) hr.le
  intro g
  let L := harmonicBoundaryFiniteL (dim := dim) (1/2 : ℝ)
  let u := harmonicFiniteSmooth f
  let v := harmonicFiniteSmooth g
  have hPf : P0 (L f) = smoothSobolev u := harmonicFirstOrderLift_finite_smooth f
  have hPg : P0 (L g) = smoothSobolev v := harmonicFirstOrderLift_finite_smooth g
  change P' (L f) = smoothSobolev b at hbP
  have hFlux : (unitSphereArea dim * ∫ w : ↥(standardSphere dim), v.1 w *
      ⟪(w : X dim), smoothBallFlux A b.1 w⟫_ℝ ∂(sphereProbability dim)) =
      E (P' (L f)) (P0 (L g)) := by
    calc
      _ = unitSphereArea dim * ∫ w : ↥(standardSphere dim), v.1 w *
          ⟪(w : X dim), smoothBallFlux a b.1 w⟫_ℝ ∂(sphereProbability dim) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with w
        have hw : (w : X dim) ∈ ball (0 : X dim) (5/4) :=
          closedBall_subset_ball (by norm_num : (1 : ℝ) < 5/4) (sphere_subset_closedBall w.2)
        rw [smoothBallFlux_congr_at (a := A) (b := a) (u := b.1) (v := b.1) (hAB hw).symm rfl]
      _ = energyFormH1 a 0 0 (smoothSobolev b) (smoothSobolev v) :=
        (energyFormH1_smooth_eq_boundary_flux (contDiff_coefficientMatrixField 2 F) b v hbH).symm
      _ = E (smoothSobolev b) (smoothSobolev v) :=
        (fixedBallSmoothEnergyL_apply ha (smoothSobolev b) (smoothSobolev v)).symm
      _ = _ := congrArg₂ (fun x y => E x y) hbP.symm hPg.symm
  have hFlux0 : energyFormH1 (fun _ => (1 : Mat dim)) 0 0 (smoothSobolev u) (smoothSobolev v) =
      E0 (P0 (L f)) (P0 (L g)) :=
    (fixedBallSmoothEnergyL_apply continuous_const (smoothSobolev u) (smoothSobolev v)).symm.trans
      (congrArg₂ (fun x y => E0 x y) hPf.symm hPg.symm)
  have hFlux1 : energyFormH1 A1 0 0 (smoothSobolev u) (smoothSobolev v) =
      E1 (P0 (L f)) (P0 (L g)) :=
    (fixedBallSmoothEnergyL_apply ha1 (smoothSobolev u) (smoothSobolev v)).symm.trans
      (congrArg₂ (fun x y => E1 x y) hPf.symm hPg.symm)
  change |_ - energyFormH1 (fun _ => (1 : Mat dim)) 0 0 (smoothSobolev u) (smoothSobolev v) -
    r*energyFormH1 A1 0 0 (smoothSobolev u) (smoothSobolev v)| ≤ B*r^2*‖L f‖*‖L g‖
  have hRepr : _ = R (L f) (L g) :=
    congrArg₂ (fun x y => x - r * y) (congrArg₂ (· - ·) hFlux hFlux0) hFlux1
  have h : ‖R (L f) (L g)‖ ≤ B*r^2*‖L f‖*‖L g‖ :=
    (R.le_opNorm₂ (L f) (L g)).trans (by gcongr)
  exact (congrArg abs hRepr).trans_le (by simpa only [Real.norm_eq_abs] using h)

end CalderonN
