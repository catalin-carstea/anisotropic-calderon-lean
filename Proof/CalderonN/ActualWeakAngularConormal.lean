module

public import Proof.CalderonN.BallRotationConormal
public import Proof.CalderonN.FiniteHarmonicRotation
public import Proof.CalderonN.ActualAngularCoefficientJets
public import Proof.CalderonN.ActualConormalSobolevTaylor

import Mathlib.Tactic
import Proof.CalderonN.AdmissibleRadius

/-! Weak angular commutator at the actual coefficient. Rotation of the
physical conormal response is tested using the exact derivative of the
bulk energy on the two harmonic replacements. -/

public section

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Matrix.Norms.Elementwise Topology
set_option maxHeartbeats 3650000
set_option maxSynthPendingDepth 26
set_option backward.isDefEq.respectTransparency false

namespace CalderonN

open OAI.AnisotropicCalderon.SmoothSphereRotation BallDirichlet TauCeti PDE

variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

/-- The conormal commutator remainder has a uniform quadratic bound at
the weak half-order endpoint on finite harmonic inputs. -/
theorem uniform_actual_weak_angular_conormal (hn : 3 ≤ dim)
    {Y Ω : Set (X dim)} (hΩ : IsOpen Ω) {m : ℕ} (hm : 4 ≤ m)
    (K ρ c₀ : ℝ) (M : Fin (m+1) → ℝ) (Cj : Fin 9 → ℝ)
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ η B : ℝ, 0 < η ∧ 0 ≤ B ∧ ∀ floor ≥ 1, ∀ ε, 0 ≤ ε → ε ≤ η → ∀ d,
      Admissible Y Ω K ρ c₀ M Cj floor ε d → ∀ y ∈ Y,
      let r := d.radius y
      let a (z : X dim) := firstNormalVelocityCoefficient d y (r • frameVector d.frame y z)
      let ell := firstDensityCenterLinear d y
      ∃ A : X dim → Mat dim, ContDiff ℝ ∞ A ∧ EqOn A a (ball (0 : X dim) (5/4)) ∧
        ∀ i j : Fin dim, ∀ f : HarmonicFiniteCoefficients dim,
          let u := harmonicFiniteSmooth f
          let ellθ := ell.comp (ballRotationGeneratorL i j)
          let qθ := harmonicFiniteDriftVariationSmooth ellθ f
          ∃ b bθ E : SmoothData dim,
            EqOn b.1 u.1 (standardSphere dim) ∧
            EqOn bθ.1 (sphereRotationDerivative i j u.1) (standardSphere dim) ∧
            EqOn (negativeBallDivergence a b.1) 0 (ball (0 : X dim) 1) ∧
            EqOn (negativeBallDivergence a bθ.1) 0 (ball (0 : X dim) 1) ∧
            (∀ z, E.1 z = sphereRotationDerivative i j (smoothBallConormal A b.1) z-
              smoothBallConormal A bθ.1 z-r*(ellθ z*fderiv ℝ u.1 z z+fderiv ℝ qθ.1 z z)) ∧
            ‖smoothBoundarySobolev hn (-(1/2 : ℝ)) (by norm_num) E‖ ≤
              B*r^2*‖harmonicBoundaryFiniteL (1/2 : ℝ) f‖ := by
  obtain ⟨η,P,Q,hη,hP,hQ,hJets⟩ := uniform_actual_angular_coefficient_jets (Y := Y)
    (by omega : 2 ≤ dim) hΩ hm K ρ c₀ M Cj hK hρ
  obtain ⟨ηW,C,hηW,hC,hWeak⟩ := uniform_actual_finite_weak_conormal_taylor (Y := Y)
    (by omega : 2 ≤ dim) hΩ hm K ρ c₀ M Cj hK hρ
  let σ := unitSphereArea dim
  let S := Real.sqrt σ
  let G := (dim : ℝ)^2*(Q+2*P)
  let D := (dim : ℝ)^2*Q
  let B := D*S*S+G*C*(S+C)+G*S*C
  have hσ : 0 < σ := unitSphereArea_pos
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨min (min η ηW) 1,B/σ,lt_min (lt_min hη hηW) zero_lt_one,by positivity,?_⟩
  intro floor hf ε he hes d hd y hy
  dsimp only
  let r := d.radius y
  let a (z : X dim) := firstNormalVelocityCoefficient d y (r • frameVector d.frame y z)
  let ell := firstDensityCenterLinear d y
  let L := harmonicBoundaryFiniteL (dim := dim) (1/2 : ℝ)
  obtain ⟨A,hA,hAa,hResp⟩ := hWeak floor hf ε he
    (hes.trans ((min_le_left _ _).trans (min_le_right _ _))) d hd y hy
  have hθ := (hJets floor hf ε he
    (hes.trans ((min_le_left _ _).trans (min_le_left _ _))) d hd y hy).2 A hA hAa
  have hInc : ball (0 : X dim) 1 ⊆ ball (0 : X dim) (5/4) := ball_subset_ball (by norm_num)
  have hH (b : SmoothData dim) (hb : EqOn (negativeBallDivergence a b.1) 0 (ball (0 : X dim) 1)) :
      EqOn (negativeBallDivergence A b.1) 0 (ball (0 : X dim) 1) := by
    intro z hz
    have hGerm : A =ᶠ[𝓝 z] a := by
      filter_upwards [isOpen_ball.mem_nhds (hInc hz)] with w hw
      exact hAa hw
    rw [negativeBallDivergence_congr_germ hGerm (EventuallyEq.rfl (f := b.1))]
    exact hb hz
  have hr : 0 < r := (hd.radius_pos hy)
  have hrε : r ≤ ε := (hd.radius_mem_Icc hf hy).2
  have hr1 : r ≤ 1 := hrε.trans (hes.trans (min_le_right _ _))
  refine ⟨A,hA,hAa,?_⟩
  intro i j f
  let u := harmonicFiniteSmooth f
  let ellθ := ell.comp (ballRotationGeneratorL i j)
  let qθ := harmonicFiniteDriftVariationSmooth ellθ f
  let fθ := finiteHarmonicRotationL i j f
  let Aθ := ballRotationCoefficient i j A
  let Fθ (z : X dim) := ellθ z • (1 : Mat dim)
  have hAθ : ContDiff ℝ ∞ Aθ := contDiff_ballRotationCoefficient i j hA
  have hFθ : ContDiff ℝ ∞ Fθ := ellθ.contDiff.smul contDiff_const
  let T := fixedBallSmoothEnergyL hAθ.continuous
  let T₁ := fixedBallSmoothEnergyL hFθ.continuous
  have hRnorm : ‖T-r • T₁‖ ≤ D*r^2 := by
    have hc := norm_fixedBallSmoothEnergyL_le
      (hAθ.continuous.sub (hFθ.continuous.const_smul r)) (Q*r^2) (by positivity)
      (fun z hz k l => by
        rw [← Real.norm_eq_abs]
        exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans ((hθ.2 i j).2 z (ball_subset_closedBall hz)).1)
    rw [fixedBallSmoothEnergyL_sub hAθ.continuous (hFθ.continuous.const_smul r),
      fixedBallSmoothEnergyL_smul hFθ.continuous] at hc
    exact hc.trans_eq (by dsimp only [D]; ring)
  have hT1 : ‖T₁‖ ≤ (dim : ℝ)^2*(2*P) := by
    apply norm_fixedBallSmoothEnergyL_le hFθ.continuous (2*P) (by positivity)
    intro z hz k l
    have hE := ((hθ.2 i j).1 : ‖ellθ‖ ≤ 2*P)
    have hzN : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (ball_subset_closedBall hz)
    have ht : |ellθ z| ≤ 2*P := (ellθ.le_opNorm z).trans
      ((mul_le_mul hE hzN (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    change |ellθ z * (1 : Mat dim) k l| ≤ _
    rw [Matrix.one_apply]
    split_ifs
    · simpa only [mul_one] using ht
    · simp only [mul_zero,abs_zero]
      positivity
  have hT : ‖T‖ ≤ G*r := by
    conv_lhs => rw [show T = (T-r • T₁)+r • T₁ by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    refine (add_le_add hRnorm (mul_le_mul_of_nonneg_left hT1 hr.le)).trans ?_
    have h := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ D*r by positivity)
    dsimp only [G,D] at h ⊢
    nlinarith only [h]
  obtain ⟨b,hbT,hbP,hbNorm,_⟩ := hResp f
  obtain ⟨bθ,hbθT,hbθP,_,_⟩ := hResp fθ
  rw [harmonicFiniteSmooth_rotation] at hbθT
  let base := smoothConormal A hA b
  let rot := smoothConormal A hA bθ
  let U := smoothBallRadialDerivative u
  let Qθ := smoothBallRadialDerivative qθ
  let V : SmoothData dim := ⟨fun z => ellθ z*U.1 z+Qθ.1 z,(ellθ.contDiff.mul U.2).add Qθ.2⟩
  let W : SmoothData dim := ⟨sphereRotationDerivative i j base.1-rot.1,
    (contDiff_sphereRotationDerivative i j base.1 base.2).sub rot.2⟩
  let E : SmoothData dim := ⟨fun z => W.1 z-r*V.1 z,W.2.sub (contDiff_const.mul V.2)⟩
  refine ⟨b,bθ,E,hbT,hbθT,hbP,hbθP,fun _ => rfl,?_⟩
  refine norm_finite_conormal_remainder_of_energy hn hr.le hr1 hC hG hD
    f E b T T₁ hbNorm hT hRnorm ?_
  intro g
  let v := harmonicFiniteSmooth g
  obtain ⟨c,hcT,hcP,hcNorm,_⟩ := hResp g
  refine ⟨c,hcNorm,?_⟩
  have hExact := integral_angular_conormal_commutator i j hA
    (fun z hz => Matrix.isHermitian_iff_isSymm.mp (hθ.1 z (ball_subset_closedBall hz)).isHermitian)
    b bθ c u hbT hbθT
      (hH b hbP) (hH bθ hbθP) (hH c hcP)
  have hW : σ*(∫ w : ↥(standardSphere dim), v.1 w*W.1 w ∂(sphereProbability dim)) =
      T (smoothSobolev b) (smoothSobolev c) := by
    rw [fixedBallSmoothEnergyL_apply,← hExact]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    rw [hcT w.property]
    rfl
  have hV : T₁ (smoothSobolev u) (smoothSobolev v) =
      σ*(∫ w : ↥(standardSphere dim), v.1 w*V.1 w ∂(sphereProbability dim)) := by
    rw [fixedBallSmoothEnergyL_apply]
    exact affineEnergy_harmonicFinite_eq_firstConormal ellθ f g
  rw [scaledSpherePairing_sub_smul E W V v r (fun _ => rfl), hW, ← hV]

end CalderonN
