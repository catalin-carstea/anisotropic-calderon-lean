module

public import Proof.CalderonN.AngularPoissonEquation
public import Proof.CalderonN.ActualAngularCoefficientJets
public import Proof.CalderonN.FiniteHarmonicRotation
public import Proof.CalderonN.NormalizedStrongPoissonTaylor

import Proof.CalderonN.StrongLinearizedBallEstimate

import Mathlib.Tactic

/-! The strong angular correction uses the same physical Dirichlet
problem and the same polynomial first variation as the conormal estimate. -/

public section

noncomputable section
open Set Filter Metric
open scoped ContDiff Matrix.Norms.Elementwise Topology
set_option maxSynthPendingDepth 28
set_option backward.isDefEq.respectTransparency false

namespace CalderonN

open BallDirichlet TauCeti PDE OAI.AnisotropicCalderon.SmoothSphereRotation
variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

/-- The genuine angular commutator, after subtracting its first
polynomial correction, is quadratic in the native bulk H2 norm. -/
theorem uniform_actual_strong_angular_correction (hn : 2 ≤ dim)
    {Y Ω : Set (X dim)} (hΩ : IsOpen Ω) {m : ℕ} (hm : 4 ≤ m)
    (K ρ c₀ : ℝ) (M : Fin (m+1) → ℝ) (Cj : Fin 9 → ℝ)
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ η B : ℝ, 0 < η ∧ 0 ≤ B ∧ ∀ floor ≥ 1, ∀ ε, 0 ≤ ε → ε ≤ η → ∀ d,
      Admissible Y Ω K ρ c₀ M Cj floor ε d → ∀ y ∈ Y,
      let r := d.radius y
      let a (z : X dim) := firstNormalVelocityCoefficient d y (r • frameVector d.frame y z)
      let ell := firstDensityCenterLinear d y
      ∀ i j : Fin dim, ∀ f : HarmonicFiniteCoefficients dim,
        let u := harmonicFiniteSmooth f
        let ellθ := ell.comp (ballRotationGeneratorL i j)
        let qθ := harmonicFiniteDriftVariationSmooth ellθ f
        ∃ b bθ e : SmoothData dim,
          EqOn b.1 u.1 (standardSphere dim) ∧
          EqOn bθ.1 (sphereRotationDerivative i j u.1) (standardSphere dim) ∧
          EqOn (negativeBallDivergence a b.1) 0 (ball (0 : X dim) 1) ∧
          EqOn (negativeBallDivergence a bθ.1) 0 (ball (0 : X dim) 1) ∧
          (∀ z, e.1 z = (angularBallCorrection i j b bθ).1 z-r*qθ.1 z) ∧
          ‖smoothBallSobolev 2 e‖ ≤ B*r^2*‖smoothBallSobolev 2 u‖ := by
  obtain ⟨η, _, _, hη, _, _, hLifts⟩ := uniform_normalized_coefficient_lifts (Y := Y)
    hn hΩ hm K ρ c₀ M Cj hK hρ
  obtain ⟨ηθ, Pθ, Qθ, hηθ, hPθ, hQθ, hJets⟩ := uniform_actual_angular_coefficient_jets (Y := Y)
    hn hΩ hm K ρ c₀ M Cj hK hρ
  obtain ⟨ηS, B, hηS, hB, hStrong⟩ := uniform_finite_linearized_ball_correction (Y := Y)
    hn hΩ hm K ρ c₀ M Cj hK hρ Pθ Qθ hPθ hQθ
  obtain ⟨F0, hF0, _, _, _, _, _⟩ := exists_uniform_strongDirichlet_neighborhood dim 0
  refine ⟨min η (min ηθ ηS), B, lt_min hη (lt_min hηθ hηS), hB, ?_⟩
  intro floor hf ε he hes d hd y hy
  dsimp only
  intro i j f
  let r := d.radius y
  let a (z : X dim) := firstNormalVelocityCoefficient d y (r • frameVector d.frame y z)
  let ell := firstDensityCenterLinear d y
  let ellθ := ell.comp (ballRotationGeneratorL i j)
  let u := harmonicFiniteSmooth f
  let qθ := harmonicFiniteDriftVariationSmooth ellθ f
  obtain ⟨F, _, hF, _, _, _, lo, hi, hEll⟩ :=
    hLifts F0 hF0 floor hf ε he (hes.trans (min_le_left _ _)) d hd y hy
  let A := coefficientMatrixField 2 F
  let Aθ := ballRotationCoefficient i j A
  have ha : ContDiff ℝ ∞ A := contDiff_coefficientMatrixField 2 F
  have hAθ : ContDiff ℝ ∞ Aθ := contDiff_ballRotationCoefficient i j ha
  have hAgerm (z : X dim) (hz : z ∈ ball (0 : X dim) 1) : A =ᶠ[𝓝 z] a := by
    filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 5/4) hz)]
      with w hw using hF hw
  have hθ := ((hJets floor hf ε he (hes.trans ((min_le_right _ _).trans (min_le_left _ _)))
    d hd y hy).2 A ha hF).2 i j
  obtain ⟨b, w, e, hbT, hwT, hbH, hwH, heEq, heBound⟩ :=
    hStrong floor hf ε he (hes.trans ((min_le_right _ _).trans (min_le_right _ _)))
      d hd y hy ellθ Aθ hAθ hθ.1 (fun z hz => hθ.2 z (ball_subset_closedBall hz)) f
  have hbA : EqOn (negativeBallDivergence A b.1) 0 (ball (0 : X dim) 1) := by
    intro z hz
    rw [negativeBallDivergence_congr_germ (hAgerm z hz) EventuallyEq.rfl]
    exact hbH hz
  obtain ⟨v, hv, hvT, hvH, _⟩ :=
    exists_native_classicalBallPoisson 0 F hEll (harmonicFiniteSmooth (finiteHarmonicRotationL i j f))
  rw [harmonicFiniteSmooth_rotation] at hvT
  let bθ : SmoothData dim := ⟨v, hv⟩
  let c := angularBallCorrection i j b bθ
  have hcT : EqOn c.1 0 (standardSphere dim) :=
    angularBallCorrection_trace_zero i j b bθ u hbT hvT
  have hcH : EqOn (negativeBallDivergence A c.1)
      (-negativeBallDivergence Aθ b.1) (ball (0 : X dim) 1) :=
    negativeBallDivergence_angularBallCorrection i j ha b bθ hbA hvH
  let vDiff : SmoothData dim := ⟨c.1 - w.1, c.2.sub w.2⟩
  have hDiffT : EqOn vDiff.1 0 (standardSphere dim) := by
    intro z hz
    exact sub_eq_zero.mpr ((hcT hz).trans (hwT hz).symm)
  have hDiffH : EqOn (negativeBallDivergence A vDiff.1) 0 (ball (0 : X dim) 1) := by
    intro z hz
    change negativeBallDivergence A (c.1 - w.1) z = 0
    rw [negativeBallDivergence_sub_solution ha c w, hcH hz,
      negativeBallDivergence_congr_germ (hAgerm z hz) EventuallyEq.rfl, hwH z hz]
    simp
  have hDiff := eqOn_closedUnitBall_of_negativeBallDivergence_eq_zero ha hEll vDiff hDiffH hDiffT
  let e' : SmoothData dim := ⟨c.1 - r • qθ.1, c.2.sub (qθ.2.const_smul r)⟩
  have hReading : EqOn e'.1 e.1 (ball (0 : X dim) 1) := by
    intro z hz
    have hValue : c.1 z = w.1 z := sub_eq_zero.mp (hDiff (ball_subset_closedBall hz))
    change c.1 z - r * qθ.1 z = e.1 z
    rw [hValue, heEq z]
  refine ⟨b, bθ, e', hbT, hvT, hbH, ?_, fun _ => rfl, ?_⟩
  · intro z hz
    rw [← negativeBallDivergence_congr_germ (hAgerm z hz) EventuallyEq.rfl]
    exact hvH hz
  · rw [smoothBallSobolev_eq_of_eqOn_ball 2 e' e hReading]
    exact heBound

end CalderonN
