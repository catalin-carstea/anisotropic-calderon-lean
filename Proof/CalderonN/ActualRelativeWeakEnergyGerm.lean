module

public import Proof.CalderonN.ActualRelativeWeakEnergyJets
public import Proof.CalderonN.AdmissibleRadius
public import Proof.CalderonN.NativeWeakHarmonicResponse

import Mathlib.Tactic

/-! The actual weak fixed-ball energy has the same affine and quadratic
parameter coefficients as the normalized metric pullback. -/

public section

noncomputable section
open Set MeasureTheory Metric
open scoped ContDiff ENNReal Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

open BallDirichlet TauCeti PDE

variable {dim : ℕ} [NeZero dim]

abbrev FixedBallEnergyOperator (dim : ℕ) :=
  FixedBallH1 dim →L[ℝ] FixedBallH1 dim →L[ℝ] ℝ

/-- The coefficient identity on the ball determines the weak energy of the
flat operator and its linear and quadratic corrections. -/
theorem fixedBallSmoothEnergyL_quadratic_eq_weak_of_eqOn {a b A : X dim → Mat dim}
    (ha : Continuous a) (hb : Continuous b) (r : ℝ)
    (h : EqOn (fun z => 1 + r • a z + r ^ 2 • b z) A (fixedBallOpens dim : Set (X dim)))
    (u v : FixedBallH1 dim) :
    (fixedBallFlatEnergyL dim + r • fixedBallSmoothEnergyL ha + r ^ 2 • fixedBallSmoothEnergyL hb) u v =
      energyFormH1 A 0 0 u v := by
  have hFlat : Continuous (fun _ : X dim => (1 : Mat dim)) := continuous_const
  have hContinuous := (hFlat.add (ha.const_smul r)).add (hb.const_smul (r ^ 2))
  have hOperator : fixedBallSmoothEnergyL hContinuous =
      fixedBallFlatEnergyL dim + r • fixedBallSmoothEnergyL ha + r ^ 2 • fixedBallSmoothEnergyL hb := by
    rw [fixedBallSmoothEnergyL_add (hFlat.add (ha.const_smul r)) (hb.const_smul (r ^ 2)),
      fixedBallSmoothEnergyL_add hFlat (ha.const_smul r),
      fixedBallSmoothEnergyL_smul, fixedBallSmoothEnergyL_smul]
    rfl
  rw [← hOperator]
  exact fixedBallSmoothEnergyL_eq_weak_of_eqOn hContinuous h u v

theorem uniform_actual_relativeWeakEnergy_germ (hn : 2 ≤ dim)
    {Y Ω : Set (X dim)} (hY : IsOpen Y) (hΩ : IsOpen Ω) (hYc : IsCompact (closure Y))
    {m : ℕ} (N : ℕ) (hm : N+4 ≤ m) (K ρ c₀ : ℝ) (M : Fin (m+1) → ℝ) (Cj : Fin 9 → ℝ)
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ floor ≥ 1, ∀ ε, 0 ≤ ε → ε ≤ η → ∀ d,
      Admissible Y Ω K ρ c₀ M Cj floor ε d →
      (∀ y i, d.frame y i = smoothMetricFrame (d.γ y) i) →
      ∀ y ∈ Y, ∃ (E₁ E₂ : X dim × ℝ → FixedBallEnergyOperator dim) (V : Set (X dim × ℝ)),
        IsOpen V ∧ (y,0) ∈ V ∧
        (∀ p ∈ V, ∀ u v : FixedBallH1 dim, E₁ p u v =
          energyFormH1 (fun z => actualRelativeCoefficientFirst d (p,z)) 0 0 u v) ∧
        (∀ p ∈ V, ∀ u v : FixedBallH1 dim,
          (fixedBallFlatEnergyL dim+(d.radius y) • E₁ p+(d.radius y)^2 • E₂ p) u v =
            energyFormH1 (fun z => actualFramedCoefficientField d
                (actualRelativeCoefficientInput (d.radius y) (p,z))) 0 0 u v) ∧
        LocalSmoothJetBudget E₁ (y,0) N C ∧ LocalSmoothJetBudget E₂ (y,0) N C := by
  obtain ⟨η,C₁,C₂,hη,hC₁,hC₂,hRel⟩ := uniform_actual_relativeCoefficient_germs
    hn hY hΩ hYc N hm K ρ c₀ M Cj hK hρ
  let D := fixedBallWeakEnergyJetBudget dim
  let C := D*(C₁+C₂)
  have hD : 0 ≤ D := by dsimp only [D,fixedBallWeakEnergyJetBudget]; positivity
  refine ⟨η,C,hη,mul_nonneg hD (add_nonneg hC₁ hC₂),?_⟩
  intro floor hf ε he hs d hd hdFrame y hy
  obtain ⟨a₁,a₂,J,W,ha₁,ha₂,hJ,hSupp,hW,hCW,hOne,_,hEq,hJet⟩ :=
    hRel floor hf ε he hs d hd hdFrame y hy
  let p₀ : X dim × ℝ := (y,0)
  let r := d.radius y
  let a₁p (p : X dim × ℝ) (z : X dim) := a₁ (p,z)
  let a₂p (p : X dim × ℝ) (z : X dim) := a₂ (p,z)
  have ha₁p (p : X dim × ℝ) : Continuous (a₁p p) := ha₁.continuous.comp (continuous_const.prodMk continuous_id)
  have ha₂p (p : X dim × ℝ) : Continuous (a₂p p) := ha₂.continuous.comp (continuous_const.prodMk continuous_id)
  let E₁ (p : X dim × ℝ) := fixedBallSmoothEnergyL (ha₁p p)
  let E₂ (p : X dim × ℝ) := fixedBallSmoothEnergyL (ha₂p p)
  obtain ⟨V,Z,hV,hZ,hpV,hCZ,hVZ⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=p₀)) (isCompact_closedBall (0:X dim) 1) hW hCW
  have hSupp₁ (p : X dim × ℝ) (z : X dim) (hz : z ∉ J) := (hSupp p z hz).1
  have hSupp₂ (p : X dim × ℝ) (z : X dim) (hz : z ∉ J) := (hSupp p z hz).2
  have hE₁ : LocalSmoothJetBudget E₁ p₀ N (D*C₁) :=
    local_fixedBallWeakEnergy_jet_budget a₁ ha₁ J hJ hSupp₁ p₀ N C₁ hC₁ (fun z hz => (hJet z hz).1)
  have hE₂ : LocalSmoothJetBudget E₂ p₀ N (D*C₂) :=
    local_fixedBallWeakEnergy_jet_budget a₂ ha₂ J hJ hSupp₂ p₀ N C₂ hC₂ (fun z hz => (hJet z hz).2)
  refine ⟨E₁,E₂,V,hV,hpV (mem_singleton _),?_,?_,
    hE₁.enlarge (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hC₂) hD),
    hE₂.enlarge (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC₁) hD)⟩
  · intro p hp u v
    exact fixedBallSmoothEnergyL_eq_weak_of_eqOn (ha₁p p)
      (fun z hz => hOne (hVZ ⟨hp,hCZ (ball_subset_closedBall hz)⟩)) u v
  · intro p hp u v
    exact fixedBallSmoothEnergyL_quadratic_eq_weak_of_eqOn (ha₁p p) (ha₂p p) r
      (fun z hz => (hEq (p,z) (hVZ ⟨hp,hCZ (ball_subset_closedBall hz)⟩)).symm) u v

end CalderonN
