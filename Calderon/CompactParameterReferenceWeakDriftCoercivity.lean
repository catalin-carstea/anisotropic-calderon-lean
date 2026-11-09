import Calderon.CompactParameterReferenceDrift
import Calderon.UniformSmallDriftCoercivity

/-! One weak radius works for the entire compact dilation/center family; no order enters its choice. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Gradient Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily
open ConnectionError NormalCoordinatesFrame MetricOperator EnergyBridge
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def UnitBallSmallDriftData
    (a : R3 → Matrix (Fin 3) (Fin 3) ℝ) (beta : R3 → R3) (lam : ℝ) : Prop :=
  (∀ z ∈ (ballOpens : Set R3), ‖beta z‖ ≤ lam/4) ∧
  (3*lam/40 > 0) ∧
  (∀ u : BallH1Zero, (3*lam/40)*‖u‖*‖u‖ ≤
    TauCeti.PDE.energyFormH1 a beta 0 (u : BallH1) (u : BallH1)) ∧
  (∃ hcoeff : MemLp (fun z => TauCeti.PDE.energyIntegrand (a z) (beta z) 0) ⊤
    ((volume : Measure R3).restrict ballOpens),
    IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff) ∧
    ‖functionalInverse (TauCeti.PDE.energyFormH1L0 hcoeff)‖ ≤ 40/(3*lam)) ∧
  ∀ f : Lp ℝ 2 ((volume : Measure R3).restrict ballOpens),
    ∃! u : BallH1Zero, TauCeti.PDE.IsWeakSolutionDirichlet a beta 0 f u ∧
      ‖u‖ ≤ (40/(3*lam))*‖f‖

theorem exists_uniform_smallRadius_parameter_drift_coercivity
    (a : (P × ℝ) × R3 → Matrix (Fin 3) (Fin 3) ℝ) (ha : ContDiff ℝ ∞ a)
    (beta : (P × ℝ) × R3 → R3) (hb : ContDiff ℝ ∞ beta)
    (Q : Set P) (eta lam Lam D : ℝ) (heta : 0 < eta) (hlam : 0 < lam) (hD : 0 ≤ D)
    (hUE : ∀ p ∈ Q ×ˢ Icc (-eta) eta, TauCeti.PDE.UniformlyEllipticOn
      (ballOpens : Set R3) (fun z => a (p,z)) lam Lam)
    (hbound : ∀ p ∈ Q ×ˢ Icc (-eta) eta, ∀ z ∈ (ballOpens : Set R3),
      ‖beta (p,z)‖ ≤ D*|p.2|) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ eta ∧
      ∀ p ∈ Q ×ˢ Icc (-delta) delta,
        UnitBallSmallDriftData (fun z => a (p,z)) (fun z => beta (p,z)) lam := by
  let delta := min eta (lam/(4*(D+1)))
  have hd : 0 < delta := lt_min heta (by positivity)
  refine ⟨delta,hd,min_le_left _ _,?_⟩
  intro p hp
  have hpE : p ∈ Q ×ˢ Icc (-eta) eta :=
    ⟨hp.1,⟨by linarith [hp.2.1,min_le_left eta (lam/(4*(D+1)))],
      by linarith [hp.2.2,min_le_left eta (lam/(4*(D+1))) ]⟩⟩
  have hsmall (z : R3) (hz : z ∈ (ballOpens : Set R3)) : ‖beta (p,z)‖ ≤ lam/4 := by
    calc
      _ ≤ D*|p.2| := hbound p hpE z hz
      _ ≤ (D+1)*|p.2| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (D+1)*(lam/(4*(D+1))) := mul_le_mul_of_nonneg_left
        ((abs_le.mpr hp.2).trans (min_le_right _ _)) (by positivity)
      _ = lam/4 := by field_simp [ne_of_gt (show 0 < D+1 by linarith)]
  have hm : AEStronglyMeasurable (fun z => a (p,z)) ((volume : Measure R3).restrict ballOpens) :=
    (ha.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbm : AEStronglyMeasurable (fun z => beta (p,z)) ((volume : Measure R3).restrict ballOpens) :=
    (hb.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  let hcoeff := unitBall_smallDrift_energy_memLp (hUE p hpE) hm hbm hsmall
  exact ⟨hsmall,by positivity,unitBall_smallDrift_coercivity (hUE p hpE) hm hbm hsmall,
    ⟨hcoeff,isCoercive_unitBall_smallDrift (hUE p hpE) hm hbm hsmall hcoeff,
      norm_unitBall_smallDrift_functionalInverse_le (hUE p hpE) hm hbm hsmall hcoeff⟩,
    existsUnique_unitBall_smallDrift_weakSolution (hUE p hpE) hm hbm hsmall⟩


end OAI.AnisotropicCalderon.DirichletFamily
