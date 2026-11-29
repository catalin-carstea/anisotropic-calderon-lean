module

public import Proof.CalderonN.ClosedLocalCoefficientJets
public import Proof.CalderonN.CommonSupportMultiplierDerivative
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Adapted from ClosedLocalZeroMultiplier in the checked Proposition 5.3 release f308cb9d. -/

public section

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 30
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology BoundedContinuousFunction
namespace CalderonN
open BallDirichlet

variable {dim : ℕ} [NeZero dim]

/-- The actual L2 multiplier needs only the local coefficient value on the
    physical ball. No spatial derivative or exterior cutoff norm enters. -/
theorem norm_coefficientMultiplier_zero_le (hcalc : (FixedSobolevCalculus dim))
    (F : SmoothCoefficientJets dim 1) (q : ℝ) (hq : 0 ≤ q)
    (hValue : ∀ x ∈ (fixedBallOpens dim:Set (X dim)),|coefficientValue 1 F x| ≤ q) :
    ‖coefficientMultiplier hcalc 0 F‖ ≤ q := by
  apply ContinuousLinearMap.opNorm_le_bound _ hq
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hv := coefficientMultiplier_value_ae hcalc 0 F u
  simp only [TauCeti.Wkp.value_zero] at hv
  filter_upwards [hv,ae_restrict_mem (fixedBallOpens dim).isOpen.measurableSet] with x hx hxB
  rw [hx,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hValue x hxB) (abs_nonneg _)

/-- The sharp local L2 multiplier bound passes to the closed coefficient
    completion, using only its true zeroth jet restricted to the unit ball. -/
theorem norm_closedCoefficientMultiplier_zero_local_le (hcalc : (FixedSobolevCalculus dim))
    (F : ClosedCoefficientJets dim 1) :
    ‖closedCoefficientMultiplierL hcalc 0 F‖ ≤ ‖closedCoefficientLocalJetL 1 ⟨0,by omega⟩ F‖ := by
  have hDense : ∀ G ∈ range (smoothCoefficientClosureInclusionL (dim:=dim) 1),
      ‖closedCoefficientMultiplierL hcalc 0 G‖ ≤ ‖closedCoefficientLocalJetL 1 ⟨0,by omega⟩ G‖ := by
    rintro _ ⟨G,rfl⟩
    rw [closedCoefficientMultiplierL_eq_on_smooth]
    let J := closedCoefficientLocalJetL 1 ⟨0,by omega⟩ (smoothCoefficientClosureInclusionL (dim:=dim) 1 G)
    apply norm_coefficientMultiplier_zero_le hcalc G ‖J‖ (norm_nonneg _)
    intro x hx
    have h := J.norm_coe_le_norm ⟨x,hx⟩
    rw [show J = closedCoefficientLocalJetL 1 ⟨0,by omega⟩ (smoothCoefficientClosureInclusionL (dim:=dim) 1 G) from rfl,
      closedCoefficientLocalJetL_apply] at h
    change ‖G.val ⟨0,by omega⟩ x‖ ≤ ‖J‖ at h
    rw [coefficientJet_eq_iteratedFDeriv,norm_iteratedFDeriv_zero] at h
    simpa only [Real.norm_eq_abs] using h
  exact (denseRange_smoothCoefficientClosureInclusionL dim 1).induction hDense
    (isClosed_le (closedCoefficientMultiplierL hcalc 0).continuous.norm
      (closedCoefficientLocalJetL 1 ⟨0,by omega⟩).continuous.norm) F

theorem norm_closedCoefficientMultiplier_zero_le_of_local_jet (hcalc : (FixedSobolevCalculus dim))
    (F : ClosedCoefficientJets dim 1) (q : ℝ) (hq : 0 ≤ q)
    (h0 : ∀ x : fixedBallOpens dim,‖F.val ⟨0,by omega⟩ x‖ ≤ q) :
    ‖closedCoefficientMultiplierL hcalc 0 F‖ ≤ q :=
  (norm_closedCoefficientMultiplier_zero_local_le hcalc F).trans <| by
    apply (BoundedContinuousFunction.norm_le hq).mpr
    intro x
    rw [closedCoefficientLocalJetL_apply]
    exact h0 x

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

end CalderonN
