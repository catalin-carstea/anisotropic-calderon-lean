import Calderon.MixedKernelConstruction.C3PartialJets
import Calderon.ActualRadiusTwoGreenL2Coefficient
import Calderon.CollaboratorUCPIdentityOct17
import Calderon.MixedKernelConstruction.MixedKernelConstructionSupportV015
import Calderon.StrictWeightNativeProductHessian
import Calderon.StrictWeightPrescribedMetricJets
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open Set Metric Filter
open scoped ContDiff Topology
attribute [local instance] Classical.propDecidable
open EnergyBridge DirichletFamily DirichletFamily.DriftBootstrap
open ExteriorSource ConnectionError MetricOperator MetricVolume
open ActualNormalizedSecondMetricDrift NormalizedPrincipalMetric
open CoordinateBootstrapJets ActualHigherRadiusProfile ConformalDepth ReferenceWeightedApproximation

open Geometry

theorem v021_original_kernel_joint_regular : OriginalKernelJointRegularityGoal :=
  v015_original_kernel_joint_regular
theorem v021_normal_packet_cover_exists : NativeNormalPacketCoverGoal :=
  v015_normal_packet_cover_exists
theorem v021_initial_cross_product : InitialCrossProductGoal := v015_initial_cross_product

end OAI.AnisotropicCalderon.MixedKernelConstructionTask

namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask

/-!
## C4 strict phase composition (S1–S6)

The strict-phase chain rule, the compact margin, the zero-level identity and
level-interval monotonicity. Nothing here is an endpoint premise.
-/
section C4StrictPhaseComposition
open MetricVolume
open scoped ContDiff

/-- S1: Christoffel chain rule for `psi = theta - kappa theta^2`. -/
theorem christoffelHess_strictPhase (G A : Fin 3 → Fin 3 → R3 → ℝ)
    {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (κ : ℝ) (x : R3) (i j : Fin 3) :
    StrictWeightCarleman.christoffelHess G A (fun y => θ y - κ * θ y ^ 2) x i j =
      (1 - 2 * κ * θ x) * StrictWeightCarleman.christoffelHess G A θ x i j -
        2 * κ * OAI.AnisotropicCalderon.pd i θ x * OAI.AnisotropicCalderon.pd j θ x := by
  simp only [StrictWeightCarleman.christoffelHess, CutoffCommutator.pd_pd_strictPhase hθ κ,
    CutoffCommutator.pd_strictPhase hθ κ]
  have hsum : ∀ C : Fin 3 → ℝ, ∑ k, C k * ((1 - 2 * κ * θ x) * pd k θ x) =
      (1 - 2 * κ * θ x) * ∑ k, C k * pd k θ x := by
    intro C
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  ring

/-- S2: the SAME native metric Hessian obeys the strict-phase chain rule. -/
theorem metricHessianMatrix_strictPhase (g : MatrixField)
    (hs : ∀ i j, ContDiff ℝ ∞ (fun y => g y i j)) (hp : ∀ y, (g y).PosDef)
    {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (κ : ℝ) (x : R3) (i j : Fin 3) :
    metricHessianMatrix g (fun y => θ y - κ * θ y ^ 2) x i j =
      (1 - 2 * κ * θ x) * metricHessianMatrix g θ x i j -
        2 * κ * OAI.AnisotropicCalderon.pd i θ x * OAI.AnisotropicCalderon.pd j θ x := by
  have hψ : ContDiff ℝ ∞ (fun y => θ y - κ * θ y ^ 2) :=
    hθ.sub (contDiff_const.mul (hθ.pow 2))
  rw [metricHessianMatrix_eq_christoffelHess g hs hp hψ,
    metricHessianMatrix_eq_christoffelHess g hs hp hθ]
  exact christoffelHess_strictPhase _ _ hθ κ x i j

/-- S3: at the zero level the gradient is unchanged. -/
theorem pd_strictPhase_of_zero {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (κ : ℝ) {x : R3}
    (h0 : θ x = 0) (i : Fin 3) :
    OAI.AnisotropicCalderon.pd i (fun y => θ y - κ * θ y ^ 2) x =
      OAI.AnisotropicCalderon.pd i θ x := by
  rw [CutoffCommutator.pd_strictPhase hθ κ i x, h0]
  ring

/-- S3: at the zero level the SAME metric Hessian loses only `2 kappa dθ ⊗ dθ`. -/
theorem metricHessianMatrix_strictPhase_of_zero (g : MatrixField)
    (hs : ∀ i j, ContDiff ℝ ∞ (fun y => g y i j)) (hp : ∀ y, (g y).PosDef)
    {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (κ : ℝ) {x : R3} (h0 : θ x = 0) (i j : Fin 3) :
    metricHessianMatrix g (fun y => θ y - κ * θ y ^ 2) x i j =
      metricHessianMatrix g θ x i j -
        2 * κ * OAI.AnisotropicCalderon.pd i θ x * OAI.AnisotropicCalderon.pd j θ x := by
  rw [metricHessianMatrix_strictPhase g hs hp hθ κ x i j, h0]
  ring

/-- Quadratic form of a coordinate matrix. -/
def coordQuad (H : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, H i j * v i * v j



/-- S4: positive margin of a positive continuous function on a compact set
(empty set handled explicitly with margin `1`). -/
theorem exists_pos_margin_of_isCompact {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) {F : E → ℝ} (hF : ContinuousOn F K) (hpos : ∀ v ∈ K, 0 < F v) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ K, c ≤ F v := by
  rcases K.eq_empty_or_nonempty with hE | hne
  · exact ⟨1, one_pos, by simp [hE]⟩
  · obtain ⟨v0, hv0, hmin⟩ := hK.exists_isMinOn hne hF
    exact ⟨F v0, hpos v0 hv0, fun v hv => hmin hv⟩


/-- S5: elementary common-kappa loss budget (scalar). -/
theorem exists_common_kappa_margin {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2)
    (d1 d2 : ℝ) : ∃ κ : ℝ, 0 < κ ∧
      2 * κ * d1 ^ 2 ≤ c1 / 2 ∧ 2 * κ * d2 ^ 2 ≤ c2 / 2 := by
  have hden1 : 0 < 4 * (1 + d1 ^ 2) := by positivity
  have hden2 : 0 < 4 * (1 + d2 ^ 2) := by positivity
  let κ : ℝ := min (c1 / (4 * (1 + d1 ^ 2))) (c2 / (4 * (1 + d2 ^ 2)))
  have hk : 0 < κ := lt_min (div_pos hc1 hden1) (div_pos hc2 hden2)
  have hb1 : κ * (4 * (1 + d1 ^ 2)) ≤ c1 :=
    (le_div_iff₀ hden1).mp (min_le_left _ _)
  have hb2 : κ * (4 * (1 + d2 ^ 2)) ≤ c2 :=
    (le_div_iff₀ hden2).mp (min_le_right _ _)
  refine ⟨κ, hk, ?_, ?_⟩
  · calc 2 * κ * d1 ^ 2 ≤ 2 * κ * (1 + d1 ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = κ * (4 * (1 + d1 ^ 2)) / 2 := by ring
      _ ≤ c1 / 2 := by linarith
  · calc 2 * κ * d2 ^ 2 ≤ 2 * κ * (1 + d2 ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = κ * (4 * (1 + d2 ^ 2)) / 2 := by ring
      _ ≤ c2 / 2 := by linarith


/-- S6: the source profile `t ↦ t - kappa t^2` is strictly increasing on the level
interval `|t| ≤ 1/(4 kappa)`. -/
theorem strictPhaseProfile_strictMonoOn {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (fun t : ℝ => t - κ * t ^ 2) (Set.Icc (-(1 / (4 * κ))) (1 / (4 * κ))) := by
  intro s hs t ht hst
  have hb : κ * (1 / (4 * κ)) = 1 / 4 := by field_simp
  have hs1 : κ * s ≤ 1 / 4 := hb ▸ mul_le_mul_of_nonneg_left hs.2 hκ.le
  have ht1 : κ * t ≤ 1 / 4 := hb ▸ mul_le_mul_of_nonneg_left ht.2 hκ.le
  have hfac : (t - κ * t ^ 2) - (s - κ * s ^ 2) = (t - s) * (1 - κ * s - κ * t) := by ring
  have hpos : 0 < (t - s) * (1 - κ * s - κ * t) :=
    mul_pos (sub_pos.mpr hst) (by linarith)
  show s - κ * s ^ 2 < t - κ * t ^ 2
  linarith


end C4StrictPhaseComposition

/-!
## C1: conformal Mgrad cancellation
Literal divergence coefficient `h * g⁻¹` versus the metric inverse `g⁻¹`. Every
derivative of `h` is kept until the exact characteristic cancellation.
-/
section C4ConformalMgrad
open scoped InnerProductSpace ContDiff Topology
open MetricOperator ConnectionError

/-- C1a: exact product rule for the native `Mgrad` under `a ↦ h a`, `X ↦ h X`. -/
theorem Mgrad_conformal (a : Fin 3 → Fin 3 → R3 → ℝ) (X : Fin 3 → R3 → ℝ) (h : R3 → ℝ)
    (ha : ∀ i k, ContDiff ℝ ∞ (a i k)) (hX : ∀ j, ContDiff ℝ ∞ (X j))
    (hh : ContDiff ℝ ∞ h) (x : R3) (ξ : Fin 3 → ℝ) :
    OAI.AnisotropicCalderon.Mgrad (fun i k y => h y * a i k y) (fun j y => h y * X j y) x ξ =
      h x ^ 2 * OAI.AnisotropicCalderon.Mgrad a X x ξ +
      4 * h x * (∑ i, ∑ l, a i l x * ξ l * OAI.AnisotropicCalderon.pd i h x) *
        (∑ j, X j x * ξ j) -
      2 * h x * (∑ j, X j x * OAI.AnisotropicCalderon.pd j h x) *
        OAI.AnisotropicCalderon.quad a x ξ := by
  have h1 : ∀ i j, OAI.AnisotropicCalderon.pd i (fun y => h y * X j y) x =
      OAI.AnisotropicCalderon.pd i h x * X j x +
        h x * OAI.AnisotropicCalderon.pd i (X j) x :=
    fun i j => OAI.AnisotropicCalderon.pd_mul hh (hX j) x
  have h2 : ∀ j i k, OAI.AnisotropicCalderon.pd j (fun y => h y * a i k y) x =
      OAI.AnisotropicCalderon.pd j h x * a i k x +
        h x * OAI.AnisotropicCalderon.pd j (a i k) x :=
    fun j i k => OAI.AnisotropicCalderon.pd_mul hh (ha i k) x
  simp only [OAI.AnisotropicCalderon.Mgrad, OAI.AnisotropicCalderon.quad, h1, h2,
    Fin.sum_univ_three]
  ring






end C4ConformalMgrad
end OAI.AnisotropicCalderon.MixedKernelConstructionTask
end
