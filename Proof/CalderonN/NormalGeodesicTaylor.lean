module

public import Proof.CalderonN.NormalGeodesicBounds
public import Proof.CalderonN.ConnectionOperatorBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Adapted from the checked Proposition 5.3 release, Proof/NormalGeodesicTaylor.lean. -/

public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped ContDiff
namespace CalderonN

variable {dim : ℕ} [NeZero dim]

/-- A coordinate acceleration bound with a uniform connection budget. -/
theorem NormalCoordinates.geodesic_acceleration_le {Y Ω : Set (X dim)} (hΩ : IsOpen Ω)
    {K G : ℝ} {g : (MetricField dim)} (hg : Elliptic Ω K g) (hK : 0 < K) (hG : 0 ≤ G)
    (hΓ : ∀ x ∈ Ω,‖connectionBilinear g x‖ ≤ G)
    {expMap : (X dim) × (X dim) → (X dim)} {R : (X dim) → ℝ}
    (hN : NormalCoordinates Y Ω g expMap R) {y : (X dim)} (hy : y ∈ Y)
    (v : (X dim)) (hv : v ∈ disk g y (R y)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖deriv (deriv (fun s : ℝ => expMap (y,s • v))) t‖ ≤ G*K^2*‖v‖^2 := by
  let V := deriv (fun s : ℝ => expMap (y,s • v)) t
  have hSpeed : ‖V‖ ≤ K*‖v‖ := hN.geodesic_speed_le hΩ hg hK hy v hv ht
  rw [((hN.2 y hy).2.2 v hv).2.2.2.2 t ht,norm_neg,← connectionBilinear_apply]
  have hOp := hΓ _ (hN.path_image hy v hv ht)
  calc
    _ ≤ ‖connectionBilinear g (expMap (y,t • v))‖*‖V‖*‖V‖ :=
      ((connectionBilinear g (expMap (y,t • v)) V).le_opNorm V).trans
        (mul_le_mul_of_nonneg_right ((connectionBilinear g (expMap (y,t • v))).le_opNorm V) (norm_nonneg V))
    _ ≤ G*(K*‖v‖)*(K*‖v‖) := by gcongr
    _ = _ := by ring

/-- The actual velocity differs from its initial value quadratically in the initial
    coordinate speed, with a constant independent of the configuration. -/
theorem NormalCoordinates.geodesic_velocity_error_le {Y Ω : Set (X dim)} (hΩ : IsOpen Ω)
    {K G : ℝ} {g : (MetricField dim)} (hg : Elliptic Ω K g) (hK : 0 < K) (hG : 0 ≤ G)
    (hΓ : ∀ x ∈ Ω,‖connectionBilinear g x‖ ≤ G)
    {expMap : (X dim) × (X dim) → (X dim)} {R : (X dim) → ℝ}
    (hN : NormalCoordinates Y Ω g expMap R) {y : (X dim)} (hy : y ∈ Y)
    (v : (X dim)) (hv : v ∈ disk g y (R y)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖deriv (fun s : ℝ => expMap (y,s • v)) t-v‖ ≤ G*K^2*‖v‖^2*t := by
  obtain ⟨U,hU,hI,hReg⟩ := hN.smoothNear_path hy v hv
  have hVel := hReg.deriv_of_isOpen (m:=∞) hU (by simp)
  have hzero : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hb := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (C:=G*K^2*‖v‖^2)
    (fun s hs => (hVel.contDiffAt (hU.mem_nhds (hI hs))).differentiableAt (by simp))
    (fun s hs => hN.geodesic_acceleration_le hΩ hg hK hG hΓ hy v hv hs) hzero ht
  simpa only [((hN.2 y hy).2.2 v hv).2.2.2.1,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] using hb

end CalderonN
