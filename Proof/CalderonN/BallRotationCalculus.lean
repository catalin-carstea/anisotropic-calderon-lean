module

public import Proof.CalderonN.SmoothSphereRotation
public import Proof.CalderonN.SmoothBallDivergence

import Proof.CalderonN.ChartBilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-! Linear vector fields on the fixed ball. Plane rotation preserves
the volume pairing, and commutes with the radial derivative. -/

public section

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace Matrix
set_option maxSynthPendingDepth 21
set_option backward.isDefEq.respectTransparency false

namespace CalderonN

open OAI.AnisotropicCalderon.SmoothSphereRotation

variable {dim : ℕ}

@[expose] def ballRotationGeneratorL (i j : Fin dim) : X dim →L[ℝ] X dim :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (axis j) -
    (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (axis i)

theorem ballRotationGeneratorL_apply (i j : Fin dim) (x : X dim) :
    ballRotationGeneratorL i j x = rotationVector i j x := by intros; rfl

theorem inner_ballRotationGeneratorL_skew (i j : Fin dim) (x y : X dim) :
    ⟪x,ballRotationGeneratorL i j y⟫_ℝ = -⟪ballRotationGeneratorL i j x,y⟫_ℝ := by
  simp only [ballRotationGeneratorL,sub_apply,ContinuousLinearMap.smulRight_apply,PiLp.proj_apply,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,axis,
    EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left,conj_trivial,one_mul]
  ring

theorem inner_ballRotationGeneratorL_self_eq_zero (i j : Fin dim) (x : X dim) :
    ⟪x,ballRotationGeneratorL i j x⟫_ℝ = 0 := by
  have h := inner_ballRotationGeneratorL_skew i j x x
  rw [real_inner_comm x (ballRotationGeneratorL i j x)] at h
  linarith only [h]

theorem norm_ballRotationGeneratorL_le (i j : Fin dim) : ‖ballRotationGeneratorL i j‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  have hs (k : Fin dim) : ‖axis k‖ = 1 := by rw [axis,PiLp.norm_single]; norm_num
  simp only [ballRotationGeneratorL,sub_apply,ContinuousLinearMap.smulRight_apply,PiLp.proj_apply]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul,hs,mul_one]
  change ‖z i‖+‖z j‖ ≤ 2*‖z‖
  linarith only [PiLp.norm_apply_le z i,PiLp.norm_apply_le z j]

/-- Derivative of the directional derivative along a linear vector field. -/
theorem fderiv_linearDirectional_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : X dim →L[ℝ] X dim) {u : X dim → V}
    (hu : ContDiff ℝ ∞ u) (x v : X dim) :
    fderiv ℝ (fun z => fderiv ℝ u z (L z)) x v =
      fderiv ℝ (fderiv ℝ u) x v (L x)+fderiv ℝ u x (L v) := by
  have h := ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
    (L.hasFDerivAt (x := x))
  have he := congrArg (fun T : X dim →L[ℝ] V => T v) h.fderiv
  simpa only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,add_comm] using he

theorem linearDirectional_commutator (L M : X dim →L[ℝ] X dim) {u : X dim → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : X dim) :
    fderiv ℝ (fun y => fderiv ℝ u y (M y)) x (L x) -
      fderiv ℝ (fun y => fderiv ℝ u y (L y)) x (M x) =
      fderiv ℝ u x (M (L x)-L (M x)) := by
  rw [fderiv_linearDirectional_apply M hu,fderiv_linearDirectional_apply L hu,map_sub]
  have hh := (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (L x) (M x)
  rw [hh]
  ring

theorem sphereRotationDerivative_comm_radial (i j : Fin dim) {u : X dim → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : X dim) :
    sphereRotationDerivative i j (fun z => fderiv ℝ u z z) x =
      fderiv ℝ (sphereRotationDerivative i j u) x x := by
  have h := linearDirectional_commutator (ballRotationGeneratorL i j) (ContinuousLinearMap.id ℝ (X dim)) hu x
  simp only [ContinuousLinearMap.id_apply,ballRotationGeneratorL_apply,sub_self,map_zero] at h
  exact sub_eq_zero.mp h

variable [NeZero dim] [Nontrivial (Fin dim)]

end CalderonN
