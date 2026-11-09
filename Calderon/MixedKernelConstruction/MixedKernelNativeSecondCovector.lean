import Calderon.MixedKernelConstruction.MixedKernelNativeFirstCovector
import Calderon.MixedKernelConstruction.MixedKernelParallelAngularTangency
import Calderon.ActualFramedJacobiVelocityRemainder
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open Set Metric Filter ConnectionError ConformalDepth ActualScalarPrincipalAdjoint
open MetricOperator NormalCoordinatesFrame
open scoped ContDiff InnerProductSpace Topology

/-- The moving-radius endpoint retains its radial derivative in the actual parallel direction. -/
theorem fderiv_variable_radius_framedEndpoint_parallel_horizontal
    (Theta : R3 × R3 → R3) (F : R3 → R3 →L[ℝ] R3)
    (Gamma : R3 → R3 →L[ℝ] R3 →L[ℝ] R3) (r : R3 → ℝ)
    (hTheta : ContDiff ℝ ∞ Theta) (hF : ContDiff ℝ ∞ F)
    (hr : ContDiff ℝ ∞ r) (y X z : R3) (hInv : (F y).IsInvertible) :
    fderiv ℝ (fun b : R3 × R3 => Theta (b.1,r b.1 • F b.1 b.2))
      (y,z) (X,framedParallelAngularVelocity F Gamma y X z) =
      fderiv ℝ Theta (y,r y • F y z) (X,-r y • Gamma y X (F y z)) +
        (fderiv ℝ r y X) • fderiv ℝ Theta (y,r y • F y z) (0,F y z) := by
  have hFp := (hF.differentiable (by simp) y).hasFDerivAt.comp (y,z)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (y,z)))
  have hV := hFp.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (y,z)))
  have hR := (hr.differentiable (by simp) y).hasFDerivAt.comp (y,z)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (y,z)))
  have hP := (hasFDerivAt_fst (𝕜 := ℝ) (p := (y,z))).prodMk (hR.smul hV)
  have hc := (hTheta.differentiable (by simp) (y,r y • F y z)).hasFDerivAt.comp (y,z) hP
  simp only [Function.comp_def,Pi.smul_apply'] at hc
  rw [hc.fderiv]
  change fderiv ℝ Theta (y,r y • F y z)
    (X,r y • (F y (framedParallelAngularVelocity F Gamma y X z) + fderiv ℝ F y X z) +
      (fderiv ℝ r y X) • F y z) = _
  rw [frame_apply_parallelAngularVelocity F Gamma y X z hInv]
  have halg : -(fderiv ℝ F y X z + Gamma y X (F y z)) + fderiv ℝ F y X z =
      -Gamma y X (F y z) := by abel
  rw [halg]
  have hv : (X,r y • -Gamma y X (F y z) + (fderiv ℝ r y X) • F y z) =
      (X,-r y • Gamma y X (F y z)) + (fderiv ℝ r y X) • ((0 : R3),F y z) := by
    simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,smul_neg,neg_smul]
  rw [hv,map_add,map_smul]

/-- The joint sphere identity fixes the second covector, with the genuine radial term. -/
theorem second_partial_formula_of_moving_sphere_identity
    (rho : R3 × R3 → ℝ) (E : R3 × R3 → R3)
    (DE : (R3 × R3) →L[ℝ] R3) (J : R3 →L[ℝ] R3)
    (r s : ℝ) (x y z X omega H e V : R3)
    (hr : r ≠ 0) (hRho : ContDiffAt ℝ ∞ rho (x,y))
    (hE : HasFDerivAt E DE (y,z)) (hx : x = E (y,z))
    (hJ : J.IsInvertible) (homega : ⟪z,omega⟫_ℝ = 0)
    (hDE : DE (X,omega) = H+s • J z)
    (hH : ContinuousLinearMap.inverse J H = e+r^2 • V)
    (hfirst : ∀ Y : R3, fderiv ℝ rho (x,y) (Y,0) =
      r⁻¹ * ⟪z,ContinuousLinearMap.inverse J Y⟫_ℝ)
    (hidentity : ∀ᶠ b : R3 × R3 in 𝓝 (y,z),
      rho (E b,b.1) = (⟪b.2,b.2⟫_ℝ-1)/2) :
    r * fderiv ℝ rho (x,y) (0,X) =
      -(⟪z,e⟫_ℝ+s*⟪z,z⟫_ℝ+r^2*⟪z,V⟫_ℝ) := by
  have hmodel : HasFDerivAt (fun w : R3 => (⟪w,w⟫_ℝ-1)/2) (innerSL ℝ z) z := by
    have hh := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1).const_smul ((2 : ℝ)⁻¹)
    have hfactor : (2 : ℝ)⁻¹ • (2 • innerSL ℝ z) = innerSL ℝ z := by
      rw [two_smul,smul_add,← add_smul]
      norm_num
    have hfunc : (fun w : R3 => (⟪w,w⟫_ℝ-1)/2) =
        (2 : ℝ)⁻¹ • (fun w : R3 => ‖w‖^2-1) := by
      funext w
      simp only [Pi.smul_apply,smul_eq_mul,real_inner_self_eq_norm_sq,div_eq_mul_inv]
      ring
    rw [hfunc]
    simpa only [hfactor] using hh
  have hRho' : HasFDerivAt rho (fderiv ℝ rho (x,y)) (E (y,z),y) := by
    rw [← hx]
    exact (hRho.differentiableAt (by simp)).hasFDerivAt
  have hpair := hE.prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := (y,z)))
  have hcompose := hRho'.comp (y,z) hpair
  have hmod := hmodel.comp (y,z) (hasFDerivAt_snd (𝕜 := ℝ) (p := (y,z)))
  have hjet := hcompose.unique (hmod.congr_of_eventuallyEq hidentity)
  have hv := congrArg (fun A : (R3 × R3) →L[ℝ] ℝ => A (X,omega)) hjet
  change fderiv ℝ rho (x,y) (DE (X,omega),X) = ⟪z,omega⟫_ℝ at hv
  rw [homega,hDE] at hv
  have hJI : ContinuousLinearMap.inverse J (J z) = z := by
    have hh := congrArg (fun A : R3 →L[ℝ] R3 => A z) hJ.inverse_comp_self
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using hh
  have hfirstH := hfirst (H+s • J z)
  rw [map_add,map_smul,hH,hJI,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right] at hfirstH
  have hscale : r*fderiv ℝ rho (x,y) (H+s • J z,0) =
      ⟪z,e⟫_ℝ+r^2*⟪z,V⟫_ℝ+s*⟪z,z⟫_ℝ := by
    rw [hfirstH,← mul_assoc,mul_inv_cancel₀ hr,one_mul]
  have hsplit : (H+s • J z,X) = (H+s • J z,(0 : R3)) + ((0 : R3),X) := by simp
  rw [hsplit,map_add] at hv
  have hh := congrArg (fun a : ℝ => r*a) hv
  simp only [mul_add,mul_zero] at hh
  linarith


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
end
