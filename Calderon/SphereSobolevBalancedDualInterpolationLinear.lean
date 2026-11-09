import Calderon.SphereSobolevBalancedDualInterpolationValues

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
open OAI.AnisotropicCalderon.SmoothKernelCodomainRestriction
namespace OAI.AnisotropicCalderon.SphereHarmonic


def sphereSobolevBalancedDualInterpolationL :
    sphereSobolevBalancedDualCompatibleEndpoints →L[ℝ]
      (SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ))) where
  toLinearMap := sphereSobolevBalancedDualInterpolationLinear
  cont := lipschitzWith_sphereSobolevBalancedDualInterpolation.continuous

lemma sphereSobolevBalancedDualInterpolationL_apply (T : sphereSobolevBalancedDualCompatibleEndpoints) :
    sphereSobolevBalancedDualInterpolationL T =
      sphereSobolevBalancedDualEndpointL T.1.1 T.1.2
        ((sphereSobolevBalancedDualCompatible_mem_iff T.1).mp T.2) := rfl


lemma sphereSobolevBalancedDualInterpolationL_lower_inclusion
    (T : sphereSobolevBalancedDualCompatibleEndpoints) :
    (sphereSobolevInclusionL (-(1/2 : ℝ)) (-(3/2 : ℝ)) (by norm_num)).comp
      (sphereSobolevBalancedDualInterpolationL T) =
    T.1.1.comp (sphereSobolevInclusionL (1/2 : ℝ) (-(1/2 : ℝ)) (by norm_num)) :=
  sphereSobolevBalancedDualEndpointL_lower_inclusion T.1.1 T.1.2
    ((sphereSobolevBalancedDualCompatible_mem_iff T.1).mp T.2)

lemma sphereSobolevBalancedDualInterpolationL_upper_inclusion
    (T : sphereSobolevBalancedDualCompatibleEndpoints) :
    (sphereSobolevBalancedDualInterpolationL T).comp
      (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num)) =
    (sphereSobolevInclusionL (1/2 : ℝ) (-(1/2 : ℝ)) (by norm_num)).comp T.1.2 :=
  sphereSobolevBalancedDualEndpointL_upper_inclusion T.1.1 T.1.2
    ((sphereSobolevBalancedDualCompatible_mem_iff T.1).mp T.2)

lemma contDiff_sphereSobolevBalancedDualInterpolationL :
    ContDiff ℝ ∞ (sphereSobolevBalancedDualInterpolationL :
      sphereSobolevBalancedDualCompatibleEndpoints →
        (SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ)))) := by
  have hg := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := sphereSobolevBalancedDualCompatibleEndpoints)
    (F := SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ))) (n := ∞)
  exact hg sphereSobolevBalancedDualInterpolationL

end OAI.AnisotropicCalderon.SphereHarmonic

#print axioms OAI.AnisotropicCalderon.SphereHarmonic.sphereSobolevBalancedDualInterpolationL
#print axioms OAI.AnisotropicCalderon.SphereHarmonic.sphereSobolevBalancedDualInterpolationL_apply
#print axioms OAI.AnisotropicCalderon.SphereHarmonic.sphereSobolevBalancedDualInterpolationL_lower_inclusion
#print axioms OAI.AnisotropicCalderon.SphereHarmonic.sphereSobolevBalancedDualInterpolationL_upper_inclusion
#print axioms OAI.AnisotropicCalderon.SphereHarmonic.contDiff_sphereSobolevBalancedDualInterpolationL
