import Calderon.NativeOrderOneCoefficientMultiplier
import Calderon.SphereSobolevCompatibleInterpolationTopology
import Calderon.ClosedCoefficientMultiplier

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace OAI.AnisotropicCalderon.NativeOrderOneCoefficientMultiplier
open EnergyBridge DirichletFamily DirichletFamily.DriftBootstrap SphereHarmonic
  NativeThreeHalfCoefficientMultiplier NativeCoefficientBoundaryMultiplier

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma coefficientValue_commonSupportCoefficientFamily_order_eq
    (r t : ℕ) (g : E × R3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (K : Set R3) (hK : IsCompact K) (hz : ∀ p x, x ∉ K → g (p,x) = 0) (p : E) :
    coefficientValue r (commonSupportCoefficientFamily r g hg K hK hz p) =
      coefficientValue t (commonSupportCoefficientFamily t g hg K hK hz p) := by
  funext x
  exact (coefficientValue_commonSupportCoefficientFamily r g hg K hK hz p x).trans
    (coefficientValue_commonSupportCoefficientFamily t g hg K hK hz p x).symm

lemma contDiff_nativeThreeHalfCoefficientMulL_commonSupport
    (hcalc : FixedSobolevCalculus) (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (g : E × R3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (K : Set R3) (hK : IsCompact K) (hz : ∀ p x, x ∉ K → g (p,x) = 0) :
    ContDiff ℝ ∞ (fun p : E => nativeThreeHalfCoefficientMulL hcalc hF hO hD τ0
      (commonSupportCoefficientFamily 3 g hg K hK hz p)) := by
  unfold nativeThreeHalfCoefficientMulL
  exact contDiff_const.clm_comp
    ((contDiff_commonSupport_actual_coefficientMultiplier hcalc 2 g hg K hK hz).clm_comp contDiff_const)


end OAI.AnisotropicCalderon.NativeOrderOneCoefficientMultiplier
#print axioms OAI.AnisotropicCalderon.NativeOrderOneCoefficientMultiplier.coefficientValue_commonSupportCoefficientFamily_order_eq
#print axioms OAI.AnisotropicCalderon.NativeOrderOneCoefficientMultiplier.contDiff_nativeThreeHalfCoefficientMulL_commonSupport
