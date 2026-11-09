import Calderon.ActualFiniteHarmonicModelAngularScalarCommutator
import Calderon.ActualFiniteHarmonicModelAngularFinitePairing

set_option autoImplicit false
noncomputable section
open Set
open scoped InnerProductSpace ContDiff Topology
namespace OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
open SphereHarmonic ActualFiniteHarmonicCore SpectralWeightedGraph ActualModelCommutatorWords
variable (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
private abbrev angularScalarProductsFunction :
    CoeFun (smoothCompactFiniteSphereCore hO hD) (fun _ => R3 → SphereL2) :=
  ⟨fun F => F.val⟩
attribute [local instance] angularScalarProductsFunction

lemma coreAngular_scalar_product_eq
    (A B : Module.End ℝ (smoothCompactFiniteSphereCore hO hD))
    (hA : ScalarCentral hO hD A)
    (c d : R3 → ℝ) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    (coreScalar hO hD c hc*A)*(coreScalar hO hD d hd*B) =
      coreScalar hO hD c hc*coreScalar hO hD d hd*(A*B) := by
  calc
    _ = coreScalar hO hD c hc*(A*coreScalar hO hD d hd)*B := by noncomm_ring
    _ = coreScalar hO hD c hc*(coreScalar hO hD d hd*A)*B := by rw [(hA d hd).eq]
    _ = _ := by noncomm_ring



end OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
