import Calderon.ActualFiniteHarmonicModelVAngularCommutators
import Calderon.ActualMixedDensityHigherCoefficientJets
import Calderon.ActualFiniteHarmonicModelDerivativeRaisingCommutator

set_option autoImplicit false
noncomputable section
open Set
open scoped InnerProductSpace ContDiff Topology
namespace OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
open SphereHarmonic ActualFiniteHarmonicCore SpectralWeightedGraph BalancedAngularShift
  ActualPhysicalMixedFirst NormalizedPrincipalMetric NormalizedPrincipalMetricSmooth
  ActualMixedDensityHigherCoefficientJets ReferenceWeightedApproximation CoordinateBootstrapJets
  SmoothMetricFrame ConformalDepth ActualAngularCoefficientCommutator
variable (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
private abbrev nativeVReferenceFirstFunction :
    CoeFun (smoothCompactFiniteSphereCore hO hD) (fun _ => R3 → SphereL2) :=
  ⟨fun F => F.val⟩
attribute [local instance] nativeVReferenceFirstFunction
lemma nativeV_referenceFirst_commutator_eq_angular_words
    (hF : SphereFischerInner) (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1)
    (L lam δ R : ℝ) (p : ℕ) (hg2 : IsAdmissibleMetric g2) (hδ : 0 < δ) (hR : 0 < R) (l i : Fin 3) :
    let m : Fin 3 → Module.End ℝ (smoothCompactFiniteSphereCore hO hD) := fun a =>
      coreScalar hO hD (physicalMixedFirstCoefficient g1 L lam (referenceNormalizedPrincipalDifference g1 g2 L lam) a l)
        (contDiff_physicalMixedFirstCoefficient g1 hg1 L lam _
          (fun j k => contDiff_referenceNormalizedPrincipalDifference_entry g1 g2 hg1 hg2 L lam j k) a l)
    let d := coreScalar hO hD (nativeFirstDegreeCoefficient g1 g2 L lam δ R p l)
      (contDiff_nativeFirstDegreeCoefficient g1 g2 hg1 hg2 L lam δ R p hδ hR l)
    let E (b : Fin 3) := nativeReferenceFrameScalar hO hD g1 hg1 L lam b i
    ActualModelCommutatorWords.commutator (nativeV hO hD hF g1 g2 hg1 L lam δ R p l hg2 hδ hR)
      (nativeReferenceFirstCoefficient hO hD hF g1 hg1 L lam δ R p hδ hR i) =
      -(∑ b : Fin 3, E b*((2 : ℝ) • d)*coreRaising hO hD hF b) -
        ∑ b : Fin 3, ∑ a : Fin 3, E b*m a*
          ActualModelCommutatorWords.commutator (coreDerivative hO hD hF a) (coreRaising hO hD hF b) := by
  dsimp only
  let V := nativeV hO hD hF g1 g2 hg1 L lam δ R p l hg2 hδ hR
  let E (b : Fin 3) := nativeReferenceFrameScalar hO hD g1 hg1 L lam b i
  let m (a : Fin 3) := coreScalar hO hD
    (physicalMixedFirstCoefficient g1 L lam (referenceNormalizedPrincipalDifference g1 g2 L lam) a l)
    (contDiff_physicalMixedFirstCoefficient g1 hg1 L lam _
      (fun j k => contDiff_referenceNormalizedPrincipalDifference_entry g1 g2 hg1 hg2 L lam j k) a l)
  let d := coreScalar hO hD (nativeFirstDegreeCoefficient g1 g2 L lam δ R p l)
    (contDiff_nativeFirstDegreeCoefficient g1 g2 hg1 hg2 L lam δ R p hδ hR l)
  have hRE (b : Fin 3) : Commute (coreRaising hO hD hF b) (E b) := by
    unfold E nativeReferenceFrameScalar
    exact scalarCentral_coreRaising hO hD hF b _ _
  have hT : nativeReferenceFirstCoefficient hO hD hF g1 hg1 L lam δ R p hδ hR i =
      ∑ b : Fin 3, E b*coreRaising hO hD hF b := by
    unfold nativeReferenceFirstCoefficient
    exact Finset.sum_congr rfl (fun b _ => (hRE b).eq)
  have hVE (b : Fin 3) : Commute V (E b) := by
    unfold E nativeReferenceFrameScalar
    exact nativeV_scalarCentral hO hD hF g1 g2 hg1 L lam δ R p hg2 hδ hR l _ _
  have hterm (b : Fin 3) : ActualModelCommutatorWords.commutator V (E b*coreRaising hO hD hF b) =
      -(E b*((2 : ℝ) • d)*coreRaising hO hD hF b) -
        ∑ a : Fin 3, E b*m a*ActualModelCommutatorWords.commutator (coreDerivative hO hD hF a) (coreRaising hO hD hF b) := by
    rw [ActualAngularCoefficientCommutator.commutator_mul_right_of_commute _ _ _ (hVE b),
      nativeV_raising_commutator hO hD hF g1 g2 hg1 L lam δ R p hg2 hδ hR l b]
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext x
    simp only [E,m,d,nativeReferenceFrameScalar,coreScalar,Module.End.mul_apply,
      LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.coe_mk,
      AddHom.coe_mk,Submodule.coe_mk,Submodule.coe_sub,Submodule.coe_neg,Submodule.coe_sum,Submodule.coe_smul,
      Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,Finset.sum_apply,smul_sub,smul_neg,Finset.smul_sum,smul_smul,_root_.mul_assoc]
  rw [hT,ActualModelCommutatorWords.commutator_sum_right]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun b _ => hterm b)
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext x
  have he := congrArg (fun T : Module.End ℝ (smoothCompactFiniteSphereCore hO hD) => T F x) hsum
  simpa only [V,E,m,d,nativeReferenceFrameScalar,coreScalar,Module.End.mul_apply,
    LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.coe_mk,
    AddHom.coe_mk,Submodule.coe_mk,Submodule.coe_sub,Submodule.coe_neg,Submodule.coe_sum,Submodule.coe_smul,
    Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,Finset.sum_apply,smul_sub,smul_neg,Finset.smul_sum,smul_smul,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib,_root_.mul_assoc] using he


end OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
