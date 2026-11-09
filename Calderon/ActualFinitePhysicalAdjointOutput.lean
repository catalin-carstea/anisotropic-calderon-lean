import Calderon.ActualDensityPrincipalFrameSmoothness
import Calderon.ActualFiniteHarmonicHighRadialGraph
import Calderon.ActualFiniteHighHorizontalSection
import Calderon.ActualFinitePhysicalDomainCommonRoom
import Calderon.ActualHighMovingBoundaryFamily
import Calderon.ActualJacobiThreeHalfBoundaryMultiplierFamily
import Calderon.NativeFiniteHarmonicProductHighTangentialGraph
import Calderon.SphereSobolevHalfNegativeInclusionZero
import Calderon.ActualFiniteCoreSobolevRepresentation
import Calderon.SphereSobolevPairing

/-! The original finite input cutoff and literal uncompressed Half section.
No finite output, inverse negative inclusion, norm change or Products premise. -/
set_option autoImplicit false
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.MainPhysicalGraphBridge
open EnergyBridge ConnectionError SphereHarmonic ActualFiniteHarmonicCore
  SpectralWeightedGraph SmoothMetricFrame MovingFrameConnection

def physicalL2Inclusion (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) :
    SphereL2 →L[ℝ] SphereSobolev (-(1/2 : ℝ)) :=
  (sphereSobolevInclusionL 0 (-(1/2 : ℝ)) (by norm_num)).comp
    (sphereSobolevZeroEquiv hO hD).toContinuousLinearEquiv.toContinuousLinearMap

theorem dualPairing_negative_half_physicalL2Inclusion
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (V : SphereL2) (U : SphereSobolev (3/2 : ℝ)) :
  sphereSobolevDualPairing (-(1/2 : ℝ)) (physicalL2Inclusion hO hD V)
    (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num) U) =
  ⟪V, (sphereSobolevZeroEquiv hO hD).symm
    (sphereSobolevInclusionL (3/2 : ℝ) 0 (by norm_num) U)⟫_ℝ := by
  let Z := sphereSobolevZeroEquiv hO hD
  have hZero : sphereSobolevDualPairing (-(1/2 : ℝ))
      (sphereSobolevInclusionL 0 (-(1/2 : ℝ)) (by norm_num) (Z V))
      (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num) U) =
      ⟪Z V, sphereSobolevInclusionL (3/2 : ℝ) 0 (by norm_num) U⟫_ℝ := by
    rw [sphereSobolevDualPairing_eq_tsum, inner_sphereSobolev 0]
    apply tsum_congr
    intro k
    have hU : sphereSobolevCoefficientL (-(-(1/2 : ℝ))) k
        (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num) U) =
        sphereSobolevCoefficientL (3/2 : ℝ) k U := by
      have hIndex := congrArg
        (fun t : ℝ => sphereSobolevCoefficientL t k
          (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num) U))
        (neg_neg (1/2 : ℝ))
      exact hIndex.trans
        (sphereSobolevCoefficientL_inclusion (3/2 : ℝ) (1/2 : ℝ) (by norm_num) U k)
    simp only [hU, sphereSobolevCoefficientL_inclusion,
      besselWeight_zero_order, one_pow, one_mul]
  change sphereSobolevDualPairing (-(1/2 : ℝ))
    (sphereSobolevInclusionL 0 (-(1/2 : ℝ)) (by norm_num) (Z V))
    (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num) U) = _
  refine hZero.trans ?_
  have h := Z.inner_map_map V
    (Z.symm (sphereSobolevInclusionL (3/2 : ℝ) 0 (by norm_num) U))
  rw [Z.apply_symm_apply] at h
  exact h

theorem dualPairing_half_physicalL2Inclusion
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (U : SphereSobolev (3/2 : ℝ)) (V : SphereL2) :
  sphereSobolevDualPairing (1/2 : ℝ)
    (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num) U)
    (physicalL2Inclusion hO hD V) =
  ⟪(sphereSobolevZeroEquiv hO hD).symm
    (sphereSobolevInclusionL (3/2 : ℝ) 0 (by norm_num) U), V⟫_ℝ := by
  let Z := sphereSobolevZeroEquiv hO hD
  have hZero : sphereSobolevDualPairing (1/2 : ℝ)
      (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num) U)
      (sphereSobolevInclusionL 0 (-(1/2 : ℝ)) (by norm_num) (Z V)) =
      ⟪sphereSobolevInclusionL (3/2 : ℝ) 0 (by norm_num) U, Z V⟫_ℝ := by
    rw [sphereSobolevDualPairing_eq_tsum, inner_sphereSobolev 0]
    apply tsum_congr
    intro k
    simp only [sphereSobolevCoefficientL_inclusion,
      besselWeight_zero_order, one_pow, one_mul]
  change sphereSobolevDualPairing (1/2 : ℝ)
    (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num) U)
    (sphereSobolevInclusionL 0 (-(1/2 : ℝ)) (by norm_num) (Z V)) = _
  refine hZero.trans ?_
  have h := Z.inner_map_map
    (Z.symm (sphereSobolevInclusionL (3/2 : ℝ) 0 (by norm_num) U)) V
  rw [Z.apply_symm_apply] at h
  exact h

private lemma tsupport_subset_of_zero_off {E : Type*} [Zero E]
    (f : R3 → E) (K : Set R3) (hK : IsClosed K)
    (hZero : ∀ x ∉ K, f x = 0) : tsupport f ⊆ K := by
  change closure (Function.support f) ⊆ K
  apply closure_minimal ?_ hK
  intro x hx
  by_contra hNot
  change f x ≠ 0 at hx
  exact hx (hZero x hNot)


private lemma physicalL2Inclusion_half_postmap
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (v : SphereSobolev (1/2 : ℝ)) :
  physicalL2Inclusion hO hD ((sphereSobolevZeroEquiv hO hD).symm
    (sphereSobolevInclusionL (1/2 : ℝ) 0 (by norm_num) v)) =
  sphereSobolevInclusionL (1/2 : ℝ) (-(1/2 : ℝ)) (by norm_num) v := by
  have hCancel := congrArg (sphereSobolevInclusionL 0 (-(1/2 : ℝ)) (by norm_num))
    ((sphereSobolevZeroEquiv hO hD).apply_symm_apply
      (sphereSobolevInclusionL (1/2 : ℝ) 0 (by norm_num) v))
  have hTrans := congrArg
    (fun T : SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) => T v)
    (sphereSobolevInclusionL_trans (1/2 : ℝ) 0 (-(1/2 : ℝ)) (by norm_num) (by norm_num))
  exact hCancel.trans hTrans


section OriginalData
variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
  (hg : IsAdmissibleMetric g) (hcalc : FixedSobolevCalculus)
  (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
  (τ0 : UnitBallValueTrace)


end OriginalData
end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.MainPhysicalGraphBridge

#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.MainPhysicalGraphBridge.dualPairing_negative_half_physicalL2Inclusion
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.MainPhysicalGraphBridge.dualPairing_half_physicalL2Inclusion
