import Calderon.ActualFiniteHarmonicModelConnectionSymmetric

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ContDiff Topology
namespace OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
open SphereHarmonic SphereHilbertDecomposition SpectralCoreRegularity ActualReferenceDDSpectralTransport
  ActualNormalizedSphereRotation SmoothSphereRotationProjection ActualReferenceParallelRaising MovingFrameConnection
  BoundedAngularShift
variable (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)

lemma normalizedRotation_adjoint_eq_neg (i j : Fin 3) :
    ContinuousLinearMap.adjoint (normalizedRotation hO hD i j) = -normalizedRotation hO hD i j := by
  have hs (u v : SphereL2) :
      ⟪normalizedRotation hO hD i j u,v⟫_ℝ = -⟪u,normalizedRotation hO hD i j v⟫_ℝ := by
    rw [inner_sphereHarmonicDecomposition hO hD (normalizedRotation hO hD i j u) v,
      inner_sphereHarmonicDecomposition hO hD u (normalizedRotation hO hD i j v),← tsum_neg]
    apply tsum_congr
    intro k
    change ⟪sphereHarmonicCoordinate hO hD k (normalizedRotation hO hD i j u),
        sphereHarmonicCoordinate hO hD k v⟫_ℝ =
      -⟪sphereHarmonicCoordinate hO hD k u,
        sphereHarmonicCoordinate hO hD k (normalizedRotation hO hD i j v)⟫_ℝ
    rw [normalizedRotation_coordinate hO hD i j u k,
      normalizedRotation_coordinate hO hD i j v k]
    rw [_root_.real_inner_smul_left (F := harmonicSphereSubspace k)
      (harmonicSphereRotation k i j (sphereHarmonicCoordinate hO hD k u))
      (sphereHarmonicCoordinate hO hD k v) (inverseDegreeWeight k),
      _root_.real_inner_smul_right (F := harmonicSphereSubspace k)
      (sphereHarmonicCoordinate hO hD k u)
      (harmonicSphereRotation k i j (sphereHarmonicCoordinate hO hD k v)) (inverseDegreeWeight k)]
    simpa only [mul_neg] using
      congrArg (fun t : ℝ => inverseDegreeWeight k*t)
        (inner_harmonicSphereRotation_skew k i j
          (sphereHarmonicCoordinate hO hD k u) (sphereHarmonicCoordinate hO hD k v))
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.neg_apply,inner_neg_left]
  linarith only [hs u v]


end OAI.AnisotropicCalderon.ActualFiniteHarmonicModel
