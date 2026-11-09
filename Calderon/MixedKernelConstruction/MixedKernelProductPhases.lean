import Calderon.MixedKernelConstruction.MixedKernelNativeProductAndBasis
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open Set Metric Filter
open MetricOperator MetricVolume ConnectionError
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Operator

/-- The exact native joint hypersurface test from the selected source criterion. -/
def ProductHessianStrictAt (g1 g2 : MatrixField) (x0 y0 : R3) (rho : R3 × R3 → ℝ) : Prop :=
  let ell : R3 × R3 →L[ℝ] ℝ := fderiv ℝ rho (x0,y0)
  let ell1 : R3 →L[ℝ] ℝ := ell.comp (ContinuousLinearMap.inl ℝ R3 R3)
  let ell2 : R3 →L[ℝ] ℝ := ell.comp (ContinuousLinearMap.inr ℝ R3 R3)
  let M1 : R3 →L[ℝ] R3 := MetricOperator.metricOperatorField g1 x0
  let M2 : R3 →L[ℝ] R3 := MetricOperator.metricOperatorField g2 y0
  let Gamma1 : R3 →L[ℝ] R3 →L[ℝ] R3 := ConnectionError.coordinateConnectionField
    (ConnectionError.inverseMetricField (MetricOperator.metricOperatorField g1))
    (MetricOperator.metricOperatorField g1) x0
  let Gamma2 : R3 →L[ℝ] R3 →L[ℝ] R3 := ConnectionError.coordinateConnectionField
    (ConnectionError.inverseMetricField (MetricOperator.metricOperatorField g2))
    (MetricOperator.metricOperatorField g2) y0
  let b1 : R3 := MetricOperator.matrixOperatorMap ((g1 x0)⁻¹)
    (WithLp.toLp 2 (fun i : Fin 3 => ell1 (coordinateVector i)))
  let b2 : R3 := MetricOperator.matrixOperatorMap ((g2 y0)⁻¹)
    (WithLp.toLp 2 (fun i : Fin 3 => ell2 (coordinateVector i)))
  let a1 : R3 := (⟪M1 b1,b1⟫_ℝ)⁻¹ • b1
  let a2 : R3 := (⟪M2 b2,b2⟫_ℝ)⁻¹ • b2
  let H : (R3 × R3) → (R3 × R3) → ℝ := fun X Y =>
    fderiv ℝ (fderiv ℝ rho) (x0,y0) X Y -
      ell (Gamma1 X.1 Y.1,Gamma2 X.2 Y.2)
  ell1 ≠ 0 ∧ ell2 ≠ 0 ∧
  (∀ v1 v2 : R3,
    ⟪M1 v1,a1⟫_ℝ = 0 → ⟪M1 v1,v1⟫_ℝ = ⟪M1 a1,a1⟫_ℝ →
    ⟪M2 v2,a2⟫_ℝ = 0 → ⟪M2 v2,v2⟫_ℝ = ⟪M2 a2,a2⟫_ℝ →
    0 < H (a1,-a2) (a1,-a2) + H (v1,v2) (v1,v2))


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
end
