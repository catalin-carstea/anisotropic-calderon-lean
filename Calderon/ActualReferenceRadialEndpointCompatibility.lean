import Calderon.ActualReferenceLowerRadialEndpoint
import Calderon.NativeH2ConormalRadialConversion
import Calderon.ActualReferenceSharpBoundaryIdentity
import Calderon.ActualReferenceInvertibleConormalCompatibility
import Calderon.ActualReferenceSharpUpperTrace

set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff ENNReal Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge SphereHarmonic NativeCoefficientBoundaryMultiplier NativeHarmonicLiftCompletion
  NativeFullSharpHalfTrace NativeNegativeHalfSmoothMultiplier
  NativeBoundaryCoefficientFamilies NativeNormalCoefficientInverseFamily
lemma referenceNegativeHalfCoefficientMultiplier_eq_of_data_eq
    (hcalc : FixedSobolevCalculus) (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (F : SmoothCoefficientJets 2) (m : SmoothData)
    (hDataEq : coefficientSmoothData F = m)
    {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ x ∈ (ballOpens : Set R3), |m.1 x| ≤ M)
    (hg : ∀ x ∈ (ballOpens : Set R3), ‖gradient m.1 x‖ ≤ M) :
    nativeNegativeHalfCoefficientMulL hcalc hF hO hD τ0 F =
      nativeNegativeHalfSmoothMulL hF hO hD τ0 m hM hm hg := by
  subst m
  exact nativeNegativeHalfCoefficientMulL_eq_smoothMulL hcalc hF hO hD τ0 F hM hm hg

lemma nativeRadialInverse_expression_congr
    (A B : SphereSobolev (-(1/2 : ℝ)) →L[ℝ] SphereSobolev (-(1/2 : ℝ)))
    (T S : Fin 3 → SphereSobolev (-(1/2 : ℝ)) →L[ℝ] SphereSobolev (-(1/2 : ℝ)))
    (D : Fin 3 → SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ)))
    (hA : A = B) (hT : ∀ j, T j = S j)
    (b d : SphereSobolev (1/2 : ℝ)) (hb : b = d)
    (c e : SphereSobolev (-(1/2 : ℝ))) (hc : c = e) :
    A.inverse (c - ∑ j : Fin 3, T j (D j b)) =
      B.inverse (e - ∑ j : Fin 3, S j (D j d)) := by
  have hInv : A.inverse = B.inverse := congrArg
    (fun Q : SphereSobolev (-(1/2 : ℝ)) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) => Q.inverse) hA
  have hSum : (∑ j : Fin 3, T j (D j b)) = ∑ j : Fin 3, S j (D j d) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (congrArg
      (fun Q : SphereSobolev (-(1/2 : ℝ)) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) => Q (D j b))
      (hT j)).trans (congrArg (fun x : SphereSobolev (1/2 : ℝ) => S j (D j x)) hb)
  have hSub : c - ∑ j : Fin 3, T j (D j b) = e - ∑ j : Fin 3, S j (D j d) :=
    congrArg₂ (fun x y : SphereSobolev (-(1/2 : ℝ)) => x-y) hc hSum
  exact congrArg₂
    (fun Q : SphereSobolev (-(1/2 : ℝ)) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) =>
      fun v : SphereSobolev (-(1/2 : ℝ)) => Q v) hInv hSub


variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)

/-! The same actual retained coefficient `a`, with no parameter-dependent bound choices in the
maps. -/
lemma referenceConormalTraceFamily_joint_coefficient_eq
    (hcalc : FixedSobolevCalculus) (τ0 : UnitBallValueTrace) (p : ℝ × (R3 × ℝ)) :
    referenceConormalTraceFamily g L y0 Φ B ε C ρ H a w hData hcalc τ0 p.1 p.2 =
      ordinaryConormalTraceL hcalc τ0 (commonSupportMatrixFamily 2 a (jointReferenceStrongCoefficient_data g L y0 Φ B ε C ρ H a w hData).1 (closedBall (0 : R3) 3) (isCompact_closedBall _ _) (jointReferenceStrongCoefficient_data g L y0 Φ B ε C ρ H a w hData).2.2.2.1 p) := by
  rfl

lemma referenceLowerRadialEndpointFamily_apply
    (hcalc : FixedSobolevCalculus) (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (p : ℝ × (R3 × ℝ)) (b : SphereSobolev (1/2 : ℝ)) :
    referenceLowerRadialEndpointFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p b =
    (referenceNormalBoundaryMultiplierFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p).inverse
      (referenceWeakConormalEndpointFamily g L y0 Φ B ε C ρ H a w hData hcalc hF p b -
        ∑ j : Fin 3, referenceTangentBoundaryMultiplierFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 j p
          (sphereTangentialDerivativeL hF hO hD j b)) := by
  simp only [referenceLowerRadialEndpointFamily,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply]


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap

#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.referenceConormalTraceFamily_joint_coefficient_eq
