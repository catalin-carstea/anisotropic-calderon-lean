import Calderon.ActualHighAdjointWeightedCorrectionPointwiseIdentity
import Calderon.ActualHighAdjointWeightedCorrectionOpenRoom
import Calderon.ActualRadiusThreeJetProfileRoom
import Calderon.ActualReferenceDDHigherLogFrameJets
import Calderon.LocalCoordinateWordEqOnTransport
import Calderon.RadiusSquaredFiveTermVectorCancellation
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Calderon.ActualReferenceSignedRemainderPivot
import Calderon.ActualMovingBoundaryTransposeIdentification
import Calderon.ActualHighMovingBoundaryFamily
import Calderon.ActualAdjointMovingBoundaryAction
import Calderon.ActualReferenceAdjointRadialEndpointConstruction
import Calderon.NativeOrderOneCoefficientMultiplier
import Calderon.JointRadialDerivativeLocalSmoothness
import Calderon.ActualJacobiNativeMultiplierProfileLocalSmoothness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Calderon.ActualNativeMovingLocalRemainderCompatibility

/-! The actual ordered pivot correction: local open products and direct
radial/coordinate/Jacobi pivots. -/
set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError SphereHarmonic NormalCoordinatesFrame SmoothMetricFrame MovingFrameConnection
  NativeCoefficientBoundaryMultiplier
  NativeThreeHalfCoefficientMultiplier NativeOrderOneCoefficientMultiplier
  ActualReferenceLocalCoordinateWordJets ActualReferenceDDHigherGeometryJets
  ActualReferenceDDHigherHCoframeJets ActualReferenceDDHigherLogFrameJets
  ConformalDepth RadiusProfile ActualHigherRadiusProfile ReferenceWeightedApproximation
local notation "Hi" => SphereSobolev (3/2 : ℝ)
local notation "Half" => SphereSobolev (1/2 : ℝ)
local notation "Neg" => SphereSobolev (-(1/2 : ℝ))
local instance actualPhysicalPivotHalfComplete : CompleteSpace Half := by
  letI : ∀ k : ℕ, CompleteSpace (harmonicSphereSubspace k) := instCompleteSpaceHarmonicSphereSubspace
  exact lp.completeSpace
local instance actualPhysicalPivotNegComplete : CompleteSpace Neg := by
  letI : ∀ k : ℕ, CompleteSpace (harmonicSphereSubspace k) := instCompleteSpaceHarmonicSphereSubspace
  exact lp.completeSpace

local instance actualPhysicalPivotHighIsBoundedSMul : IsBoundedSMul ℝ (Hi →L[ℝ] Half) :=
  @NormedSpace.toIsBoundedSMul ℝ (Hi →L[ℝ] Half) Real.normedField
    (ContinuousLinearMap.toSeminormedAddCommGroup (E := Hi) (F := Half) (σ₁₂ := RingHom.id ℝ))
    (ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (E := Hi) (F := Half) (σ₁₂ := RingHom.id ℝ))

local instance actualPhysicalPivotLowIsBoundedSMul : IsBoundedSMul ℝ (Half →L[ℝ] Neg) :=
  @NormedSpace.toIsBoundedSMul ℝ (Half →L[ℝ] Neg) Real.normedField
    (ContinuousLinearMap.toSeminormedAddCommGroup (E := Half) (F := Neg) (σ₁₂ := RingHom.id ℝ))
    (ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (E := Half) (F := Neg) (σ₁₂ := RingHom.id ℝ))

local instance actualPhysicalPivotHalfEndIsBoundedSMul : IsBoundedSMul ℝ (Half →L[ℝ] Half) :=
  @NormedSpace.toIsBoundedSMul ℝ (Half →L[ℝ] Half) Real.normedField
    (ContinuousLinearMap.toSeminormedAddCommGroup (E := Half) (F := Half) (σ₁₂ := RingHom.id ℝ))
    (ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (E := Half) (F := Half) (σ₁₂ := RingHom.id ℝ))

local instance actualPhysicalPivotNegEndIsBoundedSMul : IsBoundedSMul ℝ (Neg →L[ℝ] Neg) :=
  @NormedSpace.toIsBoundedSMul ℝ (Neg →L[ℝ] Neg) Real.normedField
    (ContinuousLinearMap.toSeminormedAddCommGroup (E := Neg) (F := Neg) (σ₁₂ := RingHom.id ℝ))
    (ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (E := Neg) (F := Neg) (σ₁₂ := RingHom.id ℝ))

def referenceAdjointMovingDifferenceQuotientPivotHigh
    (g : MatrixField) (L : ℝ) (y0 : R3)
    (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
    (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
    (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
    (hg : IsAdmissibleMetric g) (hcalc : FixedSobolevCalculus)
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (q : ℝ) (R : R3 → ℝ) (y : R3) (i : Fin 3) :
    SphereSobolev (3/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ) :=
  let r : ℝ := R y
  let S : SphereSobolev (3/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ) :=
    referenceSharpRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y r
  let D : SphereSobolev (3/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ) :=
    deriv (fun t : ℝ => referenceSharpRadialTraceFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,t))) 0
  let C0 : Fin 3 → SphereSobolev (3/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ) := fun j =>
    referenceHighCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,0)) j
  let M : Fin 3 → SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ) := fun j =>
    sphereSobolevLinearCoordinateMulL hF hO hD (1/2 : ℝ) (EuclideanSpace.single j 1)
  let N : Fin 3 → SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ) := fun j =>
    nativeHalfCoefficientMulL hcalc hF hO hD τ0
      (referenceJacobiBoundaryCoefficientFamily g hg L y0 Φ B ε C ρ H a w hData i j (q,(y,r)))
  let f : ℝ := referenceRadiusHorizontalLogDerivative g L q R y i
  (M i).comp S + (∑ j : Fin 3, (N j).comp (C0 j)) +
    r • (∑ j : Fin 3, (N j).comp ((M j).comp D)) +
    r^2 • (∑ j : Fin 3, (N j).comp ((M j).comp S)) + (r*f) • S

def referenceAdjointMovingDifferenceQuotientPivotLow
    (g : MatrixField) (L : ℝ) (y0 : R3)
    (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
    (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
    (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
    (hg : IsAdmissibleMetric g) (hcalc : FixedSobolevCalculus)
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (q : ℝ) (R : R3 → ℝ) (y : R3) (i : Fin 3) :
    SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) :=
  let r : ℝ := R y
  let S : SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) :=
    referenceLowerRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y r
  let D : SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) :=
    deriv (fun t : ℝ => referenceLowerRadialEndpointFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,t))) 0
  let C0 : Fin 3 → SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) := fun j =>
    referenceLowerCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,0)) j
  let M : Fin 3 → SphereSobolev (-(1/2 : ℝ)) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) := fun j =>
    sphereSobolevLinearCoordinateMulL hF hO hD (-(1/2 : ℝ)) (EuclideanSpace.single j 1)
  let N : Fin 3 → SphereSobolev (-(1/2 : ℝ)) →L[ℝ] SphereSobolev (-(1/2 : ℝ)) := fun j =>
    nativeNegativeHalfCoefficientMulL hcalc hF hO hD τ0
      (referenceJacobiBoundaryCoefficientFamily g hg L y0 Φ B ε C ρ H a w hData i j (q,(y,r)))
  let f : ℝ := referenceRadiusHorizontalLogDerivative g L q R y i
  (M i).comp S + (∑ j : Fin 3, (N j).comp (C0 j)) +
    r • (∑ j : Fin 3, (N j).comp ((M j).comp D)) +
    r^2 • (∑ j : Fin 3, (N j).comp ((M j).comp S)) + (r*f) • S

attribute [local irreducible] harmonicSphereSubspace referenceAdjointMovingDifferenceQuotientPivotHigh
  referenceAdjointMovingDifferenceQuotientPivotLow referenceSharpRadialTraceFamily
  referenceLowerRadialEndpointFamily referenceAdjointThreeHalfRadialFamily
  referenceAdjointHalfRadialFamily referenceSharpRadialTraceSecondRemainder
  referenceLowerRadialTraceSecondRemainder referenceRadialEndpointInvertibleLocus
  nativeHalfCoefficientMulL nativeNegativeHalfCoefficientMulL nativeThreeHalfCoefficientMulL
  referenceHighCoordinateBoundaryFamily referenceLowerCoordinateBoundaryFamily
  referenceHighAdjointCoordinateBoundaryFamily referenceLowerAdjointCoordinateBoundaryFamily
  referenceHighAdjointMovingDifferenceQuotient referenceLowerAdjointMovingDifferenceQuotient
  referenceJacobiBoundaryCoefficientFamily referenceJacobiBoundaryThreeHalfCoefficientFamily
  sphereSobolevLinearCoordinateMulL sphereSobolevInclusionL secondTaylorRemainder

lemma deriv_intertwining_clm_of_eventuallyEq
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : ℝ → X) (G : ℝ → Y) (P : X →L[ℝ] Z) (Q : Y →L[ℝ] Z) (r : ℝ)
    (hF : DifferentiableAt ℝ F r) (hG : DifferentiableAt ℝ G r)
    (hNear : (fun t : ℝ => P (F t)) =ᶠ[𝓝 r] (fun t : ℝ => Q (G t))) :
    P (deriv F r) = Q (deriv G r) := by
  have hP : HasDerivAt (fun t : ℝ => P (F t)) (P (deriv F r)) r :=
    P.hasFDerivAt.comp_hasDerivAt r hF.hasDerivAt
  have hQ : HasDerivAt (fun t : ℝ => Q (G t)) (Q (deriv G r)) r :=
    Q.hasFDerivAt.comp_hasDerivAt r hG.hasDerivAt
  exact hP.unique (hQ.congr_of_eventuallyEq hNear)

lemma referenceSharpRadialTraceFamily_deriv_zero_lower_compatibility
    (g : MatrixField) (L : ℝ) (y0 : R3)
    (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
    (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
    (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
    (hcalc : FixedSobolevCalculus) (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (q : ℝ) (y : R3)
    (h0 : (q,(y,0)) ∈ referenceRadialEndpointInvertibleLocus
      g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0) :
    (sphereSobolevInclusionL (1/2 : ℝ) (-(1/2 : ℝ)) (by norm_num)).comp
      (deriv (fun t : ℝ => referenceSharpRadialTraceFamily
        g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,t))) 0) =
      (deriv (fun t : ℝ => referenceLowerRadialEndpointFamily
        g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,t))) 0).comp
          (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num)) := by
  let I : Hi →L[ℝ] Half := sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num)
  let J : Half →L[ℝ] Neg := sphereSobolevInclusionL (1/2 : ℝ) (-(1/2 : ℝ)) (by norm_num)
  let p0 : ℝ × (R3 × ℝ) := (q,(y,0))
  let Ω := referenceRadialEndpointInvertibleLocus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0
  let Dh : ℝ → Hi →L[ℝ] Half := fun t => referenceSharpRadialTraceFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,t))
  let Dl : ℝ → Half →L[ℝ] Neg := fun t => referenceLowerRadialEndpointFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,t))
  have h0P := h0
  change p0 ∈ Ω at h0P
  unfold Ω referenceRadialEndpointInvertibleLocus at h0P
  have hΩ : IsOpen Ω := isOpen_referenceRadialEndpointInvertibleLocus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0
  have hSlice : Continuous (fun t : ℝ => (q,(y,t))) := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, (q,(y,t)) ∈ Ω :=
    hSlice.continuousAt.preimage_mem_nhds (hΩ.mem_nhds h0)
  have hDh : DifferentiableAt ℝ Dh 0 :=
    ((contDiffAt_referenceSharpRadialTraceFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p0 h0P.1).comp 0
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
  have hDl : DifferentiableAt ℝ Dl 0 :=
    ((contDiffAt_referenceLowerRadialEndpointFamily_of_isInvertible g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p0 h0P.2.2 h0P.2.1).comp 0
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
  have hCompatNear : (fun t : ℝ => J.comp (Dh t)) =ᶠ[𝓝 0] (fun t => (Dl t).comp I) := by
    filter_upwards [hNear] with t ht
    have hRaw := referenceSharpRadialTraceFamily_lower_compatibility_on_locus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,t)) ht
    change J.comp (Dh t) = (Dl t).comp I at hRaw
    exact hRaw
  have hDerivativeCompatRaw := deriv_intertwining_clm_of_eventuallyEq
    Dh Dl (ContinuousLinearMap.compL ℝ Hi Half Neg J)
    ((ContinuousLinearMap.compL ℝ Hi Half Neg).flip I) 0 hDh hDl hCompatNear
  have hDerivativeCompat : J.comp (deriv Dh 0) = (deriv Dl 0).comp I := by
    simpa only [ContinuousLinearMap.compL_apply,ContinuousLinearMap.flip_apply] using hDerivativeCompatRaw
  change J.comp (deriv Dh 0) = (deriv Dl 0).comp I
  exact hDerivativeCompat

lemma referenceAdjointMovingDifferenceQuotientPivot_inclusion
    (g : MatrixField) (L : ℝ) (y0 : R3)
    (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
    (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
    (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
    (hg : IsAdmissibleMetric g) (hcalc : FixedSobolevCalculus)
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (hreg : FixedDirichletRegularity)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
    (R : R3 → ℝ) (hR : ContDiff ℝ ∞ R)
    (y : R3) (hy : ‖y-y0‖ ≤ ρ) (hr : R y ≠ 0)
    (hInv : ∀ ξ : UnitSphere,
      (referenceFramedNormalizedJacobian g L Φ (q,((y,R y),ξ.val))).IsInvertible)
    (hSegment : ∀ θ ∈ Icc (0 : ℝ) 1, (q,(y,θ*R y)) ∈
      referenceRadialEndpointInvertibleLocus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0)
    (i : Fin 3) :
    (sphereSobolevInclusionL (1/2 : ℝ) (-(1/2 : ℝ)) (by norm_num)).comp
      (referenceAdjointMovingDifferenceQuotientPivotHigh g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0 q R y i) =
    (referenceAdjointMovingDifferenceQuotientPivotLow g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0 q R y i).comp
      (sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num)) := by
  let I : Hi →L[ℝ] Half := sphereSobolevInclusionL (3/2 : ℝ) (1/2 : ℝ) (by norm_num)
  let J : Half →L[ℝ] Neg := sphereSobolevInclusionL (1/2 : ℝ) (-(1/2 : ℝ)) (by norm_num)
  let p0 : ℝ × (R3 × ℝ) := (q,(y,0))
  let pR : ℝ × (R3 × ℝ) := (q,(y,R y))
  let Ω := referenceRadialEndpointInvertibleLocus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0
  let Dh : ℝ → Hi →L[ℝ] Half := fun t => referenceSharpRadialTraceFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,t))
  let Dl : ℝ → Half →L[ℝ] Neg := fun t => referenceLowerRadialEndpointFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,t))
  have h0 : p0 ∈ Ω := by simpa only [p0,zero_mul] using hSegment 0 ⟨le_rfl,zero_le_one⟩
  have h0P := h0
  unfold Ω referenceRadialEndpointInvertibleLocus at h0P
  have hDerivativeCompatRaw := referenceSharpRadialTraceFamily_deriv_zero_lower_compatibility
    g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y h0
  have hDerivativeCompat : J.comp (deriv Dh 0) = (deriv Dl 0).comp I := by
    change J.comp (deriv Dh 0) = (deriv Dl 0).comp I at hDerivativeCompatRaw
    exact hDerivativeCompatRaw
  have hS : J.comp (referenceSharpRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y (R y)) =
      (referenceLowerRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y (R y)).comp I :=
    referenceSharpRadialTraceSecondRemainder_lower_compatibility g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y (R y) hSegment
  have hC (j : Fin 3) : J.comp (referenceHighCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p0 j) =
      (referenceLowerCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p0 j).comp I :=
    referenceCoordinateBoundaryFamily_high_lower_compatibility g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p0 j h0P.2.2 h0P.1 h0P.2.1
  let Mh : Fin 3 → Half →L[ℝ] Half := fun j => sphereSobolevLinearCoordinateMulL hF hO hD (1/2 : ℝ) (EuclideanSpace.single j 1)
  let Ml : Fin 3 → Neg →L[ℝ] Neg := fun j => sphereSobolevLinearCoordinateMulL hF hO hD (-(1/2 : ℝ)) (EuclideanSpace.single j 1)
  let Nh : Fin 3 → Half →L[ℝ] Half := fun j => nativeHalfCoefficientMulL hcalc hF hO hD τ0
    (referenceJacobiBoundaryCoefficientFamily g hg L y0 Φ B ε C ρ H a w hData i j pR)
  let Nl : Fin 3 → Neg →L[ℝ] Neg := fun j => nativeNegativeHalfCoefficientMulL hcalc hF hO hD τ0
    (referenceJacobiBoundaryCoefficientFamily g hg L y0 Φ B ε C ρ H a w hData i j pR)
  have hM (j : Fin 3) (v : Half) : J (Mh j v) = Ml j (J v) :=
    sphereSobolevInclusionL_linearCoordinateMul hF hO hD (1/2 : ℝ) (-(1/2 : ℝ)) (by norm_num) (EuclideanSpace.single j 1) v
  have hN (j : Fin 3) (v : Half) : J (Nh j v) = Nl j (J v) :=
    congrArg (fun A : Half →L[ℝ] Neg => A v)
      (nativeCoefficientMulL_half_negative_compatibility hcalc hF hO hD τ0
        (referenceJacobiBoundaryCoefficientFamily g hg L y0 Φ B ε C ρ H a w hData i j pR))
  have hSv (v : Hi) : J (referenceSharpRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y (R y) v) =
      referenceLowerRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y (R y) (I v) :=
    congrArg (fun A : Hi →L[ℝ] Neg => A v) hS
  have hDv (v : Hi) : J (deriv Dh 0 v) = deriv Dl 0 (I v) :=
    congrArg (fun A : Hi →L[ℝ] Neg => A v) hDerivativeCompat
  have hCv (j : Fin 3) (v : Hi) : J (referenceHighCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p0 j v) =
      referenceLowerCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p0 j (I v) :=
    congrArg (fun A : Hi →L[ℝ] Neg => A v) (hC j)
  apply ContinuousLinearMap.ext
  intro u
  simp only [referenceAdjointMovingDifferenceQuotientPivotHigh,
    referenceAdjointMovingDifferenceQuotientPivotLow,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    map_add,map_sum,map_smul]
  change J (Mh i (referenceSharpRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y (R y) u)) +
      (∑ j : Fin 3, J (Nh j (referenceHighCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 p0 j u))) +
      R y • (∑ j : Fin 3, J (Nh j (Mh j (deriv Dh 0 u)))) +
      (R y)^2 • (∑ j : Fin 3, J (Nh j (Mh j (referenceSharpRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y (R y) u)))) +
      (R y * referenceRadiusHorizontalLogDerivative g L q R y i) • J (referenceSharpRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q y (R y) u) = _
  simp only [hM,hN,hSv,hDv,hCv]
  rfl



lemma contDiffOn_referenceAdjointMovingDifferenceQuotientPivot
    (g : MatrixField) (L : ℝ) (y0 : R3)
    (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
    (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
    (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
    (hg : IsAdmissibleMetric g) (hcalc : FixedSobolevCalculus)
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (hreg : FixedDirichletRegularity) (q : ℝ)
    (R : R3 → ℝ) (hR : ContDiff ℝ ∞ R) :
    let Ω : Set (ℝ × (R3 × ℝ)) := referenceRadialEndpointInvertibleLocus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0
    let U : Set R3 := {y | R y ≠ 0 ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, (q,(y,θ*R y)) ∈ Ω) ∧
      (∀ ξ : UnitSphere,
        (referenceFramedNormalizedJacobian g L Φ (q,((y,R y),ξ.val))).IsInvertible)}
    ∀ i : Fin 3,
      ContDiffOn ℝ ∞ (fun y : R3 => referenceAdjointMovingDifferenceQuotientPivotHigh g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0 q R y i) U ∧
      ContDiffOn ℝ ∞ (fun y : R3 => referenceAdjointMovingDifferenceQuotientPivotLow g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0 q R y i) U := by
  intro Ω U i
  have hΩ : IsOpen Ω := isOpen_referenceRadialEndpointInvertibleLocus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0
  let χ : R3 → ℝ × (R3 × ℝ) := fun x => (q,(x,R x))
  let χ0 : R3 → ℝ × (R3 × ℝ) := fun x => (q,(x,0))
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.prodMk (contDiff_id.prodMk hR)
  have hχ0 : ContDiff ℝ ∞ χ0 := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hDh : ContDiffOn ℝ ∞
      (fun z : ℝ × (R3 × ℝ) => deriv (fun t : ℝ => referenceSharpRadialTraceFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (z.1,(z.2.1,t))) z.2.2) Ω :=
    contDiffOn_deriv_joint_radialSlice
      (fun z => referenceSharpRadialTraceFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 z) Ω hΩ
      (contDiffOn_referenceSharpRadialTraceFamily_invertibleLocus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0)
  have hDl : ContDiffOn ℝ ∞
      (fun z : ℝ × (R3 × ℝ) => deriv (fun t : ℝ => referenceLowerRadialEndpointFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (z.1,(z.2.1,t))) z.2.2) Ω :=
    contDiffOn_deriv_joint_radialSlice
      (fun z => referenceLowerRadialEndpointFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 z) Ω hΩ
      (contDiffOn_referenceLowerRadialEndpointFamily_invertibleLocus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0)
  constructor
  · intro y hy
    have h0 : (q,(y,0)) ∈ Ω := by
      simpa only [zero_mul] using hy.2.1 0 ⟨le_rfl,zero_le_one⟩
    have h0Fields := h0
    unfold Ω referenceRadialEndpointInvertibleLocus at h0Fields
    have hS : ContDiffAt ℝ ∞ (fun x : R3 => referenceSharpRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q x (R x)) y :=
      ContDiffAt.fun_comp (f := χ)
        (g := fun z : ℝ × (R3 × ℝ) => referenceSharpRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 z.1 z.2.1 z.2.2) y
        ((contDiffAt_referencePairedRadialSecondRemainder_high_input_families_of_segment
          g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 hreg q y (R y) hy.2.1).1) hχ.contDiffAt
    have hC (j : Fin 3) : ContDiffAt ℝ ∞ (fun x : R3 => referenceHighCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(x,0)) j) y :=
      ContDiffAt.fun_comp (f := χ0)
        (g := fun z : ℝ × (R3 × ℝ) => referenceHighCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 z j) y
        (contDiffAt_referenceHighCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,0)) j h0Fields.1) hχ0.contDiffAt
    have hDerivative : ContDiffAt ℝ ∞
        (fun x : R3 => deriv (fun t : ℝ => referenceSharpRadialTraceFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(x,t))) 0) y :=
      ContDiffAt.fun_comp (f := χ0)
        (g := fun z : ℝ × (R3 × ℝ) => deriv
          (fun t : ℝ => referenceSharpRadialTraceFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (z.1,(z.2.1,t))) z.2.2) y
        (hDh.contDiffAt (hΩ.mem_nhds h0)) hχ0.contDiffAt
    have hN (j : Fin 3) : ContDiffAt ℝ ∞
        (fun x : R3 => nativeHalfCoefficientMulL hcalc hF hO hD τ0
          (referenceJacobiBoundaryCoefficientFamily g hg L y0 Φ B ε C ρ H a w hData i j (q,(x,R x)))) y :=
      ContDiffAt.fun_comp (f := χ)
        (g := fun z : ℝ × (R3 × ℝ) => nativeHalfCoefficientMulL hcalc hF hO hD τ0
          (referenceJacobiBoundaryCoefficientFamily g hg L y0 Φ B ε C ρ H a w hData i j z)) y
        (contDiffAt_nativeHalf_referenceJacobiBoundaryCoefficientFamily
          g hg L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 i j (q,(y,R y)) hy.2.2) hχ.contDiffAt
    have hf : ContDiffAt ℝ ∞ (fun x : R3 => referenceRadiusHorizontalLogDerivative g L q R x i) y :=
      (contDiffAt_referenceRadiusHorizontalLogDerivative g L hg R (q,y) i hR.contDiffAt hy.1).comp y
        (contDiffAt_const.prodMk contDiffAt_id)
    have hM (j : Fin 3) : ContDiffAt ℝ ∞
        (fun _ : R3 => sphereSobolevLinearCoordinateMulL hF hO hD (1/2 : ℝ) (EuclideanSpace.single j 1)) y := contDiffAt_const
    have hFirst := (hM i).clm_comp hS
    have hSecond := ContDiffAt.sum (s := Finset.univ) (fun j _ => (hN j).clm_comp (hC j))
    have hThird := hR.contDiffAt.smul
      (ContDiffAt.sum (s := Finset.univ) (fun j _ => (hN j).clm_comp ((hM j).clm_comp hDerivative)))
    have hFourth := (hR.contDiffAt.pow 2).smul
      (ContDiffAt.sum (s := Finset.univ) (fun j _ => (hN j).clm_comp ((hM j).clm_comp hS)))
    have hFifth := (hR.contDiffAt.mul hf).smul hS
    exact (by
      simpa only [referenceAdjointMovingDifferenceQuotientPivotHigh,Pi.smul_apply',Function.comp_apply] using
        ((((hFirst.add hSecond).add hThird).add hFourth).add hFifth).contDiffWithinAt)
  · intro y hy
    have h0 : (q,(y,0)) ∈ Ω := by
      simpa only [zero_mul] using hy.2.1 0 ⟨le_rfl,zero_le_one⟩
    have h0Fields := h0
    unfold Ω referenceRadialEndpointInvertibleLocus at h0Fields
    have hS : ContDiffAt ℝ ∞ (fun x : R3 => referenceLowerRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 q x (R x)) y :=
      ContDiffAt.fun_comp (f := χ)
        (g := fun z : ℝ × (R3 × ℝ) => referenceLowerRadialTraceSecondRemainder g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 z.1 z.2.1 z.2.2) y
        ((contDiffAt_referencePairedRadialSecondRemainder_low_input_families_of_segment
          g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 hreg q y (R y) hy.2.1).1) hχ.contDiffAt
    have hC (j : Fin 3) : ContDiffAt ℝ ∞ (fun x : R3 => referenceLowerCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(x,0)) j) y :=
      ContDiffAt.fun_comp (f := χ0)
        (g := fun z : ℝ × (R3 × ℝ) => referenceLowerCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 z j) y
        (contDiffAt_referenceLowerCoordinateBoundaryFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(y,0)) j h0Fields.2.2 h0Fields.2.1) hχ0.contDiffAt
    have hDerivative : ContDiffAt ℝ ∞
        (fun x : R3 => deriv (fun t : ℝ => referenceLowerRadialEndpointFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (q,(x,t))) 0) y :=
      ContDiffAt.fun_comp (f := χ0)
        (g := fun z : ℝ × (R3 × ℝ) => deriv
          (fun t : ℝ => referenceLowerRadialEndpointFamily g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 (z.1,(z.2.1,t))) z.2.2) y
        (hDl.contDiffAt (hΩ.mem_nhds h0)) hχ0.contDiffAt
    have hN (j : Fin 3) : ContDiffAt ℝ ∞
        (fun x : R3 => nativeNegativeHalfCoefficientMulL hcalc hF hO hD τ0
          (referenceJacobiBoundaryCoefficientFamily g hg L y0 Φ B ε C ρ H a w hData i j (q,(x,R x)))) y :=
      ContDiffAt.fun_comp (f := χ)
        (g := fun z : ℝ × (R3 × ℝ) => nativeNegativeHalfCoefficientMulL hcalc hF hO hD τ0
          (referenceJacobiBoundaryCoefficientFamily g hg L y0 Φ B ε C ρ H a w hData i j z)) y
        (contDiffAt_nativeNegativeHalf_referenceJacobiBoundaryCoefficientFamily
          g hg L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 i j (q,(y,R y)) hy.2.2) hχ.contDiffAt
    have hf : ContDiffAt ℝ ∞ (fun x : R3 => referenceRadiusHorizontalLogDerivative g L q R x i) y :=
      (contDiffAt_referenceRadiusHorizontalLogDerivative g L hg R (q,y) i hR.contDiffAt hy.1).comp y
        (contDiffAt_const.prodMk contDiffAt_id)
    have hM (j : Fin 3) : ContDiffAt ℝ ∞
        (fun _ : R3 => sphereSobolevLinearCoordinateMulL hF hO hD (-(1/2 : ℝ)) (EuclideanSpace.single j 1)) y := contDiffAt_const
    have hFirst := (hM i).clm_comp hS
    have hSecond := ContDiffAt.sum (s := Finset.univ) (fun j _ => (hN j).clm_comp (hC j))
    have hThird := hR.contDiffAt.smul
      (ContDiffAt.sum (s := Finset.univ) (fun j _ => (hN j).clm_comp ((hM j).clm_comp hDerivative)))
    have hFourth := (hR.contDiffAt.pow 2).smul
      (ContDiffAt.sum (s := Finset.univ) (fun j _ => (hN j).clm_comp ((hM j).clm_comp hS)))
    have hFifth := (hR.contDiffAt.mul hf).smul hS
    exact (by
      simpa only [referenceAdjointMovingDifferenceQuotientPivotLow,Pi.smul_apply',Function.comp_apply] using
        ((((hFirst.add hSecond).add hThird).add hFourth).add hFifth).contDiffWithinAt)





end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap

#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.referenceAdjointMovingDifferenceQuotientPivotHigh
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.referenceAdjointMovingDifferenceQuotientPivotLow
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.referenceAdjointMovingDifferenceQuotientPivot_inclusion
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.contDiffOn_referenceAdjointMovingDifferenceQuotientPivot
