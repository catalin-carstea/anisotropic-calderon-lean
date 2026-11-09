import Calderon.ActualReferenceGaugeNormalHalfCommutator
import Calderon.LocalSmoothSignedTaylorRemainder
import Calderon.CompactInverseDerivativeBounds

/-! Literal signed integral normal remainder; correct generally nonzero firstjet is subtracted. -/
set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError SphereHarmonic

variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3)
  (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
  (hg : IsAdmissibleMetric g)
  (hcalc : FixedSobolevCalculus) (hF : SphereFischerInner)
  (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)

local instance instCompleteSpaceGaugeNormalHalfRemainder : CompleteSpace (SphereSobolev (1/2 : ℝ)) := by
  letI : ∀ k : ℕ, CompleteSpace (harmonicSphereSubspace k) := instCompleteSpaceHarmonicSphereSubspace
  exact lp.completeSpace

local instance instCompleteSpaceGaugeNormalHalfRemainderEnd : CompleteSpace
    (SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ)) := by infer_instance

def referenceGaugeNormalHalfSecondRemainder (q : ℝ) (y : R3) (r : ℝ) :
    SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ) :=
  secondTaylorRemainder (fun t : ℝ => referenceGaugeNormalHalfCommutatorFamily
    g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0 (q,(y,t))) r

attribute [local irreducible] referenceGaugeNormalHalfSecondRemainder
  referenceGaugeNormalHalfCommutatorFamily referenceRadialEndpointInvertibleLocus
  referenceStrongDriftFamily referenceWeakDirichletEnergyFamily referenceNormalBoundaryMultiplierFamily
  sphereSobolevRadialDriftL sphereSobolevRadialDriftAdjointL referenceCenterDrift

lemma contDiffAt_referenceGaugeNormalHalfSecondRemainder_of_segment
    (q : ℝ) (y : R3) (r : ℝ)
    (hSegment : ∀ θ ∈ Icc (0 : ℝ) 1, (q,(y,θ*r)) ∈ referenceRadialEndpointInvertibleLocus
      g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (R3 × ℝ) => referenceGaugeNormalHalfSecondRemainder
      g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0 p.1 p.2.1 p.2.2) (q,(y,r)) := by
  let F : (ℝ × R3) × ℝ → SphereSobolev (1/2 : ℝ) →L[ℝ] SphereSobolev (1/2 : ℝ) := fun p =>
    referenceGaugeNormalHalfCommutatorFamily g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0
      (p.1.1,(p.1.2,p.2))
  let Ω : Set ((ℝ × R3) × ℝ) := {p | (p.1.1,(p.1.2,p.2)) ∈
    referenceRadialEndpointInvertibleLocus g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0}
  have hΩ : IsOpen Ω := (isOpen_referenceRadialEndpointInvertibleLocus
    g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0).preimage
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hF : ContDiffOn ℝ ∞ F Ω := by
    intro p hp
    have h := contDiffAt_referenceGaugeNormalHalfCommutatorFamily
      g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0 (p.1.1,(p.1.2,p.2)) hp
    exact (h.comp (f := fun z : (ℝ × R3) × ℝ => (z.1.1,(z.1.2,z.2))) p
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))).contDiffWithinAt
  have hR := contDiffAt_secondTaylorRemainder_joint_of_open_segment F Ω hΩ hF (q,y) r hSegment
  have hPerm : ContDiffAt ℝ ∞ (fun p : ℝ × (R3 × ℝ) => ((p.1,p.2.1),p.2.2)) (q,(y,r)) :=
    (contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
  simpa only [referenceGaugeNormalHalfSecondRemainder,Function.comp_def] using
    hR.comp (f := fun p : ℝ × (R3 × ℝ) => ((p.1,p.2.1),p.2.2)) (q,(y,r)) hPerm


lemma exists_reference_commonRadius_gaugeNormalHalfSecondRemainder_jets
    (hreg : FixedDirichletRegularity) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ ∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (closedBall y0 ρ ×ˢ Icc (-δ) δ),
        p ∈ referenceRadialEndpointInvertibleLocus
          g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 ∧
        ∀ k : ℕ, k ≤ N → ‖iteratedFDeriv ℝ k
          (fun z : ℝ × (R3 × ℝ) => referenceGaugeNormalHalfSecondRemainder
            g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0 z.1 z.2.1 z.2.2) p‖ ≤ M := by
  let Ω : Set (ℝ × (R3 × ℝ)) := referenceRadialEndpointInvertibleLocus
    g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0
  have hRadius : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧
      Icc (0 : ℝ) 1 ×ˢ (closedBall y0 ρ ×ˢ Icc (-δ) δ) ⊆ Ω :=
    exists_reference_commonRadius_subset_radialEndpointInvertibleLocus
      g L y0 Φ B ε C ρ H a w hData hcalc hF hO hD τ0 hreg
  obtain ⟨δ,hδ,hδρ,hRoom⟩ := hRadius
  let K : Set (ℝ × (R3 × ℝ)) := Icc (0 : ℝ) 1 ×ˢ (closedBall y0 ρ ×ˢ Icc (-δ) δ)
  let F := fun p : ℝ × (R3 × ℝ) => referenceGaugeNormalHalfSecondRemainder
    g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0 p.1 p.2.1 p.2.2
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall y0 ρ).prod isCompact_Icc)
  have hSmooth : ∀ p ∈ K, ContDiffAt ℝ ∞ F p := by
    intro p hp
    apply contDiffAt_referenceGaugeNormalHalfSecondRemainder_of_segment
      g L y0 Φ B ε C ρ H a w hData hg hcalc hF hO hD τ0 p.1 p.2.1 p.2.2
    intro θ hθ
    have ht : |θ| ≤ 1 := by rw [abs_of_nonneg hθ.1]; exact hθ.2
    have hr : |p.2.2| ≤ δ := abs_le.mpr hp.2.2
    have htr : |θ*p.2.2| ≤ δ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans (by simpa only [one_mul] using hr)
    exact hRoom ⟨hp.1,hp.2.1,abs_le.mp htr⟩
  refine ⟨δ,hδ,hδρ,?_⟩
  intro N
  obtain ⟨M,hM,hBound⟩ := exists_compact_iteratedFDeriv_bound F K hK hSmooth N
  exact ⟨M,hM,fun p hp => ⟨hRoom hp,fun k hk => hBound k hk p hp⟩⟩

end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap

#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.referenceGaugeNormalHalfSecondRemainder
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.contDiffAt_referenceGaugeNormalHalfSecondRemainder_of_segment
#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.exists_reference_commonRadius_gaugeNormalHalfSecondRemainder_jets
