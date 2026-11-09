import Calderon.ActualKnownSideHalfGaugeDensityIdentification
import Calderon.ReferencePhysicalPoissonDensity
set_option autoImplicit false
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology Gradient InnerProductSpace
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open EnergyBridge DirichletFamily DirichletFamily.DriftBootstrap SphereHarmonic
  ConnectionError MetricOperator MetricVolume ConformalDepth ReferenceWeightedApproximation
  ActualNormalizedSecondMetricDrift NativePolynomialBulkMoments

attribute [local irreducible] referencePhysicalHalfGaugeConormalDensity
  referencePhysicalHalfGaugeCollarForcing referencePhysicalGaugeCoefficientJets ordinaryPrincipalL
  sphereSobolevInclusionL sphereSobolevZeroEquiv sphereSobolevSingleL

theorem exists_original_global_native_density_knownSide_eq_fixedPoissonDensity
    (hcalc : FixedSobolevCalculus) (hreg : FixedDirichletRegularity) (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (S : KnownSideSourceData) (L lam delta Rstar bound separation : ℝ) (p : ℕ)
    (cover : NativeNormalCover S L)
    (K : ConstructedMixedKernel S L lam delta Rstar bound separation p cover)
    (hdelta : 0 < delta) (hRstar : 0 < Rstar)
    (hlam : 0 < lam) (hlamRoom : lam ≤ cover.dilationCeiling)
    (hRadius : ∀ y ∈ cylinder, referenceRadius delta Rstar p L y < cover.radiusCeiling)
 :
    ∃ Psi : R3 → SphereSobolev (3/2 : ℝ), ContDiff ℝ ∞ Psi ∧ HasCompactSupport Psi ∧
      (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers, ∀ u : SmoothData,
        (∀ z ∈ (ballOpens : Set R3), coordinateFluxDivergence
          (metricDivergenceFlux (fun x => S.g1 (lam • x)) u.1)
          (packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) z) = 0) →
        nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i) lam delta Rstar p Psi u y =
          nativeMixedKernelWronskianFlux S L (cover.packet i) lam K.kernel u.1
            y (referenceRadius delta Rstar p L y) y) ∧
      (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
        lam • y ∈ S.W → ∀ u : SmoothData,
        (∀ z ∈ (ballOpens : Set R3), coordinateFluxDivergence
          (metricDivergenceFlux (fun x => S.g1 (lam • x)) u.1)
          (packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) z) = 0) →
        nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i)
          lam delta Rstar p Psi u y = u.1 y) ∧
      (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
        lam • y ∈ S.W → Psi y = referencePhysicalPoissonDensity S.g1 S.g1_admissible L
          (cover.packet i).y0 (cover.packet i).Phi (cover.packet i).B
          (cover.packet i).epsGeo (cover.packet i).Cgeo (cover.packet i).rho
          (cover.packet i).H (cover.packet i).a (cover.packet i).w (cover.packet i).native_data
          hcalc hF hO hD τ0
          (lam,(y,referenceRadius delta Rstar p L y))) ∧
      ∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
        ∀ (V : Set R3), IsOpen V → ∀ u : SmoothData,
        packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) ''
          closedBall (0 : R3) 1 ⊆ V →
        (∀ x ∈ V, coordinateFluxDivergence (metricDivergenceFlux (fun z => S.g1 (lam • z)) u.1) x = 0) →
        ∃ Y : Set R3, IsOpen Y ∧ y ∈ Y ∧
          ContDiffOn ℝ ∞ (nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i)
            lam delta Rstar p Psi u) Y ∧
          ∀ z ∈ Y, normalizedSecondLaplacian S.g1 S.g2 L lam
            (nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i) lam delta Rstar p Psi u) z = 0 := by
  apply exists_original_global_native_density_knownSide_eq_halfGaugeConormalDensity
    hcalc hreg hF hO hD τ0 S L lam delta Rstar bound separation p cover K
    hdelta hRstar hlam hlamRoom hRadius unitBallSmoothCutoff parametrixCollarFactor unitBallSmoothCutoff.contDiff contDiff_parametrixCollarFactor unitBallSmoothCutoff.hasCompactSupport (1/4) (by norm_num) parametrixCollarFactor_zero_of_mem_ball parametrixBoundaryCutoff contDiff_parametrixBoundaryCutoff
  intro i y hy hyKnown v hV
  have hq : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.le,hlamRoom.trans cover.dilation_le_one⟩
  have hCenter : ‖y-(cover.packet i).y0‖ ≤ 4*(cover.packet i).rho := ((cover.packet i).centers_room y hy.2).1.le
  have hrpos := referenceRadius_pos delta Rstar p L y hdelta hRstar
  have hr : |referenceRadius delta Rstar p L y| ≤ 4*(cover.packet i).rho := by
    rw [abs_of_pos hrpos]
    exact ((hRadius y hy.1).trans (cover.radius_room i)).le
  exact referencePhysicalPoissonDensity_reproduces_native_harmonic_smooth
    S.g1 S.g1_admissible L (cover.packet i).y0 (cover.packet i).Phi (cover.packet i).B
    (cover.packet i).epsGeo (cover.packet i).Cgeo (cover.packet i).rho
    (cover.packet i).H (cover.packet i).a (cover.packet i).w (cover.packet i).native_data
    hcalc hF hO hD τ0 hreg lam hq y hCenter (referenceRadius delta Rstar p L y) hr v hV


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
