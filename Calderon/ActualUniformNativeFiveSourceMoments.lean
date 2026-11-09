import Calderon.FiniteCoverSourceTaylorBounds
import Calderon.ActualGlobalNativeDensityNormalizedSourceMoment
import Calderon.ActualSourceFreeKnownSideRestriction

noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology Distributions Gradient InnerProductSpace Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open EnergyBridge DirichletFamily ExteriorSource Literature ConnectionError MetricVolume MetricOperator
  ConformalDepth NormalizedPrincipalMetric NormalizedPrincipalMetricSmooth
  ReferenceWeightedApproximation SphereHarmonic DirichletFamily.DriftBootstrap
  ActualScalarPrincipalAdjoint ActualNormalizedSecondMetricDrift
  ExteriorSource.MetricCompatibleSourceJetAlgebra

theorem exists_native_five_source_moments_of_cover_taylor
    (hcalc : FixedSobolevCalculus) (hreg : FixedDirichletRegularity) (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (τ0 : UnitBallValueTrace)
    (hKernel : UnitBallValueTraceKernel τ0)
    (S : KnownSideSourceData)
    (hFree : ∀ x ∈ S.coordinateRoom,
      S.Xi1 x ∉ closure (fixedExteriorSourceOpens : Set R3) ∧
      S.Xi2 x ∉ closure (fixedExteriorSourceOpens : Set R3))
    (hMatch : ∀ s : 𝓓(fixedExteriorSourceOpens, ℝ), ∀ x ∈ S.W,
      radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original1 S.original1_admissible s (S.Xi1 x) =
      radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original2 S.original2_admissible s (S.Xi2 x))
    (s : Fin 5 → 𝓓(fixedExteriorSourceOpens, ℝ))
    (R1 R2 : Fin 5 → (R3 × ℝ) → ℝ)
    (L : ℝ) (cover : NativeNormalCover S L)
    (hCover :
        ∃ (eta C : ℝ) (U : Set (ℝ × R3)),
          0 < eta ∧ eta ≤ cover.dilationCeiling ∧ 1 ≤ C ∧ IsOpen U ∧
          Icc (-eta) eta ×ˢ cylinder ⊆ U ∧
          (∀ k : Fin 5, ∀ t ∈ U, t.1 ≠ 0 →
            R1 k (t.2,t.1) = (t.1^2)⁻¹ * radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original1 S.original1_admissible (s k) (S.Xi1 (t.1 • t.2))) ∧
          (∀ k : Fin 5, ∀ t ∈ U, t.1 ≠ 0 →
            R2 k (t.2,t.1) = (t.1^2)⁻¹ * radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original2 S.original2_admissible (s k) (S.Xi2 (t.1 • t.2))) ∧
          (∀ k : Fin 5, ∀ i : Fin cover.count, ∀ lam ∈ Icc (0 : ℝ) eta,
            ∀ y ∈ cylinder ∩ (cover.packet i).centers,
            ∀ r ∈ Icc (0 : ℝ) cover.radiusCeiling, ∀ z ∈ closedBall (0 : R3) 1,
              (∀ a ∈ Icc (0 : ℝ) 1,
                (lam, y+a • (packetEndpoint S L (cover.packet i) lam y r z-y)) ∈ U) ∧
              (lam,packetEndpoint S L (cover.packet i) lam y r z) ∈ U ∧
              |R1 k (packetEndpoint S L (cover.packet i) lam y r z,lam) - R1 k (y,lam) -
                fderiv ℝ (fun x : R3 => R1 k (x,lam)) y
                  (packetEndpoint S L (cover.packet i) lam y r z-y)| ≤ C*r^2)) :
        ∃ eta C : ℝ, 0 < eta ∧ eta ≤ cover.dilationCeiling ∧ 1 ≤ C ∧
        ∀ (lam delta Rstar bound separation : ℝ) (p : ℕ)
          (K : ConstructedMixedKernel S L lam delta Rstar bound separation p cover),
          0 < delta → 0 < Rstar → 0 < lam → lam ≤ eta →
          (∀ y ∈ cylinder, referenceRadius delta Rstar p L y < cover.radiusCeiling) →
    ∃ Psi : R3 → SphereSobolev (3/2 : ℝ),
      (
        ContDiff ℝ ∞ Psi ∧ HasCompactSupport Psi ∧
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
        ∀ (V : Set R3), IsOpen V → ∀ u : SmoothData,
        packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) ''
          closedBall (0 : R3) 1 ⊆ V →
        (∀ x ∈ V, coordinateFluxDivergence (metricDivergenceFlux (fun z => S.g1 (lam • z)) u.1) x = 0) →
        ∃ Y : Set R3, IsOpen Y ∧ y ∈ Y ∧
          ContDiffOn ℝ ∞ (nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i)
            lam delta Rstar p Psi u) Y ∧
          ∀ z ∈ Y, normalizedSecondLaplacian S.g1 S.g2 L lam
            (nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i) lam delta Rstar p Psi u) z = 0 ) ∧
      (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
        referencePhysicalDensityOperator S.g1 L (cover.packet i).y0 (cover.packet i).Phi
          (cover.packet i).B (cover.packet i).epsGeo (cover.packet i).Cgeo (cover.packet i).rho
          (cover.packet i).H (cover.packet i).a (cover.packet i).w (cover.packet i).native_data
          S.g1_admissible hcalc hF hO hD τ0 S.g2 lam
          (referenceRadius delta Rstar p L) Psi y = 0 ) ∧
      (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
        nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i)
          lam delta Rstar p Psi (⟨fun _ => (1 : ℝ),contDiff_const⟩ : SmoothData) y = 1 ) ∧
      (∀ V : Set R3, IsOpen V → ∀ u : SmoothData,
        (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
          packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) ''
            closedBall (0 : R3) 1 ⊆ V) →
        (∀ x ∈ V, coordinateFluxDivergence
          (metricDivergenceFlux (fun z => S.g1 (lam • z)) u.1) x = 0) →
        ∀ v : SmoothData,
        (∀ y ∈ interior cylinder, coordinateFluxDivergence
          (metricDivergenceFlux (fun z => S.g2 (lam • z)) v.1) y = 0) →
        (∀ y ∈ cylinder, lam • y ∈ S.W → u.1 y = v.1 y) →
        ∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
          nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i)
            lam delta Rstar p Psi u y = v.1 y) ∧
      (∀ k : Fin 3, ∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
        nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i)
          lam delta Rstar p Psi
          (⟨fun z : R3 => z k, (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff⟩ : SmoothData) y = y k) ∧
      (∀ s : 𝓓(fixedExteriorSourceOpens, ℝ),
        (∀ y ∈ cylinder, S.Xi1 (lam • y) ∉ tsupport s) →
        (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
          ∀ z ∈ closedBall (0 : R3) 1, S.Xi1 (lam • packetEndpoint S L (cover.packet i)
            lam y (referenceRadius delta Rstar p L y) z) ∉ tsupport s) →
        (∀ y ∈ cylinder, S.Xi2 (lam • y) ∉ tsupport s) →
        (∀ y ∈ cylinder, lam • y ∈ S.W →
          radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original1 S.original1_admissible s
            (S.Xi1 (lam • y)) =
          radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original2 S.original2_admissible s
            (S.Xi2 (lam • y))) →
        ∃ u v : SmoothData, HasCompactSupport u.1 ∧ HasCompactSupport v.1 ∧
          (∀ y ∈ cylinder, u.1 =ᶠ[𝓝 y] (fun x => radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original1 S.original1_admissible s (S.Xi1 (lam • x)))) ∧
          (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
            ∀ z ∈ closedBall (0 : R3) 1,
            u.1 =ᶠ[𝓝 (packetEndpoint S L (cover.packet i) lam y
              (referenceRadius delta Rstar p L y) z)] (fun x => radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original1 S.original1_admissible s (S.Xi1 (lam • x)))) ∧
          (∀ y ∈ cylinder, v.1 =ᶠ[𝓝 y] (fun x => radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original2 S.original2_admissible s (S.Xi2 (lam • x)))) ∧
          ∃ V : Set R3, IsOpen V ∧
            (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
              packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) ''
                closedBall (0 : R3) 1 ⊆ V) ∧
            (∀ x ∈ V, coordinateFluxDivergence
              (metricDivergenceFlux (fun z => S.g1 (lam • z)) u.1) x = 0) ∧
            ∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
              nativeMixedKernelDensityFunctional hO hD τ0 S L (cover.packet i)
                lam delta Rstar p Psi u y =
              radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original2 S.original2_admissible s
                (S.Xi2 (lam • y))) ∧
      ∀ s : 𝓓(fixedExteriorSourceOpens, ℝ),
        (∀ y ∈ cylinder, S.Xi1 (lam • y) ∉ tsupport s) →
        (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
          ∀ z ∈ closedBall (0 : R3) 1, S.Xi1 (lam • packetEndpoint S L (cover.packet i)
            lam y (referenceRadius delta Rstar p L y) z) ∉ tsupport s) →
        (∀ y ∈ cylinder, S.Xi2 (lam • y) ∉ tsupport s) →
        (∀ y ∈ cylinder, lam • y ∈ S.W →
          radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original1 S.original1_admissible s
            (S.Xi1 (lam • y)) =
          radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original2 S.original2_admissible s
            (S.Xi2 (lam • y))) →
        ∀ (R1 R2 : R3 → ℝ) (O : Set R3), IsOpen O → cylinder ⊆ O →
        (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
          ∀ z ∈ closedBall (0 : R3) 1,
            packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) z ∈ O) →
        (∀ x ∈ O, R1 x = (lam^2)⁻¹ * radiusTwoSmoothSourceResponse S.hreg S.hcalc
          S.original1 S.original1_admissible s (S.Xi1 (lam • x))) →
        (∀ y ∈ cylinder, R2 y = (lam^2)⁻¹ * radiusTwoSmoothSourceResponse S.hreg S.hcalc
          S.original2 S.original2_admissible s (S.Xi2 (lam • y))) →
        ∀ C : ℝ, 0 ≤ C →
        (∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
          ∀ z : UnitSphere,
            |R1 (packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) z.val) -
              R1 y - fderiv ℝ R1 y
                (packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) z.val-y)| ≤
              C * (referenceRadius delta Rstar p L y)^2) →
        ∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
          |R2 y-R1 y| ≤ C * (referenceRadius delta Rstar p L y)^2 *
            ‖(sphereSobolevZeroEquiv hO hD).symm
              (sphereSobolevInclusionL (3/2 : ℝ) 0 (by norm_num) (Psi y))‖
      ) ∧
      ∀ k : Fin 5, ∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
        |R2 k (y,lam) - R1 k (y,lam)| ≤
          C * (referenceRadius delta Rstar p L y)^2 *
            ‖(sphereSobolevZeroEquiv hO hD).symm
              (sphereSobolevInclusionL (3/2 : ℝ) 0 (by norm_num) (Psi y))‖ := by
  obtain ⟨eta, C, U, hEta, hEtaCover, hC1, hU, hStrip, hNorm1, hNorm2, hTaylor⟩ :=
    hCover
  refine ⟨eta, C, hEta, hEtaCover, hC1, ?_⟩
  intro lam delta Rstar bound separation p K hdelta hRstar hlam hlamEta hRadius
  have hlamRoom : lam ≤ cover.dilationCeiling := hlamEta.trans hEtaCover
  have hLamCover : lam ∈ Icc (0 : ℝ) cover.dilationCeiling := ⟨hlam.le, hlamRoom⟩
  have hLamPositive : lam ∈ Icc (0 : ℝ) eta := ⟨hlam.le, hlamEta⟩
  have hLamSigned : lam ∈ Icc (-eta) eta :=
    ⟨(neg_nonpos.mpr hEta.le).trans hlam.le, hlamEta⟩
  have hC : 0 ≤ C := zero_le_one.trans hC1
  have hRadiusClosed (y : R3) (hy : y ∈ cylinder) :
      referenceRadius delta Rstar p L y ∈ Icc (0 : ℝ) cover.radiusCeiling :=
    ⟨(referenceRadius_pos delta Rstar p L y hdelta hRstar).le, (hRadius y hy).le⟩
  let O : Set R3 := (fun x : R3 => (lam, x)) ⁻¹' U
  have hOpenO : IsOpen O := hU.preimage (continuous_const.prodMk continuous_id)
  have hCylinderO : cylinder ⊆ O := fun y hy => hStrip ⟨hLamSigned, hy⟩
  have hEndpointsO : ∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
      ∀ z ∈ closedBall (0 : R3) 1,
        packetEndpoint S L (cover.packet i) lam y (referenceRadius delta Rstar p L y) z ∈ O := by
    intro i y hy z hz
    exact (hTaylor (0 : Fin 5) i lam hLamPositive y hy
      (referenceRadius delta Rstar p L y) (hRadiusClosed y hy.1) z hz).2.1
  obtain ⟨Psi, hGlobal⟩ := exists_global_native_density_normalized_original_source_moments
    hcalc hreg hF hO hD τ0 hKernel S L lam delta Rstar bound separation p cover K
    hdelta hRstar hlam hlamRoom hRadius
  have hGlobalCopy := hGlobal
  rcases hGlobalCopy with ⟨_, _, _, _, _, _, _, _, _, _, hMoment⟩
  refine ⟨Psi, hGlobal, ?_⟩
  intro k
  obtain ⟨hCyl1, hBall1, hCyl2⟩ := source_support_avoidance_on_actual_transfer_family
    S hFree L lam delta Rstar bound separation p cover K hdelta hRstar hLamCover hRadius (s k)
  have hMatchK : ∀ y ∈ cylinder, lam • y ∈ S.W →
      radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original1 S.original1_admissible (s k)
        (S.Xi1 (lam • y)) =
      radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original2 S.original2_admissible (s k)
        (S.Xi2 (lam • y)) :=
    fun y _ hyW => hMatch (s k) (lam • y) hyW
  have hNormalize1 : ∀ x ∈ O, R1 k (x, lam) = (lam^2)⁻¹ *
      radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original1 S.original1_admissible (s k)
        (S.Xi1 (lam • x)) :=
    fun x hx => hNorm1 k (lam, x) hx hlam.ne'
  have hNormalize2 : ∀ y ∈ cylinder, R2 k (y, lam) = (lam^2)⁻¹ *
      radiusTwoSmoothSourceResponse S.hreg S.hcalc S.original2 S.original2_admissible (s k)
        (S.Xi2 (lam • y)) :=
    fun y hy => hNorm2 k (lam, y) (hCylinderO hy) hlam.ne'
  have hResidual : ∀ i : Fin cover.count, ∀ y ∈ cylinder ∩ (cover.packet i).centers,
      ∀ z : UnitSphere,
        |R1 k (packetEndpoint S L (cover.packet i) lam y
            (referenceRadius delta Rstar p L y) z.val, lam) - R1 k (y, lam) -
          fderiv ℝ (fun x : R3 => R1 k (x, lam)) y
            (packetEndpoint S L (cover.packet i) lam y
              (referenceRadius delta Rstar p L y) z.val - y)| ≤
          C * (referenceRadius delta Rstar p L y)^2 := by
    intro i y hy z
    exact (hTaylor k i lam hLamPositive y hy (referenceRadius delta Rstar p L y)
      (hRadiusClosed y hy.1) z.val (sphere_subset_closedBall z.property)).2.2
  exact hMoment (s k) hCyl1 hBall1 hCyl2 hMatchK
    (fun x : R3 => R1 k (x, lam)) (fun x : R3 => R2 k (x, lam)) O hOpenO hCylinderO
    hEndpointsO hNormalize1 hNormalize2 C hC hResidual


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
