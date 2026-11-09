import Calderon.ActualReferenceHalfGaugeCalculus
import Calderon.NativePrincipalSmoothFluxDictionary
import Calderon.SmoothPrincipalCompactTests
import Calderon.CoordinateGradientLaplacian
import Calderon.NativePolynomialAnalyticLaplacian
set_option autoImplicit false
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology Gradient InnerProductSpace ENNReal Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.ConnectionError
open EnergyBridge MetricOperator MetricVolume DirichletFamily DirichletFamily.DriftBootstrap

theorem ordinaryPrincipalL_zero_smoothBallSobolev_of_flux_harmonic
    (hcalc : FixedSobolevCalculus) (F : SmoothCoefficientMatrix 2) (u : SmoothData)
    (hHarm : ∀ z ∈ (ballOpens : Set R3), coordinateFluxDivergence
      (fun x => matrixOperatorMap (coefficientMatrixField 2 F x) (gradient u.1 x)) z = 0) :
    ordinaryPrincipalL hcalc 0 F (smoothBallSobolev 2 u) = 0 := by
  have h := ordinaryPrincipalL_smoothBallSobolev_value_ae_coordinateFlux hcalc 0 F u
  rw [TauCeti.Wkp.value_zero] at h
  apply Lp.ext
  filter_upwards [h,ae_restrict_mem ballOpens.isOpen.measurableSet,
    Lp.coeFn_zero ℝ 2 ((volume : Measure R3).restrict ballOpens)] with z hz hzB hzero
  rw [hz,hHarm z hzB,hzero]
  simp only [neg_zero,Pi.zero_apply]

theorem flux_harmonic_of_ordinaryPrincipalL_zero_smoothBallSobolev
    (hcalc : FixedSobolevCalculus) (F : SmoothCoefficientMatrix 2) (u : SmoothData)
    (hP : ordinaryPrincipalL hcalc 0 F (smoothBallSobolev 2 u) = 0) :
    ∀ z ∈ (ballOpens : Set R3), coordinateFluxDivergence
      (fun x => matrixOperatorMap (coefficientMatrixField 2 F x) (gradient u.1 x)) z = 0 := by
  have h := ordinaryPrincipalL_smoothBallSobolev_value_ae_coordinateFlux hcalc 0 F u
  rw [TauCeti.Wkp.value_zero,hP] at h
  have hZero : (fun z => -coordinateFluxDivergence (fun x => matrixOperatorMap (coefficientMatrixField 2 F x) (gradient u.1 x)) z) =ᵐ[(volume : Measure R3).restrict ballOpens] (fun _ => (0 : ℝ)) := by
    filter_upwards [h,Lp.coeFn_zero ℝ 2 ((volume : Measure R3).restrict ballOpens)] with z hz hzero
    rw [hzero] at hz
    exact hz.symm
  have hT := contDiff_neg_coordinateFluxDivergence_matrixGradient (coefficientMatrixField 2 F)
    (fun i j => contDiff_coefficientValue 2 (F i j)) u.1 u.2
  have hEq := Measure.eqOn_open_of_ae_eq hZero (show IsOpen (ballOpens : Set R3) from isOpen_ball)
    hT.continuous.continuousOn continuousOn_const
  intro z hz
  have he := hEq hz
  exact neg_eq_zero.mp he

variable (g : MatrixField) (hg : IsAdmissibleMetric g) (L : ℝ) (y0 : R3)
    (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
    (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
    (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)

include hg hData in
theorem ordinaryPrincipalL_referencePhysicalGauge_smooth_eq_zero
    (hcalc : FixedSobolevCalculus) (q : ℝ) (y : R3) (r : ℝ) (u : SmoothData)
    (hHarm : ∀ z ∈ (ballOpens : Set R3), coordinateFluxDivergence
      (fun x => matrixOperatorMap (referencePhysicalGaugeCompactPrincipalCoefficient g L Φ H ((q,(y,r)),x)) (gradient u.1 x)) z = 0) :
    ordinaryPrincipalL hcalc 0 (referencePhysicalGaugeCoefficientJets g hg L y0 Φ B ε C ρ H a w hData 2 (q,(y,r)))
      (smoothBallSobolev 2 u) = 0 := by
  apply ordinaryPrincipalL_zero_smoothBallSobolev_of_flux_harmonic
  rw [coefficientMatrixField_referencePhysicalGaugeCoefficientJets]
  exact hHarm



include hg hData in
theorem referencePhysicalGauge_flux_harmonic_of_ordinaryPrincipalL_zero
    (hcalc : FixedSobolevCalculus) (q : ℝ) (y : R3) (r : ℝ) (u : SmoothData)
    (hP : ordinaryPrincipalL hcalc 0 (referencePhysicalGaugeCoefficientJets g hg L y0 Φ B ε C ρ H a w hData 2 (q,(y,r)))
      (smoothBallSobolev 2 u) = 0) :
    ∀ z ∈ (ballOpens : Set R3), coordinateFluxDivergence
      (fun x => matrixOperatorMap (referencePhysicalGaugeCompactPrincipalCoefficient g L Φ H ((q,(y,r)),x)) (gradient u.1 x)) z = 0 := by
  have h := flux_harmonic_of_ordinaryPrincipalL_zero_smoothBallSobolev hcalc
    (referencePhysicalGaugeCoefficientJets g hg L y0 Φ B ε C ρ H a w hData 2 (q,(y,r))) u hP
  rw [coefficientMatrixField_referencePhysicalGaugeCoefficientJets] at h
  exact h

end OAI.AnisotropicCalderon.ConnectionError
