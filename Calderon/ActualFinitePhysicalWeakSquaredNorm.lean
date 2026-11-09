import Calderon.ActualDensityPrincipalFrameSmoothness
import Calderon.ActualFiniteGaugeDensityFirstSectionGraph
import Calderon.ActualFiniteGaugePhysicalDensityHalfSection
import Calderon.ActualFinitePhysicalDomainCommonRoom
import Calderon.ActualPhysicalDensityHigherFirstSectionDomain
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual finite-input weak squared norm only; no strong PdagP domain. -/
set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError SphereHarmonic ReferenceDensityBounds

lemma integrable_weighted_norm_sq_of_continuous_compact
    {E : Type*} [NormedAddCommGroup E]
    (mu : R3 → ℝ) (hmu : Continuous mu)
    (f : R3 → E) (hf : Continuous f) (hcf : HasCompactSupport f) :
    Integrable (fun y => mu y * ‖f y‖^2) (volume : Measure R3) := by
  have hn : Continuous (fun y => ‖f y‖^2) := hf.norm.pow 2
  have hcn : HasCompactSupport (fun y => ‖f y‖^2) :=
    hcf.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset (g := fun z : E => ‖z‖^2) (by simp) f)
  have hcp : HasCompactSupport (fun y => mu y * ‖f y‖^2) := hcn.mul_left
  exact (hmu.mul hn).integrable_of_hasCompactSupport hcp


variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)
  (hg : IsAdmissibleMetric g) (hcalc : FixedSobolevCalculus)
  (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
  (τ0 : UnitBallValueTrace)


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
