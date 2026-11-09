import Calderon.TauAffineBall
import Calderon.TauMetricCoercivity
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff
namespace OAI.AnisotropicCalderon.EnergyBridge

/-- Actual weak harmonic extensions for frozen admissible metrics. -/
def metricDirichletSolution (g : MatrixField) (hg : IsAdmissibleMetric g) (f : SmoothData) : BallH1 :=
  affineDirichletSolution g f (memLp_metricEnergyIntegrand g hg) (isCoercive_metricEnergyForm g hg)

/-- The actual variational boundary pairing on all smooth data. -/
def smoothBoundaryPairing (g : MatrixField) (hg : IsAdmissibleMetric g) (f h : SmoothData) : ℝ :=
  TauCeti.PDE.energyFormH1 (principalCoefficient g) (fun _ : R3 => (0 : R3)) (fun _ : R3 => (0 : ℝ))
    (metricDirichletSolution g hg f) (metricDirichletSolution g hg h)

/-- Frozen minimal energy is the diagonal of this genuine pairing. -/
theorem smoothBoundaryPairing_self (hzero : SmoothBoundaryZeroClosure)
    (g : MatrixField) (hg : IsAdmissibleMetric g) (f : SmoothData) :
    smoothBoundaryPairing g hg f f = minimalEnergy g f.1 :=
  (minimalEnergy_eq_affineDirichletSolution_energy hzero g f
    (memLp_metricEnergyIntegrand g hg) (isCoercive_metricEnergyForm g hg)
    (metricEnergy_coefficient_isSymm_ae g hg)).symm


end OAI.AnisotropicCalderon.EnergyBridge
