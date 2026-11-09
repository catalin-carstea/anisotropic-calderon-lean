import Calderon.ActualHessianErrorRows
import Calderon.ActualNormalizedHessianCoefficientInverse
import Calderon.ActualOriginalChartSourceData
import Calderon.ActualSameSourceNormalizedCoefficientRecovery
import Calderon.ActualSourceHarmonicChartCanonicalHessians
import Calderon.ActualNormalizedPairHessianFiniteJets
import Calderon.OperatorApplicationFiniteJets
import Calderon.SpatialSourceJetRecoveryBounds
import Calderon.HessianDifferenceGerm
import Mathlib.Tactic.Linarith

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology Distributions Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open EnergyBridge DirichletFamily ExteriorSource Literature ConnectionError MetricVolume MetricOperator
  ConformalDepth NormalizedPrincipalMetric NormalizedPrincipalMetricSmooth
  ExteriorSource.MetricCompatibleSourceJetAlgebra

/-- Smooth joint functions restrict to smooth spatial slices with the supplied norm. -/
theorem contDiffOn_real_prod_slice_snd
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (ℝ × R3) → V) (U : Set (ℝ × R3))
    (hf : ContDiffOn ℝ ∞ f U) (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun x : R3 => f (lam, x))
      ((fun x : R3 => (lam, x)) ⁻¹' U) := by
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => hx)


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
