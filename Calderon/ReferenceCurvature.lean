import Calderon.ProfileMetricTensorJets
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact

set_option maxSynthPendingDepth 10
noncomputable section
open scoped ContDiff InnerProductSpace Topology
namespace OAI.AnisotropicCalderon.ConformalDepth
open RadiusProfile MetricOperator

lemma referenceConnection_spatial_fderiv_eq (g : MatrixField) (hg : IsAdmissibleMetric g)
    (L : ℝ) (z : ℝ × R3) :
    fderiv ℝ (fun y => referenceConnectionFamily g L (z.1,y)) z.2 =
      (fderiv ℝ (referenceConnectionFamily g L) z).comp (ContinuousLinearMap.inr ℝ ℝ R3) := by
  have hp : HasFDerivAt (fun y : R3 => (z.1,y))
      (ContinuousLinearMap.inr ℝ ℝ R3) z.2 := hasFDerivAt_prodMk_right z.1 z.2
  exact (((contDiff_referenceConnectionFamily g hg L).differentiable (by simp) z).hasFDerivAt.comp z.2 hp).fderiv

lemma contDiff_referenceConnection_spatial_fderiv (g : MatrixField)
    (hg : IsAdmissibleMetric g) (L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × R3 => fderiv ℝ (fun y => referenceConnectionFamily g L (z.1,y)) z.2) := by
  have he : (fun z : ℝ × R3 => fderiv ℝ (fun y => referenceConnectionFamily g L (z.1,y)) z.2) =
      fun z => (fderiv ℝ (referenceConnectionFamily g L) z).comp (ContinuousLinearMap.inr ℝ ℝ R3) :=
    funext (referenceConnection_spatial_fderiv_eq g hg L)
  rw [he]
  exact ((contDiff_referenceConnectionFamily g hg L).fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem exists_referenceConnection_uniform_bounds (g : MatrixField)
    (hg : IsAdmissibleMetric g) (L : ℝ) (K : Set R3) (hK : IsCompact K) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K,
      ‖referenceConnectionFamily g L (lam,x)‖ ≤ C ∧
      ‖fderiv ℝ (fun y => referenceConnectionFamily g L (lam,y)) x‖ ≤ D := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (contDiff_referenceConnectionFamily g hg L).continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (contDiff_referenceConnection_spatial_fderiv g hg L).continuous.continuousOn
  refine ⟨max C 0+1,max D 0+1,by positivity,by positivity,?_⟩
  intro lam hlam x hx
  constructor
  · exact (hC (lam,x) ⟨hlam,hx⟩).trans (by linarith [le_max_left C 0])
  · exact (hD (lam,x) ⟨hlam,hx⟩).trans (by linarith [le_max_left D 0])


end OAI.AnisotropicCalderon.ConformalDepth
