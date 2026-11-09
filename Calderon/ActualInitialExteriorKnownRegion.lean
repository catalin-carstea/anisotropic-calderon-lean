import Calderon.ActualFrontierOriginalSourceData
import Calderon.ActualNativeValueTraceExistence
import Calderon.ActualNormalizedHessianCoefficientInverse
import Calderon.ActualNormalizedPairHessianFiniteJets
import Calderon.CollaboratorUnitBallValueTraceKernelOct17
import Calderon.LiteratureDenseSphereHarmonics
import Calderon.LiteratureOrthogonalSphereHarmonics
import Calderon.LiteratureSphereFischerInner
import Calderon.RadiusTwoSmoothSourceCommonExterior
import Mathlib.Analysis.Normed.Module.Connected
set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology Distributions Matrix BigOperators
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open EnergyBridge DirichletFamily ExteriorSource Literature ConnectionError MetricVolume MetricOperator
  ConformalDepth ActualScalarPrincipalAdjoint ActualNormalizedSecondMetricDrift
  ReferenceWeightedApproximation SphereHarmonic DirichletFamily.DriftBootstrap
  ExteriorSource.MetricCompatibleSourceJetAlgebra

theorem isConnected_exteriorAnnulusOpens : IsConnected (exteriorAnnulusOpens : Set R3) := by
  have hRank : 1 < Module.rank ℝ R3 := by
    exact Module.one_lt_rank_of_one_lt_finrank (by norm_num [R3])
  have hSphere : IsConnected (sphere (0 : R3) 1) :=
    isConnected_sphere hRank (0 : R3) (by norm_num)
  have hInterval : IsConnected (Ioo (1 : ℝ) 2) := isConnected_Ioo (by norm_num)
  let F : R3 × ℝ → R3 := fun z => z.2 • z.1
  have hF : Continuous F := continuous_snd.smul continuous_fst
  have hImage : F '' (sphere (0 : R3) 1 ×ˢ Ioo (1 : ℝ) 2) = (exteriorAnnulusOpens : Set R3) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨w,r⟩,⟨hw,hr⟩,rfl⟩
      have hw1 : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hw
      have hr0 : 0 < r := lt_trans zero_lt_one hr.1
      change 1 < ‖r • w‖ ∧ ‖r • w‖ < 2
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr0,hw1,mul_one]
      exact ⟨hr.1,hr.2⟩
    · intro x hx
      have hx0 : 0 < ‖x‖ := lt_trans zero_lt_one hx.1
      refine ⟨(‖x‖⁻¹ • x,‖x‖),⟨?_,hx⟩,?_⟩
      · change ‖‖x‖⁻¹ • x - (0 : R3)‖ = 1
        rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hx0,
          inv_mul_cancel₀ hx0.ne']
      · change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul,mul_inv_cancel₀ hx0.ne',one_smul]
  rw [← hImage]
  exact (hSphere.prod hInterval).image F hF.continuousOn


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
