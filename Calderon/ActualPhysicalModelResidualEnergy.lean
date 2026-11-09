import Calderon.ActualFinitePhysicalModelFullErrorDictionary
import Calderon.ActualSupportedMeanZeroFiniteCore
set_option autoImplicit false
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology ENNReal InnerProductSpace
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open SphereHarmonic EnergyBridge DirichletFamily DirichletFamily.DriftBootstrap
  ActualFiniteHarmonicCore ActualFiniteHarmonicModel ReferenceDensityBounds ConformalDepth

theorem referenceDensity_integrable_normSq_of_smooth_compact
    (g:MatrixField) (hg:IsAdmissibleMetric g) (L q:ℝ)
    (f:R3→SphereL2) (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f):
    Integrable (fun y=>referenceDensityFamily g L (q,y)*‖f y‖^2) := by
  have hw:Continuous (fun y:R3=>referenceDensityFamily g L (q,y)):=
    (contDiff_referenceDensityFamily g hg L).continuous.comp (continuous_const.prodMk continuous_id)
  apply (hw.mul (hf.continuous.norm.pow 2)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hc.isCompact
  intro y hy
  change referenceDensityFamily g L (q,y)*‖f y‖^2=0
  rw [image_eq_zero_of_notMem_tsupport hy,norm_zero,zero_pow (by decide:2≠0),mul_zero]

theorem referenceDensity_integrable_model_error_pairing
    (g:MatrixField) (hg:IsAdmissibleMetric g) (L q:ℝ)
    (m e:R3→SphereL2) (hm:ContDiff ℝ ∞ m) (he:ContDiff ℝ ∞ e)
    (hc:HasCompactSupport m):
    Integrable (fun y=>referenceDensityFamily g L (q,y)*inner ℝ (m y) (e y)) := by
  have hw:Continuous (fun y:R3=>referenceDensityFamily g L (q,y)):=
    (contDiff_referenceDensityFamily g hg L).continuous.comp (continuous_const.prodMk continuous_id)
  apply (hw.mul (hm.continuous.inner he.continuous)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hc.isCompact
  intro y hy
  change referenceDensityFamily g L (q,y)*inner ℝ (m y) (e y)=0
  rw [image_eq_zero_of_notMem_tsupport hy,inner_zero_left,mul_zero]



end OAI.AnisotropicCalderon.MixedKernelConstructionTask
