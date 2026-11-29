module

public import Proof.AnisotropicCalderonN.WeakBallInverse
public import Proof.CalderonN.HarmonicL2Space

import Proof.CalderonN.CrossArmCoefficients
import Proof.CalderonPatch.HarmonicRieszEvaluation

/- Adapted from Proof/CalderonPatch/GreenLocalSource.lean and GreenChartL2.lean
   at a4ac2651. Both Hilbert spaces use Lebesgue measure on Euclidean domains. -/

public section

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

namespace OAI.AnisotropicCalderonN

variable {n : ℕ}

def restrictOuterL2 {U : Set (Rn n)} (hU : U ⊆ outerBall n) :
    OuterBallL2 n →L[ℝ] CalderonN.ChartL2 U :=
  LocalMetricExtension.restrictL2 (Measure.restrict_mono_set volume hU)

theorem restrictOuterL2_ae {U : Set (Rn n)} (hU : U ⊆ outerBall n) (f : OuterBallL2 n) :
    (restrictOuterL2 hU f : Rn n → ℝ) =ᵐ[(volume : Measure (Rn n)).restrict U] f :=
  LocalMetricExtension.restrictL2_ae (Measure.restrict_mono_set volume hU) f

variable [NeZero n] {U : Set (Rn n)} (hU : IsOpen U) (hUB : U ⊆ outerBall n)
  {g : MatrixField n} (hg : CalderonN.SmoothMetric U g)

/-- The local harmonic evaluation vector, extended by the adjoint of
restriction into the global Lebesgue `L²` space. -/
def evaluationSource (p : Rn n) : OuterBallL2 n :=
  (restrictOuterL2 hUB).adjoint (CalderonN.harmonicRiesz hU hg p :
    CalderonN.harmonicL2Space hU hg)

theorem contDiffOn_evaluationSource : ContDiffOn ℝ ∞ (evaluationSource hU hUB hg) U := by
  let H := CalderonN.harmonicL2Space hU hg
  let R := (restrictOuterL2 hUB).adjoint.comp H.toSubmodule.subtypeL
  exact R.contDiff.comp_contDiffOn (CalderonN.contDiffOn_harmonicRiesz hU hg)

theorem evaluationSource_pair {p : Rn n} (hp : p ∈ U) {f : OuterBallL2 n} {u : Rn n → ℝ}
    (hu : CalderonN.Harmonic U g u) (hEq : (f : Rn n → ℝ) =ᵐ[volume.restrict U] u) :
    ⟪evaluationSource hU hUB hg p, f⟫_ℝ = u p := by
  have hRep := (restrictOuterL2_ae hUB f).trans hEq
  let w : CalderonN.harmonicL2Space hU hg :=
    ⟨restrictOuterL2 hUB f, (CalderonN.mem_harmonicL2Space_iff hU hg _).mpr ⟨u, hu, hRep⟩⟩
  have hs := CalderonN.harmonicRepresentative_spec w
  have hAgree := Measure.eqOn_open_of_ae_eq (hs.2.symm.trans hRep) hU
    hs.1.1.continuousOn hu.1.continuousOn
  simp only [evaluationSource, ContinuousLinearMap.adjoint_inner_left]
  change ⟪CalderonN.harmonicRiesz hU hg p, w⟫_ℝ = u p
  rw [CalderonN.harmonicRiesz_pair hU hg hp, hAgree hp]

omit [NeZero n] in
private theorem restriction_adjoint_ae_zero_off {U : Set (Rn n)} (hU : IsOpen U)
    (hUB : U ⊆ outerBall n) (r : CalderonN.ChartL2 U) :
    ((restrictOuterL2 hUB).adjoint r : Rn n → ℝ) =ᵐ[(volume.restrict (outerBall n)).restrict Uᶜ] 0 := by
  let μ := (volume : Measure (Rn n)).restrict (outerBallOpens n)
  let v := (restrictOuterL2 hUB).adjoint r
  have hInd : MemLp (Uᶜ.indicator (v : Rn n → ℝ)) 2 μ :=
    (Lp.memLp v).indicator hU.measurableSet.compl.nullMeasurableSet
  let w : OuterBallL2 n := hInd.toLp _
  have hMeasure : (volume : Measure (Rn n)).restrict U ≤ μ :=
    Measure.restrict_mono_set _ hUB
  have hw : (w : Rn n → ℝ) =ᵐ[(volume : Measure (Rn n)).restrict U] 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet,
      hInd.coeFn_toLp.filter_mono (ae_mono hMeasure)] with x hx ha
    rw [ha, indicator_of_notMem (show x ∉ Uᶜ from fun h => h hx)]
    rfl
  have hR : restrictOuterL2 hUB w = 0 := by
    apply Lp.ext
    exact ((restrictOuterL2_ae hUB w).trans hw).trans (Lp.coeFn_zero _ _ _).symm
  have hPair : ⟪v, w⟫_ℝ = 0 := by
    rw [show v = (restrictOuterL2 hUB).adjoint r from rfl,
      ContinuousLinearMap.adjoint_inner_left, hR, inner_zero_right]
  have hW : ⟪w, w⟫_ℝ = ⟪v, w⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hInd.coeFn_toLp] with x hx
    rw [hx]
    by_cases hm : x ∈ Uᶜ
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm, inner_zero_left, inner_zero_right]
  have hzero : w = 0 := inner_self_eq_zero.mp (hW.trans hPair)
  have hAE : (w : Rn n → ℝ) =ᵐ[μ] 0 := hzero ▸ Lp.coeFn_zero _ _ _
  filter_upwards [ae_restrict_of_ae hAE, ae_restrict_of_ae hInd.coeFn_toLp,
    ae_restrict_mem hU.measurableSet.compl (μ := μ)] with x hw hx hxC
  rw [indicator_of_mem hxC] at hx
  exact hx.symm.trans hw

theorem evaluationSource_ae_zero_off (p : Rn n) :
    (evaluationSource hU hUB hg p : Rn n → ℝ) =ᵐ[(volume.restrict (outerBall n)).restrict Uᶜ] 0 :=
  restriction_adjoint_ae_zero_off hU hUB _

end OAI.AnisotropicCalderonN
