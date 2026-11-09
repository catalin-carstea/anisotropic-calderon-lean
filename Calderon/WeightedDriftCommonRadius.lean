import Calderon.DriftRegularityBootstrap
import Calderon.SupportedDriftInverse
import Calderon.WeightedRadialDriftCoercivity
import Calderon.WeightedDriftSlice
import Calderon.OrdinaryWeightedDriftOperator

set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge

theorem commonSupportWeightedDriftOperator_apply_eq_ordinaryWeightedDriftL
    (hcalc : FixedSobolevCalculus) (s : ℕ)
    (w : (R3 × ℝ) × R3 → ℝ) (hw : ContDiff ℝ ∞ w)
    (b : (R3 × ℝ) × R3 → R3) (hb : ContDiff ℝ ∞ b)
    (K : Set R3) (hK : IsCompact K) (hz : ∀ p z, z ∉ K → w (p,z) = 0)
    (L : ℝ) (p : R3 × ℝ) (U : StrongDirichletSpace s) :
    commonSupportWeightedDriftOperator hcalc s w hw b hb K hK hz L p U =
      ordinaryWeightedDriftL hcalc s w hw b hb K hK hz L p
        (U : BallSobolev (s + 2)) := by
  exact (congrArg (fun T : StrongDirichletSpace s →L[ℝ] BallSobolev s => T U)
    (ordinaryWeightedDriftL_restriction hcalc s w hw b hb K hK hz L p)).symm

theorem commonSupportWeightedDriftOperator_value_eq_projection
    (hcalc : FixedSobolevCalculus) (s : ℕ)
    (w : (R3 × ℝ) × R3 → ℝ) (hw : ContDiff ℝ ∞ w)
    (b : (R3 × ℝ) × R3 → R3) (hb : ContDiff ℝ ∞ b)
    (K : Set R3) (hK : IsCompact K) (hz : ∀ p z, z ∉ K → w (p,z) = 0)
    (L : ℝ) (p : R3 × ℝ) (U : StrongDirichletSpace s) :
    TauCeti.Wkp.value (mu := (volume : Measure R3)) (Omega := ballOpens) (p := 2) s
      (commonSupportWeightedDriftOperator hcalc s w hw b hb K hK hz L p U) =
      supportedDriftL hcalc 0 (weightedDriftSlice w b L p)
        (contDiff_weightedDriftSlice w hw b hb L p) K hK
        (weightedDriftSlice_support w b L p K hz)
        (strongDirichletProjectionL s U : BallH1) := by
  have hRestriction := commonSupportWeightedDriftOperator_apply_eq_ordinaryWeightedDriftL
    hcalc s w hw b hb K hK hz L p U
  have hValue := congrArg (fun V : BallSobolev s =>
    TauCeti.Wkp.value (mu := (volume : Measure R3)) (Omega := ballOpens) (p := 2) s V)
    hRestriction
  have hOrdinary := ordinaryWeightedDriftL_value_eq hcalc s w hw b hb K hK hz L p
    (U : BallSobolev (s + 2))
  have hProjection := congrArg (fun u : BallH1 =>
    supportedDriftL hcalc 0 (weightedDriftSlice w b L p)
      (contDiff_weightedDriftSlice w hw b hb L p) K hK
      (weightedDriftSlice_support w b L p K hz) u)
    (strongDirichletProjectionL_apply s U).symm
  exact hValue.trans (hOrdinary.trans hProjection)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The new one-order construction is exactly the already-defined weighted strong drift. -/
theorem commonSupportWeightedDriftOperator_eq_supportedStrongDriftL
    (hcalc : FixedSobolevCalculus) (s : ℕ)
    (w : (R3 × ℝ) × R3 → ℝ) (hw : ContDiff ℝ ∞ w)
    (b : (R3 × ℝ) × R3 → R3) (hb : ContDiff ℝ ∞ b)
    (K : Set R3) (hK : IsCompact K) (hz : ∀ p z, z ∉ K → w (p,z) = 0)
    (L : ℝ) (p : R3 × ℝ) :
    commonSupportWeightedDriftOperator hcalc s w hw b hb K hK hz L p =
      supportedStrongDriftL hcalc s (weightedDriftSlice w b L p)
        (contDiff_weightedDriftSlice w hw b hb L p) K hK
        (weightedDriftSlice_support w b L p K hz) := by
  apply ContinuousLinearMap.ext
  intro U
  apply TauCeti.Wkp.ext s
  exact (commonSupportWeightedDriftOperator_value_eq_projection hcalc s w hw b hb K hK hz L p U).trans
    (supportedStrongDriftL_value_eq hcalc s (weightedDriftSlice w b L p)
      (contDiff_weightedDriftSlice w hw b hb L p) K hK
      (weightedDriftSlice_support w b L p K hz) U).symm

theorem commonSupportStrongDriftFamily_eq_supportedStrongOperatorL
    (hcalc : FixedSobolevCalculus) (s : ℕ)
    (a : (R3 × ℝ) × R3 → Matrix (Fin 3) (Fin 3) ℝ) (ha : ContDiff ℝ ∞ a)
    (w : (R3 × ℝ) × R3 → ℝ) (hw : ContDiff ℝ ∞ w)
    (b : (R3 × ℝ) × R3 → R3) (hb : ContDiff ℝ ∞ b)
    (K : Set R3) (hK : IsCompact K)
    (hza : ∀ p z, z ∉ K → a (p,z) = 0) (hzw : ∀ p z, z ∉ K → w (p,z) = 0)
    (L : ℝ) (p : R3 × ℝ) :
    commonSupportStrongDriftFamily hcalc s a ha w hw b hb K hK hza hzw L p =
      supportedStrongOperatorL hcalc s (commonSupportMatrixFamily (s + 2) a ha K hK hza p)
        (weightedDriftSlice w b L p) (contDiff_weightedDriftSlice w hw b hb L p) K hK
        (weightedDriftSlice_support w b L p K hzw) := by
  rw [commonSupportStrongDriftFamily_eq,
    commonSupportWeightedDriftOperator_eq_supportedStrongDriftL]
  rfl


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
