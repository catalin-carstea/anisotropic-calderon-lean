import Calderon.SupportedDriftOperator
import Calderon.SmoothCommonSupportStrongOperator
import Calderon.CompactDriftInverse
set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise ENNReal
namespace OAI.AnisotropicCalderon.DirichletFamily
open EnergyBridge

def commonSupportStrongDriftFamily
    (hcalc : FixedSobolevCalculus) (s : ℕ)
    (a : (R3 × ℝ) × R3 → Matrix (Fin 3) (Fin 3) ℝ) (ha : ContDiff ℝ ∞ a)
    (w : (R3 × ℝ) × R3 → ℝ) (hw : ContDiff ℝ ∞ w)
    (b : (R3 × ℝ) × R3 → R3) (hb : ContDiff ℝ ∞ b)
    (K : Set R3) (hK : IsCompact K)
    (hza : ∀ p z, z ∉ K → a (p,z)=0) (hzw : ∀ p z, z ∉ K → w (p,z)=0)
    (L : ℝ) (p : R3 × ℝ) :
    StrongDirichletSpace s →L[ℝ] BallSobolev s :=
  linearDriftOperatorFamily (fun p => strongDirichletOperator hcalc s (commonSupportMatrixFamily (s+2) a ha K hK hza p)) (commonSupportWeightedDriftBaseOperator hcalc s w hw b hb K hK hzw) L p

def commonSupportStrongDriftWeightedSolution
    (hcalc : FixedSobolevCalculus) (s : ℕ)
    (a : (R3 × ℝ) × R3 → Matrix (Fin 3) (Fin 3) ℝ) (ha : ContDiff ℝ ∞ a)
    (w : (R3 × ℝ) × R3 → ℝ) (hw : ContDiff ℝ ∞ w)
    (b : (R3 × ℝ) × R3 → R3) (hb : ContDiff ℝ ∞ b)
    (K : Set R3) (hK : IsCompact K)
    (hza : ∀ p z, z ∉ K → a (p,z)=0) (hzw : ∀ p z, z ∉ K → w (p,z)=0)
    (L : ℝ) (p : R3 × ℝ) :
    BallSobolev s →L[ℝ] StrongDirichletSpace s :=
  (commonSupportStrongDriftFamily hcalc s a ha w hw b hb K hK hza hzw L p).inverse.comp
    (coefficientMultiplier hcalc s (commonSupportCoefficientFamily (s+1) w hw K hK hzw p))

theorem commonSupportStrongDriftFamily_eq
    (hcalc : FixedSobolevCalculus) (s : ℕ)
    (a : (R3 × ℝ) × R3 → Matrix (Fin 3) (Fin 3) ℝ) (ha : ContDiff ℝ ∞ a)
    (w : (R3 × ℝ) × R3 → ℝ) (hw : ContDiff ℝ ∞ w)
    (b : (R3 × ℝ) × R3 → R3) (hb : ContDiff ℝ ∞ b)
    (K : Set R3) (hK : IsCompact K)
    (hza : ∀ p z, z ∉ K → a (p,z)=0) (hzw : ∀ p z, z ∉ K → w (p,z)=0)
    (L : ℝ) (p : R3 × ℝ) :
    commonSupportStrongDriftFamily hcalc s a ha w hw b hb K hK hza hzw L p =
      strongDirichletOperator hcalc s (commonSupportMatrixFamily (s+2) a ha K hK hza p) +
        commonSupportWeightedDriftOperator hcalc s w hw b hb K hK hzw L p := rfl

theorem contDiff_commonSupportStrongDriftFamily
    (hcalc : FixedSobolevCalculus) (s : ℕ)
    (a : (R3 × ℝ) × R3 → Matrix (Fin 3) (Fin 3) ℝ) (ha : ContDiff ℝ ∞ a)
    (w : (R3 × ℝ) × R3 → ℝ) (hw : ContDiff ℝ ∞ w)
    (b : (R3 × ℝ) × R3 → R3) (hb : ContDiff ℝ ∞ b)
    (K : Set R3) (hK : IsCompact K)
    (hza : ∀ p z, z ∉ K → a (p,z)=0) (hzw : ∀ p z, z ∉ K → w (p,z)=0)
    (L : ℝ) :
    ContDiff ℝ ∞ (commonSupportStrongDriftFamily hcalc s a ha w hw b hb K hK hza hzw L) :=
  contDiff_linearDriftOperatorFamily _ _
    (contDiff_commonSupport_actual_strongDirichletOperator hcalc s a ha K hK hza)
    (contDiff_commonSupportWeightedDriftBaseOperator hcalc s w hw b hb K hK hzw) L


end OAI.AnisotropicCalderon.DirichletFamily
