import Calderon.ClosedCoefficientMultiplier
import Calderon.CommonSupportMatrixInverse

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
namespace OAI.AnisotropicCalderon.DirichletFamily
open EnergyBridge
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

theorem contDiff_commonSupport_actual_strongDirichletOperator
    (hcalc : FixedSobolevCalculus) (s : ℕ)
    (a : H × R3 → Matrix (Fin 3) (Fin 3) ℝ) (ha : ContDiff ℝ ∞ a)
    (K : Set R3) (hK : IsCompact K) (hz : ∀ p z, z ∉ K → a (p,z) = 0) :
    ContDiff ℝ ∞ (fun p => strongDirichletOperator hcalc s
      (commonSupportMatrixFamily (s+2) a ha K hK hz p)) := by
  have hm : ContDiff ℝ ∞ (fun p => coefficientMatrixMultiplierL hcalc s
      (commonSupportMatrixFamily (s+2) a ha K hK hz p)) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact contDiff_commonSupport_actual_coefficientMultiplier hcalc (s+1)
      (fun p => a p i j) (contDiff_pi.mp (contDiff_pi.mp ha i) j) K hK
      (fun p z h => by rw [hz p z h]; rfl)
  change ContDiff ℝ ∞ (fun p => unitBallDivergenceL hcalc s
    (coefficientMatrixMultiplierL hcalc s (commonSupportMatrixFamily (s+2) a ha K hK hz p)))
  exact (unitBallDivergenceL hcalc s).contDiff.comp hm

end OAI.AnisotropicCalderon.DirichletFamily
