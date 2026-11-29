module

public import Proof.CalderonN.StrictCarlemanMargins
import Mathlib.Tactic

/-! Adapted from `Calderon/ActualPointStrictnessSignedShift.lean` at
d6704c49395a38eb07e0249afeb8ea83d67971cc. -/

@[expose] public section

set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

namespace CalderonN.Carleman.Strict

variable {dim : ℕ} [NeZero dim]

theorem exists_signed_shift_of_point_strictness
    (a : Fin dim→Fin dim→(CalderonN.X dim)→ℝ) (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i) {ϑ : (CalderonN.X dim) → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (p : (CalderonN.X dim))
    (hN : 0 < phaseNorm a ϑ p)
    (hstrict : ∀ ξ : Fin dim → ℝ, ξ ≠ 0 → ∑ j, phaseField a ϑ j p * ξ j = 0 →
      0 < Mgrad a (phaseField a ϑ) p ξ +
        4 * ((∑ j, phaseField a ϑ j p * pd j (phaseNorm a ϑ) p) / (2 * phaseNorm a ϑ p)) *
          quad a p ξ) :
    ∃ m : ℝ,
      (∀ xi : Fin dim → ℝ, xi ≠ 0 → ∑ j, phaseField a ϑ j p*xi j=0 →
        0 < Mgrad a (phaseField a ϑ) p xi+4*m*quad a p xi) ∧
      0 < 2*∑ j,phaseField a ϑ j p*pd j (phaseNorm a ϑ) p-4*m*phaseNorm a ϑ p :=
  exists_carleman_shift_at_point a p hN hstrict

end CalderonN.Carleman.Strict
