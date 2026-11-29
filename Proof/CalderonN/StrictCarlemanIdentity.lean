module

public import Proof.CalderonN.CarlemanIdentity
public import Proof.CalderonN.CarlemanWeight
import Mathlib.Tactic

/-! Adapted from `Calderon/MixedKernelConstruction/MixedKernelConstructionC3SupportV015.lean`
at d6704c49395a38eb07e0249afeb8ea83d67971cc. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace CalderonN.Carleman.Strict

variable {d : ℕ}

section SavedSquares
variable {a : Fin d → Fin d → (CalderonN.X d) → ℝ} {X : Fin d → (CalderonN.X d) → ℝ} {q θ v : (CalderonN.X d) → ℝ}

/-- T1: the exact integrated commutator identity RETAINING the squares, for every real `κ`
and every (signed) smooth auxiliary `θ`:
`∫(S+B)² = ∫Qfun + ∫(B² + (1-κ)S² + κ(S+θv)²)`. -/
theorem integral_sq_saved_eq (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hX : ∀ j, ContDiff ℝ ∞ (X j)) (hq : ContDiff ℝ ∞ q) (hθ : ContDiff ℝ ∞ θ)
    (hv : ContDiff ℝ ∞ v) (hsymm : ∀ i k, a i k = a k i) (hvc : HasCompactSupport v) (κ : ℝ) :
    Integrable (Qfun a X q θ κ v) ∧
    Integrable (fun x => Bop X v x ^ 2 + (1 - κ) * Sop a q v x ^ 2 +
        κ * (Sop a q v x + θ x * v x) ^ 2) ∧
    ∫ x, (Sop a q v x + Bop X v x) ^ 2 = (∫ x, Qfun a X q θ κ v x) +
      ∫ x, (Bop X v x ^ 2 + (1 - κ) * Sop a q v x ^ 2 +
        κ * (Sop a q v x + θ x * v x) ^ 2) :=
  integral_sq_eq_Qfun_add_squares ha hX hq hθ hv hsymm hvc κ

/-- T1 (retained `B²`): for `0 ≤ κ ≤ 1`, `∫(Qfun + B²) ≤ ∫(S+B)²`. -/
theorem integral_Qfun_add_Bop_sq_le (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hX : ∀ j, ContDiff ℝ ∞ (X j)) (hq : ContDiff ℝ ∞ q) (hθ : ContDiff ℝ ∞ θ)
    (hv : ContDiff ℝ ∞ v) (hsymm : ∀ i k, a i k = a k i) (hvc : HasCompactSupport v)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Integrable (fun x => Qfun a X q θ κ v x + Bop X v x ^ 2) ∧
    ∫ x, (Qfun a X q θ κ v x + Bop X v x ^ 2) ≤ ∫ x, (Sop a q v x + Bop X v x) ^ 2 := by
  obtain ⟨hQi, hRi, heq⟩ := integral_sq_saved_eq ha hX hq hθ hv hsymm hvc κ
  have hB := contDiff_Bop (a := a) (q := q) ha hX hq hθ hv
  have hBi : Integrable (fun x => Bop X v x ^ 2) := by
    apply integrable_of_vanish _ hvc
    · intro x hx; simp [Bop_vanish ha hX hq hθ hv hx]
    · fun_prop
  refine ⟨hQi.add hBi, ?_⟩
  rw [heq, integral_add hQi hBi]
  have hmono : ∫ x, Bop X v x ^ 2 ≤ ∫ x, (Bop X v x ^ 2 + (1 - κ) * Sop a q v x ^ 2 +
      κ * (Sop a q v x + θ x * v x) ^ 2) := by
    apply integral_mono hBi hRi
    intro x
    have h1 : 0 ≤ (1 - κ) * Sop a q v x ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ κ * (Sop a q v x + θ x * v x) ^ 2 := mul_nonneg hκ0 (sq_nonneg _)
    show Bop X v x ^ 2 ≤ Bop X v x ^ 2 + (1 - κ) * Sop a q v x ^ 2 +
      κ * (Sop a q v x + θ x * v x) ^ 2
    linarith
  linarith

end SavedSquares

end CalderonN.Carleman.Strict
