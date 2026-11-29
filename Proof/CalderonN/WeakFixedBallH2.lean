module

public import Proof.CalderonN.UniformEllipticExtension
public import Proof.CalderonN.WeakSolutionLocalization

import Mathlib.Tactic

public section

/- Interior localization of the fixed-ball weak source. The generic
   difference-quotient proof comes from the checked 3D analysis imports. -/
noncomputable section
open Set MeasureTheory Metric Filter TopologicalSpace
open scoped ContDiff ENNReal Distributions Gradient Matrix.Norms.Elementwise

namespace CalderonN
open TauCeti TauCeti.PDE OAI.AnisotropicCalderon.Regularity
variable {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem weakFixedBall_test
    {a : X n → Mat n} {F : Lp ℝ 2 ((volume : Measure (X n)).restrict (fixedBallOpens n))}
    {u : FixedBallH1Zero n} (h : IsWeakSolutionDirichlet a 0 0 F u)
    (ψ : 𝓓(fixedBallOpens n, ℝ)) :
    (∫ x in (fixedBallOpens n : Set (X n)),
      matrixBilinearForm (a x) (gradient (ψ : X n → ℝ) x) (W1p.gradient (u : FixedBallH1 n) x)) =
        ∫ x in (fixedBallOpens n : Set (X n)), F x * ψ x := by
  let v : FixedBallH1Zero n := ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have hv := (isWeakSolutionDirichlet_iff F u).mp h v
  rw [energyFormH1_def] at hv
  simp at hv
  refine (integral_congr_ae ?_).trans (hv.trans (integral_congr_ae ?_))
  · filter_upwards [gradientTestFunctionLp_apply_ae (mu := (volume : Measure (X n))) 2 ψ] with x hx
    rw [matrixBilinearForm_apply, show (v : FixedBallH1 n) =
      W1p.ofTestFunctionₗ volume (fixedBallOpens n) 2 ψ from rfl, W1p.gradient_ofTestFunctionₗ, hx]
  · filter_upwards [testFunctionLp_apply_ae (mu := (volume : Measure (X n))) 2 ψ] with x hx
    change F x * W1p.value (W1p.ofTestFunctionₗ volume (fixedBallOpens n) 2 ψ) x = _
    rw [W1p.value_ofTestFunctionₗ, hx]

end CalderonN
