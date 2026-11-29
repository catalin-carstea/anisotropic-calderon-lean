/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modification notice: this file was changed after the Proposition 5.3 release for the
anisotropic-calderon-n formalization in Leanflow v2 (November 2026). Depending on the
file, declarations that formalization does not use were removed, imports were adjusted
and proofs were rewritten. -/
module

public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.EnergyForm.Integrated.Basic
public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.SymmetricEnergy

/-! From Proof/TauCeti/Analysis/PDE/EnergyForm/Integrated/Symmetry.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

namespace TauCeti

namespace PDE

open MeasureTheory Matrix

variable {X n : Type*} [MeasurableSpace X] [Fintype n]

noncomputable local instance integratedSymmetricEnergyDecidableEq : DecidableEq n :=
  Classical.decEq n

variable {μ : Measure X}
variable {a : X → Matrix n n ℝ} {c : X → ℝ}
variable {U V : X → ℝ × EuclideanSpace ℝ n}

lemma energyFormIntegral_zero_drift_transpose_apply :
    energyFormIntegral μ (fun x => (a x)ᵀ) (fun _ => 0) c U V =
      energyFormIntegral μ a (fun _ => 0) c V U := by
  classical
  rw [energyFormIntegral_def, energyFormIntegral_def]
  refine integral_congr_ae ?_
  exact Filter.Eventually.of_forall fun x =>
    energyIntegrand_zero_drift_transpose_apply (a x) (c x) (U x) (V x)

lemma energyFormIntegral_zero_drift_comm_of_isSymm_ae (ha : ∀ᵐ x ∂μ, (a x).IsSymm) :
    energyFormIntegral μ a (fun _ => 0) c U V =
      energyFormIntegral μ a (fun _ => 0) c V U := by
  calc
    energyFormIntegral μ a (fun _ => 0) c U V =
        energyFormIntegral μ (fun x => (a x)ᵀ) (fun _ => 0) c U V := by
      refine energyFormIntegral_congr_ae (μ := μ) (a := a) (b := fun _ => 0) (c := c)
        (U := U) (V := V) (a' := fun x => (a x)ᵀ) (b' := fun _ => 0) (c' := c)
        (U' := U) (V' := V) ?_ ?_ ?_ ?_ ?_
      · filter_upwards [ha] with x hx
        exact hx.eq.symm
      · rfl
      · rfl
      · rfl
      · rfl
    _ = energyFormIntegral μ a (fun _ => 0) c V U :=
      energyFormIntegral_zero_drift_transpose_apply

end PDE

end TauCeti
