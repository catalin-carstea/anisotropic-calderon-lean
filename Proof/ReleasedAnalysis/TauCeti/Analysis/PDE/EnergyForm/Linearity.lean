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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.EnergyForm.Basic

/-! From Proof/TauCeti/Analysis/PDE/EnergyForm/Linearity.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

namespace TauCeti

namespace PDE

open Matrix

variable {n : Type*} [Fintype n]

variable (A B : Matrix n n ℝ) (b d : EuclideanSpace ℝ n) (c e m r : ℝ)
variable (U V : ℝ × EuclideanSpace ℝ n)

@[simp]
lemma energyIntegrand_add :
    energyIntegrand (A + B) (b + d) (c + e) =
      energyIntegrand A b c + energyIntegrand B d e := by
  apply ContinuousLinearMap.ext
  intro U
  apply ContinuousLinearMap.ext
  intro V
  simp [energyIntegrand_apply, Matrix.add_mulVec, dotProduct_add, driftForm_apply,
    massForm_apply, inner_add_left]
  ring_nf

lemma energyIntegrand_add_apply :
    energyIntegrand (A + B) (b + d) (c + e) U V =
      energyIntegrand A b c U V + energyIntegrand B d e U V := by
  simp

@[simp]
lemma energyIntegrand_smul :
    energyIntegrand (r • A) (r • b) (r * c) = r • energyIntegrand A b c := by
  apply ContinuousLinearMap.ext
  intro U
  apply ContinuousLinearMap.ext
  intro V
  simp [energyIntegrand_apply, Matrix.smul_mulVec, dotProduct_smul, driftForm_apply,
    massForm_apply, inner_smul_left, smul_eq_mul]
  ring

lemma energyIntegrand_smul_apply :
    energyIntegrand (r • A) (r • b) (r * c) U V = r * energyIntegrand A b c U V := by
  simp [smul_eq_mul]

variable [DecidableEq n]

end PDE

end TauCeti
