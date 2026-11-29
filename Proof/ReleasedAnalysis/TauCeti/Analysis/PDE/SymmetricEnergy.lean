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

/-! From Proof/TauCeti/Analysis/PDE/SymmetricEnergy.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

namespace TauCeti

namespace PDE

open Matrix

variable {n : Type*} [Fintype n]

noncomputable local instance symmetricEnergyDecidableEq : DecidableEq n := Classical.decEq n

lemma energyIntegrand_zero_drift_transpose_apply (A : Matrix n n ℝ) (c : ℝ)
    (U V : ℝ × EuclideanSpace ℝ n) :
    energyIntegrand Aᵀ 0 c U V = energyIntegrand A 0 c V U := by
  rw [energyIntegrand_apply, energyIntegrand_apply, matrixBilinearForm_transpose_apply]
  simp [driftForm_apply, massForm_apply, mul_comm, mul_left_comm]

end PDE

end TauCeti
