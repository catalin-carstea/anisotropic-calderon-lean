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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.EnergyForm.Continuity
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! From Proof/TauCeti/Analysis/PDE/EnergyForm/Measurability.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace TauCeti

namespace PDE

open MeasureTheory

variable {α n : Type*} [MeasurableSpace α] [Fintype n]
attribute [local irreducible] energyIntegrand energyIntegrandLinear

variable {μ : MeasureTheory.Measure α}

lemma aestronglyMeasurable_energyIntegrand {a : α → Matrix n n ℝ}
    {b : α → EuclideanSpace ℝ n} {c : α → ℝ}
    (ha : MeasureTheory.AEStronglyMeasurable a μ) (hb : MeasureTheory.AEStronglyMeasurable b μ)
    (hc : MeasureTheory.AEStronglyMeasurable c μ) :
    AEStronglyMeasurable (fun x => PDE.energyIntegrand (a x) (b x) (c x)) μ := by
  have hpack : AEStronglyMeasurable (fun x => (a x,b x,c x)) μ := ha.prodMk (hb.prodMk hc)
  have he : (fun x => PDE.energyIntegrand (a x) (b x) (c x)) =
      ((energyIntegrandLinear (n := n)) ∘ fun x => (a x,b x,c x)) :=
    funext (fun x => (energyIntegrandLinear_apply (a x) (b x) (c x)).symm)
  rw [he]
  exact (energyIntegrandLinear (n := n)).continuous.comp_aestronglyMeasurable hpack

end PDE

end TauCeti
