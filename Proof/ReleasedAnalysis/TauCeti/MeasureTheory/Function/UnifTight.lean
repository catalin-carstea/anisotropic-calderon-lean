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

public import Mathlib.MeasureTheory.Function.UnifTight

/-!
# Uniform tightness under almost everywhere domination

* `MeasureTheory.UnifTight.ae_mono`: uniform tightness passes to families which are dominated
  almost everywhere in norm by a uniformly tight family, possibly with values in another normed
  group.
* `MeasureTheory.tendsto_eLpNorm_comp_sub_comp_of_tendsto`: for a finite exponent, composing
  with a continuous map `P : β → γ` satisfying `‖P x‖ ≤ ‖x‖` preserves `Lᵖ` convergence. The map
  need not be uniformly continuous or Lipschitz; by Vitali's convergence theorem, continuity
  together with the norm bound suffices.
-/

public section

namespace MeasureTheory

open scoped ENNReal

/-- Uniform tightness passes to families dominated almost everywhere in norm by a uniformly
tight family, which may take values in a different normed group. -/
protected theorem UnifTight.ae_mono {α β γ ι : Type*} {m : MeasurableSpace α}
    [NormedAddCommGroup β] [NormedAddCommGroup γ] {μ : Measure α} {p : ℝ≥0∞} {f : ι → α → γ}
    {g : ι → α → β} (hg : UnifTight g p μ) (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hfg : ∀ i, (‖f i ·‖ₑ) ≤ᵐ[μ] (‖g i ·‖ₑ)) : UnifTight f p μ := by
  intro ε hε
  obtain ⟨s, hs, hfinite, hbound⟩ := hg.exists_measurableSet_indicator hε.ne'
  refine ⟨s, hfinite.ne, fun n ↦ (eLpNorm_mono_enorm_ae
    ((hf_meas n).indicator hs.compl) ?_).trans (hbound n)⟩
  filter_upwards [hfg n] with x hx
  by_cases hxs : x ∈ sᶜ
  · simpa only [Set.indicator_of_mem hxs] using hx
  · simp only [Set.indicator_of_notMem hxs, enorm_zero, le_refl]

end MeasureTheory
