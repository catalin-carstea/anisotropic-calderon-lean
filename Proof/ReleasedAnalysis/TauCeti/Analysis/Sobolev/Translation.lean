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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.Extension
public import Proof.ReleasedAnalysis.TauCeti.MeasureTheory.Function.Lp.Translation
import Proof.ReleasedAnalysis.TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.MeasureTheory.Group.Integral

/-! From Proof/TauCeti/Analysis/Sobolev/Translation.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

section Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ENNReal} [Fact (1 ≤ p)]

section TranslateJet

local instance : (mu.restrict ((⊤ : Opens E) : Set E)).IsAddHaarMeasure := by simp_all

omit [FiniteDimensional ℝ E] in
 
theorem Sobolev1JetLp.translateLp_mem_w1pSubmodule (h : E) {J : Sobolev1JetLp mu ⊤ p}
    (hJ : J ∈ w1pSubmodule mu ⊤ p) :
    (mu.restrict ((⊤ : Opens E) : Set E)).translateLp p h J ∈ w1pSubmodule mu ⊤ p := by
  set nu := mu.restrict ((⊤ : Opens E) : Set E)
  rw [mem_w1pSubmodule_iff] at hJ ⊢
  intro phi v
  have htop : MapsTo (· + h) (⊤ : Opens E) (⊤ : Opens E) := fun _ _ => by simp
  let f : E → ℝ := fun y =>
    lineDeriv ℝ (translateTestFunction htop phi : E → ℝ) y v * Sobolev1JetLp.value J y +
      translateTestFunction htop phi y * Sobolev1JetLp.candidateWeakFDeriv J y v
  have hq : Filter.Tendsto (· + h) (ae nu) (ae nu) :=
    (measurePreserving_add_right nu h).quasiMeasurePreserving.tendsto_ae
  calc
    ∫ x in (⊤ : Opens E), (lineDeriv ℝ (phi : E → ℝ) x v *
        Sobolev1JetLp.value (nu.translateLp p h J) x +
        phi x * Sobolev1JetLp.candidateWeakFDeriv (nu.translateLp p h J) x v) ∂mu
        = ∫ x in (⊤ : Opens E), f (x + h) ∂mu := by
      apply integral_congr_ae
      filter_upwards [Sobolev1JetLp.value_apply_ae (nu.translateLp p h J),
        Sobolev1JetLp.gradient_apply_ae (nu.translateLp p h J),
        Measure.coeFn_translateLp (mu := nu) h J,
        hq.eventually (Sobolev1JetLp.value_apply_ae J),
        hq.eventually (Sobolev1JetLp.gradient_apply_ae J)] with x hvK hgK hK hvJ hgJ
      simp only [f, Sobolev1JetLp.candidateWeakFDeriv_apply, lineDeriv_translateTestFunction,
        translateTestFunction_apply, add_sub_cancel_right, hvK, hgK, hK, Function.comp_apply,
        hvJ, hgJ]
    _ = ∫ x in (⊤ : Opens E), f x ∂mu := integral_add_right_eq_self f h
    _ = 0 := hJ (translateTestFunction htop phi) v

end TranslateJet

end Sobolev

end TauCeti
