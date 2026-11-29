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

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Consequences of dominated convergence for Lebesgue integrals

This file records a squeeze principle: if `f n ≤ g n + h n` and the integrals of `g n` and
`h n` tend to `0`, so does the integral of `f n`; and the reverse Fatou lemma for integrals over
sets: the integrals of a function of finite integral over measurable sets `s n` have limit
superior at most its integral over `limsup s n`, the set of points lying in infinitely many
`s n`.

Bounded scalar coefficients converging almost everywhere preserve `L¹` convergence of
vector-valued sequences. This lets products pass to the limit when the coefficient convergence
is pointwise and the vector-valued factor converges only in `L¹`.

## Main statements

* `TauCeti.tendsto_lintegral_zero_of_le_add`: the integral of a function bounded by the sum of
  two functions with integrals tending to `0` tends to `0`.
* `TauCeti.tendsto_setLIntegral_enorm_add_sub`: `L¹` convergence on a set is preserved by sums.
* `TauCeti.tendsto_lintegral_enorm_smul_sub`: bounded, almost everywhere convergent scalar
  coefficients preserve `L¹` convergence in any seminormed module.
* `TauCeti.limsup_setLIntegral_le`: `limsup ∫⁻_{s n} f ≤ ∫⁻_{limsup s n} f` when the `s n` lie
  in a set over which `f` has finite integral.
* `TauCeti.tendsto_lintegral_filter_limsup_of_dominated_convergence`: dominated convergence of
  `∫⁻ x, F j x ∂μ` to `∫⁻ x, limsup (fun j ↦ F j x) l ∂μ` under almost-everywhere convergence to
  some limit, without requiring a globally named limit function.
-/

public section

namespace TauCeti

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If bounded coefficients `c i` converge almost everywhere to `c₀` and `g i → g₀` in `L¹`,
then `c i • g i → c₀ • g₀` in `L¹`. The coefficients lie in any seminormed ring `𝕜` and the
functions take values in any seminormed `𝕜`-module with multiplicative norm of scalar
multiplication. -/
theorem tendsto_lintegral_enorm_smul_sub {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {ν : Measure α} {M : ℝ≥0} {c : ℕ → α → 𝕜} {c₀ : α → 𝕜} {g : ℕ → α → E} {g₀ : α → E}
    (hc : ∀ i, AEStronglyMeasurable (c i) ν)
    (hg₀ : AEStronglyMeasurable g₀ ν) (hcM : ∀ i, ∀ᵐ x ∂ν, ‖c i x‖₊ ≤ M)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun i => c i x) atTop (𝓝 (c₀ x)))
    (hg₀int : ∫⁻ x, ‖g₀ x‖ₑ ∂ν ≠ ∞)
    (hgg : Tendsto (fun i => ∫⁻ x, ‖g i x - g₀ x‖ₑ ∂ν) atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ‖c i x • g i x - c₀ x • g₀ x‖ₑ ∂ν)
      atTop (𝓝 0) := by
  have hc₀ : AEStronglyMeasurable c₀ ν := aestronglyMeasurable_of_tendsto_ae atTop hc hlim
  -- the bound passes to the almost everywhere limit
  have hc₀M : ∀ᵐ x ∂ν, ‖c₀ x‖₊ ≤ M := (ae_all_iff.2 hcM).and hlim |>.mono fun x ⟨hx, hx'⟩ =>
    le_of_tendsto' ((continuous_nnnorm.tendsto _).comp hx') hx
  have hmeas (i : ℕ) : AEMeasurable (fun x => ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ) ν :=
    ((hc i).sub hc₀).enorm.mul hg₀.enorm
  have hC : Tendsto (fun i => ∫⁻ x, ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ ∂ν) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence' (fun x => (M + M) * ‖g₀ x‖ₑ)
      (F := fun i x => ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ) (f := 0) hmeas
      (fun i => (hcM i).and hc₀M |>.mono fun x ⟨hx, hx'⟩ => by
        dsimp only
        gcongr
        exact enorm_sub_le.trans (add_le_add (enorm_le_coe.2 hx) (enorm_le_coe.2 hx')))
      (by rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_ne_top (by simp) hg₀int)
      (hlim.mono fun x hx => by
        simpa [enorm_eq_nnnorm] using ENNReal.Tendsto.mul_const (hx.sub_const (c₀ x)).enorm
          (Or.inr (enorm_ne_top (x := g₀ x))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ENNReal.Tendsto.const_mul (a := M) hgg (Or.inr ENNReal.coe_ne_top)).add hC)
    (fun _ => zero_le) fun i => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← lintegral_add_right' _ (hmeas i)]
  refine lintegral_mono_ae ((hcM i).mono fun x hx => ?_)
  calc
    ‖c i x • g i x - c₀ x • g₀ x‖ₑ
      = ‖c i x • (g i x - g₀ x) + (c i x - c₀ x) • g₀ x‖ₑ := by
          congr 1
          rw [smul_sub, sub_smul]
          abel
    _ ≤ M * ‖g i x - g₀ x‖ₑ + ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ := ?_
  have htriangle (a b : E) : ‖a + b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := by
    simp only [enorm_eq_nnnorm, ← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact nnnorm_add_le _ _
  refine (htriangle _ _).trans (add_le_add ?_ (enorm_smul (c i x - c₀ x) (g₀ x)).le)
  rw [enorm_smul]
  gcongr
  exact enorm_le_coe.2 hx

end TauCeti
