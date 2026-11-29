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

import Proof.ReleasedAnalysis.TauCeti.MeasureTheory.Function.LocallyIntegrableOperations

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Proof.ReleasedAnalysis.TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Additional lemmas for the Bochner integral

This file records general-purpose lemmas for Bochner integrals, including bridges between
real-valued Bochner integrals and extended-nonnegative Lebesgue integrals, as well as inequalities
for set and probability integrals.

## Continuous additive maps

* `AddMonoidHom.integral_comp_comm` commutes integration with a continuous additive map
  between real Banach spaces.

## Bounded multipliers

* `MeasureTheory.norm_integral_smul_le_of_support_subset`: a multiplier `g` bounded by `K` on a
  set containing the support of an integrable `f` gives `‖∫ g • f‖ ≤ K ∫ ‖f‖`.

## Differences of integrals

* `TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub` bounds the difference
  of two integrals by the integral of the norm of the difference, with no integrability
  assumption.

## Counting measures of multisets

* `Multiset.integrable_sum_map_dirac` and `Multiset.integral_sum_map_dirac`: every function is
  integrable against the counting measure `∑_{x ∈ s} δₓ` of a multiset `s`, with integral the sum
  of its values over `s`. Its measure-level facts are in `TauCeti.MeasureTheory.Measure.Dirac`.

## Measures carried by the roots of a polynomial

* `measure_compl_roots_eq_zero_of_integral_norm_eval_sq_eq_zero`: a measure against which the
  integrable function `|p|²` has integral zero is carried by the roots of the nonzero
  polynomial `p`.

## Positive parts

* `ofReal_integral_le_lintegral_ofReal` bounds the positive part of a real-valued
  function's integral by the integral of its pointwise positive part.
* `ofReal_integral_sq_div_le_lintegral_enorm` bounds `∫ h² / C` by the `L¹` norm `∫⁻ ‖h‖ₑ` of
  a real-valued function `h` with `|h| ≤ C` almost everywhere.
* `lintegral_ofReal_eq_one` gives a probability density (almost everywhere nonnegative, with
  integral one) total extended mass one.
* `ofReal_integral_add_ofReal_integral_le` adds the positive parts of two integrals `∫ F` and
  `∫ G` whose integrands satisfy `0 ≤ F ≤ N` and `F + G ≤ N` almost everywhere, for an
  integrable function `N`.
* `integral_min_le_left` and `integral_le_integral_max` compare the integral of an integrable
  function with that of its pointwise minimum or maximum with another integrable function.
* `ofReal_setIntegral_norm_sq_eq` reads the set integral of `‖f‖²` in `ℝ≥0∞` as the lower
  integral of `‖f‖ₑ ^ 2`.
* `toReal_lintegral_coe_eq_integral` identifies `(∫⁻ ω, (f ω : ℝ≥0∞) ∂μ).toReal` with
  `∫ ω, (f ω : ℝ) ∂μ` for any almost-everywhere measurable `f : Ω → ℝ≥0`.

## Exponentials

* `integrable_exp_neg_of_ae_nonneg` shows that the negative exponential of an almost-everywhere
  nonnegative function is integrable on a finite measure space.

## Set and probability integrals

* `nonpos_nonneg_of_mem_Icc_of_integral_eq_zero`: a mean zero random variable with values in
  `[a, b]` has `a ≤ 0 ≤ b`.
* `setIntegral_norm_add_sq_le` integrates the pointwise bound
  `‖g + h‖² ≤ 2 ‖g‖² + 2 ‖h‖²` over a set.
* `setIntegral_norm_sub_sq_le_add_of_le` transfers a square-mean decay estimate from `K` on a
  pair of sets `s ⊆ S` to any `f` close to `K` in square mean on `S`.
* `sq_setIntegral_le_measureReal_mul_setIntegral_sq` is Cauchy--Schwarz for a real-valued set
  integral, in squared form; on a probability space, with `S` the whole space, it is the
  second-moment lower bound `(∫ f)² ≤ ∫ f²`.
* `measureReal_inter_lt_le_setIntegral_max_sub_sq_div` is Chebyshev's inequality for truncations:
  the level set `{l < g}` in `s` has measure at most `∫_s ((g - k)⁺)² / (l - k)²`.
* `ae_le_of_setIntegral_max_sub_sq_eq_zero` gives `g ≤ k` almost everywhere on `s` when the
  squared truncation `((g - k)⁺)²` has zero integral over `s`.
* `integral_sq_le_two_mul_integral_sq_add` and `sqrt_integral_sq_le_of_ae_abs_sub_le`: if `u²` is
  integrable and `|u - g| ≤ W` almost everywhere for a finite measure `ν` (with `0 ≤ W` for the
  second), then `∫ g² ≤ 2 ∫ u² + 2 W² ν(univ)` and `√∫ g² ≤ √2 √∫ u² + √2 W √(ν univ)`.
* `measure_eq_zero_of_integral_eq_zero_of_ae_pos`: a measure against which an integrable, almost
  everywhere positive function has integral zero is zero.
* `setIntegral_rpow_le_rpow_mul_setIntegral_rpow` interpolates `L^q` between `L^∞` and `Lᵖ`:
  `∫_s w^q ≤ F^{q-p} ∫_t wᵖ` for `0 ≤ F`, `p ≤ q`, `q ≠ 0`, `wᵖ` integrable on `t`, `0 ≤ w`
  almost everywhere on `t` and `w ≤ F` almost everywhere on `s ⊆ t`.
* `setIntegral_le_setIntegral_sq_mul_of_eqOn` compares an integral over a set with a weighted
  integral over a larger set, for a weight in `[0, 1]` almost everywhere on the larger set and
  equal to one on the smaller set.
* `integral_max_sub_sq_le_mul_measureReal` bounds the integral of the squared truncation
  `((f - l)⁺)²` of a function `f ≤ M` by `(M - l)²` times the measure of `{l ≤ f}`.
* `exists_mem_sub_div_lt_of_sub_lt_integral`: if `f ≤ M` on a probability space has integral
  within `δ` of `M`, then `f` comes within `δ / μ B` of `M` on every set `B` of positive mass.

## `L¹` convergence

`L¹` convergence is often produced in the Bochner form `∫ ω, ‖f i ω - g ω‖ ∂μ → 0` but consumed
in the seminorm form `eLpNorm (f i - g) 1 μ → 0` (for instance by
`MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`).

* `tendsto_eLpNorm_one_of_tendsto_integral_norm_sub` converts the former into the latter.
* `tendsto_lintegral_enorm_of_tendsto_integral_norm` converts the vanishing of the
  integrals of `‖f j‖` over sets `B j`, for `f j` eventually integrable on `B j`, into that
  of the lower Lebesgue integrals of `‖f j‖ₑ`.

The conversion is `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, whose home is
`Mathlib.MeasureTheory.Integral.Bochner.Basic`, plus continuity of `ENNReal.ofReal` at `0`.

* `tendsto_integral_smul_of_tendsto_lintegral_enorm_sub` turns `L¹(s)` convergence into
  convergence of integrals against an almost everywhere bounded scalar multiplier vanishing
  almost everywhere outside `s`.
* `TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub`: uniform convergence on a set of finite
  measure sends the lower integrals `∫⁻_s ‖f i - g‖ₑ` to `0`, which is `L¹` convergence on that set
  when the differences are almost everywhere strongly measurable.
* `TendstoUniformly.tendsto_integral_smul_of_integrable`: integrals against a fixed integrable
  weight `w` converge along any filter when scalar multipliers, in a space acting boundedly on the
  codomain of `w`, converge uniformly to `f`, with `f • w` integrable and the products `fs i • w`
  eventually almost everywhere strongly measurable.
* `tendsto_integral_smul_of_tendstoUniformlyOn`: integrals against a continuous weight with
  compact support in an open set `Ω` pass to limits of maps continuous on `Ω` that converge
  uniformly on the support of the weight.
* `norm_integral_smul_sub_integral_smul_le` bounds the change of such an integral when the weight
  is perturbed uniformly on a set of finite measure.

## Tail lower bounds

A function on the real line whose norm stays above a positive constant on a set of infinite
measure cannot be integrable there.

* `not_integrableOn_Ioi_of_eventually_le_norm` is the half-line form, and
  `not_integrable_of_eventually_le_atTop` is its real-valued Lebesgue-integrability consequence.
* `not_memLp_of_tendsto_norm_atTop` and `not_memLp_of_tendsto_norm_atBot`: a function whose norm
  tends to infinity at one end of the line lies in no `Lᵖ` with `0 < p ≤ ∞`.

## Reflection across the origin

* `integrable_comp_abs` extends integrability on the positive half-line to an even function on the
  whole real line by reflection.

## Kernel averages on the real line

* `integral_kernel_mem_Icc_of_antitoneOn` squeezes the average of a function against a probability
  density supported in `[-ε, 0]` between the function's values at `t + ε` and `t`, given only
  antitonicity on the sampled interval `[t, t + ε]`.

## Almost-everywhere disjoint finite unions

Mathlib's `MeasureTheory.integral_biUnion_finset` splits an integral over a finite union into a
sum, but asks for genuinely measurable and genuinely disjoint pieces. A family of translates of
a fundamental domain need satisfy neither: they overlap on a null set, and
`MeasureTheory.IsFundamentalDomain` records its pieces as `MeasureTheory.NullMeasurableSet`,
pairwise `MeasureTheory.AEDisjoint`, rather than as disjoint measurable sets.

* `integral_biUnion_finset₀` is the almost-everywhere form, in the `₀` convention of
  `MeasureTheory.lintegral_biUnion_finset₀`.

Adapted from the AINTLIB `LeanModularForms` project,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>, commit
`6d87d596a5372d5b122c47b7082d4c3afa9b7c3b`, Apache-2.0 —
`HeckeRIngs/GL2/AdjointTheory/SummandAdjoint.lean`, `setIntegral_biUnion_finset_ae`, where it is
stated for the same purpose. The name here follows the Mathlib lemma it weakens rather than that
source's.
-/

public section

noncomputable section

open MeasureTheory Filter TopologicalSpace

open scoped ENNReal NNReal Function Topology

namespace Multiset

variable {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [NormedAddCommGroup E]

end Multiset

namespace TauCeti

namespace MeasureTheory

/-- If `a i → b` in `L¹(s)`, then the integrals `∫ x, c x • a i x ∂μ` converge to
`∫ x, c x • b x ∂μ` for an almost everywhere bounded scalar multiplier `c` vanishing
almost everywhere outside `s`.
The approximating pairings need only be eventually integrable, and the limiting pairing
needs only to be almost everywhere strongly measurable. -/
theorem tendsto_integral_smul_of_tendsto_lintegral_enorm_sub {α 𝕜 F ι : Type*}
    [MeasurableSpace α] [NormedField 𝕜] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace 𝕜 F] {μ : Measure α} {s : Set α} {l : Filter ι}
    {c : α → 𝕜} {K : ℝ}
    (hK : ∀ᵐ x ∂μ, ‖c x‖ ≤ K) (hcsupp : ∀ᵐ x ∂μ, x ∉ s → c x = 0)
    {a : ι → α → F} {b : α → F} (ha : ∀ᶠ i in l, Integrable (fun x => c x • a i x) μ)
    (hb : AEStronglyMeasurable (fun x => c x • b x) μ)
    (hab : Tendsto (fun i => ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, c x • a i x ∂μ) l (𝓝 (∫ x, c x • b x ∂μ)) := by
  refine tendsto_integral_of_L1 (fun x => c x • b x) hb ha ?_
  have hlim : Tendsto (fun i => ENNReal.ofReal K * ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ) l
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hab
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun i => ?_
  calc ∫⁻ x, ‖c x • a i x - c x • b x‖ₑ ∂μ
      ≤ ∫⁻ x, s.indicator (fun x => ENNReal.ofReal K * ‖a i x - b x‖ₑ) x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hK, hcsupp] with x hxK hxsupp
        rw [← smul_sub]
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs, enorm_smul]
          gcongr
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hxK
        · simp [Set.indicator_of_notMem hxs, hxsupp hxs]
    _ ≤ ∫⁻ x in s, ENNReal.ofReal K * ‖a i x - b x‖ₑ ∂μ :=
        lintegral_indicator_le _ _
    _ = ENNReal.ofReal K * ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end MeasureTheory

end TauCeti
