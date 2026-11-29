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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Weak gradients on level sets

For `1 ≤ p < ∞`, the weak gradient of a Sobolev function vanishes almost everywhere on
each of its level sets. Consequently, the weak gradients of two Sobolev functions agree
almost everywhere on the set where their values agree.

The level may be any real number, including on domains of infinite measure. These locality
statements apply to measurable level sets, which need not contain any open set. They remove
the ambiguity of truncation gradients at a threshold and support continuity of positive
truncation in the Sobolev norm.

If the superlevel sets `{u > l}`, `l > k`, have finite measure and `u > k` on a set of positive
measure, then there are levels
`lⱼ ≥ k`, each exceeded by `u` on a set of positive measure, along which the measure of
`{u > lⱼ, ∇u ≠ 0}` tends to zero. This is the measure-theoretic input of the weak maximum
principle with bounded drift.

The same holds for the classical gradient of a `C¹` function, which is read off from the weak
statement on small balls. In particular a level set of a `C¹` function on which its derivative
does not vanish is null.
-/

public section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Gradient Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

theorem W1p.value_neg_ae (u : W1p mu Omega p) :
    W1p.value (-u) =ᵐ[mu.restrict Omega] -(W1p.value u : E → ℝ) := by
  rw [← W1p.valueL_apply, map_neg, W1p.valueL_apply]
  exact Lp.coeFn_neg _

/-- The weak gradient vanishes almost everywhere on every level set, for `1 ≤ p < ∞`.
The level may be any real number, even when `Ω` has infinite measure. -/
theorem W1p.gradient_ae_eq_zero_on_level_set (hp : p ≠ ∞) (u : W1p mu Omega p) (k : ℝ) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = k → W1p.gradient u x = 0 := by
  classical
  have hneg := W1p.value_neg_ae u
  have hconst : HasWeakFDerivOn mu Omega (fun _ : E => k) 0 :=
    hasWeakFDerivOn_iff.2 fun _ => hasWeakLineDerivOn_const k
  have hsplit := (W1p.hasWeakFDerivOn_posPartAbove hp k u).sub
    (W1p.hasWeakFDerivOn_posPartAbove hp (-k) (-u))
  have hvalue :
      (fun x => max (W1p.value u x - k) 0) -
          (fun x => max (W1p.value (-u) x - -k) 0) =ᵐ[mu.restrict Omega]
        (fun x => W1p.value u x - k) := by
    filter_upwards [hneg] with x hx
    simpa only [Pi.sub_apply, hx, Pi.neg_apply, neg_sub_neg, posPart_def, negPart_def,
      neg_sub] using posPart_sub_negPart (W1p.value u x - k)
  have hderiv := ((W1p.hasWeakFDerivOn u).sub hconst).ae_eq (hsplit.congr_ae hvalue)
  filter_upwards [hneg, hderiv] with x hnegx hx
  intro hlevel
  have hpos : {y | k < W1p.value u y}.indicator (⇑(W1p.gradient u)) x = 0 :=
    indicator_of_notMem (by simpa only [mem_ofPred_eq, hlevel] using lt_irrefl k) _
  have hneg : {y | -k < W1p.value (-u) y}.indicator (⇑(W1p.gradient (-u))) x = 0 :=
    indicator_of_notMem
      (by simpa only [mem_ofPred_eq, hnegx, Pi.neg_apply, hlevel] using lt_irrefl (-k)) _
  have hz : innerSL ℝ (W1p.gradient u x) = 0 := by
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, hpos, hneg, map_zero] using hx
  exact innerSL_inj.mp (hz.trans (map_zero _).symm)

/-- At a level `k`, the jet of a Sobolev function has zero gradient almost everywhere on the
level set of its value. -/
theorem W1p.snd_ae_eq_zero_of_fst_eq (hp : p ≠ ∞) (u : W1p mu Omega p) (k : ℝ) :
    ∀ᵐ x ∂mu.restrict Omega, ((u : Sobolev1JetLp mu Omega p) x).fst = k →
      ((u : Sobolev1JetLp mu Omega p) x).snd = 0 := by
  filter_upwards [W1p.value_apply_ae u, W1p.gradient_apply_ae u,
    W1p.gradient_ae_eq_zero_on_level_set hp u k] with x hv hg hz
  intro hx
  rw [← hg]
  exact hz (hv.trans hx)

end TauCeti
