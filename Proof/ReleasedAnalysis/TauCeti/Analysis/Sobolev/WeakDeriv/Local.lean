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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Proof.ReleasedAnalysis.TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Separation.Regular
import Proof.ReleasedAnalysis.TauCeti.MeasureTheory.Function.LocallyIntegrableOperations
import Proof.ReleasedAnalysis.TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Locality of weak derivatives

A weak derivative on an open domain can be detected on all open subdomains whose closures
are compact and contained in the domain. No boundary regularity or boundedness of the domain
is needed. Thus completeness, local integrability, and the test-function identities defining
the weak derivative can be verified on relatively compact subdomains.

For arbitrary normed domains, a fixed candidate is a weak derivative if it is one near every
point, and the existence of a weak Fréchet derivative is local. In particular weak derivatives can
be checked on any open cover, including overlapping covers of unbounded domains. When the domain is
not finite dimensional, every test function vanishes, so the test-function identities hold
trivially and only completeness and local integrability remain to be glued. The open-cover
equivalences assume a complete codomain, since an empty cover cannot supply the completeness
required by the weak-derivative predicate.

In a finite-dimensional domain with its Borel measurable space, local weak Fréchet derivative
fields need not be given by a fixed global candidate: uniqueness makes them agree almost
everywhere on overlaps, and they assemble into a global weak derivative. A countable subcover
suffices even when the original cover is uncountable. Among the locality and gluing results, this
uniqueness-based gluing is the only one that needs finite dimension; the cutoff theorem
`HasWeakFDerivOn.exists_open_memLp_indicator` below also assumes it.

## Main results

* `hasWeakLineDerivOn_iff_forall_isCompact_closure`: detection of weak directional derivatives.
* `hasWeakFDerivOn_iff_forall_isCompact_closure`: detection of weak Fréchet derivatives.
* `hasWeakLineDerivOn_iff_locally` and `hasWeakFDerivOn_iff_locally`: neighborhood locality.
* `hasWeakLineDerivOn_iSup_iff` and `hasWeakFDerivOn_iSup_iff`: open-cover locality.
* `exists_hasWeakFDerivOn_iSup`: gluing local derivative fields up to almost-everywhere equality.
* `exists_hasWeakFDerivOn_iff_locally`: local existence is equivalent to global existence.
* `HasWeakFDerivOn.exists_open_memLp_indicator`: a compact subset of the domain has an open
  neighborhood on which the weakly differentiable pair is integrable, with compactly supported
  zero extension.

## Attribution

The reduction to relatively compact subdomains follows Mathlib's
`exists_open_between_and_isCompact_closure`, which places each test function's compact support
inside a single testing subdomain.
Open-cover locality uses `AddMonoidHom.eq_zero_of_locally_vanishing`, the finite
partition-of-unity localization API for test functions.
Derivative-field gluing uses `exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter` after
Mathlib's `isOpen_iUnion_countable` reduces the cover to a sequence.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {u u' : E → F} {v : E}

section RelativelyCompact

variable [LocallyCompactSpace E]

/-- Weak directional derivatives are detected on relatively compact open subdomains.
The closure of each testing subdomain must lie inside `Ω`. Completeness and local
integrability need not be assumed separately: they follow from the subdomain hypotheses,
including the empty subdomain when `Ω` is empty. -/
theorem hasWeakLineDerivOn_iff_forall_isCompact_closure :
    HasWeakLineDerivOn μ Ω u u' v ↔
      ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
        HasWeakLineDerivOn μ V u u' v := by
  constructor
  · intro h V _ hV
    exact h.mono (subset_closure.trans hV)
  · intro h
    have hc : CompleteSpace F :=
      (h ⊥ (by simp) (by simp)).completeSpace
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨hc,
      locallyIntegrableOn_iff_forall_isCompact_closure.2
        (fun V hVc hVΩ => (h V hVc hVΩ).locallyIntegrableOn),
      locallyIntegrableOn_iff_forall_isCompact_closure.2
        (fun V hVc hVΩ => (h V hVc hVΩ).locallyIntegrableOn_deriv), ?_⟩
    intro φ
    obtain ⟨V, hVo, hφV, hVΩ, hVc⟩ :=
      exists_open_between_and_isCompact_closure φ.hasCompactSupport Ω.isOpen φ.tsupport_subset
    exact (h ⟨V, hVo⟩ hVc hVΩ).integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩

/-- Weak Fréchet derivatives are detected on relatively compact open subdomains.
The equivalence holds for arbitrary real normed codomain and measure, without assumptions on the
boundary of the domain. -/
theorem hasWeakFDerivOn_iff_forall_isCompact_closure {U : E → E →L[ℝ] F} :
    HasWeakFDerivOn μ Ω u U ↔
      ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
        HasWeakFDerivOn μ V u U := by
  constructor
  · intro h V _ hV
    exact h.mono (subset_closure.trans hV)
  · intro h
    refine hasWeakFDerivOn_iff.2 fun v =>
      hasWeakLineDerivOn_iff_forall_isCompact_closure.2 ?_
    intro V hVc hVΩ
    exact (h V hVc hVΩ).hasWeakLineDerivOn v

end RelativelyCompact

section OpenCover

variable [OpensMeasurableSpace E] [CompleteSpace F]

end OpenCover

section Gluing

variable [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F]

end Gluing

section Cutoff

open Metric

variable [FiniteDimensional ℝ E] [BorelSpace E]

end Cutoff

end TauCeti
