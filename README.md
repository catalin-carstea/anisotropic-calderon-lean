# Anisotropic Calderón uniqueness in Lean

**Project authors: Cătălin I. Cârstea and Lauri Oksanen.**

Lean sources for full-boundary anisotropic Calderón uniqueness on the unit
ball in every dimension `n ≥ 3`. The metrics are smooth on `ℝⁿ` and equal to
the Euclidean metric outside the ball. Equality of their minimal Dirichlet
energies for every smooth real boundary datum implies a smooth isometry fixing
the exterior pointwise.

The theorem is `OAI.AnisotropicCalderonN.main`, in [`Solution.lean`](Solution.lean):

```lean
theorem main {n : ℕ} (hn : 3 ≤ n) (g₁ g₂ : MatrixField n)
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f) :
    ∃ Φ : Rn n ≃ Rn n, IsIsometryFixingExterior Φ g₁ g₂
```

Its ten definitions, in
[`Proof/AnisotropicCalderonN/Defs.lean`](Proof/AnisotropicCalderonN/Defs.lean),
are those of the three-dimensional comparator challenge with `Fin 3` replaced
by `Fin n`. [`Consumer.lean`](Consumer.lean) applies the theorem to show
rigidity of the Euclidean ball (`flat_of_euclidean_data`).

## The three-dimensional challenge

The case `n = 3` answers the comparator challenge of
[`l-oksanen/openai-calderon`](https://github.com/l-oksanen/openai-calderon),
commit `d1205fb493b3fbe04e55f72b76c6ff0761fb5a03`. The challenge statement and
its Comparator configuration are in [`ComparatorChallenges/`](ComparatorChallenges/).
The Lean sources use module headers and keep the original challenge definitions in
[`OAI/Analysis/AnisotropicCalderon/Defs.lean`](OAI/Analysis/AnisotropicCalderon/Defs.lean).
[`OAI/Analysis/AnisotropicCalderon/Main.lean`](OAI/Analysis/AnisotropicCalderon/Main.lean)
derives the challenge theorem `OAI.AnisotropicCalderon.main` from the
dimension-`n` theorem in a few lines.

Earlier versions of this repository proved the three-dimensional theorem
directly, with about 406,000 lines of Lean. That version remains in the Git
history (commit `0f09786`). The present proof covers every `n ≥ 3` with
about 160,000 lines in 1,248 files.

## Time and system requirements

Once Mathlib has been fetched with `lake exe cache get`, the project's own
1,248 files took about 30 minutes to build on a recent desktop with six Lean
threads; a serial build should take roughly one and a half hours. The
largest Lean process used about 5 GB of memory. Older or low-power computers take longer, and
building Mathlib from source instead of fetching its cache adds many hours.

Suggested starting requirements are:

| Resource | Recommendation |
| --- | --- |
| Software | Pinned Lean toolchain, Git, and network access for dependencies |
| Processor and OS | Modern 64-bit CPU on a [platform supported by Lean](https://lean-lang.org/doc/reference/latest/platforms/) |
| Memory | 16 GiB system RAM for a serial build; 32 GiB recommended for parallel builds |
| Free disk space | At least 20 GiB, preferably on an SSD |

These are planning recommendations; peak memory and completion time depend on
the machine and toolchain. The build command below uses one Lean thread to
reduce peak memory.

## Build and inspect the sources

Install [elan](https://github.com/leanprover/elan), then run from this directory:

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Check.lean
```

`lean-toolchain` selects Lean **4.35.0-rc3**. Mathlib and its dependencies are
locked by `lake-manifest.json`; the Mathlib revision is
`f6090c7095e1e56b3464c1daba5f24631f1290d2`. Dependency retrieval needs network
access. The used Tau Ceti sources are bundled here and need no separate checkout.

`Check.lean` prints the types and axiom dependencies of the dimension-`n`
theorem, the ball-rigidity caller and the three-dimensional challenge theorem.

The proof files use Lean's `module` system. The challenge files and the
three-dimensional bridge are ordinary files, which `allowNonModules` permits.

## Checking against the challenge

After the build, run the comparator that ships with Lake on the challenge's own
configuration:

```sh
lake comparator --config ComparatorChallenges/AnisotropicCalderon.json
```

It needs [bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`) on
`PATH`. It builds the challenge and the solution in a sandbox, checks that
`OAI.AnisotropicCalderon.main` has the same statement as in the challenge and
uses only `propext`, `Quot.sound` and `Classical.choice`, and replays the proof
through Lean's kernel. After a full build it took about ten minutes on a
recent desktop. A plain `lake build` does not build the challenge module.

To compare the 3D statement, Comparator configuration and toolchain with the
[challenge repository](https://github.com/l-oksanen/openai-calderon) at the
pinned commit (or at a revision given as argument), run

```sh
bash check-challenge.sh
```

The dimension-`n` challenge used for Palomar is in [`Challenge.lean`](Challenge.lean).
Use `lake comparator` from the repository root to check it with Lean and NanoDa.

## Reading the sources

- [Proof guide](docs/PROOF_GUIDE.md): principal files and the route to the theorem.
- [Tau Ceti attribution](THIRD_PARTY_NOTICES.md): bundled upstream code, authorship,
  revisions, modifications, and license.

## Scope

The result concerns full-boundary data on the unit ball of `ℝⁿ`, `n ≥ 3`, for
metrics Euclidean on the exterior. The broader arbitrary-boundary-patch
manuscript is background, outside the selected formalization target.

This repository contains the proof sources and build instructions. The
private project's workflow, check histories, review reports, build outputs,
and dependency caches are omitted. Building operates on the sources and pinned
dependencies, without the private workflow.

## License and citation

The project's original contributions are licensed under the
[BSD 3-Clause License](LICENSE). Bundled Tau Ceti sources retain their Apache
2.0 license and original copyright notices; other upstream material retains
its existing terms. See [third-party notices](THIRD_PARTY_NOTICES.md).

If you use or build upon this formalization in your research, please cite
Cătălin I. Cârstea and Lauri Oksanen, *Anisotropic Calderón uniqueness in Lean*.
Citation metadata is provided in [`CITATION.cff`](CITATION.cff).

## Acknowledgements

Cătălin I. Cârstea acknowledges support from Taiwan's National Science and
Technology Council (NSTC), award **113-2115-M-A49-018-MY3**. Lauri Oksanen
acknowledges European Union funding through the European Research Council's
**LoCal** project, award **101086697**, together with awards **359182**,
**347715**, and **353096** from the Research Council of Finland.
The authors' views are their own; the funders and the European Union bear no
responsibility for them.

We thank the [Tau Ceti project](https://github.com/TauCetiProject/TauCeti) and
its contributors for the analytic library used by this formalization. Their
99 bundled source files are upstream work, adapted for this project, with
their original copyright and author notices intact. See [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)
for revisions, modifications and license. We also acknowledge the Lean and
Mathlib developers and contributors.
