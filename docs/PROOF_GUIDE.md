# Proof guide

This guide follows the proof of `OAI.AnisotropicCalderonN.main` from the
statement down to the local engine. Paths are relative to the repository root.

## Statement and callers

| File | Contents |
| --- | --- |
| [`Proof/AnisotropicCalderonN/Defs.lean`](../Proof/AnisotropicCalderonN/Defs.lean) | The ten definitions of the comparator challenge with `Fin 3` replaced by `Fin n` |
| [`Solution.lean`](../Solution.lean) | `OAI.AnisotropicCalderonN.main`, assembled from the four ball premises below |
| [`Consumer.lean`](../Consumer.lean) | `flat_of_euclidean_data`: rigidity of the Euclidean ball, a caller that exercises `main` |
| [`OAI/Analysis/AnisotropicCalderon/Main.lean`](../OAI/Analysis/AnisotropicCalderon/Main.lean) | The three-dimensional challenge theorem as the case `n = 3` |

## The ball argument

[`Proof/AnisotropicCalderonN/BallAssembly.lean`](../Proof/AnisotropicCalderonN/BallAssembly.lean)
states the four premises the argument needs (`BallProofPremises`) and
assembles them. Each metric has a Dirichlet Green kernel on the ball of
radius two, with responses to fixed sources in the annulus outside the unit
ball. Equal boundary energies make these exterior data agree, each kernel
carries source jets, and continuation from the exterior produces an isometry
of the ball. `BallIsometry.extend` extends it by the identity to all of `ℝⁿ`.

| Premise | Main file |
| --- | --- |
| Dirichlet problem and Green kernels on the ball (`dirichlet`) | [`BallGreen.lean`](../Proof/AnisotropicCalderonN/BallGreen.lean), with `BallData`, `WeakBall*`, `Green*` |
| Equal energies give equal exterior data (`commonExterior`) | [`GreenAgreement.lean`](../Proof/AnisotropicCalderonN/GreenAgreement.lean), with `ExteriorEnergy`, `ExteriorAgreement` |
| Source jets of Green kernels (`sourceJets`) | [`SourceJets.lean`](../Proof/AnisotropicCalderonN/SourceJets.lean), with `SourceJet*`, `SourceSeparation` |
| Continuation into the ball (`continuation`) | [`BallContinuation.lean`](../Proof/AnisotropicCalderonN/BallContinuation.lean), with `LocalMatches`, `MatchGeometry`, `TouchingBallExtension` |

## The local engine

Continuation moves the region where the metrics agree inward one small ball at
a time. Each step is Theorem 3.1 of the manuscript, proved in
[`Proof/CalderonN/CheckedLocalExtension.lean`](../Proof/CalderonN/CheckedLocalExtension.lean)
as `CalderonN.localMetricExtension`: in a common harmonic chart, metrics that
agree on an open set touching the boundary of the chart domain, with equal Green
kernels there, agree on a neighbourhood of the origin. Its key estimate is
Proposition 5.3 (`CalderonN.coercivity` in the same file), a coercivity bound
for the moving-trace operator.

| Folder | Role |
| --- | --- |
| `Proof/CalderonN/` | Theorem 3.1 and Proposition 5.3 with their supporting analysis: harmonic coordinates, geodesic and normal-map jets, moving traces, spherical-harmonic multipliers, Green-kernel jets |
| `Proof/CalderonN/BallRegularity/` | Elliptic regularity on balls |
| `Proof/CalderonPatch/` | Chart changes, point distributions and Green off-pole jets used by the engine |
| `Proof/Archive/` | Polynomial and Fischer-space estimates used by the coercivity proof |
| `Proof/ReleasedAnalysis/TauCeti/`, `Proof/PriorAnalysis/TauCeti/`, `Proof/LocalMetricExtension/ODE/` | Bundled Tau Ceti analysis: Sobolev spaces, weak derivatives, energy forms, ODE flows. See [THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md) |

## Mathematical source

The route follows the OpenAI manuscript *Smooth anisotropic uniqueness in the
Calderón problem from one boundary patch* (September 24, 2026), specialized to
full-boundary data on the unit ball. The boundary-determination and cap
constructions of the general manuscript are not needed in this setting.
