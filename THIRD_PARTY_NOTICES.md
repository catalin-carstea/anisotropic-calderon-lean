# Third-party code and attribution

The formalization project authors are Cătălin I. Cârstea and Lauri Oksanen.
This authorship credit does not attribute upstream library code to them.

## Tau Ceti

The 99 Lean files listed below derive from the
[Tau Ceti project](https://github.com/TauCetiProject/TauCeti). They were
written by the Tau Ceti contributors, whose copyright and author notices are
preserved at the top of each file. They are distributed under the
[Apache License, Version 2.0](licenses/TauCeti-Apache-2.0.txt); a copy of the
license also sits in each folder that holds them
([`Proof/ReleasedAnalysis/TauCeti/`](Proof/ReleasedAnalysis/TauCeti/LICENSE),
[`Proof/PriorAnalysis/TauCeti/`](Proof/PriorAnalysis/TauCeti/LICENSE),
[`Proof/LocalMetricExtension/ODE/`](Proof/LocalMetricExtension/ODE/LICENSE)).
Two further files with the Tau Ceti header sit in `Proof/CalderonN/`.

They reached this project by two routes:

- most were bundled with the earlier three-dimensional formalization in this
  repository (Tau Ceti revision `d87e7f1676050bccc88913a473d5aae77156313c`);
- 23 files, marked below, were bundled with the conformal Poisson
  formalization of Cătălin I. Cârstea, Tony Liimatainen, Yi-Hsuan Lin and
  William Trad,
  [`catalin-carstea/arxiv-2610.13592-lean`](https://github.com/catalin-carstea/arxiv-2610.13592-lean/tree/4cfcab036aedbb4f825a3aeb366da12fe5673ddd)
  at `4cfcab036aedbb4f825a3aeb366da12fe5673ddd`, which records Tau Ceti
  revision `4d91513e4d30746eb1fa96658c18e051c772e55e`. Only Tau Ceti code from
  that package is included here.

Module paths were adapted to this project's layout in every file. 81 files,
marked "modified", were changed further for this formalization: depending on
the file, declarations it does not use were removed, imports were adjusted and
proofs were rewritten. Each modified file says so in a notice below its
copyright header. The provenance note in each file names the earlier bundle it
was taken from; earlier development also adapted imports and some results.

`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/InvariantTranslation.lean`
carries no Tau Ceti header. It was written for this project and sits in that
folder only because it extends the Tau Ceti Sobolev files.

The almost-everywhere finite-union integration lemma in
[`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Integral/Bochner/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Integral/Bochner/Basic.lean)
records that it is adapted from the AINTLIB `LeanModularForms` project
(commit `6d87d596a5372d5b122c47b7082d4c3afa9b7c3b`, Apache 2.0).

## Other dependencies and source material

Lean and Mathlib are dependencies developed by their respective contributors.
Mathlib and its transitive packages are retrieved at the revisions in
`lake-manifest.json`; their sources and licenses are provided by those packages.

The ten defining declarations and the three-dimensional theorem statement come
from [`l-oksanen/openai-calderon`](https://github.com/l-oksanen/openai-calderon),
commit `d1205fb493b3fbe04e55f72b76c6ff0761fb5a03`; the dimension-`n`
definitions replace `Fin 3` by `Fin n`. The mathematical route follows the
OpenAI manuscript
[*Smooth anisotropic uniqueness in the Calderón problem from one boundary patch*](https://github.com/openai/math/blob/main/preprints/Smooth-Anisotropic-Uniqueness-in-the-Calderon-Problem-from-One-Boundary-Patch-September-24-2026/paper.pdf).
The project's own proof modules were developed with AI assistance.

The project's original contributions are licensed under the
[BSD 3-Clause License](LICENSE). Upstream material retains its existing
copyright and license terms.

## Tau Ceti files

- [`Proof/CalderonN/DetIdentity.lean`](Proof/CalderonN/DetIdentity.lean)
- [`Proof/CalderonN/IntervalDistributionConstancy.lean`](Proof/CalderonN/IntervalDistributionConstancy.lean)
- [`Proof/LocalMetricExtension/ODE/Analysis/Calculus/BumpFunction/FiniteDimension.lean`](Proof/LocalMetricExtension/ODE/Analysis/Calculus/BumpFunction/FiniteDimension.lean) (modified)
- [`Proof/LocalMetricExtension/ODE/Analysis/Calculus/ContinuousMap.lean`](Proof/LocalMetricExtension/ODE/Analysis/Calculus/ContinuousMap.lean) (modified)
- [`Proof/LocalMetricExtension/ODE/Analysis/ODE/GlobalSolution.lean`](Proof/LocalMetricExtension/ODE/Analysis/ODE/GlobalSolution.lean) (modified)
- [`Proof/LocalMetricExtension/ODE/Analysis/ODE/InitialCondition.lean`](Proof/LocalMetricExtension/ODE/Analysis/ODE/InitialCondition.lean) (modified)
- [`Proof/LocalMetricExtension/ODE/Analysis/ODE/SmoothParameter.lean`](Proof/LocalMetricExtension/ODE/Analysis/ODE/SmoothParameter.lean) (modified)
- [`Proof/LocalMetricExtension/ODE/MeasureTheory/Integral/Cosh.lean`](Proof/LocalMetricExtension/ODE/MeasureTheory/Integral/Cosh.lean)
- [`Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Embedding.lean`](Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Embedding.lean) (modified)
- [`Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Mollification/Basic.lean`](Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Mollification/Basic.lean) (modified)
- [`Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Mollification/Interior.lean`](Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Mollification/Interior.lean) (modified)
- [`Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Wkp/Approximation.lean`](Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Wkp/Approximation.lean) (modified)
- [`Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Wkp/LocalApproximation.lean`](Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Wkp/LocalApproximation.lean) (modified)
- [`Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Wkp/Mollification.lean`](Proof/PriorAnalysis/TauCeti/Analysis/Sobolev/Wkp/Mollification.lean) (modified)
- [`Proof/PriorAnalysis/TauCeti/MeasureTheory/Function/Lp/LocalApproximateIdentity.lean`](Proof/PriorAnalysis/TauCeti/MeasureTheory/Function/Lp/LocalApproximateIdentity.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/BumpFunction/Average.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/BumpFunction/Average.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/BumpFunction/Cutoff.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/BumpFunction/Cutoff.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/Gradient.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/Gradient.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/IteratedGradient.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/IteratedGradient.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/LineDeriv/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/LineDeriv/Basic.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/SegmentIncrement.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Calculus/SegmentIncrement.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Distribution/TestFunction/LineDeriv.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Distribution/TestFunction/LineDeriv.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Distribution/TestFunction/PartitionOfUnity.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Distribution/TestFunction/PartitionOfUnity.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Distribution/TestFunction/Translation.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Distribution/TestFunction/Translation.lean)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/InnerProductSpace/LaxMilgram.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/InnerProductSpace/LaxMilgram.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Normed/Group/Prod.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Normed/Group/Prod.lean)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Normed/Lp/ProdLp.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Normed/Lp/ProdLp.lean)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/DirichletProblem.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/DirichletProblem.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Ellipticity/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Ellipticity/Basic.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Ellipticity/Energy.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Ellipticity/Energy.lean)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Ellipticity/LipschitzReading.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Ellipticity/LipschitzReading.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Basic.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Continuity.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Continuity.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Integrated/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Integrated/Basic.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Integrated/Symmetry.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Integrated/Symmetry.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/InvariantDifferenceQuotient.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/InvariantDifferenceQuotient.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Linearity.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Linearity.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Measurability.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Measurability.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Sobolev.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/Sobolev.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/VariableLp.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyForm/VariableLp.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyLowerBounds.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/EnergyLowerBounds.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/LowerOrder.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/LowerOrder.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Regularity/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Regularity/Basic.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Regularity/InvariantDirection.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Regularity/InvariantDirection.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Regularity/SmoothCutoff.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/Regularity/SmoothCutoff.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/SymmetricEnergy.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/PDE/SymmetricEnergy.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/CompactSupport.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/CompactSupport.lean)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/DifferenceQuotient.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/DifferenceQuotient.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/GraphStep.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/GraphStep.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Leibniz.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Leibniz.lean)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Poincare/Slab.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Poincare/Slab.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Poincare/W1p0.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Poincare/W1p0.lean)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/TestFunctionLp.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/TestFunctionLp.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Translation.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Translation.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Basic.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/ChainRule.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/ChainRule.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/CompactSupport.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/CompactSupport.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Density.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Density.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/DifferenceQuotient.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/DifferenceQuotient.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Extension.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Extension.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/InvariantDifferenceQuotient.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/InvariantDifferenceQuotient.lean) (via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/LevelSet.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/LevelSet.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Mollification.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Mollification.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Multiplication.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Multiplication.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Restriction.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Restriction.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Translation.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Translation.lean)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Truncation.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Truncation.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/VanishingBoundary.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/VanishingBoundary.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Zero.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/W1p/Zero.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/WeakDeriv/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/WeakDeriv/Basic.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/WeakDeriv/Limit.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/WeakDeriv/Limit.lean) (via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/WeakDeriv/Local.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/WeakDeriv/Local.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/WeakDeriv/Symmetry.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/WeakDeriv/Symmetry.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/WeakDeriv/Translation.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/WeakDeriv/Translation.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Wkp/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Wkp/Basic.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Wkp/Classical.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Wkp/Classical.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Wkp/Restriction.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Wkp/Restriction.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Wkp/SecondOrder.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Wkp/SecondOrder.lean)
- [`Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Wkp/Zero.lean`](Proof/ReleasedAnalysis/TauCeti/Analysis/Sobolev/Wkp/Zero.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/Data/ENNReal/Inv.lean`](Proof/ReleasedAnalysis/TauCeti/Data/ENNReal/Inv.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/LinearAlgebra/Matrix/ToQuadraticForm.lean`](Proof/ReleasedAnalysis/TauCeti/LinearAlgebra/Matrix/ToQuadraticForm.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/LocallyIntegrable.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/LocallyIntegrable.lean)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/LocallyIntegrableOperations.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/LocallyIntegrableOperations.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/ApproximateIdentity.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/ApproximateIdentity.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/BilinearForm.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/BilinearForm.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/CompMeasurePreservingEquiv.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/CompMeasurePreservingEquiv.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/DominatedConvergence.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/DominatedConvergence.lean)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/Exponent.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/Exponent.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/ExtendByZero.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/ExtendByZero.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/L1Convergence.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/L1Convergence.lean) (via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/LIntegralRpow.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/LIntegralRpow.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/MollificationBridge.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/MollificationBridge.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/Norm.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/Norm.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/Restriction.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/Restriction.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/Translation.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/Lp/Translation.lean) (modified)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/UnifTight.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Function/UnifTight.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Integral/Bochner/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Integral/Bochner/Basic.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Integral/Lebesgue/DominatedConvergence.lean`](Proof/ReleasedAnalysis/TauCeti/MeasureTheory/Integral/Lebesgue/DominatedConvergence.lean) (modified, via conformal Poisson package)
- [`Proof/ReleasedAnalysis/TauCeti/Topology/MetricSpace/Lipschitz/Basic.lean`](Proof/ReleasedAnalysis/TauCeti/Topology/MetricSpace/Lipschitz/Basic.lean) (via conformal Poisson package)
