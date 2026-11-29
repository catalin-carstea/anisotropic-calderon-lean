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

public import Proof.ReleasedAnalysis.TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Relative-integrability lemmas from Tau Ceti revision
4d91513e4d30746eb1fa96658c18e051c772e55e as released with
arxiv-2610.13592-lean revision 4cfcab036aedbb4f825a3aeb366da12fe5673ddd. -/

public section

open Set
open scoped Topology

namespace MeasureTheory

end MeasureTheory

namespace MeasureTheory.LocallyIntegrableOn

variable {X E 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {μ : Measure X} {s : Set X} {f : X → 𝕜} {g : X → E}

end MeasureTheory.LocallyIntegrableOn
