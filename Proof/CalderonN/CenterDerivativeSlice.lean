module

public import Proof.CalderonN.CenterJetCalculus

import Proof.CalderonN.SecondDerivativeCompositionBounds
import Proof.CalderonN.CurveAffineError
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Recover a quadratic spatial Taylor estimate for a center derivative
from the mixed jets of a locally smooth coefficient. -/

public section

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 30
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace CalderonN

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

end CalderonN
