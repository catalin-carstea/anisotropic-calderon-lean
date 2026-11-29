module

public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Proof.PoissonFirstVariationBound
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! From InverseAffineRemainderFactorization in the checked Proposition 5.3 release f308cb9d. -/

public section

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 30
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped ContDiff Topology
namespace ShrinkingSpheres

variable {P E F U Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Exact zero-boundary Poisson correction remainder. The same actual inverse
    multiplies its gained forcing; no independent solution is introduced. -/
theorem poisson_affine_remainder_factorization
    (A A0 : E →L[ℝ] F) (T T0 T1 : U →L[ℝ] F) (H : Z →L[ℝ] U)
    (hA : A.IsInvertible) (hA0 : A0.IsInvertible) (hFlat : T0.comp H = 0) (r : ℝ) :
    A.inverse.comp (T.comp H)-r • A0.inverse.comp (T1.comp H) =
      A.inverse.comp (((T-T0-r • T1).comp H)-
        r • (A-A0).comp (A0.inverse.comp (T1.comp H))) := by
  apply ContinuousLinearMap.ext
  intro x
  have hZero : T0 (H x) = 0 := congrArg (fun L : Z →L[ℝ] F => L x) hFlat
  simp only [ContinuousLinearMap.comp_apply,_root_.sub_apply,_root_.smul_apply,
    map_sub,map_smul,hA.inverse_apply_self,hA0.self_apply_inverse,hZero,sub_zero]
  module

variable [CompleteSpace E]

theorem eventually_isInvertible_of_continuousAt (A : P → E →L[ℝ] F) (x : P)
    (hA : ContinuousAt A x) (hAx : (A x).IsInvertible) :
    ∀ᶠ p in 𝓝 x,(A p).IsInvertible :=
  hA.preimage_mem_nhds (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hAx)

theorem poisson_affine_remainder_factorization_germ
    (A : P → E →L[ℝ] F) (A0 : E →L[ℝ] F) (T T1 : P → U →L[ℝ] F)
    (T0 : U →L[ℝ] F) (H : Z →L[ℝ] U) (x : P)
    (hA : ContinuousAt A x) (hAx : (A x).IsInvertible) (hA0 : A0.IsInvertible)
    (hFlat : T0.comp H = 0) (r : ℝ) :
    (fun p => (A p).inverse.comp ((T p).comp H)-r • A0.inverse.comp ((T1 p).comp H)) =ᶠ[𝓝 x]
      (fun p => (A p).inverse.comp (((T p-T0-r • T1 p).comp H)-
        r • (A p-A0).comp (A0.inverse.comp ((T1 p).comp H)))) := by
  filter_upwards [eventually_isInvertible_of_continuousAt A x hA hAx] with p hp
  exact poisson_affine_remainder_factorization (A p) A0 (T p) T0 (T1 p) H hp hA0 hFlat r

end ShrinkingSpheres
