import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Tactic

/-! Generic joint chart construction. -/
set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace OAI.AnisotropicCalderon.ConnectionError

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def parameterFiberDerivative (f : P × V → V) (a : P × V) : V →L[ℝ] V :=
  (fderiv ℝ f a).comp (ContinuousLinearMap.inr ℝ P V)

def parameterFiberMap (f : P × V → V) (a : P × V) : P × V := (a.1,f a)



theorem contDiff_parameterFiberMap (f : P × V → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (parameterFiberMap f) := contDiff_fst.prodMk hf

theorem isInvertible_fderiv_parameterFiberMap (f : P × V → V)
    (hf : ContDiff ℝ ∞ f) (a : P × V) (hD : (parameterFiberDerivative f a).IsInvertible) :
    (fderiv ℝ (parameterFiberMap f) a).IsInvertible := by
  let D : P × V →L[ℝ] V := fderiv ℝ f a
  let A : P →L[ℝ] V := D.comp (ContinuousLinearMap.inl ℝ P V)
  let L : P × V →L[ℝ] P × V := (ContinuousLinearMap.fst ℝ P V).prod D
  have hd : HasFDerivAt (parameterFiberMap f) L a :=
    hasFDerivAt_fst.prodMk (hf.differentiable (by simp) a).hasFDerivAt
  obtain ⟨eB,hBeq⟩ := hD
  let e : (P × V) ≃L[ℝ] (P × V) := (ContinuousLinearEquiv.refl ℝ P).skewProd eB A
  have heq : (e : P × V →L[ℝ] P × V) = L := by
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext
    · rfl
    · change (eB : V →L[ℝ] V) v.2 + A v.1 = D v
      rw [hBeq,add_comm]
      exact D.comp_inl_add_comp_inr v
  rw [hd.fderiv]
  exact ⟨e,heq⟩

variable [CompleteSpace P] [CompleteSpace V]


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Full ambient inverse derivatives on a fixed compact subset of one open smooth domain. -/
theorem exists_compact_uniform_iteratedFDeriv_bound_on_open (G : E → F)
    (O : Set E) (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    (T : Set E) (hT : IsCompact T) (hTO : T ⊆ O) :
    ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, j ≤ N → ∀ x ∈ T,
      ‖iteratedFDeriv ℝ j G x‖ ≤ D := by
  have hsingle (j : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ T,
      ‖iteratedFDeriv ℝ j G x‖ ≤ D := by
    have hc : ContinuousOn (iteratedFDeriv ℝ j G) O :=
      ContinuousOn.continuousOn_iteratedFDeriv hG hO (by simp)
    obtain ⟨D,hD⟩ := hT.exists_bound_of_continuousOn (hc.mono hTO)
    exact ⟨max D 0,le_max_right _ _,fun x hx => (hD x hx).trans (le_max_left _ _)⟩
  choose D hD hb using hsingle
  intro N
  refine ⟨∑ j ∈ Finset.range (N+1),D j,Finset.sum_nonneg (fun j _ => hD j),?_⟩
  intro j hj x hx
  have hmem : j ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (hb j x hx).trans (Finset.single_le_sum (fun k _ => hD k) hmem)

end OAI.AnisotropicCalderon.ConnectionError
