import Calderon.CompactInverseDerivativeBounds
import Mathlib.Analysis.InnerProductSpace.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped ContDiff ENNReal Topology InnerProductSpace

/-! ## Generic typed finite cancellations and within-jet caps -/

namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.ActualAngularHighDraft



section Generic
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]



end Generic

/-- Lemma K: within-jet caps on a compact UniqueDiffOn set. -/
theorem exists_compact_iteratedFDerivWithin_bound {E V : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → V) (s : Set E) (hs : IsCompact s) (hu : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ∞ f s) (N : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ n : ℕ, n ≤ N → ∀ x ∈ s, ‖iteratedFDerivWithin ℝ n f s x‖ ≤ M := by
  have hb (n : ℕ) : ∃ M, 0 ≤ M ∧ ∀ x ∈ s, ‖iteratedFDerivWithin ℝ n f s x‖ ≤ M := by
    have hc : ContinuousOn (iteratedFDerivWithin ℝ n f s) s :=
      hf.continuousOn_iteratedFDerivWithin (by simp) hu
    obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hc
    exact ⟨max M 0,le_max_right _ _,fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  let Mn : ℕ → ℝ := fun n => Classical.choose (hb n)
  have hn (n : ℕ) : 0 ≤ Mn n ∧ ∀ x ∈ s, ‖iteratedFDerivWithin ℝ n f s x‖ ≤ Mn n :=
    Classical.choose_spec (hb n)
  refine ⟨∑ i : Fin (N+1), Mn i.val,Finset.sum_nonneg (fun i _ => (hn i.val).1),?_⟩
  intro n hnN x hx
  let i : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hnN⟩
  exact ((hn n).2 x hx).trans
    (Finset.single_le_sum (fun j _ => (hn j.val).1) (Finset.mem_univ i))


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.ActualAngularHighDraft
