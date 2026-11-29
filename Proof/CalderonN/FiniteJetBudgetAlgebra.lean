module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Proof.CalderonN.FiniteJetBoundCalculus

/-! From FiniteJetBudgetAlgebra in the checked Proposition 5.3 release f308cb9d. -/

public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology
namespace ShrinkingSpheres

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma norm_iteratedFDeriv_add_at_le (f g : P → V) (x : P)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun p => f p+g p) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖ := by
  change ‖iteratedFDeriv ℝ n (f+g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact norm_add_le _ _

lemma norm_iteratedFDeriv_sub_at_le (f g : P → V) (x : P)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun p => f p-g p) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖ := by
  change ‖iteratedFDeriv ℝ n (f-g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact norm_sub_le _ _

lemma norm_iteratedFDeriv_const_smul_at (f : P → V) (x : P)
    (hf : ContDiffAt ℝ ∞ f x) (c : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun p => c • f p) x‖ = |c| * ‖iteratedFDeriv ℝ n f x‖ := by
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by simp)),norm_smul,Real.norm_eq_abs]

lemma norm_iteratedFDeriv_neg_at (f : P → V) (x : P)
    (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun p => -f p) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  have h := norm_iteratedFDeriv_const_smul_at f x hf (-1) n
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using h

lemma norm_iteratedFDeriv_operator_postcomp_fixed_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (A : P → E →L[ℝ] F) (x : P) (hA : ContDiffAt ℝ ∞ A x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun p => L.comp (A p)) x‖ ≤ ‖L‖*‖iteratedFDeriv ℝ n A x‖ := by
  let T := (ContinuousLinearMap.compL ℝ E F G) L
  have hT : ‖T‖ ≤ ‖L‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro B
    exact ContinuousLinearMap.opNorm_comp_le _ _
  exact (norm_iteratedFDeriv_clm_comp_le T A x hA n).trans
    (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

end ShrinkingSpheres
