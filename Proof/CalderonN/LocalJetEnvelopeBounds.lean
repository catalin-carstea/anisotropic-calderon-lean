module

public import Proof.CalderonN.ThirdDerivativeProductBounds
import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-! Adapted from the checked Proposition 5.3 release, Proof/LocalJetEnvelopeBounds.lean. -/

public section

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 30
open Set Filter
open scoped ContDiff Topology
namespace CalderonN

variable {P Q E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The higher chain-rule bound is local in both functions and their jets. -/
lemma norm_iteratedFDeriv_comp_at_le (f : P → Q) (g : Q → E) (x : P) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x)) (C D : ℝ)
    (hC : ∀ i,i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i,1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial*C*D^n := by
  obtain ⟨u,hu,hfu⟩ := hf.contDiffOn (m:=(n:ℕ∞ω)) (by simp) (by simp)
  obtain ⟨v,hv,hgv⟩ := hg.contDiffOn (m:=(n:ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U,hUu,hU,hxU⟩ := mem_nhds_iff.mp hu
  obtain ⟨V,hVv,hV,hfxV⟩ := mem_nhds_iff.mp hv
  obtain ⟨W,hWpre,hW,hxW⟩ := mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds (hV.mem_nhds hfxV))
  let S := U ∩ W
  have hS : IsOpen S := hU.inter hW
  have hxS : x ∈ S := ⟨hxU,hxW⟩
  have hb := norm_iteratedFDerivWithin_comp_le (hgv.mono hVv)
    (hfu.mono (fun y hy => hUu hy.1)) (show n ≤ (n:ℕ∞ω) from le_rfl)
    hV.uniqueDiffOn hS.uniqueDiffOn (fun y hy => hWpre hy.2) hxS
    (C:=C) (D:=D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hV hfxV];exact hC i hi)
    (fun i hi hin => by rw [iteratedFDerivWithin_of_isOpen i hS hxS];exact hD i hi hin)
  rwa [iteratedFDerivWithin_of_isOpen n hS hxS] at hb

lemma norm_iteratedFDeriv_comp_three_envelope (f : P → Q) (g : Q → E) (x : P)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x)) (C D : ℝ)
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hG : ∀ i,i ≤ 3 → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hF : ∀ i,1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i f x‖ ≤ D) :
    ∀ n,n ≤ 3 → ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ 6*C*D^3 := by
  intro n hn
  have hPow (i : ℕ) (hi : 1 ≤ i) : D ≤ D^i := by
    simpa only [pow_one] using pow_le_pow_right₀ hD hi
  have hb := norm_iteratedFDeriv_comp_at_le f g x n hf hg C D
    (fun i hi => hG i (hi.trans hn))
    (fun i hi hin => (hF i hi (hin.trans hn)).trans (hPow i hi))
  have hFact : (n.factorial:ℝ) ≤ 6 := by interval_cases n <;> norm_num
  have hPn : D^n ≤ D^3 := pow_le_pow_right₀ hD hn
  exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right hFact hC) hPn (by positivity) (by positivity))

end CalderonN
