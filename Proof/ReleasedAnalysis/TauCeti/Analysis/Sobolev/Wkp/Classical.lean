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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.Wkp.Basic

/-! From Proof/TauCeti/Analysis/Sobolev/Wkp/Classical.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff

section Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem norm_iteratedFDeriv_iteratedGradientChain (f : E → ℝ) (i k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (iteratedGradientChain f k) x‖ =
      ‖iteratedFDeriv ℝ (i + k + 1) f x‖ := by
  induction k generalizing i with
  | zero =>
      rw [iteratedGradientChain_zero]
       
      exact ((InnerProductSpace.toDual ℝ E).symm.norm_iteratedFDeriv_comp_left
        (fderiv ℝ f) x i).trans norm_iteratedFDeriv_fderiv
  | succ k ih =>
      rw [iteratedGradientChain_succ, norm_iteratedFDeriv_fderiv]
      exact (ih (i + 1)).trans (congrArg
        (fun j => ‖iteratedFDeriv ℝ (j + 1) f x‖) (by omega))

@[simp]
theorem norm_iteratedGradientChain (f : E → ℝ) (k : ℕ) (x : E) :
    ‖iteratedGradientChain f k x‖ = ‖iteratedFDeriv ℝ (k + 1) f x‖ :=
  (norm_iteratedFDeriv_zero (f := iteratedGradientChain f k) (x := x)).symm.trans
    ((norm_iteratedFDeriv_iteratedGradientChain f 0 k x).trans
      (congrArg (fun j => ‖iteratedFDeriv ℝ (j + 1) f x‖) (Nat.zero_add k)))

end Classical

section Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

theorem Wkp.iteratedGradient_ae_eq_of_contDiffOn (k : ℕ) (u : Wkp mu Omega p (k + 1))
    {f : E → ℝ} (hf : ContDiffOn ℝ (k + 1) f Omega)
    (hu : (value (k + 1) u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    (iteratedGradient k u : E → IteratedGradient E k) =ᵐ[mu.restrict Omega]
      iteratedGradientChain f k := by
  induction k with
  | zero =>
      have hd := ((hasWeakFDerivOn_value u).congr_ae hu).ae_eq_fderiv
        ((hf.continuousOn_fderiv_of_isOpen Omega.isOpen (by simp)).locallyIntegrableOn
          Omega.isOpen.measurableSet)
        (fun x hx => (hf.contDiffAt (Omega.isOpen.mem_nhds hx)).differentiableAt (by simp))
      filter_upwards [hd] with x hx
      exact (InnerProductSpace.toDual ℝ E).injective (by
         
        ext y
        simpa only [iteratedGradientChain_zero, gradient,
          LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
          innerSL_apply_apply] using congrArg (fun l : E →L[ℝ] ℝ => l y) hx)
  | succ k ih =>
      have hprev : (value (k + 1) (lowerOrder (k + 1) u) : E → ℝ) =ᵐ[mu.restrict Omega] f := by
        simpa only [value_succ] using hu
      have hs : ContDiffOn ℝ 1 (iteratedGradientChain f k) Omega := fun x hx =>
        (contDiffAt_iteratedGradientChain (hf.contDiffAt (Omega.isOpen.mem_nhds hx)) k
          (by simp [add_comm, add_left_comm])).contDiffWithinAt
      have hc := hs.continuousOn_fderiv_of_isOpen Omega.isOpen (by simp)
      have hd := ((hasWeakFDerivOn_iteratedGradient k u).congr_ae
        (ih _ (hf.of_le (by simp)) hprev)).ae_eq_fderiv
        (hc.locallyIntegrableOn Omega.isOpen.measurableSet)
        (fun x hx => (hs.contDiffAt (Omega.isOpen.mem_nhds hx)).differentiableAt (by simp))
      simpa only [iteratedGradientChain_succ] using hd

end Sobolev

end TauCeti
