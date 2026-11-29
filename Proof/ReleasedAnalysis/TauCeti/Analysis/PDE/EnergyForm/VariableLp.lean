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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.SymmetricEnergy
public import Proof.ReleasedAnalysis.TauCeti.MeasureTheory.Function.Lp.BilinearForm

/-! From Proof/TauCeti/Analysis/PDE/EnergyForm/VariableLp.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

noncomputable section

namespace TauCeti

namespace PDE

open ENNReal MeasureTheory

variable {X : Type*} [MeasurableSpace X]

section Energy

open Matrix

variable {n : Type*} [Fintype n]

@[expose] noncomputable def energyFormLpVariable (μ : Measure X) (a : X → Matrix n n ℝ)
    (b : X → EuclideanSpace ℝ n) (c : X → ℝ)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ μ) :
    Lp (ℝ × EuclideanSpace ℝ n) 2 μ →L[ℝ]
      Lp (ℝ × EuclideanSpace ℝ n) 2 μ →L[ℝ] ℝ :=
  lpBilinearForm μ (hcoeff.toLp (fun x ↦ energyIntegrand (a x) (b x) (c x)))

@[simp]
theorem energyFormLpVariable_apply (μ : Measure X) (a : X → Matrix n n ℝ)
    (b : X → EuclideanSpace ℝ n) (c : X → ℝ)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ μ)
    (U V : Lp (ℝ × EuclideanSpace ℝ n) 2 μ) :
    energyFormLpVariable μ a b c hcoeff U V =
      ∫ x, energyIntegrand (a x) (b x) (c x) (U x) (V x) ∂μ := by
  rw [energyFormLpVariable, lpBilinearForm_apply]
  apply integral_congr_ae
  have hcoe :
      (hcoeff.toLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) :
        X → ℝ × EuclideanSpace ℝ n →L[ℝ] ℝ × EuclideanSpace ℝ n →L[ℝ] ℝ) =ᵐ[μ]
          fun x ↦ energyIntegrand (a x) (b x) (c x) := hcoeff.coeFn_toLp
  filter_upwards [hcoe] with x hx
  rw [hx]

end Energy

end PDE

end TauCeti

end
