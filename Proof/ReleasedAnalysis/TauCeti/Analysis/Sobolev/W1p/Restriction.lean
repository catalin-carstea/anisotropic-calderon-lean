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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Proof.ReleasedAnalysis.TauCeti.MeasureTheory.Function.Lp.Restriction

/-! From Proof/TauCeti/Analysis/Sobolev/W1p/Restriction.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega U V : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {S : Set E}

omit [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure] in
 
@[expose] def Sobolev1JetLp.restrictL (hU : U ≤ Omega) :
    Sobolev1JetLp mu Omega p →L[ℝ] Sobolev1JetLp mu U p :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
    simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU))

omit [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
 
theorem Sobolev1JetLp.coeFn_restrictL (hU : U ≤ Omega) (J : Sobolev1JetLp mu Omega p) :
    Sobolev1JetLp.restrictL hU J =ᵐ[mu.restrict U] J := by
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)) J

omit [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
 
theorem Sobolev1JetLp.norm_restrictL_le (hU : U ≤ Omega) (J : Sobolev1JetLp mu Omega p) :
    ‖Sobolev1JetLp.restrictL hU J‖ ≤ ‖J‖ := by
  have hop : ‖Sobolev1JetLp.restrictL (mu := mu) (p := p) hU‖ ≤ 1 := by
    simpa only [Sobolev1JetLp.restrictL, ENNReal.toReal_one, Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := Sobolev1Jet E) (p := p)
        (μ := mu.restrict U) (ν := mu.restrict Omega) (c := 1) (by simp)
        (by simpa only [one_smul] using
          Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU))
  simpa only [one_mul] using
    (Sobolev1JetLp.restrictL (mu := mu) (p := p) hU).le_of_opNorm_le hop J

omit [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
 
@[simp]
theorem Sobolev1JetLp.value_restrictL (hU : U ≤ Omega) (J : Sobolev1JetLp mu Omega p) :
    Sobolev1JetLp.value (Sobolev1JetLp.restrictL hU J) =
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        simpa only [one_smul] using
          Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU))
        (Sobolev1JetLp.value J) := by
  apply Lp.ext
  have hmeasure : mu.restrict U ≤ (1 : ENNReal) • mu.restrict Omega := by
    simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)
  have hvalue := (Sobolev1JetLp.value_apply_ae J).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)))
  filter_upwards [Sobolev1JetLp.value_apply_ae (Sobolev1JetLp.restrictL hU J),
    Sobolev1JetLp.coeFn_restrictL hU J,
    Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeasure (Sobolev1JetLp.value J), hvalue]
    with x hleft hrestrict hright hvalue
  rw [hleft, hrestrict, hright, hvalue]

omit [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
 
@[simp]
theorem Sobolev1JetLp.gradient_restrictL (hU : U ≤ Omega) (J : Sobolev1JetLp mu Omega p) :
    Sobolev1JetLp.gradient (Sobolev1JetLp.restrictL hU J) =
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        simpa only [one_smul] using
          Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU))
        (Sobolev1JetLp.gradient J) := by
  apply Lp.ext
  have hmeasure : mu.restrict U ≤ (1 : ENNReal) • mu.restrict Omega := by
    simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)
  have hgradient := (Sobolev1JetLp.gradient_apply_ae J).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)))
  filter_upwards [Sobolev1JetLp.gradient_apply_ae (Sobolev1JetLp.restrictL hU J),
    Sobolev1JetLp.coeFn_restrictL hU J,
    Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeasure (Sobolev1JetLp.gradient J), hgradient]
    with x hleft hrestrict hright hgradient
  rw [hleft, hrestrict, hright, hgradient]

theorem Sobolev1JetLp.restrictL_mem_w1pSubmodule (hU : U ≤ Omega)
    (u : W1p mu Omega p) :
    Sobolev1JetLp.restrictL hU (u : Sobolev1JetLp mu Omega p) ∈ w1pSubmodule mu U p := by
  rw [mem_w1pSubmodule_iff_hasWeakFDerivOn]
  let J := Sobolev1JetLp.restrictL hU (u : Sobolev1JetLp mu Omega p)
  have hJ := Sobolev1JetLp.coeFn_restrictL (mu := mu) (p := p) hU
    (u : Sobolev1JetLp mu Omega p)
  have hu_value := (W1p.value_apply_ae u).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)))
  have hvalue : Sobolev1JetLp.value J =ᵐ[mu.restrict U] W1p.value u := by
    filter_upwards [Sobolev1JetLp.value_apply_ae J, hu_value, hJ] with x hJv huv hJu
    rw [hJv, huv, hJu]
  have hu_gradient := (W1p.gradient_apply_ae u).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)))
  have hgradient : Sobolev1JetLp.gradient J =ᵐ[mu.restrict U] W1p.gradient u := by
    filter_upwards [Sobolev1JetLp.gradient_apply_ae J, hu_gradient, hJ]
      with x hJg hug hJu
    rw [hJg, hug, hJu]
  refine ((W1p.hasWeakFDerivOn u).mono hU).congr_ae hvalue.symm |>.congr_ae_deriv ?_
  filter_upwards [hgradient] with x hx
  apply ContinuousLinearMap.ext
  intro v
  rw [Sobolev1JetLp.candidateWeakFDeriv_apply, innerSL_apply_apply, real_inner_comm, hx]

@[expose] def W1p.restrictL (hU : U ≤ Omega) : W1p mu Omega p →L[ℝ] W1p mu U p :=
  ContinuousLinearMap.codRestrict
    ((Sobolev1JetLp.restrictL hU).comp (w1pSubmodule mu Omega p).toSubmodule.subtypeL)
    (w1pSubmodule mu U p).toSubmodule
    (Sobolev1JetLp.restrictL_mem_w1pSubmodule hU)

@[simp]
theorem W1p.coe_restrictL (hU : U ≤ Omega) (u : W1p mu Omega p) :
    ((W1p.restrictL hU u : W1p mu U p) : Sobolev1JetLp mu U p) =
      Sobolev1JetLp.restrictL hU (u : Sobolev1JetLp mu Omega p) :=
  (rfl)

@[simp]
theorem W1p.value_restrictL (hU : U ≤ Omega) (u : W1p mu Omega p) :
    W1p.value (W1p.restrictL hU u) =
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        simpa only [one_smul] using
          Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)) (W1p.value u) := by
  rw [W1p.value_coe, W1p.coe_restrictL, Sobolev1JetLp.value_restrictL, W1p.value_coe]

@[simp]
theorem W1p.gradient_restrictL (hU : U ≤ Omega) (u : W1p mu Omega p) :
    W1p.gradient (W1p.restrictL hU u) =
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        simpa only [one_smul] using
          Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)) (W1p.gradient u) := by
  rw [W1p.gradient_coe, W1p.coe_restrictL, Sobolev1JetLp.gradient_restrictL,
    W1p.gradient_coe]

theorem W1p.value_restrictL_ae (hU : U ≤ Omega) (u : W1p mu Omega p) :
    W1p.value (W1p.restrictL hU u) =ᵐ[mu.restrict U] W1p.value u := by
  rw [W1p.value_restrictL]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)) (W1p.value u)

theorem W1p.gradient_restrictL_ae (hU : U ≤ Omega) (u : W1p mu Omega p) :
    W1p.gradient (W1p.restrictL hU u) =ᵐ[mu.restrict U] W1p.gradient u := by
  rw [W1p.gradient_restrictL]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)) (W1p.gradient u)

theorem W1p.norm_restrictL_le (hU : U ≤ Omega) (u : W1p mu Omega p) :
    ‖W1p.restrictL hU u‖ ≤ ‖u‖ :=
  Sobolev1JetLp.norm_restrictL_le hU (u : Sobolev1JetLp mu Omega p)

@[simp]
theorem W1p.restrictL_self (u : W1p mu Omega p) : W1p.restrictL le_rfl u = u := by
  apply W1p.ext_value
  apply Lp.ext
  exact W1p.value_restrictL_ae le_rfl u

end TauCeti
