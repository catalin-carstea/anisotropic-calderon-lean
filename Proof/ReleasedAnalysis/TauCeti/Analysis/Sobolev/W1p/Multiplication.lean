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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.Leibniz
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.Zero

/-! From Proof/TauCeti/Analysis/Sobolev/W1p/Multiplication.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {psi : E → ℝ} {M : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
 
theorem ContDiff.continuous_gradient (hpsi : ContDiff ℝ ∞ psi) : Continuous (∇ psi) :=
  (hpsi.gradient_right (m := ∞) (by simp)).continuous

omit [FiniteDimensional ℝ E] in
 
theorem W1p.memLp_smul_value (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (u : W1p mu Omega p) :
    MemLp (fun x => psi x • W1p.value u x) p (mu.restrict Omega) := by
  refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M) ?_ ?_
  · exact hpsi.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hpsiM x hx) (abs_nonneg _)

theorem W1p.memLp_smul_gradient (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    MemLp (fun x => psi x • W1p.gradient u x + W1p.value u x • ∇ psi x) p (mu.restrict Omega) := by
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul M) ?_ ?_
    · exact hpsi.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
    · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
      rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hpsiM x hx) (norm_nonneg _)
  · refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M) ?_ ?_
    · exact (Lp.aestronglyMeasurable _).smul
        (ContDiff.continuous_gradient hpsi).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hgradM x hx) (abs_nonneg _)

@[expose] def W1p.contDiffSMul (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi) {M : ℝ}
    (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) (u : W1p mu Omega p) :
    W1p mu Omega p :=
  W1p.mk ((W1p.memLp_smul_value hpsi hM hpsiM u).toLp _)
    ((W1p.memLp_smul_gradient hpsi hM hpsiM hgradM u).toLp _)
    (by
      have hv := (W1p.memLp_smul_value (mu := mu) (Omega := Omega) (p := p)
        hpsi hM hpsiM u).coeFn_toLp
      have hg := (W1p.memLp_smul_gradient (mu := mu) (Omega := Omega) (p := p)
        hpsi hM hpsiM hgradM u).coeFn_toLp
      refine (((W1p.hasWeakFDerivOn u).contDiff_smul_gradient hpsi).congr_ae
        hv.symm).congr_ae_deriv (hg.mono fun x hx => ?_)
      simp only [hx])

theorem W1p.value_contDiffSMul_ae (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u) x
        = psi x • W1p.value u x := by
  rw [W1p.contDiffSMul, W1p.value_mk]
  exact MemLp.coeFn_toLp _

theorem W1p.gradient_contDiffSMul_ae (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.gradient (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u) x
        = psi x • W1p.gradient u x + W1p.value u x • ∇ psi x := by
  rw [W1p.contDiffSMul, W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

theorem W1p.contDiffSMul_add (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u v : W1p mu Omega p) :
    W1p.contDiffSMul psi hpsi hM hpsiM hgradM (u + v)
      = W1p.contDiffSMul psi hpsi hM hpsiM hgradM u
        + W1p.contDiffSMul psi hpsi hM hpsiM hgradM v := by
  have hvalue : ∀ w z : W1p mu Omega p, W1p.value (w + z) = W1p.value w + W1p.value z := by
    intro w z
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
  refine W1p.ext_value (Lp.ext ?_)
  rw [hvalue]
  filter_upwards [W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM (u + v),
    W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM u,
    W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM v,
    Lp.coeFn_add (W1p.value (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u))
      (W1p.value (W1p.contDiffSMul psi hpsi hM hpsiM hgradM v)),
    Lp.coeFn_add (W1p.value u) (W1p.value v)] with x h h₁ h₂ hadd hadd'
  simp only [h, h₁, h₂, hadd, hadd', hvalue u v, Pi.add_apply, smul_eq_mul]
  ring

theorem W1p.contDiffSMul_smul (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (c : ℝ) (u : W1p mu Omega p) :
    W1p.contDiffSMul psi hpsi hM hpsiM hgradM (c • u)
      = c • W1p.contDiffSMul psi hpsi hM hpsiM hgradM u := by
  have hvalue : ∀ (a : ℝ) (w : W1p mu Omega p), W1p.value (a • w) = a • W1p.value w := by
    intro a w
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  refine W1p.ext_value (Lp.ext ?_)
  rw [hvalue]
  filter_upwards [W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM (c • u),
    W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM u,
    Lp.coeFn_smul c (W1p.value (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u)),
    Lp.coeFn_smul c (W1p.value u)] with x h h₁ hsmul hsmul'
  simp only [h, h₁, hsmul, hsmul', hvalue c u, Pi.smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
 
private theorem norm_sq_coe_ae (w : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖(w : Sobolev1JetLp mu Omega p) x‖ ^ 2
        = ‖W1p.value w x‖ ^ 2 + ‖W1p.gradient w x‖ ^ 2 := by
  filter_upwards [W1p.value_apply_ae w, W1p.gradient_apply_ae w] with x hv hg
  rw [hv, hg]
  exact WithLp.prod_norm_sq_eq_of_L2 _

theorem W1p.norm_contDiffSMul_le (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ‖W1p.contDiffSMul psi hpsi hM hpsiM hgradM u‖ ≤ 2 * M * ‖u‖ := by
  have hle : ‖(W1p.contDiffSMul psi hpsi hM hpsiM hgradM u : Sobolev1JetLp mu Omega p)‖
      ≤ ‖(2 * M) • (u : Sobolev1JetLp mu Omega p)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [norm_sq_coe_ae (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u),
      norm_sq_coe_ae u, W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM u,
      W1p.gradient_contDiffSMul_ae hpsi hM hpsiM hgradM u,
      Lp.coeFn_smul (2 * M) (u : Sobolev1JetLp mu Omega p),
      ae_restrict_mem Omega.isOpen.measurableSet] with x hsq hsq' hv hg hsmul hx
    have ha : (0 : ℝ) ≤ ‖W1p.value u x‖ := norm_nonneg _
    have hb : (0 : ℝ) ≤ ‖W1p.gradient u x‖ := norm_nonneg _
    have h₁ : ‖psi x • W1p.value u x‖ ≤ M * ‖W1p.value u x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hpsiM x hx) ha
    have h₂ : ‖psi x • W1p.gradient u x + W1p.value u x • ∇ psi x‖
        ≤ M * ‖W1p.gradient u x‖ + ‖W1p.value u x‖ * M := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hpsiM x hx) hb
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hgradM x hx) (norm_nonneg _)
    have hsqle : ‖(W1p.contDiffSMul psi hpsi hM hpsiM hgradM u : Sobolev1JetLp mu Omega p) x‖ ^ 2
        ≤ (2 * M * ‖(u : Sobolev1JetLp mu Omega p) x‖) ^ 2 := by
      rw [hsq, hv, hg, mul_pow, hsq']
      have hs₁ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      have hs₂ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
      nlinarith [sq_nonneg (‖W1p.value u x‖ - ‖W1p.gradient u x‖), sq_nonneg M,
        mul_nonneg ha hb, mul_nonneg (mul_nonneg hM hM) (mul_nonneg ha hb)]
    have hBnn : (0 : ℝ) ≤ 2 * M * ‖(u : Sobolev1JetLp mu Omega p) x‖ := by positivity
    have hfinal := Real.sqrt_le_sqrt hsqle
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hBnn] at hfinal
    rw [hsmul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hfinal
  calc ‖W1p.contDiffSMul psi hpsi hM hpsiM hgradM u‖
      ≤ ‖(2 * M) • (u : Sobolev1JetLp mu Omega p)‖ := hle
    _ = 2 * M * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * M)]
        rfl

@[expose] def W1p.contDiffSMulL (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi) {M : ℝ}
    (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) :
    W1p mu Omega p →L[ℝ] W1p mu Omega p :=
  LinearMap.mkContinuous
    { toFun := W1p.contDiffSMul psi hpsi hM hpsiM hgradM
      map_add' := W1p.contDiffSMul_add hpsi hM hpsiM hgradM
      map_smul' := W1p.contDiffSMul_smul hpsi hM hpsiM hgradM }
    (2 * M) (W1p.norm_contDiffSMul_le hpsi hM hpsiM hgradM)

@[simp]
theorem W1p.contDiffSMulL_apply (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    W1p.contDiffSMulL psi hpsi hM hpsiM hgradM u
      = W1p.contDiffSMul psi hpsi hM hpsiM hgradM u :=
  (rfl)

theorem W1p.contDiffSMul_ofTestFunctionₗ (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (phi Phi : 𝓓(Omega, ℝ))
    (hPhi : (Phi : E → ℝ) = psi * (phi : E → ℝ)) :
    W1p.contDiffSMul psi hpsi hM hpsiM hgradM (W1p.ofTestFunctionₗ mu Omega p phi)
      = W1p.ofTestFunctionₗ mu Omega p Phi := by
  refine W1p.ext_value (Lp.ext ?_)
  rw [W1p.value_ofTestFunctionₗ]
  filter_upwards [W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM
      (W1p.ofTestFunctionₗ mu Omega p phi),
    testFunctionLp_apply_ae (mu := mu) p phi, testFunctionLp_apply_ae (mu := mu) p Phi]
    with x h h₁ h₂
  rw [h, W1p.value_ofTestFunctionₗ, h₁, h₂, hPhi, Pi.mul_apply, smul_eq_mul]

theorem W1p.norm_contDiffSMulL_le (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) :
    ‖W1p.contDiffSMulL (mu := mu) (Omega := Omega) (p := p)
      psi hpsi hM hpsiM hgradM‖ ≤ 2 * M :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end TauCeti
