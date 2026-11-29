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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.InvariantDifferenceQuotient

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Gradient NNReal
namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {K : ℝ≥0}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  {Omega : Opens (EuclideanSpace ℝ ι)}

theorem memLp_energyIntegrand_comp_add_right
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (h : EuclideanSpace ℝ ι) (hOmega : (Omega : Set _) = (· + h) ⁻¹' Omega) :
    MemLp (fun x => energyIntegrand (a (x + h)) 0 0) ⊤ (mu.restrict Omega) := by
  let : NormedAddCommGroup
      ((ℝ × EuclideanSpace ℝ ι) →L[ℝ] (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) := inferInstance
  have hres : MeasurePreserving (· + h) (mu.restrict Omega) (mu.restrict Omega) :=
    by simpa only [← hOmega] using
      (measurePreserving_add_right mu h).restrict_preimage Omega.isOpen.measurableSet
  exact hcoeff.comp_measurePreserving hres

/-- **The drift- and mass-free energy form.** With no drift or mass term, the energy form on
`H¹(Ω)` is the integral of `⟨a ∇u, ∇v⟩` over `Ω`. This is the shape the difference-quotient
arguments of elliptic regularity work with. -/
theorem energyFormH1_zero_zero_eq_setIntegral (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u v : W1p mu Omega 2) :
    energyFormH1 a 0 0 u v
      = ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu := by
  rw [energyFormH1_def]
  simp

/-- Expanding a difference quotient in the first argument of the energy form. -/
theorem energyFormH1_differenceQuotient_left
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤
      (mu.restrict Omega))
    (w : EuclideanSpace ℝ ι) (t : ℝ) {hw : MapsTo (· + t • w) Omega Omega}
    (u v : W1p mu Omega 2) :
    energyFormH1 a b c
        (W1p.differenceQuotient le_rfl w t hw u) v
      = t⁻¹ * (energyFormH1 a b c (W1p.translate hw u) v
        - energyFormH1 a b c u v) := by
  rw [W1p.differenceQuotient_def, W1p.restrictL_self,
    ← energyFormH1L_apply (b := b) (c := c) hcoeff]
  simp only [map_smul, map_sub, smul_apply, sub_apply, energyFormH1L_apply, smul_eq_mul]

/-- Expanding a difference quotient in the second argument of the energy form. -/
theorem energyFormH1_differenceQuotient_right
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤
      (mu.restrict Omega))
    (w : EuclideanSpace ℝ ι) (t : ℝ) {hw : MapsTo (· + t • w) Omega Omega}
    (u v : W1p mu Omega 2) :
    energyFormH1 a b c u
        (W1p.differenceQuotient le_rfl w t hw v)
      = t⁻¹ * (energyFormH1 a b c u (W1p.translate hw v)
        - energyFormH1 a b c u v) := by
  rw [W1p.differenceQuotient_def, W1p.restrictL_self,
    ← energyFormH1L_apply (b := b) (c := c) hcoeff]
  simp only [map_smul, map_sub, energyFormH1L_apply, smul_eq_mul]

/-- **Translation moves across the energy form.** For opposite vectors `h` and `k`, translating
the first argument of the energy form of `a` by `h` is the same as translating the second
argument and the coefficient field by `k`:

`∫ ⟨a(x) ∇u(x + h), ∇v(x)⟩ dx = ∫ ⟨a(x + k) ∇u(x), ∇v(x + k)⟩ dx`.

This is the integrated form of the substitution `x ↦ x + k`, and needs no hypothesis on `a`. For
a constant coefficient matrix the translated coefficient field is the original one. -/
theorem energyFormH1_translate_invariant (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {h k : EuclideanSpace ℝ ι} (hk : h + k = 0)
    (hOmega : (Omega : Set _) = (· + h) ⁻¹' Omega)
    {hh : MapsTo (· + h) Omega Omega} {hkOmega : MapsTo (· + k) Omega Omega}
    (u v : W1p mu Omega 2) :
    energyFormH1 a 0 0 (W1p.translate hh u) v
      = energyFormH1 (fun x => a (x + k)) 0 0 u
        (W1p.translate hkOmega v) := by
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
  have hres : MeasurePreserving (· + h) (mu.restrict Omega) (mu.restrict Omega) :=
    by simpa only [← hOmega] using
      (measurePreserving_add_right mu h).restrict_preimage Omega.isOpen.measurableSet
  have hcancel : ∀ x : EuclideanSpace ℝ ι, x + h + k = x := fun x => by
    rw [add_assoc, hk, add_zero]
  have htr : ∀ (s : EuclideanSpace ℝ ι) (hs : MapsTo (· + s) Omega Omega)
      (z : W1p mu Omega 2),
      (W1p.gradient (W1p.translate hs z) :
        EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
        =ᵐ[mu.restrict Omega] fun x => W1p.gradient z (x + s) :=
    fun s hs z => W1p.gradient_translate_ae hs z
  calc ∫ x, matrixBilinearForm (a x) (W1p.gradient v x)
        (W1p.gradient (W1p.translate hh u) x) ∂mu.restrict Omega
      = ∫ x, matrixBilinearForm (a (x + h + k)) (W1p.gradient v (x + h + k))
          (W1p.gradient u (x + h)) ∂mu.restrict Omega := by
        refine integral_congr_ae ?_
        filter_upwards [htr h hh u] with x hx
        rw [hx, hcancel]
    _ = ∫ x, matrixBilinearForm (a (x + k)) (W1p.gradient v (x + k))
          (W1p.gradient u x) ∂mu.restrict Omega :=
        hres.integral_comp (Homeomorph.addRight h).measurableEmbedding
          (fun y => matrixBilinearForm (a (y + k)) (W1p.gradient v (y + k)) (W1p.gradient u y))
    _ = ∫ x, matrixBilinearForm (a (x + k))
          (W1p.gradient (W1p.translate hkOmega v) x)
          (W1p.gradient u x) ∂mu.restrict Omega := by
        refine integral_congr_ae ?_
        filter_upwards [htr k hkOmega v] with x hx
        rw [hx]

/-- **Translating a Lipschitz coefficient field moves the energy form by little.** If
`x ↦ a(x)` has essentially bounded energy densities and is `K`-Lipschitz in the operator norm
of its bilinear forms, then
translating it by `s` changes the energy form by at most `K ‖s‖ ‖∇y‖_{L²} ‖∇z‖_{L²}`. -/
theorem norm_energyFormH1_comp_add_sub_le_invariant
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤
      (mu.restrict Omega))
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (s : EuclideanSpace ℝ ι) (hOmega : (Omega : Set _) = (· + s) ⁻¹' Omega)
    (y z : W1p mu Omega 2) :
    ‖energyFormH1 (fun x => a (x + s)) 0 0 y z - energyFormH1 a 0 0 y z‖
      ≤ K * ‖s‖ * ‖W1p.gradient y‖ * ‖W1p.gradient z‖ := by
  -- The difference is the energy form of the difference of the coefficient fields.
  have hdiff : energyFormH1 (fun x => a (x + s)) 0 0 y z - energyFormH1 a 0 0 y z
      = ∫ x, (matrixBilinearForm (a (x + s)) - matrixBilinearForm (a x))
          (W1p.gradient z x) (W1p.gradient y x) ∂mu.restrict Omega := by
    simp only [energyFormH1_def, Pi.zero_apply]
    rw [← integral_sub
      (integrable_energyIntegrand_jetField
        (memLp_energyIntegrand_comp_add_right hcoeff s hOmega) y z)
      (integrable_energyIntegrand_jetField hcoeff y z)]
    simp
  -- The Lipschitz bound on the coefficient field, pointwise.
  have hpt : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      ‖(matrixBilinearForm (a (x + s)) - matrixBilinearForm (a x))
      (W1p.gradient z x) (W1p.gradient y x)‖
        ≤ K * ‖s‖ * (‖W1p.gradient z x‖ * ‖W1p.gradient y x‖) := fun x hx => by
    have hxs : x + s ∈ Omega := (Set.ext_iff.mp hOmega x).mp hx
    calc _ ≤ ‖matrixBilinearForm (a (x + s)) - matrixBilinearForm (a x)‖
            * ‖W1p.gradient z x‖ * ‖W1p.gradient y x‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ K * ‖s‖ * ‖W1p.gradient z x‖ * ‖W1p.gradient y x‖ := by
          gcongr
          exact (hK.norm_sub_le hxs hx).trans_eq (by rw [add_sub_cancel_left])
      _ = _ := by ring
  -- Cauchy--Schwarz for the two gradients.
  have hmem : ∀ q : W1p mu Omega 2, MemLp (W1p.gradient q : EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι) (ENNReal.ofReal (2 : ℝ)) (mu.restrict Omega) := fun q => by
    simpa using Lp.memLp (W1p.gradient q)
  have hsq : ∀ q : W1p mu Omega 2,
      √(∫ x, ‖W1p.gradient q x‖ ^ 2 ∂mu.restrict Omega) = ‖W1p.gradient q‖ :=
    fun q => by
      have := W1p.integral_norm_gradient_sq_eq_norm_gradient_sq q
      rw [this, Real.sqrt_sq (norm_nonneg _)]
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hmem z) (hmem y)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hsq] at hCS
  have hint : Integrable (fun x => ‖W1p.gradient z x‖ * ‖W1p.gradient y x‖)
      (mu.restrict Omega) := by
    have hmem' : ∀ q : W1p mu Omega 2,
        MemLp (fun x => ‖W1p.gradient q x‖) 2 (mu.restrict Omega) := fun q => by
      simpa using (Lp.memLp (W1p.gradient q)).norm
    exact (hmem' z).integrable_mul (hmem' y)
  rw [hdiff]
  calc _ ≤ ∫ x, K * ‖s‖ * (‖W1p.gradient z x‖ * ‖W1p.gradient y x‖) ∂mu.restrict Omega :=
        norm_integral_le_of_norm_le (hint.const_mul _)
          ((ae_restrict_mem (μ := mu) Omega.isOpen.measurableSet).mono fun x hx => hpt x hx)
    _ = K * ‖s‖ * ∫ x, ‖W1p.gradient z x‖ * ‖W1p.gradient y x‖ ∂mu.restrict Omega :=
        integral_const_mul _ _
    _ ≤ K * ‖s‖ * (‖W1p.gradient z‖ * ‖W1p.gradient y‖) := by gcongr
    _ = K * ‖s‖ * ‖W1p.gradient y‖ * ‖W1p.gradient z‖ := by ring

end TauCeti.PDE
