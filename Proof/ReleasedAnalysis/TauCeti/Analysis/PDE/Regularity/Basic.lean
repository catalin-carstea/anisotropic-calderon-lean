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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.DirichletProblem
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.Wkp.SecondOrder
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.DifferenceQuotient
import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.Density

/-! From Proof/TauCeti/Analysis/PDE/Regularity/Basic.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {A : Matrix ι ι ℝ} {lam : ℝ}

omit [DecidableEq ι] in
/-- Translating a whole-space energy argument also translates the coefficients. -/
theorem energyFormH1_translate_coeff (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {h k : EuclideanSpace ℝ ι} (hk : h + k = 0) (u v : W1p mu ⊤ 2) :
    energyFormH1 a 0 0 u (W1p.translate (Set.mapsTo_univ (· + k) _) v)
      = energyFormH1 (fun x => a (x + h)) 0 0
          (W1p.translate (Set.mapsTo_univ (· + h) _) u) v := by
  have hinv : ∀ F : EuclideanSpace ℝ ι → ℝ,
      ∫ x in ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)), F (x + h) ∂mu
        = ∫ x in ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)), F x ∂mu := by
    intro F
    simp only [Opens.coe_top, Measure.restrict_univ]
    exact integral_add_right_eq_self F h
  have hcancel : ∀ x : EuclideanSpace ℝ ι, x + h + k = x := fun x => by
    rw [add_assoc, hk, add_zero]
  rw [energyFormH1_def, energyFormH1_def]
  simp only [energyIntegrand_apply, jetField_apply, Pi.zero_apply, driftForm_apply,
    massForm_apply, add_zero, zero_mul, inner_zero_left]
  calc ∫ x in ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)),
        matrixBilinearForm (a x)
          (W1p.gradient (W1p.translate (Set.mapsTo_univ (· + k) _) v) x)
          (W1p.gradient u x) ∂mu
      = ∫ x in ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)),
          matrixBilinearForm (a x) (W1p.gradient v (x + k)) (W1p.gradient u x) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_translate_ae (Set.mapsTo_univ (· + k) _) v] with x hx
        rw [hx]
    _ = ∫ x in ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)),
          matrixBilinearForm (a (x + h)) (W1p.gradient v (x + h + k))
            (W1p.gradient u (x + h)) ∂mu :=
        (hinv fun y => matrixBilinearForm (a y) (W1p.gradient v (y + k))
          (W1p.gradient u y)).symm
    _ = ∫ x in ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)),
          matrixBilinearForm (a (x + h)) (W1p.gradient v x)
            (W1p.gradient (W1p.translate (Set.mapsTo_univ (· + h) _) u) x) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_translate_ae (Set.mapsTo_univ (· + h) _) u] with x hx
        rw [hx, hcancel]

omit [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- Cancel the gradient norm in the quadratic energy inequality, including the zero case. -/
theorem nonneg_le_div_of_mul_sq_le {lam n C : ℝ} (hlam : 0 < lam) (hn : 0 ≤ n) (hC : 0 ≤ C)
    (h : lam * n ^ 2 ≤ C * n) : n ≤ C / lam := by
  rw [le_div_iff₀ hlam]
  rcases hn.eq_or_lt with h0 | hpos
  · subst h0
    simpa using hC
  · exact le_of_mul_le_mul_right (by linarith) hpos

omit [DecidableEq ι] in
/-- A uniform bound on gradient difference quotients supplies every second
    weak directional derivative along an invariant direction. -/
theorem exists_norm_le_hasWeakLineDerivOn_gradient_of_dq_bound
    {Omega : Opens (EuclideanSpace ℝ ι)} {w : EuclideanSpace ℝ ι}
    (hw : ∀ t : ℝ, MapsTo (· + t • w) Omega Omega)
    (u : W1p mu Omega 2) (y : EuclideanSpace ℝ ι) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ t : ℝ, ‖W1p.gradient
      (W1p.differenceQuotient le_rfl w t (hw t) u)‖ ≤ C) :
    ∃ G : Lp ℝ 2 (mu.restrict Omega),
      ‖G‖ ≤ ‖y‖ * C ∧
        HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient u x, y⟫_ℝ) G w := by
  have hloc : LocallyIntegrableOn
      (fun x => ⟪W1p.gradient u x, y⟫_ℝ)
      Omega mu := by
    simpa using
      ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn y).locallyIntegrableOn_deriv
   
  have hglobal : ∀ t : ℝ, eLpNorm
      (fun x => t⁻¹ * (⟪W1p.gradient u (x + t • w), y⟫_ℝ
        - ⟪W1p.gradient u x, y⟫_ℝ)) 2
      (mu.restrict Omega)
      ≤ ENNReal.ofReal (‖y‖ * C) := by
    intro t
    set g := W1p.differenceQuotient le_rfl w t (hw t) u
    have hae : (fun x => t⁻¹ * (⟪W1p.gradient u (x + t • w), y⟫_ℝ
          - ⟪W1p.gradient u x, y⟫_ℝ))
        =ᵐ[mu.restrict Omega]
          fun x => ⟪W1p.gradient g x, y⟫_ℝ := by
      filter_upwards [W1p.gradient_differenceQuotient_ae le_rfl w t (hw t)
        u] with x hx
      rw [hx, inner_smul_left, inner_sub_left]
      simp [mul_sub]
    rw [eLpNorm_congr_ae hae]
    calc eLpNorm (fun x => ⟪W1p.gradient g x, y⟫_ℝ) 2
          (mu.restrict Omega)
        ≤ eLpNorm (‖y‖ • (W1p.gradient g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) 2
            (mu.restrict Omega) :=
          have hmeas : AEStronglyMeasurable (fun x => ⟪W1p.gradient g x, y⟫_ℝ)
              (mu.restrict Omega) :=
            (Lp.aestronglyMeasurable (W1p.gradient g)).inner_const
          eLpNorm_mono_ae hmeas (Filter.Eventually.of_forall fun x => by
            rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, mul_comm]
            exact abs_real_inner_le_norm _ y)
      _ = ‖y‖ₑ * eLpNorm (W1p.gradient g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
            (mu.restrict Omega) := by
          rw [eLpNorm_const_smul, enorm_norm]
      _ = ‖y‖ₑ * ENNReal.ofReal ‖W1p.gradient g‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      _ ≤ ‖y‖ₑ * ENNReal.ofReal C := by
          gcongr
          exact hC t
      _ = ENNReal.ofReal (‖y‖ * C) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg y)]
  refine exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le hloc w
    (by positivity) fun K hK _ => Filter.Eventually.frequently ?_
  filter_upwards with t
  exact le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono hK le_rfl)) (hglobal t)

end PDE

end TauCeti
