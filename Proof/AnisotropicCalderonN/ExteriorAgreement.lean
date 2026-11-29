module

public import Proof.AnisotropicCalderonN.ExteriorEnergy

public section

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff

namespace OAI.AnisotropicCalderonN

variable {n : ℕ}

@[expose] def exteriorLoad (f u : Rn n → ℝ) : ℝ :=
  ∫ x in outerBall n \ B n, f x * u x

@[expose] def sourceAction (g : MatrixField n) (f u : Rn n → ℝ) : ℝ :=
  outerEnergy g u / 2 - exteriorLoad f u

/-- The exact quadratic variation of the Dirichlet action at a solution.
The PDE proof provides this identity by testing with the difference of
two zero-trace functions. -/
@[expose] def SourceVariation (g : MatrixField n) (f u : Rn n → ℝ) : Prop :=
  ∀ v : Rn n → ℝ, ContDiff ℝ ∞ v → EqOn v 0 (sphere 0 2) →
    sourceAction g f v = sourceAction g f u + outerEnergy g (v - u) / 2

private theorem sourceAction_le_with_exteriorEnergy
    {g₁ g₂ : MatrixField n} (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f)
    {f u₁ u₂ : Rn n → ℝ} (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (htrace : EqOn u₁ 0 (sphere 0 2)) (hvar : SourceVariation g₂ f u₂) :
    sourceAction g₂ f u₂ + exteriorEnergy (u₁ - u₂) / 2 ≤ sourceAction g₁ f u₁ := by
  let c := sourceAction g₂ f u₂ + exteriorEnergy (u₁ - u₂) / 2
  have hLower : 2 * (c + exteriorLoad f u₁) - exteriorEnergy u₁ ≤ minimalEnergy g₂ u₁ := by
    apply le_minimalEnergy hu₁
    intro v hv heq
    have htrace' : EqOn v 0 (sphere 0 2) := by
      intro x hx
      have hNorm : ‖x‖ = 2 := by simpa only [mem_sphere, dist_zero_right] using hx
      have hOut : x ∈ (B n)ᶜ := by
        intro h
        have := mem_ball_zero_iff.mp (show x ∈ ball 0 1 from h)
        linarith
      exact (heq hOut).trans (htrace hx)
    have hLoad : exteriorLoad f v = exteriorLoad f u₁ := by
      apply setIntegral_congr_fun (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
      intro x hx
      exact congrArg (f x * ·) (heq hx.2)
    have hSmoothDiff : ContDiff ℝ ∞ (v - u₂) := hv.sub hu₂
    have hSmoothRefDiff : ContDiff ℝ ∞ (u₁ - u₂) := hu₁.sub hu₂
    have hValue := hvar v hv htrace'
    rw [sourceAction, outerEnergy_eq hg₂ hv, exteriorEnergy_eq hv hu₁ heq, hLoad,
      outerEnergy_eq hg₂ hSmoothDiff,
      exteriorEnergy_eq hSmoothDiff hSmoothRefDiff
        (fun x hx => by simp only [Pi.sub_apply, heq hx])] at hValue
    have hPos := energy_nonneg hg₂ (v - u₂)
    dsimp [c]
    linarith
  rw [← hΛ u₁ hu₁] at hLower
  have hUpper := minimalEnergy_le_energy hg₁ hu₁
  change c ≤ sourceAction g₁ f u₁
  rw [sourceAction, outerEnergy_eq hg₁ hu₁]
  linarith

theorem exteriorEnergy_nonneg (u : Rn n → ℝ) : 0 ≤ exteriorEnergy u :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Equal boundary measurements force the gradients of the two smooth
variational solutions to agree in the exterior. The comparison takes the
infimum over the original smooth competitors in `minimalEnergy`. -/
theorem exteriorEnergy_sub_eq_zero_of_variation
    {g₁ g₂ : MatrixField n} (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f)
    {f u₁ u₂ : Rn n → ℝ} (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (ht₁ : EqOn u₁ 0 (sphere 0 2)) (ht₂ : EqOn u₂ 0 (sphere 0 2))
    (hv₁ : SourceVariation g₁ f u₁) (hv₂ : SourceVariation g₂ f u₂) :
    exteriorEnergy (u₁ - u₂) = 0 := by
  have h₁ := sourceAction_le_with_exteriorEnergy hg₁ hg₂ hΛ hu₁ hu₂ ht₁ hv₂
  have h₂ := sourceAction_le_with_exteriorEnergy hg₂ hg₁ (fun v hv => (hΛ v hv).symm)
    hu₂ hu₁ ht₂ hv₁
  have h₃ := exteriorEnergy_nonneg (u₁ - u₂)
  have h₄ := exteriorEnergy_nonneg (u₂ - u₁)
  linarith

private theorem fderiv_eq_zero_on_annulus {w : Rn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (hE : exteriorEnergy w = 0) :
    EqOn (fderiv ℝ w) 0 (exteriorAnnulus n) := by
  let e (x : Rn n) : ℝ := ∑ i, (d w x i) ^ 2
  have hC : Continuous e := continuous_finsetSum _ fun i _ =>
    ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).pow _
  have hI : IntegrableOn e (outerBall n \ B n) :=
    hC.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Rn n) 2) |>.mono_set
      (sdiff_subset.trans ball_subset_closedBall)
  have hAE : e =ᵐ[volume.restrict (outerBall n \ B n)] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) hI).mp
    exact hE
  have hSub : exteriorAnnulus n ⊆ outerBall n \ B n := by
    intro x hx
    exact ⟨mem_ball_zero_iff.mpr hx.2, fun hb => (not_lt_of_ge hx.1.le) (mem_ball_zero_iff.mp hb)⟩
  have hOpen : IsOpen (exteriorAnnulus n) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hEq : EqOn e 0 (exteriorAnnulus n) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hSub hAE) hOpen
      hC.continuousOn continuousOn_const
  intro x hx
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro i
  change fderiv ℝ w x (EuclideanSpace.basisFun (Fin n) ℝ i) = 0
  rw [EuclideanSpace.basisFun_apply]
  have hsq : d w x i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (d w x j))).mp
      (hEq hx) i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

/-- A smooth zero-trace function with zero exterior energy vanishes on the
annulus. Integrate along a radial segment from each point to the outer sphere. -/
theorem eqOn_annulus_zero_of_exteriorEnergy_eq_zero
    {w : Rn n → ℝ} (hw : ContDiff ℝ ∞ w) (htrace : EqOn w 0 (sphere 0 2))
    (hE : exteriorEnergy w = 0) : EqOn w 0 (exteriorAnnulus n) := by
  have hD := fderiv_eq_zero_on_annulus hw hE
  intro x hx
  have hpos : 0 < ‖x‖ := zero_lt_one.trans hx.1
  let r := 2 / ‖x‖
  have hr : 1 < r := (lt_div_iff₀ hpos).mpr (by simpa using hx.2)
  have hscale {s : ℝ} (hs : 1 ≤ s) : ‖s • x‖ = s * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hs)]
  let v (s : ℝ) := w (s • x)
  have hv : Continuous v := hw.continuous.comp (continuous_id.smul continuous_const)
  have hvd : ∀ s ∈ Ico 1 r, HasDerivWithinAt v 0 (Ici s) s := by
    intro s hs
    have hAnn : s • x ∈ exteriorAnnulus n := by
      rw [show (s • x ∈ exteriorAnnulus n) ↔ 1 < ‖s • x‖ ∧ ‖s • x‖ < 2 from Iff.rfl,
        hscale hs.1]
      refine ⟨hx.1.trans_le ?_, (lt_div_iff₀ hpos).mp hs.2⟩
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.1 hpos.le
    have hPath : HasDerivAt (fun t : ℝ => t • x) x s := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const x
    have hComp := (hw.differentiable (by simp) (s • x)).hasFDerivAt.comp_hasDerivAt s hPath
    change HasDerivWithinAt (w ∘ fun t : ℝ => t • x) 0 (Ici s) s
    simpa only [hD hAnn, Pi.zero_apply, zero_apply] using hComp.hasDerivWithinAt
  have hAtR := constant_of_has_deriv_right_zero hv.continuousOn hvd r (right_mem_Icc.mpr hr.le)
  have hxR : r • x ∈ sphere (0 : Rn n) 2 := by
    rw [mem_sphere, dist_zero_right, hscale hr.le]
    exact div_mul_cancel₀ 2 hpos.ne'
  have hz : w (r • x) = 0 := htrace hxR
  simpa only [v, one_smul, hz, Pi.zero_apply] using hAtR.symm

theorem eqOn_annulus_of_variation
    {g₁ g₂ : MatrixField n} (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f)
    {f u₁ u₂ : Rn n → ℝ} (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (ht₁ : EqOn u₁ 0 (sphere 0 2)) (ht₂ : EqOn u₂ 0 (sphere 0 2))
    (hv₁ : SourceVariation g₁ f u₁) (hv₂ : SourceVariation g₂ f u₂) :
    EqOn u₁ u₂ (exteriorAnnulus n) := by
  have hs : ContDiff ℝ ∞ (u₁ - u₂) := hu₁.sub hu₂
  have ht : EqOn (u₁ - u₂) 0 (sphere 0 2) := fun x hx => by
    simp only [Pi.sub_apply, ht₁ hx, ht₂ hx, sub_self, Pi.zero_apply]
  have hE := exteriorEnergy_sub_eq_zero_of_variation hg₁ hg₂ hΛ hu₁ hu₂ ht₁ ht₂ hv₁ hv₂
  exact fun x hx => sub_eq_zero.mp (eqOn_annulus_zero_of_exteriorEnergy_eq_zero hs ht hE hx)

end OAI.AnisotropicCalderonN
