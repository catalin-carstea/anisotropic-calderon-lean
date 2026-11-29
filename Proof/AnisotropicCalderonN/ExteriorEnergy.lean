module

public import Proof.AnisotropicCalderonN.BallData

public section

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Matrix Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ}

@[expose] def energyDensity (g : MatrixField n) (u : Rn n → ℝ) (x : Rn n) : ℝ :=
  (∑ i, ∑ j, (g x)⁻¹ i j * d u x i * d u x j) * vol g x

theorem energyDensity_nonneg {g : MatrixField n} (hg : IsAdmissibleMetric g)
    (u : Rn n → ℝ) (x : Rn n) : 0 ≤ energyDensity g u x := by
  have hq : 0 ≤ d u x ⬝ᵥ ((g x)⁻¹ *ᵥ d u x) := by
    simpa using (hg.posDef x).inv.posSemidef.dotProduct_mulVec_nonneg (d u x)
  unfold energyDensity vol
  refine mul_nonneg ?_ (Real.sqrt_nonneg _)
  convert hq using 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem energy_nonneg {g : MatrixField n} (hg : IsAdmissibleMetric g) (u : Rn n → ℝ) :
    0 ≤ energy g u :=
  integral_nonneg (fun x => energyDensity_nonneg hg u x)

theorem continuous_energyDensity {g : MatrixField n} (hg : IsAdmissibleMetric g)
    {u : Rn n → ℝ} (hu : ContDiff ℝ ∞ u) : Continuous (energyDensity g u) := by
  have hg' : Continuous g :=
    continuous_pi fun i => continuous_pi fun j => (hg.smooth i j).continuous
  have hgi : Continuous fun x => (g x)⁻¹ := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (continuousAt_matrix_inv (g x) _).comp hg'.continuousAt
    simpa only [Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ (ne_of_gt (hg.posDef x).det_pos) : ContinuousAt Inv.inv (g x).det)
  have hd (i : Fin n) : Continuous (fun x => d u x i) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((continuous_apply j).comp ((continuous_apply i).comp hgi)).mul (hd i)).mul (hd j)).mul
    (Real.continuous_sqrt.comp hg'.matrix_det)

theorem closure_strictExterior (n : ℕ) :
    closure {x : Rn n | 1 < ‖x‖} = (B n)ᶜ := by
  have h : {x : Rn n | 1 < ‖x‖} = (closedBall 0 1)ᶜ := by aesop
  rw [h, closure_compl, interior_closedBall _ one_ne_zero]
  rfl

theorem fderiv_eqOn_unitExterior {u v : Rn n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (heq : EqOn u v (B n)ᶜ) :
    EqOn (fderiv ℝ u) (fderiv ℝ v) (B n)ᶜ := by
  have hOpen : IsOpen {x : Rn n | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hEq : EqOn u v {x : Rn n | 1 < ‖x‖} := by
    intro x hx
    apply heq
    change x ∉ ball (0 : Rn n) 1
    exact fun hball => (not_lt_of_ge (le_of_lt hx)) (mem_ball_zero_iff.mp hball)
  have hD : EqOn (fderiv ℝ u) (fderiv ℝ v) {x : Rn n | 1 < ‖x‖} := fun _ hx =>
    (hEq.eventuallyEq_of_mem (hOpen.mem_nhds hx)).fderiv_eq
  rw [← closure_strictExterior]
  exact hD.closure (hu.continuous_fderiv (by simp)) (hv.continuous_fderiv (by simp))

@[expose] def outerEnergy (g : MatrixField n) (u : Rn n → ℝ) : ℝ :=
  ∫ x in outerBall n, energyDensity g u x

/-- Include the unit sphere in this integration domain. The metric already
equals the Euclidean metric there. -/
@[expose] def exteriorEnergy (u : Rn n → ℝ) : ℝ :=
  ∫ x in outerBall n \ B n, ∑ i, (d u x i) ^ 2

theorem exteriorEnergy_eq {u v : Rn n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (heq : EqOn u v (B n)ᶜ) :
    exteriorEnergy u = exteriorEnergy v := by
  apply setIntegral_congr_fun (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
  intro x hx
  simp only [d, fderiv_eqOn_unitExterior hu hv heq hx.2]

theorem outerEnergy_eq {g : MatrixField n} (hg : IsAdmissibleMetric g)
    {u : Rn n → ℝ} (hu : ContDiff ℝ ∞ u) :
    outerEnergy g u = energy g u + exteriorEnergy u := by
  have hB : B n ⊆ outerBall n := ball_subset_ball (by norm_num)
  have hi : IntegrableOn (energyDensity g u) (outerBall n) :=
    (continuous_energyDensity hg hu).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Rn n) 2) |>.mono_set ball_subset_closedBall
  have hd : Disjoint (B n) (outerBall n \ B n) := disjoint_sdiff_right
  have hm : MeasurableSet (outerBall n \ B n) :=
    isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  unfold outerEnergy
  rw [← union_sdiff_cancel hB, setIntegral_union hd hm (hi.mono_set hB) (hi.mono_set sdiff_subset)]
  congr 1
  apply setIntegral_congr_fun hm
  intro x hx
  have hx' : 1 ≤ ‖x‖ := le_of_not_gt fun h => hx.2 (mem_ball_zero_iff.mpr h)
  simp only [energyDensity, vol, hg.euclidean_exterior x hx', inv_one, Matrix.det_one,
    Real.sqrt_one, mul_one, Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul, zero_mul, sq]

theorem le_minimalEnergy {g : MatrixField n} {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ}
    (h : ∀ u : Rn n → ℝ, ContDiff ℝ ∞ u → EqOn u f (B n)ᶜ → a ≤ energy g u) :
    a ≤ minimalEnergy g f := by
  unfold minimalEnergy
  apply le_csInf
  · exact ⟨energy g f, ⟨f, ⟨hf, fun _ _ => rfl⟩, rfl⟩⟩
  · rintro _ ⟨u, ⟨hu, he⟩, rfl⟩
    exact h u hu (fun _ hx => he _ (le_of_not_gt fun hn => hx (mem_ball_zero_iff.mpr hn)))

theorem minimalEnergy_le_energy {g : MatrixField n} (hg : IsAdmissibleMetric g)
    {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) : minimalEnergy g f ≤ energy g f := by
  unfold minimalEnergy
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨u, _, rfl⟩; exact energy_nonneg hg u⟩
  · exact ⟨f, ⟨hf, fun _ _ => rfl⟩, rfl⟩

end OAI.AnisotropicCalderonN
