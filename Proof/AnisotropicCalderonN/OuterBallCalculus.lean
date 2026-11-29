module

public import Proof.AnisotropicCalderonN.DirichletResponse
public import Proof.AnisotropicCalderonN.ExteriorAgreement
public import Proof.CalderonN.MetricDivergence
public import Proof.CalderonN.Piola

import Proof.CalderonN.DilationHarmonic
import Proof.CalderonN.EuclideanVolume
import Proof.CalderonN.GreenWeak
import Proof.CalderonN.MetricPullback
import Proof.CalderonN.SmoothBallDivergence

public section

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

namespace OAI.AnisotropicCalderonN

open CalderonN (chartVolume coordDeriv coordinateFluxDivergence divergenceCoeff divergenceFlux
  laplace metricFluxVector)

variable {n : ℕ}

/-- A smooth vector field vanishing on the outer sphere has zero total
divergence. Apply the checked unit-ball theorem to the dilated field. -/
theorem integral_outerBall_coordinateFluxDivergence_eq_zero [NeZero n] (hn : 3 ≤ n)
    {W : Rn n → Rn n} (hW : ContDiff ℝ ∞ W) (hzero : EqOn W 0 (sphere 0 2)) :
    ∫ x in outerBall n, coordinateFluxDivergence W x = 0 := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let V (x : Rn n) := W ((2 : ℝ) • x)
  have hV : ContDiff ℝ ∞ V := hW.comp ((2 : ℝ) • ContinuousLinearMap.id ℝ (Rn n)).contDiff
  have hD : coordinateFluxDivergence V =
      fun x => (2 : ℝ) * coordinateFluxDivergence W ((2 : ℝ) • x) := by
    funext x
    unfold coordinateFluxDivergence
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact CalderonN.coordDeriv_dilated
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hW).differentiable (by simp) _) i
  have hFlux : CalderonN.unitSphereFlux V = 0 := by
    unfold CalderonN.unitSphereFlux
    have he (x : ↥(sphere (0 : Rn n) 1)) : V x = 0 := by
      apply hzero
      have hx : ‖(x : Rn n)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.property
      simp [norm_smul, hx]
    simp_rw [he, inner_zero_right, integral_zero]
  have hUnit := CalderonN.integral_unitBall_coordinateFluxDivergence V hV
  rw [hFlux, hD, integral_const_mul] at hUnit
  have hScale := CalderonN.setIntegral_comp_affineChart_ball
    (coordinateFluxDivergence W) 0 (by norm_num : (0 : ℝ) < 2) 1
  simp only [zero_add, mul_one] at hScale
  rw [hScale, ← mul_assoc] at hUnit
  exact (mul_eq_zero.mp hUnit).resolve_left (by positivity)

@[expose] def energyPairDensity (g : MatrixField n)
    (v u : Rn n → ℝ) (x : Rn n) : ℝ :=
  ∑ i, d v x i * divergenceFlux g u x i

theorem energyPairDensity_self (g : MatrixField n) (u : Rn n → ℝ) (x : Rn n) :
    energyPairDensity g u u x = energyDensity g u x := by
  unfold energyPairDensity energyDensity divergenceFlux divergenceCoeff
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change d u x i * (vol g x * (g x)⁻¹ i j * d u x j) = _
    ring

theorem continuous_energyPairDensity {g : MatrixField n} (hg : IsAdmissibleMetric g)
    {v u : Rn n → ℝ} (hv : ContDiff ℝ ∞ v) (hu : ContDiff ℝ ∞ u) :
    Continuous (energyPairDensity g v u) := by
  apply continuous_finsetSum
  intro i _
  have hd : Continuous (fun x => d v x i) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hd.mul (contDiffOn_univ.mp
    (CalderonN.contDiffOn_divergenceFlux isOpen_univ hg.smoothMetric hu.contDiffOn i)).continuous

private theorem divergence_test_smul {g : MatrixField n} (hg : IsAdmissibleMetric g)
    [NeZero n] {u w : Rn n → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (x : Rn n) :
    coordinateFluxDivergence (fun z => w z • metricFluxVector g u z) x =
      energyPairDensity g w u x + w x * (chartVolume g x * laplace g u x) := by
  have hProd (i : Fin n) :
      coordDeriv i (fun z => (w z • metricFluxVector g u z) i) x =
        d w x i * divergenceFlux g u x i +
          w x * coordDeriv i (fun z => divergenceFlux g u z i) x := by
    have hf := (contDiffOn_univ.mp
      (CalderonN.contDiffOn_divergenceFlux isOpen_univ hg.smoothMetric hu.contDiffOn i)).differentiable
        (by simp) x
    change coordDeriv i (fun z => w z * divergenceFlux g u z i) x = _
    simp only [d, coordDeriv, CalderonN.axis, fderiv_fun_mul (hw.differentiable (by simp) x) hf,
      add_apply, smul_apply, smul_eq_mul]
    ring
  unfold coordinateFluxDivergence energyPairDensity
  simp_rw [hProd, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← CalderonN.chartVolume_mul_laplace_eq_divergence isOpen_univ hg.smoothMetric
    hu.contDiffOn (y := x) (mem_univ _)]

/-- First Green identity for the classical response and a smooth
zero-trace test, expressed with the frozen energy's coefficient. -/
theorem integral_energyPairDensity_eq_load (hn : 3 ≤ n)
    {g : MatrixField n} (hg : IsAdmissibleMetric g)
    {f u w : Rn n → ℝ} (hf : Continuous f) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hw₀ : EqOn w 0 (sphere 0 2))
    (heq : EqOn (fun x => -(chartVolume g x * laplace g u x)) f (outerBall n)) :
    (∫ x in outerBall n, energyPairDensity g w u x) = ∫ x in outerBall n, f x * w x := by
  let : NeZero n := ⟨by omega⟩
  have hFlux : ContDiff ℝ ∞ (metricFluxVector g u) :=
    contDiffOn_univ.mp
      (CalderonN.contDiffOn_metricFluxVector isOpen_univ hg.smoothMetric hu.contDiffOn)
  have hInt := integral_outerBall_coordinateFluxDivergence_eq_zero hn (hw.smul hFlux)
    (fun x hx => by
      have hx₀ : w x = 0 := hw₀ hx
      simp [hx₀])
  let F (x : Rn n) := f x * w x
  have hF : Continuous F := hf.mul hw.continuous
  have hFi : IntegrableOn F (outerBall n) :=
    hF.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Rn n) 2) |>.mono_set
      ball_subset_closedBall
  have hP : IntegrableOn (energyPairDensity g w u) (outerBall n) :=
    (continuous_energyPairDensity hg hw hu).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Rn n) 2) |>.mono_set ball_subset_closedBall
  have hAt (x : Rn n) (hx : x ∈ outerBall n) :
      coordinateFluxDivergence (fun z => w z • metricFluxVector g u z) x =
        energyPairDensity g w u x - F x := by
    have hL : -(chartVolume g x * laplace g u x) = f x := heq hx
    rw [divergence_test_smul hg hu hw, show chartVolume g x * laplace g u x = -f x by linarith]
    dsimp [F]
    ring
  have hIntegrals :
      (∫ x in outerBall n, coordinateFluxDivergence (fun z => w z • metricFluxVector g u z) x) =
        ∫ x in outerBall n, energyPairDensity g w u x - F x :=
    setIntegral_congr_fun isOpen_ball.measurableSet hAt
  change (∫ x in outerBall n,
    coordinateFluxDivergence (fun z => w z • metricFluxVector g u z) x) = 0 at hInt
  rwa [hIntegrals, integral_sub hP hFi, sub_eq_zero] at hInt

theorem integral_energyPairDensity_eq_exteriorLoad (hn : 3 ≤ n)
    {g : MatrixField n} (hg : IsAdmissibleMetric g)
    (f : AnnulusSource n) {u w : Rn n → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hw₀ : EqOn w 0 (sphere 0 2))
    (heq : EqOn (fun x => -laplace g u x) f.val (outerBall n)) :
    (∫ x in outerBall n, energyPairDensity g w u x) = exteriorLoad f.val w := by
  let F (x : Rn n) := f.val x * w x
  have hFi : IntegrableOn F (outerBall n) :=
    (f.property.1.continuous.mul hw.continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Rn n) 2) |>.mono_set ball_subset_closedBall
  have hb : B n ⊆ outerBall n := ball_subset_ball (by norm_num)
  have hp : (∫ x in B n, F x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hout : x ∉ sourceShell n := fun h =>
      (not_lt_of_ge (sourceShell_subset_exteriorAnnulus n h).1.le) (mem_ball_zero_iff.mp hx)
    simp [F, show f.val x = 0 from f.property.2 hout]
  have hext : (∫ x in outerBall n, F x) = exteriorLoad f.val w := by
    have hDisjoint : Disjoint (B n) (outerBall n \ B n) := disjoint_sdiff_right
    have hMeasurable : MeasurableSet (outerBall n \ B n) :=
      isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    rw [← union_sdiff_cancel hb, setIntegral_union hDisjoint hMeasurable
      (hFi.mono_set hb) (hFi.mono_set sdiff_subset), hp, zero_add]
    rfl
  rw [← hext]
  apply integral_energyPairDensity_eq_load hn hg f.property.1.continuous hu hw hw₀
  intro x hx
  change -(chartVolume g x * laplace g u x) = f.val x
  have h := heq hx
  change -laplace g u x = f.val x at h
  rw [mul_comm, ← neg_mul, h]
  by_cases h : x ∈ sourceShell n
  · have h₁ : 1 ≤ ‖x‖ := (sourceShell_subset_exteriorAnnulus n h).1.le
    simp [chartVolume, hg.euclidean_exterior x h₁]
  · rw [show f.val x = 0 from f.property.2 h, zero_mul]

private theorem energyPairDensity_comm {g : MatrixField n} (hg : IsAdmissibleMetric g)
    (v u : Rn n → ℝ) (x : Rn n) : energyPairDensity g v u x = energyPairDensity g u v x := by
  simp only [energyPairDensity, divergenceFlux, Finset.mul_sum]
  calc
    _ = ∑ j, ∑ i, d v x i * (divergenceCoeff g x i j * coordDeriv j u x) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [CalderonN.divergenceCoeff_symm hg.smoothMetric (mem_univ x) i j]
      change d v x i * (divergenceCoeff g x j i * d u x j) =
        d u x j * (divergenceCoeff g x j i * d v x i)
      ring

private theorem energyPairDensity_add_left {g : MatrixField n} {u v w : Rn n → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : Rn n) :
    energyPairDensity g (v + w) u x = energyPairDensity g v u x + energyPairDensity g w u x := by
  have h (i : Fin n) : d (v + w) x i = d v x i + d w x i := by
    change fderiv ℝ (fun y => v y + w y) x _ = _
    rw [fderiv_fun_add (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)]
    rfl
  simp only [energyPairDensity, h, add_mul, Finset.sum_add_distrib]

private theorem outerEnergy_add {g : MatrixField n} (hg : IsAdmissibleMetric g)
    {u w : Rn n → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    outerEnergy g (u + w) = outerEnergy g u + outerEnergy g w +
      2 * ∫ x in outerBall n, energyPairDensity g w u x := by
  have hd (x : Rn n) :
      energyDensity g (u + w) x = energyDensity g u x + energyDensity g w x +
        2 * energyPairDensity g w u x := by
    rw [← energyPairDensity_self, energyPairDensity_add_left hu hw,
      energyPairDensity_comm hg u (u + w), energyPairDensity_add_left hu hw,
      energyPairDensity_comm hg w (u + w), energyPairDensity_add_left hu hw,
      energyPairDensity_self, energyPairDensity_self, energyPairDensity_comm hg u w]
    ring
  have hi {f : Rn n → ℝ} (hf : Continuous f) : IntegrableOn f (outerBall n) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Rn n) 2)).mono_set
      ball_subset_closedBall
  have hi₁ := hi (continuous_energyDensity hg hu)
  have hi₂ := hi (continuous_energyDensity hg hw)
  have hi₃ := hi (continuous_energyPairDensity hg hw hu)
  unfold outerEnergy
  simp_rw [hd]
  rw [integral_add (f := fun x => energyDensity g u x + energyDensity g w x)
    (g := fun x => 2 * energyPairDensity g w u x) (hi₁.add hi₂) (hi₃.const_mul 2),
    integral_add hi₁ hi₂, integral_const_mul]

private theorem exteriorLoad_add (f : AnnulusSource n) {u w : Rn n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    exteriorLoad f.val (u + w) = exteriorLoad f.val u + exteriorLoad f.val w := by
  have hi {z : Rn n → ℝ} (hz : Continuous z) :
      IntegrableOn (fun x => f.val x * z x) (outerBall n \ B n) :=
    (f.property.1.continuous.mul hz).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Rn n) 2) |>.mono_set (sdiff_subset.trans ball_subset_closedBall)
  simp only [exteriorLoad, Pi.add_apply, mul_add, integral_add (hi hu.continuous) (hi hw.continuous)]

theorem sourceVariation_of_classical (hn : 3 ≤ n) {g : MatrixField n}
    (hg : IsAdmissibleMetric g) (f : AnnulusSource n) {u : Rn n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu₀ : EqOn u 0 (sphere 0 2))
    (heq : EqOn (fun x => -laplace g u x) f.val (outerBall n)) :
    SourceVariation g f.val u := by
  intro v hv hv₀
  let w := v - u
  have hw : ContDiff ℝ ∞ w := hv.sub hu
  have hw₀ : EqOn w 0 (sphere 0 2) := by
    intro x hx
    simp only [w, Pi.sub_apply, hv₀ hx, hu₀ hx, sub_self, Pi.zero_apply]
  have hd : u + w = v := by ring
  have hPair := integral_energyPairDensity_eq_exteriorLoad hn hg f hu hw hw₀ heq
  calc
    sourceAction g f.val v = sourceAction g f.val (u + w) := by rw [hd]
    _ = sourceAction g f.val u + outerEnergy g w / 2 := by
      unfold sourceAction
      rw [outerEnergy_add hg hu hw, exteriorLoad_add f hu hw, hPair]
      ring

/-- The comparison of exterior responses for two classical solutions
to the same annulus source. -/
theorem eqOn_annulus_of_classical (hn : 3 ≤ n) {g₁ g₂ : MatrixField n}
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f)
    (f : AnnulusSource n) {u₁ u₂ : Rn n → ℝ} (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (ht₁ : EqOn u₁ 0 (sphere 0 2)) (ht₂ : EqOn u₂ 0 (sphere 0 2))
    (he₁ : EqOn (fun x => -laplace g₁ u₁ x) f.val (outerBall n))
    (he₂ : EqOn (fun x => -laplace g₂ u₂ x) f.val (outerBall n)) :
    EqOn u₁ u₂ (exteriorAnnulus n) :=
  eqOn_annulus_of_variation hg₁ hg₂ hΛ hu₁ hu₂ ht₁ ht₂
    (sourceVariation_of_classical hn hg₁ f hu₁ ht₁ he₁)
    (sourceVariation_of_classical hn hg₂ f hu₂ ht₂ he₂)

private theorem BallDirichlet.classical_response {g : MatrixField n} (T : BallDirichlet g)
    (f : AnnulusSource n) :
    ∃ u, ContDiff ℝ ∞ u ∧ EqOn u (T.solve f) (closedBall 0 2) ∧
      EqOn u 0 (sphere 0 2) ∧ EqOn (fun x => -laplace g u x) f.val (outerBall n) := by
  obtain ⟨u, hu, he⟩ := T.smooth_extension f
  refine ⟨u, hu, he, (he.mono sphere_subset_closedBall).trans (T.zero_trace f), ?_⟩
  intro x hx
  change -laplace g u x = f.val x
  rw [CalderonN.laplace_congrOn isOpen_ball
    (fun _ _ => rfl : EqOn g g (outerBall n)) (he.mono ball_subset_closedBall) hx]
  exact T.equation f hx

theorem eqOn_annulus_responses (hn : 3 ≤ n) {g₁ g₂ : MatrixField n}
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f)
    (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂) (f : AnnulusSource n) :
    EqOn (T₁.solve f) (T₂.solve f) (exteriorAnnulus n) := by
  obtain ⟨u₁, hu₁, hc₁, ht₁, he₁⟩ := T₁.classical_response f
  obtain ⟨u₂, hu₂, hc₂, ht₂, he₂⟩ := T₂.classical_response f
  have hs : exteriorAnnulus n ⊆ closedBall (0 : Rn n) 2 := fun _ hx =>
    mem_closedBall_zero_iff.mpr hx.2.le
  exact (hc₁.symm.mono hs).trans <|
    (eqOn_annulus_of_classical hn hg₁ hg₂ hΛ f hu₁ hu₂ ht₁ ht₂ he₁ he₂).trans (hc₂.mono hs)

end OAI.AnisotropicCalderonN
