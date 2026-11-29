module

public import Proof.AnisotropicCalderonN.EuclideanCharts

import Proof.CalderonN.GreenRestriction
import Proof.CalderonN.GreenWeak
import Proof.CalderonN.LinearMetric
import Mathlib.MeasureTheory.Function.Jacobian

public section

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace OAI.AnisotropicCalderonN

open CalderonN (GreenGerm OffDiagonal chartVolume coordinateJacobian laplace pullbackMetric)

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem tsupport_comp_chart_inverse {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    {φ : Rn n → ℝ} (hφC : HasCompactSupport φ) (hφS : tsupport φ ⊆ e.source) :
    tsupport (e.target.indicator (φ ∘ e.symm)) ⊆ e '' tsupport φ := by
  have hi := hφC.isCompact.image_of_continuousOn (e.continuousOn.mono hφS)
  apply closure_minimal _ hi.isClosed
  intro x hx
  have hxT : x ∈ e.target := by simp_all
  have hS : e.symm x ∈ tsupport φ := by
    by_contra h
    exact hx ((indicator_of_mem hxT _).trans (image_eq_zero_of_notMem_tsupport (f := φ) h))
  exact ⟨e.symm x, hS, e.right_inv hxT⟩

omit [NeZero n] in
private theorem contDiff_comp_chart_inverse {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {φ : Rn n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) (hφS : tsupport φ ⊆ e.source) :
    ContDiff ℝ ∞ (e.target.indicator (φ ∘ e.symm)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ e.target
  · exact ((hφ.comp_contDiffOn hes).contDiffAt (e.open_target.mem_nhds hx)).congr_of_eventuallyEq
      (mem_of_superset (e.open_target.mem_nhds hx) (fun _ hy => indicator_of_mem hy _))
  · have hN : x ∉ tsupport (e.target.indicator (φ ∘ e.symm)) := by
      intro h
      obtain ⟨y, hy, rfl⟩ := tsupport_comp_chart_inverse hφC hφS h
      exact hx (e.map_source (hφS hy))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hN)

private theorem locallyIntegrableOn_chart_comp {Ω : Set (Rn n)} {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    (hT : e.target ⊆ Ω) (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {v : Rn n → ℝ} (hv : LocallyIntegrableOn v Ω volume) :
    LocallyIntegrableOn (v ∘ e) e.source volume := by
  apply (locallyIntegrableOn_iff e.open_source.isLocallyClosed).mpr
  intro K hKS hK
  have hImage := hK.image_of_continuousOn (e.continuousOn.mono hKS)
  have hKΩ : e '' K ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact hT (e.map_source (hKS hx))
  have hD (x : Rn n) (hx : x ∈ e.source) : HasFDerivAt e (fderiv ℝ e x) x :=
    ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  let a (x : Rn n) := |LinearMap.det (fderiv ℝ e x).toLinearMap|
  have hInt := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure (Rn n)) hK.measurableSet
    (fun x hx => (hD x (hKS hx)).hasFDerivWithinAt) (e.injOn.mono hKS) v).mp
    (hv.integrableOn_compact_subset hKΩ hImage)
  have hnz (x : Rn n) (hx : x ∈ e.source) : a x ≠ 0 := by
    have h := chart_det_ne_zero he hes hx
    simpa [a, coordinateJacobian, CalderonN.coordinateMatrix_det_eq] using h
  have hA : ContinuousOn a e.source :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (he.fderiv_of_isOpen e.open_source (m := ∞) (by simp)).continuousOn).abs
  have hinv := (hA.inv₀ hnz).mono hKS
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hinv
  have hB' : ∀ᵐ x ∂volume.restrict K, ‖(a x)⁻¹‖ ≤ B :=
    (ae_restrict_mem hK.measurableSet).mono hB
  refine (hInt.bdd_mul (hinv.aestronglyMeasurable hK.measurableSet) hB').congr ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  change (a x)⁻¹ * (a x * v (e x)) = v (e x)
  rw [← mul_assoc, inv_mul_cancel₀ (hnz x (hKS hx)), one_mul]

/-- Restrict the same Green kernel to a smooth Euclidean chart, carrying
the metric density by the Jacobian change of variables. -/
theorem greenGerm_chart_pullback {Ω : Set (Rn n)} (hΩ : IsOpen Ω)
    {g : MatrixField n} (hg : CalderonN.SmoothMetric Ω g) {G : Rn n × Rn n → ℝ}
    (hG : GreenGerm Ω g G) {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    (hT : e.target ⊆ Ω) (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target) :
    GreenGerm e.source (pullbackMetric g e) (fun p => G (e p.1, e p.2)) := by
  let γ := pullbackMetric g e
  have hMap : MapsTo e e.source Ω := fun _ hx => hT (e.map_source hx)
  have hPair : MapsTo (fun p : Rn n × Rn n => (e p.1, e p.2))
      (OffDiagonal e.source) (OffDiagonal Ω) := fun _ h =>
    ⟨hMap h.1, hMap h.2.1, fun h' => h.2.2 (e.injOn h.1 h.2.1 h')⟩
  refine ⟨hG.1.comp ((he.comp contDiffOn_fst (fun _ h => h.1)).prodMk
    (he.comp contDiffOn_snd (fun _ h => h.2.1))) hPair,
    fun _ h => hG.2.1 _ (hPair h), ?_⟩
  intro p hp
  refine ⟨locallyIntegrableOn_chart_comp hT he hes (hG.2.2 (e p) (hMap hp)).1, ?_⟩
  intro φ hφ hφC hφS
  let ψ := e.target.indicator (φ ∘ e.symm)
  have hS := tsupport_comp_chart_inverse hφC hφS
  have hψT : tsupport ψ ⊆ e.target := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hS hx
    exact e.map_source (hφS hy)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_comp_chart_inverse hes hφ hφC hφS
  have hψC : HasCompactSupport ψ :=
    (hφC.isCompact.image_of_continuousOn (e.continuousOn.mono hφS)).of_isClosed_subset
      (isClosed_tsupport _) hS
  have hψe : EqOn (ψ ∘ e) φ e.source := by
    intro x hx
    rw [Function.comp_apply, show ψ (e x) = _ from indicator_of_mem (e.map_source hx) _, Function.comp_apply,
      e.left_inv hx]
  have hLaw := (hG.2.2 (e p) (hMap hp)).2 ψ hψ hψC (hψT.trans hT)
  rw [show ψ (e p) = φ p from hψe hp] at hLaw
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hT
    (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hψT (CalderonN.tsupport_laplace_subset g ψ h))),
        neg_zero, mul_zero, zero_mul]),
    integral_target_eq_integral_abs_det_fderiv_smul (volume : Measure (Rn n))
      (f := e) (fun x hx => ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt)] at hLaw
  refine (setIntegral_congr_fun e.open_source.measurableSet fun x hx => ?_).trans hLaw
  have hL : laplace γ φ x = laplace g ψ (e x) :=
    (CalderonN.laplace_congrOn e.open_source (fun _ _ => rfl) hψe.symm hx).trans
      (laplace_pullbackOn hΩ e.open_source hg he hMap hψ.contDiffOn hx (chart_det_ne_zero he hes hx))
  change G (e x, e p) * (-laplace γ φ x) * chartVolume γ x =
    |LinearMap.det (fderiv ℝ e x).toLinearMap| • (G (e x, e p) * (-laplace g ψ (e x)) * chartVolume g (e x))
  rw [hL, CalderonN.chartVolume_pullbackMetric]
  simp only [coordinateJacobian, CalderonN.coordinateMatrix_det_eq, smul_eq_mul]
  ring

end OAI.AnisotropicCalderonN
