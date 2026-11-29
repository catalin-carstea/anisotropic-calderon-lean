module

public import Proof.AnisotropicCalderonN.BallData
public import Proof.CalderonN.MetricPullback

import Proof.CalderonN.CompactSmoothExtension
import Proof.CalderonN.GreenWeak
import Proof.CalderonN.LinearMetric
import Proof.CalderonN.LocalMixedParameterJetCalculus

public section

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace OAI.AnisotropicCalderonN

open CalderonN (Mat axis coordinateJacobian laplace pullbackMetric)

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem inverse_fderiv_comp {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {x : Rn n} (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ (Rn n) := by
  have hEq : ((e.symm : Rn n → Rn n) ∘ e) =ᶠ[𝓝 x] id :=
    mem_of_superset (e.open_source.mem_nhds hx) (fun _ hy => e.left_inv hy)
  have h₁ := ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((hes.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt
    (by simp)).hasFDerivAt
  exact (h₂.comp x h₁).fderiv.symm.trans (hEq.fderiv_eq.trans (hasFDerivAt_id x).fderiv)

omit [NeZero n] in
theorem chart_fderiv_bijective {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {x : Rn n} (hx : x ∈ e.source) : Function.Bijective (fderiv ℝ e x) := by
  have h₁ := inverse_fderiv_comp he hes hx
  have h₂ := inverse_fderiv_comp (e := e.symm) hes he (e.map_source hx)
  change (fderiv ℝ e (e.symm (e x))).comp (fderiv ℝ e.symm (e x)) = _ at h₂
  rw [e.left_inv hx] at h₂
  exact ⟨(show Function.LeftInverse (fderiv ℝ e.symm (e x)) (fderiv ℝ e x)
    from fun v => DFunLike.congr_fun h₁ v).injective,
    (show Function.RightInverse (fderiv ℝ e.symm (e x)) (fderiv ℝ e x)
    from fun v => DFunLike.congr_fun h₂ v).surjective⟩

theorem chart_det_ne_zero {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {x : Rn n} (hx : x ∈ e.source) : (coordinateJacobian e x).det ≠ 0 :=
  CalderonN.coordinateJacobian_det_ne_zero (chart_fderiv_bijective he hes hx)

omit [NeZero n] in
theorem coordinateJacobian_eq_D (F : Rn n → Rn n) (x : Rn n) :
    coordinateJacobian F x = D F x := rfl

theorem jacobian_comp {F H : Rn n → Rn n} {x : Rn n}
    (hF : DifferentiableAt ℝ F (H x)) (hH : DifferentiableAt ℝ H x) :
    D (F ∘ H) x = D F (H x) * D H x := by
  change CalderonN.coordinateMatrix (fderiv ℝ (F ∘ H) x) =
    CalderonN.coordinateMatrix (fderiv ℝ F (H x)) * CalderonN.coordinateMatrix (fderiv ℝ H x)
  rw [(hF.hasFDerivAt.comp x hH.hasFDerivAt).fderiv, CalderonN.coordinateMatrix_comp]

theorem pullbackMetric_comp_apply (g : MatrixField n) {F H : Rn n → Rn n} {x : Rn n}
    (hF : DifferentiableAt ℝ F (H x)) (hH : DifferentiableAt ℝ H x) :
    pullbackMetric g (F ∘ H) x = pullbackMetric (pullbackMetric g F) H x := by
  simp only [pullbackMetric, Function.comp_apply, coordinateJacobian_eq_D, jacobian_comp hF hH,
    Matrix.transpose_mul, Matrix.mul_assoc]

theorem pullbackMetric_id (g : MatrixField n) :
    pullbackMetric g id = g := by
  funext x
  rw [pullbackMetric, coordinateJacobian, (hasFDerivAt_id x).fderiv, CalderonN.coordinateMatrix_id]
  simp

omit [NeZero n] in
theorem pullbackMetric_eqOn_of_eqOn {g : MatrixField n} {F H : Rn n → Rn n} {V : Set (Rn n)}
    (hV : IsOpen V) (he : EqOn F H V) :
    EqOn (pullbackMetric g F) (pullbackMetric g H) V := by
  intro x hx
  have hNear : F =ᶠ[𝓝 x] H := mem_of_superset (hV.mem_nhds hx) he
  simp [pullbackMetric, coordinateJacobian, hNear.fderiv_eq, he hx]

omit [NeZero n] in
theorem smoothMetric_pullbackOn {U V : Set (Rn n)} {g : MatrixField n}
    (hg : CalderonN.SmoothMetric U g) (hV : IsOpen V) {F : Rn n → Rn n}
    (hF : ContDiffOn ℝ ∞ F V) (hMap : MapsTo F V U)
    (hDet : ∀ x ∈ V, (coordinateJacobian F x).det ≠ 0) :
    CalderonN.SmoothMetric V (pullbackMetric g F) := by
  have hA (i j : Fin n) : ContDiffOn ℝ ∞ (fun x => coordinateJacobian F x i j) V := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) i
    change ContDiffOn ℝ ∞ (fun x => L (fderiv ℝ F x (axis j))) V
    exact L.contDiff.comp_contDiffOn ((hF.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const)
  refine ⟨fun i j => ?_, fun x hx => ?_⟩
  · simp only [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun a _ => (ContDiffOn.sum fun b _ =>
      (hA b i).mul ((hg.1 b a).comp hF hMap)).mul (hA a j)
  · unfold pullbackMetric
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hg.2 _ (hMap hx)).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (hDet x hx))))

theorem laplace_pullbackOn {U V : Set (Rn n)} (hU : IsOpen U) (hV : IsOpen V)
    {g : MatrixField n} (hg : CalderonN.SmoothMetric U g) {F : Rn n → Rn n}
    (hF : ContDiffOn ℝ ∞ F V) (hMap : MapsTo F V U) {u : Rn n → ℝ} (hu : ContDiffOn ℝ ∞ u U)
    {x : Rn n} (hx : x ∈ V) (hDet : (coordinateJacobian F x).det ≠ 0) :
    CalderonN.laplace (pullbackMetric g F) (u ∘ F) x = CalderonN.laplace g u (F x) := by
  obtain ⟨H, hH, he⟩ := CalderonN.exists_global_smooth_germ_of_open F hV hF hx
  obtain ⟨W, hWsub, hW, hxW⟩ := _root_.mem_nhds_iff.mp (inter_mem (hV.mem_nhds hx) he)
  have hEq : EqOn H F W := fun _ hz => (hWsub hz).2
  have hUcomp : EqOn (u ∘ F) (u ∘ H) W := fun y hy => congrArg u (hEq hy).symm
  have hL := CalderonN.laplace_congrOn hW (pullbackMetric_eqOn_of_eqOn (g := g) hW hEq).symm
    hUcomp hxW
  have hD : (coordinateJacobian H x).det ≠ 0 := by
    simpa only [coordinateJacobian, he.fderiv_eq] using hDet
  exact hL.trans ((CalderonN.laplace_pullbackMetric hU hg hH hu
    (he.eq_of_nhds.symm ▸ hMap hx) hD).trans (congrArg (laplace g u) he.eq_of_nhds))

theorem harmonic_pullbackOn {U V : Set (Rn n)} (hU : IsOpen U) (hV : IsOpen V)
    {g : MatrixField n} (hg : CalderonN.SmoothMetric U g) {F : Rn n → Rn n}
    (hF : ContDiffOn ℝ ∞ F V) (hMap : MapsTo F V U)
    (hDet : ∀ x ∈ V, (coordinateJacobian F x).det ≠ 0)
    {u : Rn n → ℝ} (hu : CalderonN.Harmonic U g u) :
    CalderonN.Harmonic V (pullbackMetric g F) (u ∘ F) :=
  ⟨hu.1.comp hF hMap, fun x hx => (laplace_pullbackOn hU hV hg hF hMap hu.1 hx (hDet x hx)).trans
    (hu.2 _ (hMap hx))⟩

end OAI.AnisotropicCalderonN
