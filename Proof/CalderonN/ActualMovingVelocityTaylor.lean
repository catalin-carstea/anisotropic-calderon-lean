module

public import Proof.CalderonN.NormalizedCenterDerivative
public import Proof.CalderonN.NormalCoefficientVelocityJets
public import Proof.CalderonN.EnlargedNormalInverse
public import Proof.CalderonN.UniformSecondConnection
public import Proof.CalderonN.AdmissibleRadius
public import Proof.CalderonN.MovingBallFamilies

import Proof.CalderonN.FrameOperators
import Proof.CalderonN.NormalizedVelocityAtZero
import Mathlib.Tactic

/-! The normalized physical velocity is the flat translation plus the
logarithmic-radius term, with a quadratic C1 spatial error. -/

public section

noncomputable section
open Set Metric
open scoped ContDiff Topology
set_option maxSynthPendingDepth 25
set_option backward.isDefEq.respectTransparency false

namespace CalderonN

variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

theorem scaledNormalTraceVelocity_eq_center_add_radius
    {Y Ω : Set (X dim)} {γ : MetricField dim} {E : X dim × X dim → X dim} {R : X dim → ℝ}
    (hN : NormalCoordinates Y Ω γ E R) (e : Frame dim)
    {y : X dim} (hy : y ∈ Y) (hframe : ∀ k l, metricPair γ y (e y k) (e y l) = if k=l then 1 else 0)
    (s b : ℝ) (z a : X dim) (hv : s • frameVector e y z ∈ disk γ y (R y)) :
    scaledNormalTraceVelocity γ E e y s b z a =
      frameCoordinatesL γ y (e y) (normalizedParallelCenterJacobian γ E y (s • frameVector e y z) a)+b • z := by
  let v := s • frameVector e y z
  let w := frameVector e y z
  let J := normalVerticalJacobian E y v
  let C := normalParallelCenterJacobian γ E y v
  let G := normalizedParallelCenterJacobian γ E y v
  let F := frameVectorLinear e y
  let H := frameCoordinatesL γ y (e y)
  let D := normalizedBallDerivative E e y s z
  have hJ := hN.normalVerticalJacobian_isInvertible hy v hv
  have hU : Function.Bijective F := by
    simpa only [show ⇑F = frameVector e y from funext (frameVectorLinear_apply e y)] using
      bijective_frameVector γ e y hframe
  have hD : D = J.comp F := by
    obtain ⟨U,hU,hTube,hReg⟩ := hN.1
    have hP : (y,v) ∈ {q : X dim × X dim | q.1 ∈ Y ∧ q.2 ∈ disk γ q.1 (R q.1)} := ⟨hy,hv⟩
    have hE : DifferentiableAt ℝ E (y,v) :=
      (hReg.contDiffAt (hU.mem_nhds (hTube hP))).differentiableAt (by simp)
    have hd := (hE.hasFDerivAt.comp v (hasFDerivAt_prodMk_right y v)).fderiv
    change fderiv ℝ (fun x => E (y,x)) v = _ at hd
    have hFr : frameVectorL (e y) = F := by rfl
    change (fderiv ℝ (fun x => E (y,x)) v).comp (frameVectorL (e y)) = _
    rw [hd,hFr]
    rfl
  have hDbi : Function.Bijective D := by
    rw [hD]
    exact hJ.bijective.comp hU
  let Deq : X dim ≃L[ℝ] X dim := (LinearEquiv.ofBijective D.toLinearMap hDbi).toContinuousLinearEquiv
  have hDeq : Deq.toContinuousLinearMap = D := by ext x; rfl
  have hdet : (coordinateMatrix D).det ≠ 0 := by
    rw [← hDeq]
    exact coordinateMatrix_det_ne_zero Deq
  have hFH (x : X dim) : F (H x) = x := by
    have h := frameVectorL_frameCoordinatesL γ y (e y) hframe x
    rw [frameVectorL_apply _ _ y] at h
    rw [frameVectorLinear_apply]
    exact h
  have hCf : J (G a) = C a := hJ.self_apply_inverse (C a)
  have hJF (x : X dim) : J x = fderiv ℝ E (y,v) (0,x) := rfl
  have hSplit : (a,b • w-s • connection γ y a w) = (a,-connection γ y a v)+b • ((0 : X dim),w) := by
    rw [show connection γ y a v = s • connection γ y a w from by
      rw [← connectionBilinear_apply,← connectionBilinear_apply]
      exact map_smul (connectionBilinear γ y a) s w]
    simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
    abel
  apply hDbi.injective
  rw [normalizedBallDerivative_scaledNormalTraceVelocity γ E e y s b z a hdet,hD]
  change fderiv ℝ E (y,v) (a,b • w-s • connection γ y a w) = J (F (H (G a)+b • z))
  have hRF : F (H (G a)+b • z) = G a+b • w := by
    rw [map_add,map_smul,hFH,show F z = w from frameVectorLinear_apply e y z]
  rw [hRF,map_add,map_smul,hCf,hJF,hSplit,map_add,map_smul,
    ← normalParallelCenterJacobian_apply]

end CalderonN
