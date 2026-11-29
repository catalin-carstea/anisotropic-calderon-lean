module

public import Proof.CalderonN.MovingRadius
public import Proof.CalderonN.NormalPullbackMetric
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Tactic

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped ContDiff

namespace CalderonN

variable {n : ℕ} [NeZero n]

lemma NormalCoordinates.normalVerticalJacobian_isInvertible {Y Ω : Set (X n)} {g : (MetricField n)}
    {expMap : (X n) × (X n) → (X n)} {R : (X n) → ℝ}
    (hN : NormalCoordinates Y Ω g expMap R) {y : (X n)} (hy : y ∈ Y)
    (v : (X n)) (hv : v ∈ disk g y (R y)) : (normalVerticalJacobian expMap y v).IsInvertible := by
  obtain ⟨U,hU,hTube,hReg⟩ := hN.1
  have hE : HasFDerivAt expMap (fderiv ℝ expMap (y,v)) (y,v) :=
    ((hReg.contDiffAt (hU.mem_nhds (hTube ⟨hy,hv⟩))).differentiableAt (by simp)).hasFDerivAt
  have hSlice : HasFDerivAt (fun w : (X n) => (y,w)) (ContinuousLinearMap.inr ℝ (X n) (X n)) v :=
    (hasFDerivAt_const (𝕜:=ℝ) y v).prodMk (hasFDerivAt_id v)
  have hd : HasFDerivAt (fun w : (X n) => expMap (y,w)) (normalVerticalJacobian expMap y v) v := by
    exact hE.comp v hSlice
  have hBij := ((hN.2 y hy).2.2 v hv).2.1
  rw [hd.fderiv] at hBij
  refine ⟨(LinearEquiv.ofBijective (normalVerticalJacobian expMap y v).toLinearMap hBij).toContinuousLinearEquiv,?_⟩
  ext w
  rfl

/-- The physical center velocity with the initial normal vector transported
    parallel in the reference connection. -/
@[expose] def normalParallelCenterJacobian (g : (MetricField n)) (expMap : (X n) × (X n) → (X n)) (y v : (X n)) : (X n) →L[ℝ] (X n) :=
  (fderiv ℝ expMap (y,v)).comp
    ((ContinuousLinearMap.id ℝ (X n)).prod (-((connectionBilinear g y).flip v)))

lemma normalParallelCenterJacobian_apply (g : (MetricField n)) (expMap : (X n) × (X n) → (X n)) (y v a : (X n)) :
    normalParallelCenterJacobian g expMap y v a = fderiv ℝ expMap (y,v) (a,-connection g y a v) := by
  simp only [normalParallelCenterJacobian,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.flip_apply,connectionBilinear_apply]

/-- The center velocity acting on the normalized unit-ball pullback, before
    multiplication by the reciprocal physical radius. -/
@[expose] def normalizedParallelCenterJacobian (g : (MetricField n)) (expMap : (X n) × (X n) → (X n)) (y v : (X n)) : (X n) →L[ℝ] (X n) :=
  (normalVerticalJacobian expMap y v).inverse.comp (normalParallelCenterJacobian g expMap y v)

end CalderonN
