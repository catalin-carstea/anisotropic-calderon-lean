module

public import Proof.AnisotropicCalderonN.EuclideanCharts

import Proof.AnisotropicCalderonN.PuncturedDomains
import Proof.CalderonN.GreenWeak
import Proof.CalderonN.LinearMetric
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

noncomputable section
open Filter Metric Set
open scoped ContDiff Polynomial Topology

namespace OAI.AnisotropicCalderonN

open CalderonN (Mat axis coordinateJacobian pullbackMetric)

variable {n : ℕ} {g g₁ g₂ : MatrixField n}

@[expose] def sourceTuple (T : BallDirichlet g) (a : Fin n → AnnulusSource n) (x : Rn n) : Rn n :=
  WithLp.toLp 2 fun i => T.solve (a i) x

theorem contDiffOn_sourceTuple (T : BallDirichlet g) (a : Fin n → AnnulusSource n) :
    ContDiffOn ℝ ∞ (sourceTuple T a) (outerBall n) :=
  (contDiffOn_piLp 2).mpr fun i => T.smooth (a i)

private theorem sourceTuple_jacobian_entry (T : BallDirichlet g) (a : Fin n → AnnulusSource n)
    {p : Rn n} (hp : p ∈ outerBall n) (i j : Fin n) :
    D (sourceTuple T a) p i j = fderiv ℝ (T.solve (a i)) p (axis j) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  have hD := ((contDiffOn_sourceTuple T a).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt
    (by simp)
  exact (DFunLike.congr_fun (L.hasFDerivAt.comp p hD.hasFDerivAt).fderiv (axis j)).symm

private theorem exists_identity_sourceJacobian (T : BallDirichlet g) (hJ : SourceJets T)
    {p : Rn n} (hp : p ∈ outerBall n \ sourceShell n) :
    ∃ a : Fin n → AnnulusSource n, D (sourceTuple T a) p = 1 := by
  choose a ha using fun i : Fin n => hJ.first p hp (EuclideanSpace.proj (𝕜 := ℝ) i)
  refine ⟨a, Matrix.ext fun i j => ?_⟩
  rw [sourceTuple_jacobian_entry T a hp.1, ha i]
  simp [axis, EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply]

/-- A single family of labels can be used at both limiting points. Take
an affine combination of two families with invertible Jacobians and
avoid the finite zero sets of the two determinant polynomials. -/
theorem exists_common_sourceTuple (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂)
    (hJ₁ : SourceJets T₁) (hJ₂ : SourceJets T₂)
    {q p : Rn n} (hq : q ∈ outerBall n \ sourceShell n) (hp : p ∈ outerBall n \ sourceShell n) :
    ∃ a : Fin n → AnnulusSource n,
      (D (sourceTuple T₁ a) q).det ≠ 0 ∧ (D (sourceTuple T₂ a) p).det ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_identity_sourceJacobian T₁ hJ₁ hq
  obtain ⟨b, hb⟩ := exists_identity_sourceJacobian T₂ hJ₂ hp
  let family (t : ℝ) (i : Fin n) := (1 - t) • a i + t • b i
  let M {h : MatrixField n} (T : BallDirichlet h) (z : Rn n) :
      Matrix (Fin n) (Fin n) ℝ[X] := fun i j =>
    (1 - Polynomial.X) * Polynomial.C (D (sourceTuple T a) z i j) +
      Polynomial.X * Polynomial.C (D (sourceTuple T b) z i j)
  have hMatrix {h : MatrixField n} (T : BallDirichlet h) {z : Rn n} (hz : z ∈ outerBall n) (t : ℝ) :
      (M T z).map (Polynomial.evalRingHom t) = D (sourceTuple T (family t)) z := by
    ext i j
    change ((M T z) i j).eval t = D (sourceTuple T (family t)) z i j
    simp only [M, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_C, sourceTuple_jacobian_entry T _ hz]
    have hF (f : AnnulusSource n) : DifferentiableAt ℝ (T.solve f) z :=
      ((T.smooth f).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hEq : T.solve (family t i) = (1 - t) • T.solve (a i) + t • T.solve (b i) := by
      simp only [family, map_add, map_smul]
    rw [hEq, fderiv_add ((hF _).const_smul _) ((hF _).const_smul _),
      fderiv_const_smul (hF _), fderiv_const_smul (hF _), add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hDet {h : MatrixField n} (T : BallDirichlet h) {z : Rn n} (hz : z ∈ outerBall n) (t : ℝ) :
      (M T z).det.eval t = (D (sourceTuple T (family t)) z).det := by
    change (Polynomial.evalRingHom t) ((M T z).det) = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det (hMatrix T hz t)
  let P := (M T₁ q).det
  let Q := (M T₂ p).det
  have hP : P ≠ 0 := by
    intro h
    have he := hDet T₁ hq.1 0
    change P.eval 0 = _ at he
    simp [family, h, ha] at he
  have hQ : Q ≠ 0 := by
    intro h
    have he := hDet T₂ hp.1 1
    change Q.eval 1 = _ at he
    simp [family, h, hb] at he
  have hFin := (Polynomial.finite_setOfPred_isRoot hP).union (Polynomial.finite_setOfPred_isRoot hQ)
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hFin).nonempty
  refine ⟨family t, ?_, ?_⟩
  · rw [← hDet T₁ hq.1 t]
    exact fun h => ht.2 (Or.inl h)
  · rw [← hDet T₂ hp.1 t]
    exact fun h => ht.2 (Or.inr h)

variable [NeZero n]

private theorem bijective_fderiv_of_det_ne_zero {F : Rn n → Rn n} {p : Rn n}
    (h : (D F p).det ≠ 0) : Function.Bijective (fderiv ℝ F p) := by
  let L := (fderiv ℝ F p).toLinearMap
  have hD : LinearMap.det L ≠ 0 := by
    rw [← CalderonN.coordinateMatrix_det_eq]
    exact h
  have hUnit := (LinearMap.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hD)
  have hInj := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot L).mp hUnit)
  exact ⟨hInj, (LinearMap.injective_iff_surjective (f := L)).mp hInj⟩

theorem exists_sourceTupleChart (F : Rn n → Rn n) {U : Set (Rn n)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) {p : Rn n} (hp : p ∈ U) (hDet : (D F p).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Rn n) (Rn n), p ∈ e.source ∧ e.source ⊆ U ∧
      (e : Rn n → Rn n) = F ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let L := fderiv ℝ F p
  have hBij := bijective_fderiv_of_det_ne_zero hDet
  let A := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hBij.1) (LinearMap.range_eq_top.mpr hBij.2)
  have hP := hF.contDiffAt (hU.mem_nhds hp)
  have hF' : HasFDerivAt F (A : Rn n →L[ℝ] Rn n) p :=
    (hP.differentiableAt (by simp)).hasFDerivAt
  let E := hP.toOpenPartialHomeomorph F hF' (by simp)
  have hEF : (E : Rn n → Rn n) = F := hP.toOpenPartialHomeomorph_coe hF' (by simp)
  let V := U ∩ {x | (D F x).det ≠ 0}
  have hFDeriv : ContinuousOn (fun x => fderiv ℝ F x) U :=
    (hF.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn
  have hD : ContinuousOn (fun x => (D F x).det) U := by
    simp only [← coordinateJacobian_eq_D, coordinateJacobian, CalderonN.coordinateMatrix_det_eq]
    exact ContinuousLinearMap.continuous_det.comp_continuousOn hFDeriv
  have hV : IsOpen V := hD.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  let e := E.restrOpen V hV
  have heV : e.source ⊆ V := inter_subset_right
  have heU := heV.trans inter_subset_left
  have he : (e : Rn n → Rn n) = F := hEF
  refine ⟨e, ⟨hP.mem_toOpenPartialHomeomorph_source hF' (by simp), hp, hDet⟩,
    heU, he, he.symm ▸ hF.mono heU, ?_⟩
  intro y hy
  have hyE : y ∈ E.target := hy.1
  have hx := heV (e.map_target hy)
  let B := fderiv ℝ F (e.symm y)
  have hB := bijective_fderiv_of_det_ne_zero hx.2
  let B' := ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.mpr hB.1) (LinearMap.range_eq_top.mpr hB.2)
  have hLocal := hF.contDiffAt (hU.mem_nhds hx.1)
  apply (E.contDiffAt_symm (f₀' := B') hyE ?_ ?_).contDiffWithinAt
  · rw [hEF]
    exact (hLocal.differentiableAt (by simp)).hasFDerivAt
  · rw [hEF]
    exact hLocal

theorem sourceTupleChart_harmonicCoordinates (T : BallDirichlet g) (hg : IsAdmissibleMetric g)
    (a : Fin n → AnnulusSource n) {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    (heU : e.source ⊆ outerBall n \ sourceShell n) (he : ContDiffOn ℝ ∞ e e.source)
    (hes : ContDiffOn ℝ ∞ e.symm e.target) (hEq : EqOn e (sourceTuple T a) e.source) :
    CalderonN.HarmonicCoordinates e.target (pullbackMetric g e.symm) := by
  intro i
  let U := outerBall n \ sourceShell n
  have hU : IsOpen U := isOpen_ball.sdiff (isClosed_sourceShell n)
  have hH := harmonic_pullbackOn hU e.open_target
    ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩ hes
    (fun _ hx => heU (e.map_target hx))
    (fun _ hx => chart_det_ne_zero (e := e.symm) hes he hx) (T.harmonic_away_sources (a i))
  have hR : EqOn (fun x : Rn n => x i) (T.solve (a i) ∘ e.symm) e.target := by
    intro x hx
    change x i = sourceTuple T a (e.symm x) i
    rw [← hEq (e.map_target hx), e.right_inv hx]
  refine ⟨hH.1.congr hR, fun x hx => ?_⟩
  exact (CalderonN.laplace_congrOn e.open_target (fun _ _ => rfl) hR hx).trans (hH.2 x hx)

end OAI.AnisotropicCalderonN
