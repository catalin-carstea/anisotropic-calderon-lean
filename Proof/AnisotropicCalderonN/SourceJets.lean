module

public import Proof.AnisotropicCalderonN.BallData

import Proof.AnisotropicCalderonN.EuclideanCharts
import Proof.AnisotropicCalderonN.SourceJetPointSupport
import Proof.AnisotropicCalderonN.SourceSeparation
import Proof.CalderonN.GreenWeak
import Proof.CalderonN.TraceFrameCoefficients
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

public section

noncomputable section
open Filter Metric Set TopologicalSpace CalderonPatch
open scoped ContDiff Distributions Topology

namespace OAI.AnisotropicCalderonN

open CalderonN (axis axis_sum_chart coordDeriv hessian coordinateJacobian pullbackMetric)

variable {n : ℕ} [NeZero n] {g : MatrixField n}

private theorem eq_clm_of_axis_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : Rn n →L[ℝ] F} (h : ∀ i, A (axis i) = B (axis i)) : A = B := by
  ext x
  rw [← axis_sum_chart x, map_sum, map_sum]
  simp only [map_smul, h]

private theorem fderiv_fderiv_eq_of_hessian_eq {u v : Rn n → ℝ} {p : Rn n}
    (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ v p) (h : hessian u p = hessian v p) :
    fderiv ℝ (fderiv ℝ u) p = fderiv ℝ (fderiv ℝ v) p := by
  apply eq_clm_of_axis_eq
  intro i
  apply eq_clm_of_axis_eq
  intro j
  let E := ContinuousLinearMap.apply ℝ ℝ (axis j : Rn n)
  have huD := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hvD := (hv.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hU := (E.hasFDerivAt.comp p huD.hasFDerivAt).fderiv
  have hV := (E.hasFDerivAt.comp p hvD.hasFDerivAt).fderiv
  have hU' : hessian u p i j = fderiv ℝ (fderiv ℝ u) p (axis i) (axis j) :=
    DFunLike.congr_fun hU (axis i)
  have hV' : hessian v p i j = fderiv ℝ (fderiv ℝ v) p (axis i) (axis j) :=
    DFunLike.congr_fun hV (axis i)
  rw [← hU', ← hV', h]

/-- Equality of actual second jets is preserved under a smooth chart
change. This compares the jets of the responses with the prescribed test. -/
private theorem smoothSecondJet_comp_congr {U V : Set (Rn n)} (hU : IsOpen U) (hV : IsOpen V)
    {u v : Rn n → ℝ} (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    {F : Rn n → Rn n} (hF : ContDiffOn ℝ ∞ F V) (hMap : MapsTo F V U)
    {x : Rn n} (hx : x ∈ V)
    (h : smoothSecondJet hU (hMap hx) u hu = smoothSecondJet hU (hMap hx) v hv) :
    smoothSecondJet hV hx (u ∘ F) (hu.comp hF hMap) =
      smoothSecondJet hV hx (v ∘ F) (hv.comp hF hMap) := by
  have hp := hMap hx
  have h0 : u (F x) = v (F x) := congrArg Prod.fst h
  have h1 : fderiv ℝ u (F x) = fderiv ℝ v (F x) :=
    eq_clm_of_axis_eq (fun i => congrArg (fun w : ScalarSecondJet n => w.2.1 i) h)
  have h2 : hessian u (F x) = hessian v (F x) :=
    congrArg secondJetHessian h
  have h2' := fderiv_fderiv_eq_of_hessian_eq (hu.contDiffAt (hU.mem_nhds hp))
    (hv.contDiffAt (hU.mem_nhds hp)) h2
  have hFd (y : Rn n) (hy : y ∈ V) : DifferentiableAt ℝ F y :=
    (hF.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hDeriv (f : Rn n → ℝ) (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
      coordDeriv i (f ∘ F) =ᶠ[𝓝 x]
        fun y => fderiv ℝ f (F y) (fderiv ℝ F y (axis i)) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    have hfd := (hf.contDiffAt (hU.mem_nhds (hMap hy))).differentiableAt (by simp)
    rw [coordDeriv, (hfd.hasFDerivAt.comp y (hFd y hy).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
  have hFirst (i : Fin n) : coordDeriv i (u ∘ F) x = coordDeriv i (v ∘ F) x := by
    rw [(hDeriv u hu i).eq_of_nhds, (hDeriv v hv i).eq_of_nhds, h1]
  have hFu : DifferentiableAt ℝ (fun y => fderiv ℝ u (F y)) x :=
    (((hu.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).comp x (hFd x hx)
  have hFv : DifferentiableAt ℝ (fun y => fderiv ℝ v (F y)) x :=
    (((hv.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).comp x (hFd x hx)
  have hCompDeriv : fderiv ℝ (fun y => fderiv ℝ u (F y)) x =
      fderiv ℝ (fun y => fderiv ℝ v (F y)) x := by
    change fderiv ℝ (fderiv ℝ u ∘ F) x = fderiv ℝ (fderiv ℝ v ∘ F) x
    have hu' := ((hu.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
    have hv' := ((hv.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
    rw [fderiv_comp x hu' (hFd x hx), fderiv_comp x hv' (hFd x hx), h2']
  have hSecond (i j : Fin n) : hessian (u ∘ F) x i j = hessian (v ∘ F) x i j := by
    have hDi : DifferentiableAt ℝ (fun y => fderiv ℝ F y (axis j)) x :=
      (((hF.contDiffAt (hV.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).differentiableAt (by simp)
    change fderiv ℝ (coordDeriv j (u ∘ F)) x (axis i) = fderiv ℝ (coordDeriv j (v ∘ F)) x (axis i)
    rw [(hDeriv u hu j).fderiv_eq, (hDeriv v hv j).fderiv_eq,
      fderiv_clm_apply hFu hDi, fderiv_clm_apply hFv hDi, hCompDeriv, h1]
  exact Prod.ext h0 (Prod.ext (funext hFirst) (Subtype.ext (Matrix.ext hSecond)))

private theorem exists_smoothSecondJet_at {U : Set (Rn n)} (hU : IsOpen U)
    {x : Rn n} (hx : x ∈ U) (j : ScalarSecondJet n) :
    ∃ (u : Rn n → ℝ) (hu : ContDiff ℝ ∞ u), smoothSecondJet hU hx u hu.contDiffOn = j := by
  let K : Compacts (Rn n) := ⟨closedBall 0 1, isCompact_closedBall _ _⟩
  obtain ⟨f, hf⟩ := surjective_compactSecondJet (K := K) (closedBall_mem_nhds _ (by norm_num)) j
  let u (z : Rn n) := f (z - x)
  have hu : ContDiff ℝ ∞ u := f.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨u, hu, ?_⟩
  rw [← smoothSecondJet_translate hU hx hu.contDiffOn, ← hf, compactSecondJet]
  apply smoothSecondJet_congr_germ
  exact EventuallyEq.of_eq (funext fun y => by simp [u, add_comm x])

private theorem BallDirichlet.sourceSecondJet_range_chart (T : BallDirichlet g) (hn : 3 ≤ n)
    (hg : IsAdmissibleMetric g) (e : OpenPartialHomeomorph (Rn n) (Rn n))
    (heU : e.source ⊆ outerBall n \ sourceShell n)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {x : Rn n} (hx : x ∈ e.target) :
    let R : AnnulusSource n →ₗ[ℝ] (Rn n → ℝ) :=
      ⟨⟨fun f => T.solve f ∘ e.symm, fun _ _ => by ext; simp⟩, fun a f => by ext; simp⟩
    let hR (f : AnnulusSource n) : ContDiffOn ℝ ∞ (R f) e.target :=
      (T.harmonic_away_sources f).1.comp hes (fun y hy => heU (e.map_target hy))
    (sourceSecondJet e.open_target hx R hR).range = (laplaceOnSecondJet (pullbackMetric g e.symm) x).ker := by
  intro R hR
  let V := outerBall n \ sourceShell n
  have hV : IsOpen V := isOpen_awaySources n
  have hgV : CalderonN.SmoothMetric V g := ⟨fun i j => (hg.smooth i j).contDiffOn, fun y _ => hg.posDef y⟩
  have hMap : MapsTo e.symm e.target V := fun _ hy => heU (e.map_target hy)
  have hDet (y : Rn n) (hy : y ∈ e.target) : (coordinateJacobian e.symm y).det ≠ 0 :=
    chart_det_ne_zero (e := e.symm) hes he hy
  let γ := pullbackMetric g e.symm
  let p := e.symm x
  have hp : p ∈ e.source := e.map_target hx
  let J := sourceSecondJet e.open_target hx R hR
  apply le_antisymm
  · rintro A ⟨f, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [show J f = _ from sourceSecondJet_apply _ _ _ _ _, smoothSecondJet_laplace]
    exact (harmonic_pullbackOn hV e.open_target hgV hes hMap hDet (T.harmonic_away_sources f)).2 x hx
  · intro A hA
    have hA' : laplaceOnSecondJet γ x A = 0 := LinearMap.mem_ker.mp hA
    obtain ⟨u, hu, hJet⟩ := exists_smoothSecondJet_at e.open_target hx A
    let v := u ∘ e
    have hv : ContDiffOn ℝ ∞ v e.source := hu.comp_contDiffOn he
    have hInv : EqOn (v ∘ e.symm) u e.target := fun y hy => congrArg u (e.right_inv hy)
    have hL := laplace_pullbackOn e.open_source e.open_target
      ⟨fun i j => (hg.smooth i j).contDiffOn, fun y _ => hg.posDef y⟩
      hes (fun _ hy => e.map_target hy) hv hx (hDet x hx)
    have hvL : CalderonN.laplace g v p = 0 := by
      rw [← hL, CalderonN.laplace_congrOn e.open_target (fun _ _ => rfl) hInv hx,
        ← smoothSecondJet_laplace e.open_target hx γ u hu.contDiffOn, hJet]
      exact hA'
    let vJ := smoothSecondJet e.open_source hp v hv
    have hMem : vJ ∈ (laplaceOnSecondJet g p).ker := by
      apply LinearMap.mem_ker.mpr
      rw [smoothSecondJet_laplace]
      exact hvL
    obtain ⟨f, hf⟩ := LinearMap.mem_range.mp
      ((T.sourceSecondJet_range hn hg (heU hp)).symm ▸ hMem)
    rw [sourceSecondJet_apply] at hf
    have hSame : smoothSecondJet e.open_source hp (T.solve f) ((T.harmonic_away_sources f).1.mono heU) =
        smoothSecondJet e.open_source hp v hv :=
      (smoothSecondJet_congr_germ e.open_source hV hp (heU hp) _ _ EventuallyEq.rfl).trans hf
    have hComp := smoothSecondJet_comp_congr e.open_source e.open_target _ hv hes
      (fun _ hy => e.map_target hy) hx hSame
    refine LinearMap.mem_range.mpr ⟨f, ?_⟩
    rw [show J f = _ from sourceSecondJet_apply _ _ _ _ _]
    exact hComp.trans ((smoothSecondJet_congr_germ e.open_target e.open_target hx hx _ _
      (mem_of_superset (e.open_target.mem_nhds hx) hInv)).trans hJet)

/-- The radius-two Dirichlet responses satisfy each source separation
and jet premise of the local-to-global argument. -/
theorem BallDirichlet.sourceJets (T : BallDirichlet g) (hn : 3 ≤ n)
    (hg : IsAdmissibleMetric g) : SourceJets T := by
  refine ⟨fun _ hp _ hq h => T.separates hn hg hp hq h, ?_, ?_⟩
  · intro p hp A
    exact exists_source_fderiv_of_harmonicJetRange (isOpen_awaySources n) hp (hg.posDef p)
      T.solve (fun f => (T.harmonic_away_sources f).1) (T.sourceSecondJet_range hn hg hp) A
  · intro e heU he hes γ hγ x hx A
    let R : AnnulusSource n →ₗ[ℝ] (Rn n → ℝ) :=
      ⟨⟨fun f => T.solve f ∘ e.symm, fun _ _ => by ext; simp⟩, fun a f => by ext; simp⟩
    have hR (f : AnnulusSource n) : ContDiffOn ℝ ∞ (R f) e.target :=
      (T.harmonic_away_sources f).1.comp hes (fun y hy => heU (e.map_target hy))
    have hRange : (sourceSecondJet e.open_target hx R hR).range =
        (laplaceOnSecondJet γ x).ker := by
      have h := T.sourceSecondJet_range_chart hn hg e heU he hes hx
      change _ = (laplaceOnSecondJet (pullbackMetric g e.symm) x).ker at h
      rw [show pullbackMetric g e.symm = γ by
        funext z
        simp only [pullbackMetric, coordinateJacobian_eq_D, γ]] at h
      exact h
    exact hessianSpan_of_harmonicJetRange e.open_target hx hγ R hR hRange A

end OAI.AnisotropicCalderonN
