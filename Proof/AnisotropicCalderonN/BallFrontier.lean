module

public import Proof.AnisotropicCalderonN.MatchGeometry

import Proof.AnisotropicCalderonN.GreenChart
import Proof.AnisotropicCalderonN.MatchedGreen
import Proof.AnisotropicCalderonN.SourceSeparation
import Proof.AnisotropicCalderonN.TouchingBallExtension
import Proof.CalderonN.ChartUniqueContinuation
import Proof.CalderonN.GreenWeak
import Proof.CalderonPatch.TouchingBall

public section

noncomputable section
open Filter Metric Set
open scoped ContDiff Matrix.Norms.Elementwise Topology

namespace OAI.AnisotropicCalderonN

open CalderonN (Harmonic HarmonicCoordinates OffDiagonal hessian pullbackMetric coordinateJacobian)

variable {n : ℕ} {g₁ g₂ : MatrixField n} {T₁ : BallDirichlet g₁} {T₂ : BallDirichlet g₂}

private theorem exists_finite_hessian_span {γ : MatrixField n} {z : Rn n}
    {F : Type*} {u : F → Rn n → ℝ}
    (hSpan : ∀ H : CalderonN.Mat n, H ∈ Submodule.span ℝ (range fun a => hessian (u a) z) ↔
      H.transpose = H ∧ ((γ z)⁻¹ * H).trace = 0) :
    ∃ (k : ℕ) (a : Fin k → F), ∀ H : CalderonN.Mat n,
      H ∈ Submodule.span ℝ (range fun i => hessian (u (a i)) z) ↔
        H.transpose = H ∧ ((γ z)⁻¹ * H).trace = 0 := by
  classical
  let H : F → CalderonN.Mat n := fun a => hessian (u a) z
  obtain ⟨ι, a, _, hsp, hLI⟩ := exists_linearIndependent' (K := ℝ) H
  let _ : Finite ι := hLI.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let d := Fintype.equivFin ι
  refine ⟨Fintype.card ι, a ∘ d.symm, fun A => ?_⟩
  have hR : range (H ∘ (a ∘ d.symm)) = range (H ∘ a) :=
    d.symm.surjective.range_comp (H ∘ a)
  change A ∈ Submodule.span ℝ (range (H ∘ (a ∘ d.symm))) ↔ _
  rw [hR, hsp]
  exact hSpan A

private theorem matched_coordinateMetric_eq [NeZero n]
    (E : LocalBallMatch T₁ T₂) {a : Fin n → AnnulusSource n} {q p : Rn n}
    (C : PairedBallCharts E a q p) {W : Set (Rn n)} (hW : IsOpen W)
    (hW₂ : W ⊆ C.second.target) (hWE : MapsTo C.second.symm W E.chart.source) :
    EqOn (pullbackMetric g₁ C.first.symm) (pullbackMetric g₂ C.second.symm) W := by
  have hEq : EqOn C.first.symm (E.chart ∘ C.second.symm) W :=
    fun x hx => C.inverse_match x (hW₂ hx) (hWE hx)
  intro x hx
  have hFD := (E.smooth.contDiffAt (E.chart.open_source.mem_nhds (hWE hx))).differentiableAt (by simp)
  have hHD := (C.second_inverse.contDiffAt (C.second.open_target.mem_nhds (hW₂ hx))).differentiableAt
    (by simp)
  calc
    _ = pullbackMetric g₁ (E.chart ∘ C.second.symm) x := pullbackMetric_eqOn_of_eqOn hW hEq hx
    _ = pullbackMetric (pullbackMetric g₁ E.chart) C.second.symm x := pullbackMetric_comp_apply _ hFD hHD
    _ = _ := by
      have h := E.isometry (C.second.symm x) (hWE hx)
      change g₂ (C.second.symm x) = pullbackMetric g₁ E.chart (C.second.symm x) at h
      exact congrArg (fun A : CalderonN.Mat n =>
        (coordinateJacobian C.second.symm x).transpose * A * coordinateJacobian C.second.symm x) h.symm

private theorem exists_new_match [NeZero n] (E : LocalBallMatch T₁ T₂)
    {a : Fin n → AnnulusSource n} {p q : Rn n} (C : PairedBallCharts E a q p)
    {z : Rn n} {r : ℝ} (hr : 0 < r) (hB : ball z r ⊆ C.second.target)
    (hEq : EqOn (pullbackMetric g₁ C.first.symm) (pullbackMetric g₂ C.second.symm) (ball z r))
    (hEv : ∀ x ∈ ball z r, sourceEvaluation T₂ (C.second.symm x) = sourceEvaluation T₁ (C.first.symm x)) :
    ∃ P : LocalBallMatch T₁ T₂, C.second.symm z ∈ P.chart.source ∧ IsConnected P.chart.source := by
  let B := ball z r
  let R := C.second.source ∩ C.second ⁻¹' B
  have hR : IsOpen R := C.second.continuousOn.isOpen_inter_preimage C.second.open_source isOpen_ball
  have hB₁ : B ⊆ C.first.target := C.target_eq.symm ▸ hB
  let F := C.second.trans C.first.symm
  let P := F.restrOpen R hR
  have hP : P.source = R := by
    change (C.second.source ∩ C.second ⁻¹' C.first.target) ∩ R = R
    exact inter_eq_right.mpr fun _ h => ⟨h.1, hB₁ h.2⟩
  have hPtar : P.target ⊆ C.first.source := fun _ h => h.1.1
  have hz : z ∈ B := mem_ball_self hr
  have hzP : C.second.symm z ∈ P.source := by
    rw [hP]
    exact ⟨C.second.map_target (hB hz), show C.second (C.second.symm z) ∈ B from
      (C.second.right_inv (hB hz)).symm ▸ hz⟩
  have hRImg : R = C.second.symm '' B := by
    ext y
    constructor
    · intro hy
      exact ⟨C.second y, hy.2, C.second.left_inv hy.1⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨C.second.map_target (hB hx), show C.second (C.second.symm x) ∈ B from
        (C.second.right_inv (hB hx)).symm ▸ hx⟩
  have hConn : IsConnected P.source := by
    rw [hP, hRImg]
    exact (isConnected_ball hr).image _ (C.second.continuousOn_symm.mono hB)
  refine ⟨⟨P, fun _ hx => (C.second_inside ((hP ▸ hx).1)).1,
    fun _ hx => (C.first_inside (hPtar hx)).1, ?_, ?_, ?_, ?_⟩, hzP, hConn⟩
  · exact C.first_inverse.comp (C.second_smooth.mono fun _ hx => (hP ▸ hx).1)
      (fun _ hx => hB₁ (hP ▸ hx).2)
  · exact C.second_inverse.comp (C.first_smooth.mono hPtar)
      (fun y hy => show C.first y ∈ C.second.target from C.target_eq ▸ C.first.map_source (hPtar hy))
  · intro y hy
    have hyR : y ∈ R := hP ▸ hy
    exact (congrArg (sourceEvaluation T₂) (C.second.left_inv hyR.1)).symm.trans
      (hEv (C.second y) hyR.2)
  · intro y hy
    have hyR : y ∈ R := hP ▸ hy
    have hD₂ := (C.second_smooth.contDiffAt (C.second.open_source.mem_nhds hyR.1)).differentiableAt
      (by simp)
    have hD₂i := (C.second_inverse.contDiffAt (C.second.open_target.mem_nhds (hB hyR.2))).differentiableAt
      (by simp)
    have hD₁i := (C.first_inverse.contDiffAt (C.first.open_target.mem_nhds (hB₁ hyR.2))).differentiableAt
      (by simp)
    have hInv : EqOn (C.second.symm ∘ C.second) id C.second.source :=
      fun _ hs => C.second.left_inv hs
    change g₂ y = pullbackMetric g₁ (C.first.symm ∘ C.second) y
    rw [pullbackMetric_comp_apply _ hD₁i hD₂]
    have hEq₂ := pullbackMetric_eqOn_of_eqOn (g := g₂) C.second.open_source hInv hyR.1
    have h₂ : g₂ y = pullbackMetric (pullbackMetric g₂ C.second.symm) C.second y := by
      calc
        _ = pullbackMetric g₂ id y := (congrFun (pullbackMetric_id g₂) y).symm
        _ = pullbackMetric g₂ (C.second.symm ∘ C.second) y := hEq₂.symm
        _ = _ := pullbackMetric_comp_apply _ hD₂i hD₂
    refine h₂.trans ?_
    change (D C.second y).transpose * pullbackMetric g₂ C.second.symm (C.second y) * D C.second y =
      (D C.second y).transpose * pullbackMetric g₁ C.first.symm (C.second y) * D C.second y
    rw [hEq hyR.2]

/-- An interior frontier of a connected matching region supplies a new
local match across a touching ball in paired harmonic coordinates. -/
theorem LocalBallMatch.exists_beyond_frontier (E : LocalBallMatch T₁ T₂) (hn : 3 ≤ n)
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂) (hExterior : CommonExterior T₁ T₂)
    (hJ₁ : SourceJets T₁) (hJ₂ : SourceJets T₂)
    (hConn : IsConnected E.chart.source) (hAnn : exteriorAnnulus n ⊆ E.chart.source)
    (hId : EqOn E.chart id (exteriorAnnulus n))
    {p : Rn n} (hp : p ∈ outerBall n) (hpCl : p ∈ closure E.chart.source) (hpOut : p ∉ E.chart.source) :
    ∃ P : LocalBallMatch T₁ T₂, IsConnected P.chart.source ∧
      (P.chart.source ∩ E.chart.source).Nonempty ∧ ¬P.chart.source ⊆ E.chart.source := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨q, ⟨hq, hEval⟩, hUnique⟩ := existsUnique_partner_of_mem_closure hn hg₁ hg₂ T₁ T₂ hp hpCl
    (fun y hy => ⟨E.chart y, ball_subset_closedBall (E.target_subset (E.chart.map_source hy)),
      E.evaluation y hy⟩)
  have hqB := partner_mem_outerBall hn hg₂ T₁ T₂ hp hq hEval
  have hpU : p ∈ outerBall n \ sourceShell n :=
    ⟨hp, fun h => hpOut (hAnn (sourceShell_subset_exteriorAnnulus n h))⟩
  have hqU : q ∈ outerBall n \ sourceShell n := by
    refine ⟨hqB, fun h => ?_⟩
    have hqA := sourceShell_subset_exteriorAnnulus n h
    have he : ∀ f, T₂.solve f p = T₂.solve f q :=
      fun f => (congrFun hEval f).trans (hExterior.response f hqA)
    exact hpOut ((T₂.separates hn hg₂ hp hq he).symm ▸ hAnn hqA)
  obtain ⟨a, ⟨C⟩⟩ := E.exists_pairedCharts hJ₁ hJ₂ hqU hpU hEval (fun r hr he => hUnique r ⟨hr, he⟩)
  let Ω := C.second.target
  let W := Ω ∩ C.second.symm ⁻¹' E.chart.source
  have hΩ : IsOpen Ω := C.second.open_target
  have hW : IsOpen W := C.second.continuousOn_symm.isOpen_inter_preimage hΩ E.chart.open_source
  let z₀ := C.second p
  have hzΩ : z₀ ∈ Ω := C.second.map_source C.second_center
  have hzOff : z₀ ∉ W := by
    intro h
    exact hpOut (C.second.left_inv C.second_center ▸ h.2)
  have hpCl' : p ∈ closure (E.chart.source ∩ C.second.source) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp (C.second.open_source.mem_nhds C.second_center)
    obtain ⟨x, hx, hpx⟩ := Metric.mem_closure_iff.mp hpCl (min ε r) (lt_min hε hr)
    exact ⟨x, ⟨hx, hrS ((dist_comm p x ▸ hpx).trans_le (min_le_right _ _))⟩,
      hpx.trans_le (min_le_left _ _)⟩
  have hzCl : z₀ ∈ closure W := by
    apply closure_mono _ (mem_closure_image
      (C.second.continuousOn.continuousAt (C.second.open_source.mem_nhds C.second_center)) hpCl')
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨C.second.map_source hy.2, ?_⟩
    change C.second.symm (C.second y) ∈ E.chart.source
    rw [C.second.left_inv hy.2]
    exact hy.1
  obtain ⟨c, r, z, _, hr, hz, hzW, hContact, _, hBall⟩ :=
    CalderonPatch.exists_touchingBall hΩ hW hzΩ hzCl hzOff
  let γ₁ := pullbackMetric g₁ C.first.symm
  let γ₂ := pullbackMetric g₂ C.second.symm
  let G₁ (x : Rn n × Rn n) := T₁.green (C.first.symm x.1, C.first.symm x.2)
  let G₂ (x : Rn n × Rn n) := T₂.green (C.second.symm x.1, C.second.symm x.2)
  let V := outerBall n \ sourceShell n
  have hV : IsOpen V := isOpen_ball.sdiff (isClosed_sourceShell n)
  have hV₁ : MapsTo C.first.symm C.first.target V := fun _ hx => C.first_inside (C.first.map_target hx)
  have hV₂ : MapsTo C.second.symm C.second.target V := fun _ hx => C.second_inside (C.second.map_target hx)
  have hD₁ (x : Rn n) (hx : x ∈ C.first.target) : (coordinateJacobian C.first.symm x).det ≠ 0 :=
    chart_det_ne_zero (e := C.first.symm) C.first_inverse C.first_smooth hx
  have hD₂ (x : Rn n) (hx : x ∈ C.second.target) : (coordinateJacobian C.second.symm x).det ≠ 0 :=
    chart_det_ne_zero (e := C.second.symm) C.second_inverse C.second_smooth hx
  have hg₁V : CalderonN.SmoothMetric V g₁ := ⟨fun i j => (hg₁.smooth i j).contDiffOn, fun y _ => hg₁.posDef y⟩
  have hg₂V : CalderonN.SmoothMetric V g₂ := ⟨fun i j => (hg₂.smooth i j).contDiffOn, fun y _ => hg₂.posDef y⟩
  have hγ₁ : CalderonN.SmoothMetric Ω γ₁ := by
    change CalderonN.SmoothMetric C.second.target γ₁
    rw [← C.target_eq]
    exact smoothMetric_pullbackOn hg₁V C.first.open_target C.first_inverse hV₁ hD₁
  have hγ₂ : CalderonN.SmoothMetric Ω γ₂ :=
    smoothMetric_pullbackOn hg₂V C.second.open_target C.second_inverse hV₂ hD₂
  have hC₁ : HarmonicCoordinates C.first.target γ₁ := sourceTupleChart_harmonicCoordinates
    T₁ hg₁ a C.first_inside C.first_smooth C.first_inverse C.first_coordinates
  have hC₂ : HarmonicCoordinates Ω γ₂ := sourceTupleChart_harmonicCoordinates
    T₂ hg₂ a C.second_inside C.second_smooth C.second_inverse C.second_coordinates
  have hEq := matched_coordinateMetric_eq E C hW inter_subset_left (fun _ hx => hx.2)
  have hEvalW : ∀ f : AnnulusSource n, EqOn (T₁.solve f ∘ C.first.symm) (T₂.solve f ∘ C.second.symm) W := by
    intro f x hx
    change T₁.solve f (C.first.symm x) = T₂.solve f (C.second.symm x)
    rw [C.inverse_match x hx.1 hx.2]
    exact (congrFun (E.evaluation _ hx.2) f).symm
  have hG₁ : CalderonN.GreenGerm Ω γ₁ G₁ := by
    change CalderonN.GreenGerm C.second.target γ₁ G₁
    rw [← C.target_eq]
    exact greenGerm_chart_pullback (e := C.first.symm) isOpen_ball
      ⟨fun i j => (hg₁.smooth i j).contDiffOn, fun y _ => hg₁.posDef y⟩
      T₁.green_germ (C.first_inside.trans sdiff_subset) C.first_inverse C.first_smooth
  have hG₂ : CalderonN.GreenGerm Ω γ₂ G₂ := greenGerm_chart_pullback
    (e := C.second.symm) isOpen_ball ⟨fun i j => (hg₂.smooth i j).contDiffOn, fun y _ => hg₂.posDef y⟩
    T₂.green_germ (C.second_inside.trans sdiff_subset) C.second_inverse C.second_smooth
  have hGEq : EqOn G₁ G₂ (OffDiagonal W) := by
    intro xy hxy
    have hx : xy.1 ∈ W := hxy.1
    have hy : xy.2 ∈ W := hxy.2.1
    change T₁.green (C.first.symm xy.1, C.first.symm xy.2) =
      T₂.green (C.second.symm xy.1, C.second.symm xy.2)
    rw [C.inverse_match _ hx.1 hx.2, C.inverse_match _ hy.1 hy.2]
    have hPair : (C.second.symm xy.1, C.second.symm xy.2) ∈ OffDiagonal E.chart.source :=
      ⟨hx.2, hy.2, fun h => hxy.2.2 (C.second.symm.injOn hx.1 hy.1 h)⟩
    exact E.green_eq hn hg₁ hg₂ hConn hAnn hId hPair
  have hH₁ (f : AnnulusSource n) : Harmonic Ω γ₁ (T₁.solve f ∘ C.first.symm) := by
    change Harmonic C.second.target γ₁ (T₁.solve f ∘ C.first.symm)
    rw [← C.target_eq]
    exact harmonic_pullbackOn hV C.first.open_target hg₁V C.first_inverse hV₁ hD₁
      (T₁.harmonic_away_sources f)
  have hH₂ (f : AnnulusSource n) : Harmonic Ω γ₂ (T₂.solve f ∘ C.second.symm) :=
    harmonic_pullbackOn hV C.second.open_target hg₂V C.second_inverse hV₂ hD₂
      (T₂.harmonic_away_sources f)
  obtain ⟨k, b, hSpan⟩ := exists_finite_hessian_span (γ := γ₁) (z := z)
    (u := fun f => T₁.solve f ∘ C.first.symm) (by
      intro M
      exact hJ₁.hessian_span C.first C.first_inside C.first_smooth C.first_inverse
        hC₁ z (C.target_eq.symm ▸ hz) M)
  have hC₁Ω : HarmonicCoordinates Ω γ₁ := by
    change HarmonicCoordinates C.second.target γ₁
    rwa [← C.target_eq]
  obtain ⟨ρ, hρ, hρΩ, hρEq⟩ := localMetricExtension_at_touchingBall hn
    hΩ hW inter_subset_left hz hr hContact hBall hγ₁ hγ₂ hC₁Ω hC₂
    hG₁ hG₂ hEq hGEq (fun i => hH₁ (b i)) (fun i => hH₂ (b i)) (fun i => hEvalW (b i)) hSpan
  have hzClW : z ∈ closure W := by
    apply closure_mono hBall
    rw [closure_ball _ hr.ne']
    exact mem_closedBall.mpr hContact.le
  have hSW : (ball z ρ ∩ W).Nonempty := by
    obtain ⟨x, hx, hzx⟩ := Metric.mem_closure_iff.mp hzClW ρ hρ
    exact ⟨x, mem_ball.mpr (dist_comm z x ▸ hzx), hx⟩
  have hEvalρ (f : AnnulusSource n) :
      EqOn (T₁.solve f ∘ C.first.symm) (T₂.solve f ∘ C.second.symm) (ball z ρ) := by
    have h₂' : Harmonic (ball z ρ) γ₁ (T₂.solve f ∘ C.second.symm) :=
      ⟨(hH₂ f).1.mono hρΩ, fun x hx =>
        (CalderonN.laplace_congrOn isOpen_ball hρEq (fun _ _ => rfl) hx).trans ((hH₂ f).2 x (hρΩ hx))⟩
    exact CalderonN.harmonic_eqOn_of_eqOn_open isOpen_ball (isConnected_ball hρ)
      (isOpen_ball.inter hW) hSW inter_subset_left
      ⟨fun i j => (hγ₁.1 i j).mono hρΩ, fun x hx => hγ₁.2 x (hρΩ hx)⟩
      ⟨(hH₁ f).1.mono hρΩ, fun x hx => (hH₁ f).2 x (hρΩ hx)⟩ h₂'
      ((hEvalW f).mono inter_subset_right)
  obtain ⟨P, hzP, hPConn⟩ := exists_new_match E C hρ hρΩ hρEq
    (fun x hx => funext fun f => (hEvalρ f hx).symm)
  have hOutside : C.second.symm z ∉ E.chart.source := fun h => hzW ⟨hz, h⟩
  have hCl : C.second.symm z ∈ closure E.chart.source := by
    apply closure_mono _ (mem_closure_image
      (C.second.continuousOn_symm.continuousAt (hΩ.mem_nhds hz)) hzClW)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hInter : (P.chart.source ∩ E.chart.source).Nonempty :=
    inter_comm E.chart.source P.chart.source ▸
      (closure_inter_open_nonempty_iff P.chart.open_source).mp ⟨C.second.symm z, hCl, hzP⟩
  exact ⟨P, hPConn, hInter, fun h => hOutside (h hzP)⟩

end OAI.AnisotropicCalderonN
