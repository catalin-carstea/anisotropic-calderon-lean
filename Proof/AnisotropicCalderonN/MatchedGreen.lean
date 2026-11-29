module

public import Proof.AnisotropicCalderonN.LocalMatches

import Proof.AnisotropicCalderonN.EuclideanCharts
import Proof.AnisotropicCalderonN.GreenAgreement
import Proof.CalderonN.ChartUniqueContinuation
import Proof.CalderonN.GreenWeak

public section

noncomputable section
open Filter Metric Set
open scoped ContDiff Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} {g₁ g₂ : MatrixField n} {T₁ : BallDirichlet g₁} {T₂ : BallDirichlet g₂}

theorem LocalBallMatch.green_eq (E : LocalBallMatch T₁ T₂) (hn : 3 ≤ n)
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hConn : IsConnected E.chart.source) (hAnn : exteriorAnnulus n ⊆ E.chart.source)
    (hId : EqOn E.chart id (exteriorAnnulus n)) :
    EqOn (fun p => T₁.green (E.chart p.1, E.chart p.2)) T₂.green
      (CalderonN.OffDiagonal E.chart.source) := by
  let : NeZero n := ⟨by omega⟩
  let e := E.chart
  rintro ⟨x, p⟩ ⟨hx, hp, hxp⟩
  let U := e.source \ {p}
  let V := (sourceOpen n \ {p}) \ {e p}
  have hU : IsOpen U := e.open_source.sdiff isClosed_singleton
  have hV : IsOpen V := ((isOpen_sourceOpen n).sdiff isClosed_singleton).sdiff isClosed_singleton
  have hVAnn : V ⊆ exteriorAnnulus n :=
    fun _ h => sourceShell_subset_exteriorAnnulus n (sourceOpen_subset_shell n h.1.1)
  have hVU : V ⊆ U := fun _ h => ⟨hAnn (hVAnn h), h.1.2⟩
  have hRank := rank_rn_one_lt (by omega : 2 ≤ n)
  have hCU : IsConnected U := isConnected_open_sdiff_singleton hRank e.open_source hConn p
  have hCV : IsConnected V := isConnected_open_sdiff_singleton hRank
    ((isOpen_sourceOpen n).sdiff isClosed_singleton)
    (isConnected_open_sdiff_singleton hRank (isOpen_sourceOpen n) (isConnected_sourceOpen (by omega)) p)
    (e p)
  have hg₁B : CalderonN.SmoothMetric (outerBall n) g₁ :=
    ⟨fun i j => (hg₁.smooth i j).contDiffOn, fun y _ => hg₁.posDef y⟩
  have hg₂B : CalderonN.SmoothMetric (outerBall n) g₂ :=
    ⟨fun i j => (hg₂.smooth i j).contDiffOn, fun y _ => hg₂.posDef y⟩
  have hTarget : e p ∈ outerBall n := E.target_subset (e.map_source hp)
  have h₁ := T₁.green_germ.harmonic_left isOpen_ball hg₁B hTarget
  have h₂ := T₂.green_germ.harmonic_left isOpen_ball hg₂B (E.source_subset hp)
  have hMap : MapsTo e U (outerBall n \ {e p}) := fun y hy =>
    ⟨E.target_subset (e.map_source hy.1),
      notMem_singleton_iff.mpr (fun h => hy.2 (mem_singleton_iff.mpr (e.injOn hy.1 hp h)))⟩
  have h₁' := harmonic_pullbackOn (isOpen_ball.sdiff isClosed_singleton) hU
    ⟨fun i j => (hg₁.smooth i j).contDiffOn, fun y _ => hg₁.posDef y⟩
    (E.smooth.mono sdiff_subset) hMap
    (fun y hy => chart_det_ne_zero E.smooth E.smooth_inv hy.1) h₁
  have hMetric : EqOn g₂ (CalderonN.pullbackMetric g₁ e) U := by
    intro y hy
    simpa only [CalderonN.pullbackMetric, coordinateJacobian_eq_D] using E.isometry y hy.1
  have h₁'' : CalderonN.Harmonic U g₂ (fun y => T₁.green (e y, e p)) := by
    refine ⟨h₁'.1, fun y hy => ?_⟩
    exact (CalderonN.laplace_congrOn hU hMetric (fun _ _ => rfl) hy).trans (h₁'.2 y hy)
  have hSub : U ⊆ outerBall n \ {p} := fun _ hy => ⟨E.source_subset hy.1, hy.2⟩
  have hSmall := eqOn_greenColumns_of_sourceValues hg₁ hg₂ T₁ T₂ hTarget (E.source_subset hp)
    hV (fun _ h => h.1.1)
    (fun _ h => ⟨notMem_singleton_iff.mp h.2, notMem_singleton_iff.mp h.1.2⟩)
    (congrFun (E.evaluation p hp).symm)
  have hSmall' : EqOn (fun y => T₁.green (e y, e p)) (fun y => T₂.green (y, p)) V := by
    intro y hy
    change T₁.green (e y, e p) = T₂.green (y, p)
    rw [show e y = y from hId (hVAnn hy)]
    exact hSmall hy
  exact CalderonN.harmonic_eqOn_of_eqOn_open hU hCU hV hCV.nonempty hVU
    ⟨fun i j => (hg₂.smooth i j).contDiffOn, fun y _ => hg₂.posDef y⟩ h₁''
    ⟨h₂.1.mono hSub, fun y hy => h₂.2 y (hSub hy)⟩ hSmall' ⟨hx, hxp⟩

end OAI.AnisotropicCalderonN
