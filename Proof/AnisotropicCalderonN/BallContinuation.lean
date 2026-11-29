module

public import Proof.AnisotropicCalderonN.BallAssembly

import Proof.AnisotropicCalderonN.BallFrontier
import Proof.AnisotropicCalderonN.PuncturedDomains
import Proof.AnisotropicCalderonN.SourceSeparation

public section

noncomputable section
open Metric Set
open scoped ContDiff Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} {g₁ g₂ : MatrixField n} {T₁ : BallDirichlet g₁} {T₂ : BallDirichlet g₂}

/-- The connected match issuing from the exterior annulus has no interior
frontier. Compactness of the closed ball also makes its range relatively
closed, so the local isometry covers both full radius-two balls. -/
theorem exists_ballIsometry_of_sourceJets (hn : 3 ≤ n)
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hExterior : CommonExterior T₁ T₂) (hJ₁ : SourceJets T₁) (hJ₂ : SourceJets T₂) :
    Nonempty (BallIsometry g₁ g₂) := by
  obtain ⟨Seed, hSeed, hSeedId⟩ := exists_seedMatch hg₁ hg₂ hExterior
  obtain ⟨M, hM, hAgree⟩ := exists_maximalMatch hn hg₁ hg₂ T₁ T₂
  have hAnnConn := isConnected_exteriorAnnulus (by omega : 2 ≤ n)
  obtain ⟨s, hs⟩ := hAnnConn.nonempty
  let D₀ := matchingDomain T₁ T₂
  let W := connectedComponentIn D₀ s
  have hAnnD : exteriorAnnulus n ⊆ D₀ := hSeed ▸ Seed.source_subset_matchingDomain
  have hsD : s ∈ D₀ := hAnnD hs
  have hsW : s ∈ W := mem_connectedComponentIn hsD
  have hW : IsOpen W := (isOpen_matchingDomain T₁ T₂).connectedComponentIn
  have hWC : IsConnected W := isConnected_connectedComponentIn_iff.mpr hsD
  have hAnnW : exteriorAnnulus n ⊆ W :=
    hAnnConn.isPreconnected.subset_connectedComponentIn hs hAnnD
  let E := M.restrict W hW
  have hES : E.chart.source = W := LocalBallMatch.restrict_source M hW
    (hM.symm ▸ connectedComponentIn_subset D₀ s)
  have hAnnE : exteriorAnnulus n ⊆ E.chart.source := hES.symm ▸ hAnnW
  have hId : EqOn E.chart id (exteriorAnnulus n) := by
    intro x hx
    rw [LocalBallMatch.restrict_apply]
    exact (hAgree Seed (hSeed.symm ▸ hx)).trans (hSeedId hx)
  have hBC : IsConnected (outerBall n) := isConnected_ball (by norm_num : (0 : ℝ) < 2)
  have hsE : s ∈ E.chart.source := hAnnE hs
  have hFullSrc : E.chart.source = outerBall n := by
    apply E.source_subset.antisymm
    apply hBC.isPreconnected.subset_of_closure_inter_subset E.chart.open_source
      ⟨s, E.source_subset hsE, hsE⟩
    intro p hp
    by_contra hpout
    obtain ⟨P, hPC, hInter, hOut⟩ := E.exists_beyond_frontier hn hg₁ hg₂ hExterior hJ₁ hJ₂
      (hES.symm ▸ hWC) hAnnE hId hp.2 hp.1 hpout
    have hInter' : (W ∩ P.chart.source).Nonempty :=
      hES ▸ (inter_comm P.chart.source E.chart.source ▸ hInter)
    have hUnion := hWC.isPreconnected.union' hInter' hPC.isPreconnected
    have hSub : W ∪ P.chart.source ⊆ D₀ :=
      union_subset (connectedComponentIn_subset D₀ s) P.source_subset_matchingDomain
    have hAll := hUnion.subset_connectedComponentIn (show s ∈ W ∪ P.chart.source from Or.inl hsW) hSub
    exact hOut (hES.symm ▸ subset_union_right.trans hAll)
  have hsT : s ∈ E.chart.target := by
    have h := E.chart.map_source hsE
    have he : E.chart s = s := hId hs
    rwa [he] at h
  have hFullTar : E.chart.target = outerBall n := by
    apply E.target_subset.antisymm
    apply hBC.isPreconnected.subset_of_closure_inter_subset E.chart.open_target
      ⟨s, E.target_subset hsT, hsT⟩
    intro y hy
    obtain ⟨p, ⟨hp, he⟩, _⟩ := existsUnique_partner_of_mem_closure hn hg₂ hg₁ T₂ T₁ hy.2 hy.1
      (fun x hx => ⟨E.chart.symm x, ball_subset_closedBall (E.source_subset (E.chart.map_target hx)), by
        have h := (E.evaluation (E.chart.symm x) (E.chart.map_target hx)).symm
        rwa [E.chart.right_inv hx] at h⟩)
    have hpB := partner_mem_outerBall hn hg₁ T₂ T₁ hy.2 hp he
    have hpE : p ∈ E.chart.source := hFullSrc.symm ▸ hpB
    have heq : y = E.chart p :=
      T₁.separates hn hg₁ hy.2 (ball_subset_closedBall (E.target_subset (E.chart.map_source hpE)))
        (congrFun (he.trans (E.evaluation p hpE)))
    exact heq.symm ▸ E.chart.map_source hpE
  exact ⟨⟨E.chart, hFullSrc, hFullTar, hFullSrc ▸ E.smooth, hFullTar ▸ E.smooth_inv, hId,
    fun x hx => E.isometry x (hFullSrc.symm ▸ hx)⟩⟩

end OAI.AnisotropicCalderonN
