module

public import Proof.AnisotropicCalderonN.MatchingLimits

import Proof.AnisotropicCalderonN.ExtendIsometry
import Proof.AnisotropicCalderonN.PuncturedDomains
import Proof.AnisotropicCalderonN.SourceSeparation

/- Gluing adapted from Proof/CalderonPatch/MatchingDomains.lean and
   InteriorContinuation.lean at a4ac2651, with ambient Cartesian derivatives. -/

public section

noncomputable section
open Filter Metric Set
open scoped ContDiff Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} {g₁ g₂ : MatrixField n}

structure LocalBallMatch (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂) where
  chart : OpenPartialHomeomorph (Rn n) (Rn n)
  source_subset : chart.source ⊆ outerBall n
  target_subset : chart.target ⊆ outerBall n
  smooth : ContDiffOn ℝ ∞ chart chart.source
  smooth_inv : ContDiffOn ℝ ∞ chart.symm chart.target
  evaluation : ∀ p ∈ chart.source, sourceEvaluation T₂ p = sourceEvaluation T₁ (chart p)
  isometry : ∀ p ∈ chart.source,
    g₂ p = (D chart p).transpose * g₁ (chart p) * D chart p

@[expose] def matchingDomain (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂) : Set (Rn n) :=
  ⋃ E : LocalBallMatch T₁ T₂, E.chart.source

variable {T₁ : BallDirichlet g₁} {T₂ : BallDirichlet g₂}

theorem isOpen_matchingDomain (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂) :
    IsOpen (matchingDomain T₁ T₂) :=
  isOpen_iUnion fun E => E.chart.open_source

theorem matchingDomain_subset (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂) :
    matchingDomain T₁ T₂ ⊆ outerBall n :=
  iUnion_subset fun E => E.source_subset

theorem LocalBallMatch.source_subset_matchingDomain (e : LocalBallMatch T₁ T₂) :
    e.chart.source ⊆ matchingDomain T₁ T₂ :=
  subset_iUnion (fun E : LocalBallMatch T₁ T₂ => E.chart.source) e

theorem exists_seedMatch (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (h : CommonExterior T₁ T₂) :
    ∃ E : LocalBallMatch T₁ T₂, E.chart.source = exteriorAnnulus n ∧
      EqOn E.chart id (exteriorAnnulus n) := by
  let e := (OpenPartialHomeomorph.refl (Rn n)).restrOpen (exteriorAnnulus n)
    (isOpen_exteriorAnnulus n)
  have hsrc : e.source = exteriorAnnulus n := by simp [e]
  have htar : e.target = exteriorAnnulus n := by simp [e]
  have hsub : exteriorAnnulus n ⊆ outerBall n := fun _ hx => mem_ball_zero_iff.mpr hx.2
  refine ⟨⟨e, hsrc ▸ hsub, htar ▸ hsub, contDiff_id.contDiffOn, contDiff_id.contDiffOn,
    ?_, ?_⟩, hsrc, fun _ _ => rfl⟩
  · intro x hx
    exact funext fun f => (h.response f (hsrc ▸ hx)).symm
  · intro x hx
    have hx' : x ∈ exteriorAnnulus n := hsrc ▸ hx
    change g₂ x = (D id x).transpose * g₁ x * D id x
    rw [jacobian_id, hg₁.euclidean_exterior x hx'.1.le, hg₂.euclidean_exterior x hx'.1.le]
    simp

/-- The local isometries agree wherever their domains overlap, because
their common source evaluations identify the target point. -/
theorem exists_maximalMatch (hn : 3 ≤ n) (hg₁ : IsAdmissibleMetric g₁)
    (hg₂ : IsAdmissibleMetric g₂) (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂) :
    ∃ E : LocalBallMatch T₁ T₂, E.chart.source = matchingDomain T₁ T₂ ∧
      ∀ S : LocalBallMatch T₁ T₂, EqOn E.chart S.chart S.chart.source := by
  classical
  let S := matchingDomain T₁ T₂
  have hS := isOpen_matchingDomain T₁ T₂
  let picked (x : Rn n) (hx : x ∈ S) := (mem_iUnion.mp hx).choose
  have hPicked (x : Rn n) (hx : x ∈ S) : x ∈ (picked x hx).chart.source :=
    (mem_iUnion.mp hx).choose_spec
  let F (x : Rn n) : Rn n := if hx : x ∈ S then (picked x hx).chart x else 0
  have hFx (x : Rn n) (hx : x ∈ S) : F x = (picked x hx).chart x := dite_eq_left hx
  have hMap : MapsTo F S (outerBall n) := by
    intro x hx
    rw [hFx x hx]
    exact (picked x hx).target_subset ((picked x hx).chart.map_source (hPicked x hx))
  have hEval (x : Rn n) (hx : x ∈ S) : sourceEvaluation T₂ x = sourceEvaluation T₁ (F x) := by
    rw [hFx x hx]
    exact (picked x hx).evaluation x (hPicked x hx)
  have hAgree (E : LocalBallMatch T₁ T₂) : EqOn F E.chart E.chart.source := by
    intro x hx
    have hxS := E.source_subset_matchingDomain hx
    exact T₁.separates hn hg₁ (hMap hxS)
      (ball_subset_closedBall (E.target_subset (E.chart.map_source hx)))
      (congrFun ((hEval x hxS).symm.trans (E.evaluation x hx)))
  have hInj : InjOn F S := by
    intro x hx y hy hxy
    apply T₂.separates hn hg₂ (matchingDomain_subset T₁ T₂ hx)
      (ball_subset_closedBall (matchingDomain_subset T₁ T₂ hy))
    exact congrFun ((hEval x hx).trans ((congrArg (sourceEvaluation T₁) hxy).trans (hEval y hy).symm))
  have hLocal : IsLocalHomeomorphOn F S := IsLocalHomeomorphOn.mk F S fun x hx =>
    ⟨(picked x hx).chart, hPicked x hx, hAgree (picked x hx)⟩
  have hOpen : IsOpenMap (S.domRestrict F) := by
    intro U hU
    have hU' := hS.isOpenMap_subtype_val U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    change (S.domRestrict F) '' U ∈ 𝓝 (F x)
    rw [← hLocal.map_nhds_eq x.property]
    have hImg : F '' (Subtype.val '' U) ∈ map F (𝓝 (x : Rn n)) :=
      image_mem_map (hU'.mem_nhds ⟨x, hx, rfl⟩)
    change (fun y : S => F y) '' U ∈ map F (𝓝 (x : Rn n))
    simpa only [image_image] using hImg
  let pe := BijOn.toPartialEquiv F S (F '' S)
    ⟨mapsTo_image F S, hInj, surjOn_image F S⟩
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict pe hLocal.continuousOn hOpen hS
  have hInvAgree (E : LocalBallMatch T₁ T₂) : EqOn e.symm E.chart.symm E.chart.target := by
    intro y hy
    have hx := E.chart.map_target hy
    have hApp : e (E.chart.symm y) = y := (hAgree E hx).trans (E.chart.right_inv hy)
    exact (congrArg e.symm hApp.symm).trans (e.left_inv (E.source_subset_matchingDomain hx))
  have hTarget : e.target ⊆ outerBall n := by aesop
  have hGerm (E : LocalBallMatch T₁ T₂) {x : Rn n} (hx : x ∈ E.chart.source) :
      (e : Rn n → Rn n) =ᶠ[𝓝 x] E.chart :=
    mem_of_superset (E.chart.open_source.mem_nhds hx) (fun _ hy => hAgree E hy)
  refine ⟨⟨e, matchingDomain_subset T₁ T₂, hTarget, ?_, ?_, hEval, ?_⟩, rfl, hAgree⟩
  · intro x hx
    exact ((picked x hx).smooth.contDiffAt ((picked x hx).chart.open_source.mem_nhds
      (hPicked x hx))).congr_of_eventuallyEq (hGerm _ (hPicked x hx)) |>.contDiffWithinAt
  · intro y hy
    have hx := e.map_target hy
    let E := picked (e.symm y) hx
    have hp := hPicked (e.symm y) hx
    have hY : y ∈ E.chart.target := by
      have hq := E.chart.map_source hp
      rw [← hAgree E hp] at hq
      change e (e.symm y) ∈ E.chart.target at hq
      rwa [e.right_inv hy] at hq
    have heq : (e.symm : Rn n → Rn n) =ᶠ[𝓝 y] E.chart.symm :=
      mem_of_superset (E.chart.open_target.mem_nhds hY) (fun _ hz => hInvAgree E hz)
    exact ((E.smooth_inv.contDiffAt (E.chart.open_target.mem_nhds hY)).congr_of_eventuallyEq
      heq).contDiffWithinAt
  · intro x hx
    let E := picked x hx
    have hLoc := hGerm E (hPicked x hx)
    have hD : D e x = D E.chart x := by simp only [D, hLoc.fderiv_eq]
    rw [hD, hLoc.self_of_nhds]
    exact E.isometry x (hPicked x hx)

end OAI.AnisotropicCalderonN
