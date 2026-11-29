module

public import Proof.AnisotropicCalderonN.GreenAgreement

import Proof.CalderonN.ChartUniqueContinuation
import Proof.CalderonN.GreenWeak

public section

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ}

private theorem exists_testAt {U : Set (Rn n)} (hU : IsOpen U) {p : Rn n} (hp : p ∈ U) :
    ∃ φ : Rn n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ φ p = 1 := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let φ : ContDiffBump p :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, ?_, ?_⟩
  · rw [φ.tsupport_eq]
    exact (closedBall_subset_ball (show r / 2 < r by linarith)).trans hsub
  · exact φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)

private theorem ae_outside_singleton (hn : 2 ≤ n) (p : Rn n) :
    ∀ᵐ x ∂(volume : Measure (Rn n)), x ∉ ({p} : Set (Rn n)) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [ae_iff]
  simp

theorem BallDirichlet.exists_nonzero_response {g : MatrixField n} (T : BallDirichlet g)
    (hn : 3 ≤ n) (hg : IsAdmissibleMetric g) {p : Rn n} (hp : p ∈ outerBall n) :
    ∃ f, T.solve f p ≠ 0 := by
  let : NeZero n := ⟨by omega⟩
  by_contra! hZero
  let U := outerBall n \ {p}
  let V := sourceOpen n \ {p}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hV : IsOpen V := (isOpen_sourceOpen n).sdiff isClosed_singleton
  have hVU : V ⊆ U := fun x hx => ⟨mem_ball_zero_iff.mpr
    (sourceShell_subset_exteriorAnnulus n (sourceOpen_subset_shell n hx.1)).2, hx.2⟩
  have hn₂ : 2 ≤ n := by omega
  have hC : IsConnected U :=
    isConnected_open_sdiff_singleton (rank_rn_one_lt hn₂) isOpen_ball
      (Metric.isConnected_ball (by norm_num : (0 : ℝ) < 2)) p
  have hVne : V.Nonempty := (isConnected_open_sdiff_singleton (rank_rn_one_lt hn₂)
    (isOpen_sourceOpen n) (isConnected_sourceOpen hn₂) p).nonempty
  have hgU : CalderonN.SmoothMetric U g :=
    ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩
  have hG := T.green_germ.harmonic_left isOpen_ball
    (⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩) hp
  have hSmall : EqOn (fun x => T.green (x, p)) 0 V := by
    apply eqOn_of_testPairings hV (hVU.trans sdiff_subset)
      (hG.1.continuousOn.mono hVU) continuousOn_const
    intro φ hφ _ hs
    let f : AnnulusSource n := ⟨φ, hφ, fun _ hx => image_eq_zero_of_notMem_tsupport
      (fun h => hx (sourceOpen_subset_shell n (hs h).1))⟩
    have hv := (T.representation_exterior hg f hp).symm.trans (hZero f)
    change (∫ x in outerBall n, φ x * T.green (x, p)) =
      ∫ x in outerBall n, φ x * (0 : ℝ)
    simpa only [mul_zero, integral_zero] using hv
  have hAll := CalderonN.harmonic_eq_zero_of_eqOn_open hU hC hV hVne hVU hgU hG hSmall
  obtain ⟨φ, hφ, hc, hs, hφp⟩ := exists_testAt isOpen_ball hp
  have hGreen := (T.green_germ.2.2 p hp).2 φ hφ hc hs
  have hInt : (∫ x in outerBall n,
      T.green (x, p) * (-CalderonN.laplace g φ x) * Real.sqrt (g x).det) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) isOpen_ball.measurableSet,
      ae_restrict_of_ae (ae_outside_singleton hn₂ p)] with x hx hxp
    have hz : T.green (x, p) = 0 := hAll ⟨hx, hxp⟩
    simp [hz]
  rw [hInt, hφp] at hGreen
  exact zero_ne_one hGreen

/-- Evaluations at two points of the closed ball distinguish an interior
point from any other point. Away from the two poles, matching tests and
unique continuation would make the Green columns agree almost everywhere.
The distributional Green laws would then identify the two point masses. -/
theorem BallDirichlet.separates {g : MatrixField n} (T : BallDirichlet g)
    (hn : 3 ≤ n) (hg : IsAdmissibleMetric g) {p q : Rn n}
    (hp : p ∈ outerBall n) (hq : q ∈ closedBall (0 : Rn n) 2)
    (hev : ∀ f, T.solve f p = T.solve f q) : p = q := by
  let : NeZero n := ⟨by omega⟩
  by_contra hne
  by_cases hqB : q ∈ outerBall n
  · let U := (outerBall n \ {p}) \ {q}
    let V := (sourceOpen n \ {p}) \ {q}
    have hU : IsOpen U := (isOpen_ball.sdiff isClosed_singleton).sdiff isClosed_singleton
    have hV : IsOpen V := ((isOpen_sourceOpen n).sdiff isClosed_singleton).sdiff isClosed_singleton
    have hVU : V ⊆ U := fun x hx => ⟨⟨mem_ball_zero_iff.mpr
      (sourceShell_subset_exteriorAnnulus n (sourceOpen_subset_shell n hx.1.1)).2, hx.1.2⟩, hx.2⟩
    have hn₂ : 2 ≤ n := by omega
    have hRank := rank_rn_one_lt hn₂
    have hConn : IsConnected U := isConnected_open_sdiff_singleton hRank
      (isOpen_ball.sdiff isClosed_singleton)
      (isConnected_open_sdiff_singleton hRank isOpen_ball
        (Metric.isConnected_ball (by norm_num : (0 : ℝ) < 2)) p) q
    have hVne : V.Nonempty := (isConnected_open_sdiff_singleton hRank
      ((isOpen_sourceOpen n).sdiff isClosed_singleton)
      (isConnected_open_sdiff_singleton hRank (isOpen_sourceOpen n) (isConnected_sourceOpen hn₂) p)
      q).nonempty
    have hgU : CalderonN.SmoothMetric U g :=
      ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩
    have hgBall : CalderonN.SmoothMetric (outerBall n) g :=
      ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩
    have h₁ := T.green_germ.harmonic_left isOpen_ball hgBall hp
    have h₂ := T.green_germ.harmonic_left isOpen_ball hgBall hqB
    have hNear := eqOn_greenColumns_of_sourceValues hg hg T T hp hqB hV
      (sdiff_subset.trans sdiff_subset) (fun _ hx => ⟨hx.1.2, hx.2⟩) hev
    have hAll := CalderonN.harmonic_eqOn_of_eqOn_open hU hConn hV hVne hVU hgU
      ⟨h₁.1.mono sdiff_subset, fun x hx => h₁.2 x hx.1⟩
      ⟨h₂.1.mono (fun _ hx => ⟨hx.1.1, hx.2⟩), fun x hx => h₂.2 x ⟨hx.1.1, hx.2⟩⟩ hNear
    obtain ⟨φ, hφ, hc, hs, hφp⟩ := exists_testAt (isOpen_ball.sdiff isClosed_singleton)
      (show p ∈ outerBall n \ {q} from ⟨hp, hne⟩)
    have hφq : φ q = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).2 (mem_singleton q))
    have hInt :
        (∫ x in outerBall n, T.green (x, p) * (-CalderonN.laplace g φ x) * Real.sqrt (g x).det) =
          ∫ x in outerBall n, T.green (x, q) * (-CalderonN.laplace g φ x) * Real.sqrt (g x).det := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) isOpen_ball.measurableSet,
        ae_restrict_of_ae (ae_outside_singleton hn₂ p),
        ae_restrict_of_ae (ae_outside_singleton hn₂ q)] with x hx hxp hxq
      rw [show T.green (x, p) = T.green (x, q) from hAll ⟨⟨hx, hxp⟩, hxq⟩]
    rw [(T.green_germ.2.2 p hp).2 φ hφ hc (hs.trans sdiff_subset),
      (T.green_germ.2.2 q hqB).2 φ hφ hc (hs.trans sdiff_subset), hφp, hφq] at hInt
    exact one_ne_zero hInt
  · have hqSphere : q ∈ sphere (0 : Rn n) 2 := by
      rw [mem_sphere, dist_zero_right]
      exact le_antisymm (mem_closedBall_zero_iff.mp hq)
        (le_of_not_gt (fun h => hqB (mem_ball_zero_iff.mpr h)))
    obtain ⟨f, hf⟩ := T.exists_nonzero_response hn hg hp
    exact hf ((hev f).trans (T.zero_trace f hqSphere))

end OAI.AnisotropicCalderonN
