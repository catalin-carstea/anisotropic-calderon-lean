module

public import Proof.AnisotropicCalderonN.PuncturedDomains

import Proof.AnisotropicCalderonN.OuterBallCalculus
import Proof.CalderonN.ChartUniqueContinuation
import Proof.CalderonN.GreenWeak
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/- The test-pairing argument adapts eqOn_of_weighted_test_pairings in
   Proof/CalderonPatch/CapGreenAgreement.lean at a4ac2651. -/

public section

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ}

private theorem integrable_test_mul {V : Set (Rn n)} (hV : IsOpen V)
    {a φ : Rn n → ℝ} (ha : ContinuousOn a V) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    Integrable (fun x => φ x * a x) := by
  apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ V
  · exact hφ.continuousAt.mul (ha.continuousAt (hV.mem_nhds hx))
  · have hZero : ContinuousAt (fun _ : Rn n => (0 : ℝ)) x := continuousAt_const
    apply hZero.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hx (hs h))] with y hy
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _

/-- Continuous functions on an open set are determined by their pairings
with smooth compactly supported scalar tests there. -/
theorem eqOn_of_testPairings {U V : Set (Rn n)} (hV : IsOpen V) (hVU : V ⊆ U)
    {a b : Rn n → ℝ} (ha : ContinuousOn a V) (hb : ContinuousOn b V)
    (hPair : ∀ φ : Rn n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x in U, φ x * a x) = ∫ x in U, φ x * b x) :
    EqOn a b V := by
  let d (x : Rn n) := a x - b x
  have hd : ContinuousOn d V := ha.sub hb
  have hTests (φ : Rn n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ V) : (∫ x, φ x • d x) = 0 := by
    have h := hPair φ hφ hc hs
    have hz (x : Rn n) (hx : x ∉ U) : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hy => hx (hVU (hs hy)))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])] at h
    simp only [d, smul_eq_mul, mul_sub]
    rw [integral_sub (integrable_test_mul hV ha hφ.continuous hc hs)
      (integrable_test_mul hV hb hφ.continuous hc hs), h, sub_self]
  have hAE : d =ᵐ[(volume : Measure (Rn n)).restrict V] 0 :=
    (ae_restrict_iff' hV.measurableSet).mpr
      (hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hd.locallyIntegrableOn hV.measurableSet) hTests)
  have hZero := Measure.eqOn_open_of_ae_eq hAE hV hd continuousOn_const
  exact fun x hx => sub_eq_zero.mp (hZero hx)

theorem BallDirichlet.representation_exterior {g : MatrixField n} (hg : IsAdmissibleMetric g)
    (T : BallDirichlet g) (f : AnnulusSource n) {p : Rn n} (hp : p ∈ outerBall n) :
    T.solve f p = ∫ z in outerBall n, f.val z * T.green (z, p) := by
  rw [T.representation f p hp]
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro z _
  by_cases hz : z ∈ sourceShell n
  · have hnorm : 1 ≤ ‖z‖ := (sourceShell_subset_exteriorAnnulus n hz).1.le
    simp [vol, hg.euclidean_exterior z hnorm, mul_comm]
  · simp [show f.val z = 0 from f.property.2 hz]

/-- Matching source evaluations identify the kernel columns on every open
subset of the source region avoiding the two poles. -/
theorem eqOn_greenColumns_of_sourceValues
    {g₁ g₂ : MatrixField n} (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂)
    {p₁ p₂ : Rn n} (hp₁ : p₁ ∈ outerBall n) (hp₂ : p₂ ∈ outerBall n)
    {V : Set (Rn n)} (hV : IsOpen V) (hShell : V ⊆ sourceOpen n)
    (hOff : ∀ z ∈ V, z ≠ p₁ ∧ z ≠ p₂)
    (hEval : ∀ f : AnnulusSource n, T₁.solve f p₁ = T₂.solve f p₂) :
    EqOn (fun z => T₁.green (z, p₁)) (fun z => T₂.green (z, p₂)) V := by
  have hVU : V ⊆ outerBall n := fun z hz => mem_ball_zero_iff.mpr
    ((sourceShell_subset_exteriorAnnulus n (sourceOpen_subset_shell n (hShell hz))).2)
  have hC₁ : ContinuousOn (fun z => T₁.green (z, p₁)) V :=
    T₁.green_germ.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz => ⟨hVU hz, hp₁, (hOff z hz).1⟩)
  have hC₂ : ContinuousOn (fun z => T₂.green (z, p₂)) V :=
    T₂.green_germ.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz => ⟨hVU hz, hp₂, (hOff z hz).2⟩)
  apply eqOn_of_testPairings hV hVU hC₁ hC₂
  intro φ hφ _ hSupp
  let f : AnnulusSource n := ⟨φ, hφ, fun _ hx => image_eq_zero_of_notMem_tsupport
    (fun h => hx (sourceOpen_subset_shell n (hShell (hSupp h))))⟩
  exact (T₁.representation_exterior hg₁ f hp₁).symm.trans <|
    (hEval f).trans (T₂.representation_exterior hg₂ f hp₂)

theorem commonExterior_of_minimalEnergy (hn : 3 ≤ n) {g₁ g₂ : MatrixField n}
    (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    (hΛ : ∀ f : Rn n → ℝ, ContDiff ℝ ∞ f → minimalEnergy g₁ f = minimalEnergy g₂ f)
    (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂) : CommonExterior T₁ T₂ := by
  let : NeZero n := ⟨by omega⟩
  have hResponse := eqOn_annulus_responses hn hg₁ hg₂ hΛ T₁ T₂
  refine ⟨hResponse, ?_⟩
  rintro ⟨z, p⟩ ⟨hz, hp, hzp⟩
  let U := exteriorAnnulus n \ {p}
  let V := sourceOpen n \ {p}
  have hU : IsOpen U := (isOpen_exteriorAnnulus n).sdiff isClosed_singleton
  have hV : IsOpen V := (isOpen_sourceOpen n).sdiff isClosed_singleton
  have hn₂ : 2 ≤ n := by omega
  have hConn : IsConnected U := isConnected_open_sdiff_singleton (rank_rn_one_lt hn₂)
    (isOpen_exteriorAnnulus n) (isConnected_exteriorAnnulus hn₂) p
  have hVne : V.Nonempty := (isConnected_open_sdiff_singleton (rank_rn_one_lt hn₂)
    (isOpen_sourceOpen n) (isConnected_sourceOpen hn₂) p).nonempty
  have hVU : V ⊆ U := fun x hx => ⟨sourceShell_subset_exteriorAnnulus n
    (sourceOpen_subset_shell n hx.1), hx.2⟩
  have hpBall : p ∈ outerBall n := mem_ball_zero_iff.mpr hp.2
  have hSub : U ⊆ outerBall n \ {p} := fun _ hx => ⟨mem_ball_zero_iff.mpr hx.1.2, hx.2⟩
  have hArm₁ := T₁.green_germ.harmonic_left isOpen_ball
    (⟨fun i j => (hg₁.smooth i j).contDiffOn, fun x _ => hg₁.posDef x⟩) hpBall
  have hArm₂ := T₂.green_germ.harmonic_left isOpen_ball
    (⟨fun i j => (hg₂.smooth i j).contDiffOn, fun x _ => hg₂.posDef x⟩) hpBall
  have hMetric : EqOn g₁ g₂ U := fun x hx =>
    (hg₁.euclidean_exterior x hx.1.1.le).trans (hg₂.euclidean_exterior x hx.1.1.le).symm
  have h₁ : CalderonN.Harmonic U g₁ (fun x => T₁.green (x, p)) :=
    ⟨hArm₁.1.mono hSub, fun x hx => hArm₁.2 x (hSub hx)⟩
  have h₂ : CalderonN.Harmonic U g₁ (fun x => T₂.green (x, p)) :=
    ⟨hArm₂.1.mono hSub, fun x hx => (CalderonN.laplace_congrOn hU hMetric (fun _ _ => rfl) hx).trans
      (hArm₂.2 x (hSub hx))⟩
  have hFirst := eqOn_greenColumns_of_sourceValues hg₁ hg₂ T₁ T₂ hpBall hpBall
    hV sdiff_subset (fun _ hx => ⟨hx.2, hx.2⟩) (fun f => hResponse f hp)
  exact CalderonN.harmonic_eqOn_of_eqOn_open hU hConn hV hVne hVU
    (⟨fun i j => (hg₁.smooth i j).contDiffOn, fun x _ => hg₁.posDef x⟩) h₁ h₂ hFirst
      ⟨hz, hzp⟩

end OAI.AnisotropicCalderonN
