module

public import Proof.AnisotropicCalderonN.SourceJetContinuity

import Proof.AnisotropicCalderonN.BallGreen
import Proof.AnisotropicCalderonN.DirichletResponse
import Proof.AnisotropicCalderonN.GreenAgreement
import Proof.AnisotropicCalderonN.GreenJetPairing
import Proof.AnisotropicCalderonN.GreenRepresentation
import Proof.AnisotropicCalderonN.WeakBallRegularity
import Proof.CalderonN.AffineChart
import Proof.CalderonN.ChartUniqueContinuation
import Proof.CalderonN.GreenWeak
import Proof.CalderonPatch.PointLaplaceOrder
import Proof.CalderonPatch.SecondJetIntegral
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace CalderonPatch
open scoped ContDiff Distributions Topology

namespace OAI.AnisotropicCalderonN

open CalderonN (parameterSecondOrder)

variable {n : ℕ} [NeZero n] {g : MatrixField n}

theorem isOpen_awaySources (n : ℕ) : IsOpen (outerBall n \ sourceShell n) :=
  isOpen_ball.sdiff (isClosed_sourceShell n)

private theorem testResponse_parameterJet (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T)
    (hn : 3 ≤ n) (hg : IsAdmissibleMetric g) {p : Rn n} (hp : p ∈ outerBall n)
    (f : OuterSmoothLoad n) (hfC : HasCompactSupport f.val) (hfB : tsupport f.val ⊆ outerBall n)
    (hpf : p ∉ tsupport f.val) (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ) :
    parameterSecondOrder a b c (T.smoothResponse hn hg f) p =
      ∫ x in outerBall n, f.val x * parameterSecondOrder a b c
        (fun z => offDiagonalKernel T hg (x, z)) p := by
  let G := offDiagonalKernel T hg
  have hNear : T.smoothResponse hn hg f =ᶠ[𝓝 p] fun z => ∫ x in outerBall n, f.val x * G (x, z) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with z hz
    simpa only [G, mul_comm] using (offDiagonalKernel_represents T hT hn hg hz f).symm
  exact (parameterSecondOrder_congr_germ a b c hNear).trans
    (parameterSecondOrder_green_pairing isOpen_ball (offDiagonalKernel_greenGerm T hT hn hg)
      hp f.property hfC hfB hpf a b c)

private theorem eqOn_zero_of_annihilatingSourceJets (D : BallDirichlet g)
    (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T) (hn : 3 ≤ n)
    (hg : IsAdmissibleMetric g) {p : Rn n} (hp : p ∈ outerBall n \ sourceShell n)
    (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ)
    (hZero : ∀ f : AnnulusSource n, parameterSecondOrder a b c (D.solve f) p = 0) :
    EqOn (fun x => parameterSecondOrder a b c (fun z => offDiagonalKernel T hg (x, z)) p)
      0 (outerBall n \ {p}) := by
  let G := offDiagonalKernel T hg
  let w := fun x => parameterSecondOrder a b c (fun z => G (x, z)) p
  let V := sourceOpen n
  let U := outerBall n \ {p}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hV : IsOpen V := isOpen_sourceOpen n
  have hVU : V ⊆ U := fun x hx => ⟨mem_ball_zero_iff.mpr
    (sourceShell_subset_exteriorAnnulus n (sourceOpen_subset_shell n hx)).2,
    notMem_singleton_iff.mpr (fun h => hp.2 (h ▸ sourceOpen_subset_shell n hx))⟩
  have hConn : IsConnected U := isConnected_open_sdiff_singleton
    (rank_rn_one_lt (by omega)) isOpen_ball (isConnected_ball (by norm_num : (0 : ℝ) < 2)) p
  have hMetric : CalderonN.SmoothMetric (outerBall n) g :=
    ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩
  have hw : CalderonN.Harmonic U g w := harmonic_green_parameterJet isOpen_ball hMetric
    (offDiagonalKernel_greenGerm T hT hn hg) hp.1 a b c
  apply CalderonN.harmonic_eq_zero_of_eqOn_open hU hConn hV
    (isConnected_sourceOpen (by omega : 2 ≤ n)).nonempty hVU
    ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩ hw
  apply eqOn_of_testPairings hV (hVU.trans sdiff_subset)
    (hw.1.continuousOn.mono hVU) continuousOn_const
  intro φ hφ hφC hφV
  let f : AnnulusSource n := ⟨φ, hφ, fun x hx => image_eq_zero_of_notMem_tsupport
    (fun hs => hx (sourceOpen_subset_shell n (hφV hs)))⟩
  let q := sourceToSmoothLoad n f
  have hPair := testResponse_parameterJet T hT hn hg hp.1 q hφC
    (hφV.trans (hVU.trans sdiff_subset)) (fun h => (hVU (hφV h)).2 (mem_singleton _)) a b c
  have hCongr := parameterSecondOrder_congr_germ a b c
    (mem_of_superset (isOpen_ball.mem_nhds hp.1) (fun x hx => D.eqOn_smoothResponse T hn hg f hx))
  change parameterSecondOrder a b c (D.solve f) p =
    parameterSecondOrder a b c (T.smoothResponse hn hg q) p at hCongr
  rw [hZero f, hPair] at hCongr
  change 0 = ∫ x in outerBall n, φ x * w x at hCongr
  change (∫ x in outerBall n, φ x * w x) = ∫ x in outerBall n, φ x * (0 : ℝ)
  simpa only [mul_zero, integral_zero] using hCongr.symm

private theorem translatedTestLaplace_inverse (T : WeakBallInverse g) (hn : 3 ≤ n)
    (hg : IsAdmissibleMetric g) {p : Rn n} (hp : p ∈ outerBall n)
    {K : Compacts (Rn n)} (hK : (K : Set (Rn n)) ⊆ (p + ·) ⁻¹' outerBall n)
    (f : 𝓓_{K}(Rn n, ℝ)) :
    let U := (p + ·) ⁻¹' outerBall n
    let hU : IsOpen U := isOpen_ball.preimage (continuous_const.add continuous_id)
    let γ := fun x => g (p + x)
    let hγ : CalderonN.SmoothMetric U γ :=
      CalderonPatch.smoothMetric_translate
        ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩ p
    inverseTestJet T hn hg hp (compactLaplace hU hK hγ f) = -compactSecondJet f := by
  intro U hU γ hγ
  let ψ (x : Rn n) := -(f (x - p))
  have hψ : ContDiff ℝ ∞ ψ := (f.contDiff.comp (contDiff_id.sub contDiff_const)).neg
  have hψB : tsupport ψ ⊆ outerBall n := by
    let A := Homeomorph.addRight p
    change tsupport (-((f : Rn n → ℝ) ∘ A.symm)) ⊆ outerBall n
    rw [tsupport_neg, tsupport_comp_eq_preimage]
    intro x hx
    have h := hK (f.tsupport_subset hx)
    change p + (x - p) ∈ outerBall n at h
    simpa [add_comm p, sub_add_cancel] using h
  have hTrace : EqOn ψ 0 (sphere 0 2) := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hs => Set.disjoint_left.mp sphere_disjoint_ball hx (hψB hs))
  let q := translatedTestLoad hg p (compactLaplace hU hK hγ f)
  have hComp : (fun z => ψ (p + z)) = -(f : Rn n → ℝ) := by aesop
  have hPDE : EqOn (fun x => -(CalderonN.chartVolume g x * CalderonN.laplace g ψ x)) q.val (outerBall n) := by
    intro x _
    have hL := CalderonN.laplace_translate g ψ p (x - p)
    rw [hComp, show p + (x - p) = x by abel] at hL
    have hDer (f : Rn n → ℝ) (j : Fin n) :
        CalderonN.coordDeriv j (-f) = -CalderonN.coordDeriv j f := by
      funext y
      simp only [CalderonN.coordDeriv, fderiv_neg, neg_apply, Pi.neg_apply]
    have hNeg : CalderonN.laplace γ (-(f : Rn n → ℝ)) (x - p) =
        -CalderonN.laplace γ f (x - p) := by
      simp only [CalderonN.laplace, hDer, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib, neg_sub_neg]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    change -(CalderonN.chartVolume g x * CalderonN.laplace g ψ x) = q.val x
    rw [← hL, hNeg, mul_neg, neg_neg]
    simp only [q, translatedTestLoad_apply]
    rfl
  have he := T.smoothResponse_eq_classical hn hg q hψ hTrace hPDE
  rw [inverseTestJet_apply, smoothSecondJet_congr_germ isOpen_ball isOpen_ball hp hp
    (T.smoothResponse_smooth hn hg q) hψ.contDiffOn (mem_of_superset (isOpen_ball.mem_nhds hp) he)]
  refine (smoothSecondJet_translate (U := outerBall n) isOpen_ball hp hψ.contDiffOn).symm.trans ?_
  have h0 : (0 : Rn n) ∈ U := by simpa [U] using hp
  refine (smoothSecondJet_congr_germ hU isOpen_univ h0 (mem_univ _) _
    (f.contDiff.neg.contDiffOn) (EventuallyEq.of_eq hComp)).trans ?_
  let j := openChartSecondJet (n := n) isOpen_univ (mem_univ (0 : Rn n))
  let v : openChartScalars (univ : Set (Rn n)) := ⟨f, f.contDiff.contDiffOn⟩
  calc
    _ = j (-v) := (openChartSecondJet_apply isOpen_univ (mem_univ _) (-v)).symm
    _ = -(j v) := map_neg j v
    _ = _ := congrArg Neg.neg (openChartSecondJet_apply isOpen_univ (mem_univ _) v)

/-- At any point outside the source shell, the labelled responses realize
every two-jet in the Laplace–Beltrami hyperplane. Unique continuation
puts the transposed inverse at the pole, and the order calculation
identifies its annihilator. -/
theorem BallDirichlet.sourceSecondJet_range (D : BallDirichlet g) (hn : 3 ≤ n)
    (hg : IsAdmissibleMetric g) {p : Rn n} (hp : p ∈ outerBall n \ sourceShell n) :
    (sourceSecondJet (isOpen_awaySources n) hp D.solve (fun f => (D.harmonic_away_sources f).1)).range =
      (laplaceOnSecondJet g p).ker := by
  let U := (p + ·) ⁻¹' outerBall n
  let hU : IsOpen U := isOpen_ball.preimage (continuous_const.add continuous_id)
  have h0 : (0 : Rn n) ∈ U := by simpa [U] using hp.1
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let K : Compacts (Rn n) := ⟨closedBall 0 (r / 2), isCompact_closedBall _ _⟩
  have hK : (K : Set (Rn n)) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hBall
  have hK0 : (K : Set (Rn n)) ∈ 𝓝 (0 : Rn n) := closedBall_mem_nhds _ (half_pos hr)
  let γ := fun x => g (p + x)
  have hγ : CalderonN.SmoothMetric U γ := CalderonPatch.smoothMetric_translate
    ⟨fun i j => (hg.smooth i j).contDiffOn, fun x _ => hg.posDef x⟩ p
  have hLap : laplaceOnSecondJet γ 0 = laplaceOnSecondJet g p := by
    apply LinearMap.ext
    intro j
    obtain ⟨f, rfl⟩ := surjective_compactSecondJet hK0 j
    let ψ : Rn n → ℝ := fun x => f (x - p)
    have hψ : ContDiff ℝ ∞ ψ := f.contDiff.comp (contDiff_id.sub contDiff_const)
    have hComp : (fun z => ψ (p + z)) = (f : Rn n → ℝ) := by aesop
    have hj : compactSecondJet f = smoothSecondJet isOpen_ball hp.1 ψ hψ.contDiffOn := by
      rw [← smoothSecondJet_translate isOpen_ball hp.1 hψ.contDiffOn]
      exact smoothSecondJet_congr_germ isOpen_univ hU (mem_univ _) h0 _ _
        (EventuallyEq.of_eq hComp.symm)
    conv_lhs => rw [compactSecondJet, smoothSecondJet_laplace]
    calc
      _ = CalderonN.laplace g ψ p := by
        simpa only [hComp, add_zero] using CalderonN.laplace_translate g ψ p 0
      _ = _ := by
        rw [hj]
        exact (smoothSecondJet_laplace (U := outerBall n) isOpen_ball hp.1 g ψ hψ.contDiffOn).symm
  rw [← hLap]
  let A := sourceSecondJet (isOpen_awaySources n) hp D.solve (fun f => (D.harmonic_away_sources f).1)
  have hA (f : AnnulusSource n) : laplaceOnSecondJet γ 0 (A f) = 0 := by
    rw [hLap, show A f = _ from sourceSecondJet_apply _ _ _ _ _, smoothSecondJet_laplace]
    exact (D.harmonic_away_sources f).2 p hp
  obtain ⟨T⟩ := WeakBallInverse.exists_of_metric hn hg
  let hT := T.localRegularity hg
  apply range_sourceSecondJet_of_pointSupported_inverses hU hK hK0 hγ A hA
  intro L hL
  obtain ⟨a, b, c, hJet⟩ := exists_parameterSecondOrder_for_jetFunctional L
  have hZero (f : AnnulusSource n) : parameterSecondOrder a b c (D.solve f) p = 0 := by aesop
  have hW := eqOn_zero_of_annihilatingSourceJets D T hT hn hg hp a b c hZero
  let J := inverseTestJet (K := K) T hn hg hp.1
  let W : 𝓓_{K}(Rn n, ℝ) →L[ℝ] ℝ :=
    ⟨-(L.comp J), (L.continuous_of_finiteDimensional.comp
      (continuous_inverseTestJet T hn hg hp.1)).neg⟩
  refine ⟨W, ?_, ?_⟩
  · intro f hf
    let q := translatedTestLoad hg p f
    have hSupp := tsupport_translatedTestLoad_subset hg p f
    have hqC : HasCompactSupport q.val :=
      (f.compact_supp.isCompact.image (Homeomorph.addRight p).continuous).of_isClosed_subset
        (isClosed_tsupport _) hSupp
    have hqB : tsupport q.val ⊆ outerBall n := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := hSupp hx
      change z + p ∈ outerBall n
      rw [add_comm z p]
      exact hK (f.tsupport_subset hz)
    have hpq : p ∉ tsupport q.val := by
      intro hx
      obtain ⟨z, hz, he⟩ := hSupp hx
      have hz0 : z = 0 := add_right_cancel (he.trans (zero_add p).symm)
      exact (notMem_tsupport_iff_eventuallyEq.mpr hf) (hz0 ▸ hz)
    change -L (J f) = 0
    rw [show J f = _ from inverseTestJet_apply T hn hg hp.1 f,
      hJet isOpen_ball hp.1 _ (T.smoothResponse_smooth hn hg q),
      testResponse_parameterJet T hT hn hg hp.1 q hqC hqB hpq a b c]
    apply neg_eq_zero.mpr
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    by_cases hxp : x = p
    · subst x
      rw [image_eq_zero_of_notMem_tsupport hpq, zero_mul]
    · have h := hW ⟨hx, notMem_singleton_iff.mpr hxp⟩
      rw [show parameterSecondOrder a b c (fun z => offDiagonalKernel T hg (x, z)) p = 0 from h,
        mul_zero]
  · intro f
    change -L (J (compactLaplace hU hK hγ f)) = L (compactSecondJet f)
    rw [show J (compactLaplace hU hK hγ f) = _ from translatedTestLaplace_inverse T hn hg hp.1 hK f,
      map_neg, neg_neg]

end OAI.AnisotropicCalderonN
