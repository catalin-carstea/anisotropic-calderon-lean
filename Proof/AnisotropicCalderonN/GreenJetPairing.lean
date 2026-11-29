module

public import Proof.AnisotropicCalderonN.BallData
public import Proof.CalderonN.FixedKernelIntegral

import Proof.CalderonN.GreenWeak
import Proof.CalderonPatch.OffPoleJetHarmonic

/- Euclidean specialization of the off-pole and pairing lemmas in
   Proof/CalderonPatch/GreenParameterJetOffPole.lean and GreenJetPairing.lean
   at a4ac2651. -/

public section

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace OAI.AnisotropicCalderonN

open CalderonN (GreenGerm Harmonic OffDiagonal axis parameterSecondOrder)

variable {n : ℕ} [NeZero n] {g : MatrixField n}
variable {Ω : Set (Rn n)} {G : Rn n × Rn n → ℝ}

omit [NeZero n] in
theorem parameterSecondOrder_congr_germ (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ)
    {f h : Rn n → ℝ} {z : Rn n} (he : f =ᶠ[𝓝 z] h) :
    parameterSecondOrder a b c f z = parameterSecondOrder a b c h z := by
  have h₁ (i : Fin n) : fderiv ℝ f z (axis i) = fderiv ℝ h z (axis i) := by rw [he.fderiv_eq]
  have h₂ (i j : Fin n) : fderiv ℝ (fun p => fderiv ℝ f p (axis j)) z (axis i) =
      fderiv ℝ (fun p => fderiv ℝ h p (axis j)) z (axis i) := by
    have h : (fun p => fderiv ℝ f p (axis j)) =ᶠ[𝓝 z]
        (fun p => fderiv ℝ h p (axis j)) :=
      (he.fderiv (𝕜 := ℝ)).mono fun _ h => DFunLike.congr_fun h (axis j)
    rw [h.fderiv_eq]
  simp only [parameterSecondOrder, h₁, h₂, he.eq_of_nhds]

omit [NeZero n] in
private theorem contDiffOn_green_rectangle (hG : GreenGerm Ω g G)
    {U V : Set (Rn n)} (hUΩ : U ⊆ Ω) (hVΩ : V ⊆ Ω) (hUV : Disjoint U V) :
    ContDiffOn ℝ ∞ G (U ×ˢ V) :=
  hG.1.mono fun _ h => ⟨hUΩ h.1, hVΩ h.2, Disjoint.ne_of_mem hUV h.1 h.2⟩

theorem harmonic_green_parameterJet (hΩ : IsOpen Ω) (hg : CalderonN.SmoothMetric Ω g)
    (hG : GreenGerm Ω g G) {p : Rn n} (hp : p ∈ Ω)
    (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ) :
    Harmonic (Ω \ {p}) g (fun x => parameterSecondOrder a b c (fun y => G (x, y)) p) := by
  let w := fun x => parameterSecondOrder a b c (fun y => G (x, y)) p
  have hLocal (x : Rn n) (hx : x ∈ Ω \ {p}) : ∃ U, IsOpen U ∧ x ∈ U ∧ Harmonic U g w := by
    obtain ⟨A, B, hA, hB, hxA, hpB, hAB⟩ := t2_separation (notMem_singleton_iff.mp hx.2)
    let U := A ∩ Ω
    let V := B ∩ Ω
    have hU : IsOpen U := hA.inter hΩ
    have hV : IsOpen V := hB.inter hΩ
    have hd : Disjoint U V := hAB.mono inter_subset_left inter_subset_left
    have hUΩ : U ⊆ Ω := inter_subset_right
    have hVΩ : V ⊆ Ω := inter_subset_right
    have hSlices (y : Rn n) (hy : y ∈ V) : Harmonic U g (fun t => G (t, y)) := by
      have hH := hG.harmonic_left hΩ hg (hVΩ hy)
      have hSub : U ⊆ Ω \ {y} :=
        fun _ ht => ⟨hUΩ ht, notMem_singleton_iff.mpr (Disjoint.ne_of_mem hd ht hy)⟩
      exact ⟨hH.1.mono hSub, fun _ ht => hH.2 _ (hSub ht)⟩
    refine ⟨U, hU, ⟨hxA, hx.1⟩, ?_⟩
    exact CalderonPatch.harmonic_parameterSecondOrder (G := fun x y => G (x, y)) hU hV
      ⟨fun i j => (hg.1 i j).mono hUΩ, fun _ hy => hg.2 _ (hUΩ hy)⟩
      (contDiffOn_green_rectangle hG hUΩ hVΩ hd) hSlices ⟨hpB, hp⟩ a b c
  constructor
  · intro x hx
    obtain ⟨U, hU, hxU, hH⟩ := hLocal x hx
    exact (hH.1.contDiffAt (hU.mem_nhds hxU)).contDiffWithinAt
  · intro x hx
    obtain ⟨U, _, hxU, hH⟩ := hLocal x hx
    exact hH.2 x hxU

/-- Differentiate an integral with a fixed compactly supported source in
the pole variable whenever the source stays away from the pole. -/
theorem parameterSecondOrder_green_pairing (hΩ : IsOpen Ω) (hG : GreenGerm Ω g G)
    {p : Rn n} (hp : p ∈ Ω) {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfC : HasCompactSupport f) (hfΩ : tsupport f ⊆ Ω) (hpf : p ∉ tsupport f)
    (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ) :
    parameterSecondOrder a b c (fun z => ∫ x in Ω, f x * G (x, z)) p =
      ∫ x in Ω, f x * parameterSecondOrder a b c (fun z => G (x, z)) p := by
  let K := tsupport f
  have hK : IsCompact K := hfC.isCompact
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    ((hΩ.inter (isClosed_tsupport f).isOpen_compl).mem_nhds
      (show p ∈ Ω ∩ Kᶜ from ⟨hp, hpf⟩))
  let V := ball p (r / 2)
  let U := Ω \ closedBall p (r / 2)
  have hU : IsOpen U := hΩ.sdiff isClosed_closedBall
  have hV : IsOpen V := isOpen_ball
  have hpV : p ∈ V := mem_ball_self (half_pos hr)
  have hKU : K ⊆ U := fun x hx => ⟨hfΩ hx, fun hc =>
    (hBall (closedBall_subset_ball (half_lt_self hr) hc)).2 hx⟩
  have hVΩ : V ⊆ Ω := (ball_subset_ball (half_le_self hr.le)).trans (hBall.trans inter_subset_left)
  have hUV : Disjoint U V := disjoint_left.mpr fun _ hu hv => hu.2 (ball_subset_closedBall hv)
  have hKernel := contDiffOn_green_rectangle hG (show U ⊆ Ω from sdiff_subset) hVΩ hUV
  let H (x z : Rn n) := f x * G (x, z)
  have hH : ContDiffOn ℝ ∞ (Function.uncurry H) (U ×ˢ V) :=
    (hf.comp contDiff_fst).contDiffOn.mul hKernel
  let ν := (volume : Measure (Rn n)).restrict K
  have : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  have hν : ν Kᶜ = 0 := by simp [ν, Measure.restrict_apply hK.measurableSet.compl]
  have hD := CalderonN.integral_parameterSecondOrder hK hKU hU hV hν
    (hH.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)) a b c hpV
  have hZero (x : Rn n) (hx : x ∉ K) : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hInt : (fun z => ∫ x in Ω, f x * G (x, z)) = fun z => ∫ x, H x z ∂ν := by
    funext z
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hfΩ
      (fun x hx => mul_eq_zero_of_left (hZero x hx.2) _)
  rw [hInt, hD]
  change (∫ x in K, parameterSecondOrder a b c (H x) p) = _
  calc
    _ = ∫ x in K, f x * parameterSecondOrder a b c (fun z => G (x, z)) p := by
      apply setIntegral_congr_fun hK.measurableSet
      intro x hx
      have hS : ContDiffOn ℝ ∞ (fun z => G (x, z)) V :=
        hKernel.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨hKU hx, hz⟩)
      exact CalderonPatch.parameterSecondOrder_const_mul a b c (f x) hV hS hpV
    _ = _ := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hfΩ
      (fun x hx => mul_eq_zero_of_left (hZero x hx.2) _)).symm

end OAI.AnisotropicCalderonN
