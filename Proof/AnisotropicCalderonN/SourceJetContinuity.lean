module

public import Proof.AnisotropicCalderonN.OuterSmoothResponse
public import Proof.CalderonPatch.SourceJetRange

import Proof.AnisotropicCalderonN.OuterResponseEstimates
import Proof.CalderonN.CompactFiniteJets
import Proof.CalderonN.CoordinateJets
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

noncomputable section
open Filter Metric Set TopologicalSpace CalderonPatch
open scoped ContDiff Distributions Matrix.Norms.Elementwise Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} [NeZero n] {g : MatrixField n} {K : Compacts (Rn n)}

omit [NeZero n] in
private theorem contDiff_shifted {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) (p : Rn n) :
    ContDiff ℝ ∞ (fun x => f (x - p)) :=
  hf.comp (contDiff_id.sub contDiff_const)

/-- Use ordinary Lebesgue loads for the weak inverse and convert a
translated geometric source by its metric density. -/
@[expose] def translatedTestLoad (hg : IsAdmissibleMetric g) (p : Rn n) :
    𝓓_{K}(Rn n, ℝ) →ₗ[ℝ] OuterSmoothLoad n where
  toFun f := ⟨fun x => CalderonN.chartVolume g x * f (x - p),
    (contDiff_chartVolume hg).mul (f.contDiff.comp (contDiff_id.sub contDiff_const))⟩
  map_add' f h := by aesop
  map_smul' a f := by
    apply Subtype.ext
    funext x
    change CalderonN.chartVolume g x * (a * f (x - p)) =
      a * (CalderonN.chartVolume g x * f (x - p))
    ring

omit [NeZero n] in
@[simp] theorem translatedTestLoad_apply (hg : IsAdmissibleMetric g) (p : Rn n)
    (f : 𝓓_{K}(Rn n, ℝ)) (x : Rn n) :
    (translatedTestLoad hg p f).val x = CalderonN.chartVolume g x * f (x - p) := rfl

omit [NeZero n] in
theorem tsupport_translatedTestLoad_subset (hg : IsAdmissibleMetric g) (p : Rn n)
    (f : 𝓓_{K}(Rn n, ℝ)) :
    tsupport (translatedTestLoad hg p f).val ⊆ (Homeomorph.addRight p) '' tsupport (f : Rn n → ℝ) := by
  let A := Homeomorph.addRight p
  have h := tsupport_comp_eq_preimage (f : Rn n → ℝ) A.symm
  have hSub : tsupport (fun x => f (x - p)) ⊆ A '' tsupport (f : Rn n → ℝ) := by
    change tsupport ((f : Rn n → ℝ) ∘ A.symm) ⊆ _
    rw [h]
    exact fun x hx => ⟨A.symm x, hx, A.apply_symm_apply x⟩
  simp only [show (translatedTestLoad hg p f).val =
    CalderonN.chartVolume g * (fun x => f (x - p)) from funext (translatedTestLoad_apply hg p f)]
  exact tsupport_mul_subset_right.trans hSub

private theorem exists_translated_load_derivative_bound (hg : IsAdmissibleMetric g) (p : Rn n) :
    ∃ C ≥ (0 : ℝ), ∀ (f : 𝓓_{K}(Rn n, ℝ)) j, j ≤ n + 2 → ∀ x,
      ‖iteratedFDeriv ℝ j (translatedTestLoad hg p f).val x‖ ≤
        C * ((Finset.range (n + 3)).sup fun i => N[ℝ]_{K, i}) f := by
  let A := Homeomorph.addRight p
  let H := A '' (K : Set (Rn n))
  obtain ⟨B, hB, hDensity⟩ := CalderonN.exists_uniform_finite_jet_bound
    (K.isCompact.image A.continuous) (contDiff_chartVolume hg) (n + 2)
  refine ⟨(2 : ℝ) ^ (n + 2) * B, by positivity, fun f j hj x => ?_⟩
  let q (x : Rn n) := (translatedTestLoad hg p f).val x
  let M := ((Finset.range (n + 3)).sup fun i => N[ℝ]_{K, i}) f
  change ‖iteratedFDeriv ℝ j q x‖ ≤ _ * M
  have hM : 0 ≤ M := apply_nonneg _ _
  by_cases hx : x ∈ H
  · have hF (k : ℕ) (hk : k ≤ n + 2) :
        ‖iteratedFDeriv ℝ k (fun y => f (y - p)) x‖ ≤ M := by
      rw [iteratedFDeriv_comp_sub]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Finset.le_sup (f := fun i => N[ℝ]_{K, i}) (Finset.mem_range.mpr (by omega)) f)
    have hMul := CalderonN.norm_iteratedFDeriv_mul_le_of_finite_bounds (contDiff_chartVolume hg)
      (contDiff_shifted f.contDiff p) x hj (zero_le_one.trans hB) hM (hDensity x hx) hF
    have hq : q = fun y => CalderonN.chartVolume g y * f (y - p) :=
      funext (translatedTestLoad_apply hg p f)
    rw [hq]
    exact hMul.trans_eq (mul_assoc _ _ _).symm
  · have hS : tsupport q ⊆ H := (tsupport_translatedTestLoad_subset hg p f).trans
      (image_mono f.tsupport_subset)
    have hNot : x ∉ Function.support (iteratedFDeriv ℝ j q) := fun hh =>
      hx (hS (support_iteratedFDeriv_subset j hh))
    have hz : iteratedFDeriv ℝ j q x = 0 := by simp_all
    rw [hz, norm_zero]
    positivity

private theorem norm_smoothSecondJet_le {U : Set (Rn n)} (hU : IsOpen U)
    {p : Rn n} (hp : p ∈ U) {u : Rn n → ℝ} (hu : ContDiff ℝ ∞ u)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j u p‖ ≤ B) :
    ‖smoothSecondJet hU hp u hu.contDiffOn‖ ≤ B := by
  change max ‖u p‖ (max ‖fun i => CalderonN.coordDeriv i u p‖ ‖CalderonN.hessian u p‖) ≤ B
  apply max_le
  · simpa only [norm_iteratedFDeriv_zero] using h 0 (by decide)
  · refine max_le ((pi_norm_le_iff_of_nonneg hB).mpr fun i => ?_)
      ((Matrix.norm_le_iff hB).mpr fun i j => ?_)
    · simpa only [norm_iteratedFDeriv_zero] using
        (CalderonN.norm_iteratedFDeriv_coordDeriv_le hu.contDiffAt i 0).trans (h 1 (by decide))
    · simpa only [norm_iteratedFDeriv_zero] using
        (CalderonN.norm_iteratedFDeriv_hessian_entry_le hu.contDiffAt i j 0).trans (h 2 (by decide))

def inverseTestJet (T : WeakBallInverse g) (hn : 3 ≤ n) (hg : IsAdmissibleMetric g)
    {p : Rn n} (hp : p ∈ outerBall n) : 𝓓_{K}(Rn n, ℝ) →ₗ[ℝ] ScalarSecondJet n :=
  (sourceSecondJet isOpen_ball hp (T.smoothResponse hn hg)
    (T.smoothResponse_smooth hn hg)).comp (translatedTestLoad hg p)

theorem inverseTestJet_apply (T : WeakBallInverse g) (hn : 3 ≤ n) (hg : IsAdmissibleMetric g)
    {p : Rn n} (hp : p ∈ outerBall n) (f : 𝓓_{K}(Rn n, ℝ)) :
    inverseTestJet T hn hg hp f = smoothSecondJet isOpen_ball hp
      (T.smoothResponse hn hg (translatedTestLoad hg p f)) (T.smoothResponse_smooth hn hg _) := by
  unfold inverseTestJet
  rw [LinearMap.comp_apply]
  exact sourceSecondJet_apply (U := outerBall n) isOpen_ball hp _ _ _

theorem continuous_inverseTestJet (T : WeakBallInverse g) (hn : 3 ≤ n) (hg : IsAdmissibleMetric g)
    {p : Rn n} (hp : p ∈ outerBall n) : Continuous (inverseTestJet (K := K) T hn hg hp) := by
  obtain ⟨C, hC, hCjet⟩ := exists_outer_response_twoJet_bound hn hg
  obtain ⟨B, hB, hBload⟩ := exists_translated_load_derivative_bound (K := K) hg p
  refine WithSeminorms.continuous_normedSpace_rng (ScalarSecondJet n)
    (ContDiffMapSupportedIn.withSeminorms ℝ (Rn n) ℝ ⊤ K) (inverseTestJet T hn hg hp)
    ⟨Finset.range (n + 3), ⟨C * B, mul_nonneg hC hB⟩, ?_⟩
  intro f
  let q := translatedTestLoad hg p f
  let M := ((Finset.range (n + 3)).sup fun i => N[ℝ]_{K, i}) f
  have hM : 0 ≤ M := apply_nonneg _ _
  have hqC : HasCompactSupport q.val :=
    (f.compact_supp.isCompact.image (Homeomorph.addRight p).continuous).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_translatedTestLoad_subset hg p f)
  obtain ⟨u, hu, huEq, htrace, heq, _⟩ := T.smoothResponse_spec hn hg q
  have h := hCjet q.val u q.property hqC hu htrace heq (B * M) (mul_nonneg hB hM)
    (hBload f)
  have hNear : u =ᶠ[𝓝 p] T.smoothResponse hn hg q :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hp) (fun x hx => huEq (ball_subset_closedBall hx))
  change ‖inverseTestJet T hn hg hp f‖ ≤ C * B * M
  rw [inverseTestJet_apply, ← smoothSecondJet_congr_germ isOpen_ball isOpen_ball hp hp hu.contDiffOn
    (T.smoothResponse_smooth hn hg q) hNear]
  exact (norm_smoothSecondJet_le isOpen_ball hp hu (by positivity)
    (fun j hj => h j hj p hp)).trans_eq (mul_assoc C B M).symm

end OAI.AnisotropicCalderonN
