module

public import Proof.CalderonN.EnlargedTraceDensity

import Proof.CalderonN.MetricPair
import Mathlib.Tactic

/-! Adapted from `TracePairUniqueness` in the checked Theorem 3.1 release. -/

public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace CalderonN

variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

/-- All smooth Dirichlet traces on the same sphere determine a continuous
complex fiber function. The real and imaginary parts supply real tests. -/
theorem complex_eq_zero_on_frame_of_dirichlet_pairings
    {Y : Set (X dim)} {γ g : (MetricField dim)} {E : (X dim) × (X dim) → (X dim)} {r : (X dim) → ℝ} {y : (X dim)}
    (hy : y ∈ Y) (hDir : Dirichlet Y γ g E r)
    (e : (Frame dim)) (hframe : ∀ i j, metricPair γ y (e y i) (e y j) = if i = j then 1 else 0)
    {v : (X dim) → ℂ} (hv : smoothNear v (sphereAt γ y))
    (hAnn : ∀ u : (X dim) → ℝ, HarmonicOnBall g (closedBallImage γ E r y) u →
      sphereAverage e y (fun w => v w * (u (endpoint E r (y,w)) : ℂ)) = 0) :
    ∀ w : ↥(standardSphere dim), v (frameVector e y w) = 0 := by
  let f (w : ↥(standardSphere dim)) := v (frameVector e y w)
  have hw (w : ↥(standardSphere dim)) : frameVector e y w ∈ sphereAt γ y :=
    frameVector_mem_sphere γ e y hframe w
  obtain ⟨U,hU,hSU,hvU⟩ := hv
  have hCont : Continuous f :=
    hvU.continuousOn.comp_continuous ((continuous_frameVector e y).comp continuous_subtype_val)
      (fun w => hSU (hw w))
  have hRe : smoothNear (fun w : (X dim) => (v w).re) (sphereAt γ y) :=
    ⟨U,hU,hSU,Complex.reCLM.contDiff.comp_contDiffOn hvU⟩
  have hIm : smoothNear (fun w : (X dim) => (v w).im) (sphereAt γ y) :=
    ⟨U,hU,hSU,Complex.imCLM.contDiff.comp_contDiffOn hvU⟩
  obtain ⟨u,hu,_⟩ := hDir y hy _ hRe
  obtain ⟨b,hb,_⟩ := hDir y hy _ hIm
  have heRe : ∫ w, f w * ((f w).re : ℂ) ∂(sphereProbability dim) = 0 := by
    have hz := hAnn u hu.1
    change (∫ w : ↥(standardSphere dim), f w * (u (endpoint E r (y,frameVector e y w)) : ℂ) ∂(sphereProbability dim)) = 0 at hz
    rw [← hz]
    apply integral_congr_ae
    filter_upwards with w
    rw [hu.2 _ (hw w)]
  have heIm : ∫ w, f w * ((f w).im : ℂ) ∂(sphereProbability dim) = 0 := by
    have hz := hAnn b hb.1
    change (∫ w : ↥(standardSphere dim), f w * (b (endpoint E r (y,frameVector e y w)) : ℂ) ∂(sphereProbability dim)) = 0 at hz
    rw [← hz]
    apply integral_congr_ae
    filter_upwards with w
    rw [hb.2 _ (hw w)]
  have he := complex_eq_zero_of_enlarged_trace_duality hCont (ε := 1) one_pos
    (fun p => (f p.2).re) (fun p => (f p.2).im)
    ((Complex.continuous_re.comp (hCont.comp continuous_snd)).continuousOn)
    ((Complex.continuous_im.comp (hCont.comp continuous_snd)).continuousOn)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => heRe) (fun _ _ => heIm)
  exact fun w => congrFun he w

end CalderonN
