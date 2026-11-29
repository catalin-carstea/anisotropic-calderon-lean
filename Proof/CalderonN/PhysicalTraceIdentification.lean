module

public import Proof.CalderonN.SmoothSupportedTraceHorizontal
public import Proof.CalderonN.MovingBallFamilies

import Proof.CalderonN.MetricSmooth
import Mathlib.Tactic

/-! Restriction of a physical sphere field to the common smooth
trace domain, for arbitrary real or imaginary components. -/

public section

noncomputable section
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

open BallDirichlet OAI.AnisotropicCalderon SphereHarmonic
variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]
variable {Y : Set (X dim)} {g : MetricField dim} {e : Frame dim}
variable (hY : IsOpen Y) {K : ℝ} (hg : Elliptic Y K g) (hK : 0 < K)
  (he : ∀ i, ContDiffOn ℝ ∞ (fun x => e x i) Y)
  (hframe : ∀ x ∈ Y,∀ i j,metricPair g x (e x i) (e x j) = if i=j then 1 else 0)

@[expose] def TraceComponentMatches (e : Frame dim) (L : ℂ →L[ℝ] ℝ)
    (φ : Field dim) (u : SmoothSupportedTraceSection Y) : Prop :=
  ∀ x ∈ Y, ∀ z : UnitSphere dim,u.1 (x,z) = L (φ (x,frameVector e x z))

include hframe in
theorem supportedHorizontal_matches_physical
    (a : X dim → X dim) (ha : ContDiffOn ℝ ∞ a Y)
    {φ : Field dim} (hφ : smoothNear φ (bundle Y g)) (L : ℂ →L[ℝ] ℝ) (u : SmoothSupportedTraceSection Y)
    (hu : TraceComponentMatches e L φ u) :
    TraceComponentMatches e L (fun p => horizontal g φ p.1 p.2 (a p.1))
      (supportedHorizontal hY hg hK he a ha u) := by
  intro x hx z
  obtain ⟨G,hG,hRep⟩ := smoothSupportedTraceSection_repr u
  let F : X dim × X dim → ℂ := fun q => φ (q.1,frameVector e q.1 q.2)
  have hφ' : DifferentiableAt ℝ φ (x,frameVector e x z) := by
    obtain ⟨U,hU,hBU,hS⟩ := hφ
    exact (hS.contDiffAt (hU.mem_nhds (hBU
      ⟨hx,frameVector_mem_sphere g e x (hframe x hx) z⟩))).differentiableAt (by simp)
  have he' : ∀ j,DifferentiableAt ℝ (fun x => e x j) x :=
    fun j => ((he j).contDiffAt (hY.mem_nhds hx)).differentiableAt (by simp)
  have hF := differentiableAt_frame_pullback e φ x (z:X dim) he' hφ'
  have hω := frameConnection_skew hY hg hK e he hframe hx (a x)
  have hEq : ∀ y ∈ Y,∀ w : UnitSphere dim,(L ∘ F) (y,w) = G (y,w) :=
    fun y hy w => (hu y hy w).symm.trans (hRep y w)
  have hDer := fderiv_covariant_eq_of_eqOn_spheres hY hx z (L ∘ F) G
    (L.differentiableAt.comp _ hF) (hG.differentiable (by simp) _) hEq _ hω (a x)
  change _ = L (horizontal g φ x (frameVector e x z) (a x))
  rw [supportedHorizontal_apply_of_repr hY hg hK he hframe a ha u hG hRep hx,← hDer,
    horizontal_eq_frame_pullback g e φ x (z:X dim) (a x) he' (hframe x hx) hφ',
    fderiv_comp _ L.differentiableAt hF,L.fderiv]
  rfl

end CalderonN
