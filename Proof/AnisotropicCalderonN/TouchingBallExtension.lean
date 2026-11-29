module

public import Proof.AnisotropicCalderonN.BallData

import Proof.CalderonN.CheckedLocalExtension
import Proof.CalderonPatch.ChartTranslation
import Proof.CalderonPatch.TouchingBall

/- Euclidean part of Proof/CalderonPatch/FrontierLocalExtension.lean
   at a4ac2651. The manifold-kernel wrapper is unnecessary here. -/

public section

open Metric Set
open scoped ContDiff

namespace OAI.AnisotropicCalderonN

open CalderonN (Mat MetricField GreenGerm Harmonic HarmonicCoordinates HessianSpanning OffDiagonal hessian)
open CalderonPatch (containsSmoothSide_of_ball smoothMetric_translate harmonicCoordinates_translate
  greenGerm_translate harmonic_translate hessian_translate)

variable {n : ℕ} [NeZero n]

theorem localMetricExtension_at_touchingBall (hn : 3 ≤ n)
    {Ω W : Set (Rn n)} (hΩ : IsOpen Ω) (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    {q c : Rn n} {r : ℝ} (hq : q ∈ Ω) (hr : 0 < r) (hcontact : dist q c = r)
    (hball : ball c r ⊆ W)
    {g₁ g₂ : MatrixField n} (hg₁ : CalderonN.SmoothMetric Ω g₁)
    (hg₂ : CalderonN.SmoothMetric Ω g₂)
    (hchart₁ : HarmonicCoordinates Ω g₁) (hchart₂ : HarmonicCoordinates Ω g₂)
    {G₁ G₂ : Rn n × Rn n → ℝ} (hG₁ : GreenGerm Ω g₁ G₁) (hG₂ : GreenGerm Ω g₂ G₂)
    (hmetric : EqOn g₁ g₂ W) (hgreen : EqOn G₁ G₂ (OffDiagonal W))
    {m : ℕ} {u₁ u₂ : Fin m → Rn n → ℝ} (hu₁ : ∀ a, Harmonic Ω g₁ (u₁ a))
    (hu₂ : ∀ a, Harmonic Ω g₂ (u₂ a)) (hpairs : ∀ a, EqOn (u₁ a) (u₂ a) W)
    (hspan : ∀ H : Mat n, H ∈ Submodule.span ℝ (range fun a => hessian (u₁ a) q) ↔
      H.transpose = H ∧ ((g₁ q)⁻¹ * H).trace = 0) :
    ∃ ρ > 0, ball q ρ ⊆ Ω ∧ EqOn g₁ g₂ (ball q ρ) := by
  let T : Set (Rn n) := (q + ·) ⁻¹' Ω
  let S : Set (Rn n) := (q + ·) ⁻¹' W
  let g₁' (x : Rn n) := g₁ (q + x)
  let u₁' (a : Fin m) (x : Rn n) := u₁ a (q + x)
  have hT : IsOpen T := hΩ.preimage (continuous_const.add continuous_id)
  have hS : IsOpen S := hW.preimage (continuous_const.add continuous_id)
  have h₀ : (0 : Rn n) ∈ T := by simpa only [T, mem_preimage, add_zero] using hq
  have hc : ‖c - q‖ = r := by rw [← dist_eq_norm, dist_comm, hcontact]
  have hball' : ball (c - q) r ⊆ S := by
    intro x hx
    apply hball
    rw [mem_ball, dist_eq_norm] at hx ⊢
    rwa [show q + x - c = x - (c - q) by abel]
  have hside := containsSmoothSide_of_ball hT h₀ hr hc hball'
  have hg' : EqOn (fun p : Rn n × Rn n => G₁ (q + p.1, q + p.2))
      (fun p => G₂ (q + p.1, q + p.2)) (OffDiagonal S) :=
    fun _ hp => hgreen ⟨hp.1, hp.2.1, fun h => hp.2.2 (add_left_cancel h)⟩
  have hspan' : HessianSpanning g₁' u₁' := by
    simpa only [HessianSpanning, g₁', u₁', hessian_translate, add_zero] using hspan
  obtain ⟨ρ, hρ, hρT, hEq⟩ := CalderonN.localMetricExtension hn hT hS
    (fun _ hx => hWΩ hx) hside
    (smoothMetric_translate hg₁ q) (smoothMetric_translate hg₂ q)
    (harmonicCoordinates_translate hΩ hchart₁ q) (harmonicCoordinates_translate hΩ hchart₂ q)
    (greenGerm_translate hΩ hG₁ q) (greenGerm_translate hΩ hG₂ q)
    (fun _ hx => hmetric hx) hg'
    (fun a => harmonic_translate (hu₁ a) q) (fun a => harmonic_translate (hu₂ a) q)
    (fun a _ hx => hpairs a hx) hspan'
  have hshift {x : Rn n} (hx : x ∈ ball q ρ) : x - q ∈ ball (0 : Rn n) ρ := by
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hx
  have hcancel (x : Rn n) : q + (x - q) = x := by abel
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro x hx
    have ht : q + (x - q) ∈ Ω := hρT (hshift hx)
    simpa only [hcancel] using ht
  · intro x hx
    have he : g₁ (q + (x - q)) = g₂ (q + (x - q)) := hEq (hshift hx)
    simpa only [hcancel] using he

end OAI.AnisotropicCalderonN
