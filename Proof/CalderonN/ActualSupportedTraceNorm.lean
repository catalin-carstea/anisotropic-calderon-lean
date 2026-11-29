module

public import Proof.CalderonN.ActualSupportedGaussFiber

import Proof.CalderonN.MetricSmooth
import Proof.CalderonN.PrincipalMetric
import Mathlib.Tactic

/-! The norm measured by the frozen Proposition 5.3 caller is the
pairing norm of the actual common-domain moving trace operator. -/

public section

noncomputable section
open Set
open scoped ContDiff Classical
set_option autoImplicit false
set_option maxSynthPendingDepth 25
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

theorem contDiffOn_drift_entry {Y : Set (X dim)} (hY : IsOpen Y)
    {γ g₂ : MetricField dim} (hγ : SmoothMetric Y γ) (hg₂ : SmoothMetric Y g₂) (k : I dim) :
    ContDiffOn ℝ ∞ (fun x => drift γ g₂ x k) Y :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (contDiffOn_principal_entry hγ hg₂ i j).mul
    ((contDiffOn_christoffel hY hγ k i j).sub (contDiffOn_christoffel hY hg₂ k i j))

theorem supportedMovingTrace_traceNorm (hn : 3 ≤ dim) {Y : Set (X dim)} (hY : IsOpen Y)
    {d : Data dim} {K : ℝ} (hγ : Elliptic Y K d.γ) (hK : 0 < K)
    (he : ∀ i,ContDiffOn ℝ ∞ (fun x => d.frame x i) Y)
    (hframe : ∀ x ∈ Y,∀ i j,metricPair d.γ x (d.frame x i) (d.frame x j) = if i=j then 1 else 0)
    (hAdj : IsMovingTraceAdjoint Y d.γ d.g₁ d.frame d.expMap d.radius d.adjoint)
    (C : I dim → X dim → Module.End ℝ (SmoothSphereTrace dim))
    (hC : ∀ i,SmoothSupportedTraceFiberRegular Y (C i)) (hr : ContDiffOn ℝ ∞ d.radius Y)
    (hQ : ∀ i j,ContDiffOn ℝ ∞ (fun x => principal d.γ d.g₂ x i j) Y)
    (hb : ∀ k,ContDiffOn ℝ ∞ (fun x => drift d.γ d.g₂ x k) Y)
    (hRe : ∀ i,MovingAdjointFiberMatches (Y:=Y) d.γ d.frame d.adjoint i (C i) Complex.reCLM)
    (hIm : ∀ i,MovingAdjointFiberMatches (Y:=Y) d.γ d.frame d.adjoint i (C i) Complex.imCLM)
    {v : Field dim} (hv : smoothNear v (bundle Y d.γ)) (D : HarmonicTestExpansion Y d.γ d.frame v) :
    let P := supportedMovingTrace hY hγ hK he C hC hr hQ hb
    let u := P (D.traceComponent Complex.reCLM)
    let w := P (D.traceComponent Complex.imCLM)
    traceNorm Y d v = Real.sqrt (smoothSupportedTracePairing hn (chartVolume d.γ) u u+
      smoothSupportedTracePairing hn (chartVolume d.γ) w w) := by
  let P := supportedMovingTrace hY hγ hK he C hC hr hQ hb
  exact congrArg Real.sqrt (outputSq_eq_supportedTracePairings (e:=d.frame) hn hY (hγ.contDiffOn_density hK)
    (movingTrace d.γ d.g₂ d.radius d.adjoint v) (P (D.traceComponent Complex.reCLM))
      (P (D.traceComponent Complex.imCLM))
    (supportedMovingTrace_matches hY hγ hK he hframe hAdj C hC hr hQ hb Complex.reCLM hRe hv
      (fun _ hx z => D.traceComponent_apply Complex.reCLM hx z))
    (supportedMovingTrace_matches hY hγ hK he hframe hAdj C hC hr hQ hb Complex.imCLM hIm hv
      (fun _ hx z => D.traceComponent_apply Complex.imCLM hx z)))

end CalderonN
