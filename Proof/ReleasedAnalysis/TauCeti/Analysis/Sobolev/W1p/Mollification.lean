/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modification notice: this file was changed after the Proposition 5.3 release for the
anisotropic-calderon-n formalization in Leanflow v2 (November 2026). Depending on the
file, declarations that formalization does not use were removed, imports were adjusted
and proofs were rewritten. -/
module

public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.Translation
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.Zero
public import Proof.ReleasedAnalysis.TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
public import Proof.ReleasedAnalysis.TauCeti.MeasureTheory.Function.Lp.MollificationBridge

/-! From Proof/TauCeti/Analysis/Sobolev/W1p/Mollification.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Convolution Distributions ENNReal Topology

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ENNReal} [Fact (1 ≤ p)]

local instance : (mu.restrict ((⊤ : Opens E) : Set E)).IsAddHaarMeasure := by simp_all

theorem Sobolev1JetLp.normedBumpLp_mem_w1pSubmodule (hp : p ≠ ∞) (phi : ContDiffBump (0 : E))
    {J : Sobolev1JetLp mu ⊤ p} (hJ : J ∈ w1pSubmodule mu ⊤ p) :
    normedBumpLp hp phi (mu.restrict ((⊤ : Opens E) : Set E)) J ∈ w1pSubmodule mu ⊤ p := by
  set nu := mu.restrict ((⊤ : Opens E) : Set E)
  let S := (w1pSubmodule mu ⊤ p).toSubmodule
  let g : E → S := fun t =>
    ⟨phi.normed nu t • nu.translateLp p (-t) J,
      S.smul_mem _ (Sobolev1JetLp.translateLp_mem_w1pSubmodule (-t) hJ)⟩
  have hint : normedBumpLp hp phi nu J = S.subtypeₗᵢ (∫ t, g t ∂nu) := by
    rw [← LinearIsometry.integral_comp_comm, normedBumpLp_apply]
    simp only [g, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype]
  rw [hint]
  exact (∫ t, g t ∂nu).2

@[expose] def W1p.normedBumpL (hp : p ≠ ∞) (phi : ContDiffBump (0 : E)) :
    W1p mu ⊤ p →L[ℝ] W1p mu ⊤ p :=
  ContinuousLinearMap.codRestrict
    ((normedBumpLp hp phi (mu.restrict ((⊤ : Opens E) : Set E))).comp
      (w1pSubmodule mu ⊤ p).toSubmodule.subtypeL)
    (w1pSubmodule mu ⊤ p).toSubmodule
    fun u => Sobolev1JetLp.normedBumpLp_mem_w1pSubmodule hp phi u.2

theorem W1p.coe_normedBumpL (hp : p ≠ ∞) (phi : ContDiffBump (0 : E)) (u : W1p mu ⊤ p) :
    ((W1p.normedBumpL hp phi u : W1p mu ⊤ p) : Sobolev1JetLp mu ⊤ p) =
      normedBumpLp hp phi (mu.restrict ((⊤ : Opens E) : Set E)) (u : Sobolev1JetLp mu ⊤ p) :=
  (rfl)

theorem W1p.tendsto_normedBumpL (hp : p ≠ ∞) {I : Type*} {l : Filter I}
    {phi : I → ContDiffBump (0 : E)} (hphi : Tendsto (fun i => (phi i).rOut) l (𝓝 0))
    (u : W1p mu ⊤ p) :
    Tendsto (fun i => W1p.normedBumpL hp (phi i) u) l (𝓝 u) := by
  rw [tendsto_subtype_rng]
  exact tendsto_normedBumpLp hp hphi (u : Sobolev1JetLp mu ⊤ p)

theorem W1p.normedBumpL_mem_range_of_ae_eq_zero (hp : p ≠ ∞) (phi : ContDiffBump (0 : E))
    {u : W1p mu ⊤ p} {K : Set E} (hK : IsCompact K)
    (hu : ∀ᵐ x ∂(mu.restrict ((⊤ : Opens E) : Set E)), x ∉ K →
      (u : Sobolev1JetLp mu ⊤ p) x = 0) :
    W1p.normedBumpL hp phi u ∈ LinearMap.range (W1p.ofTestFunctionₗ mu ⊤ p) := by
  set nu := mu.restrict ((⊤ : Opens E) : Set E)
  set J : Sobolev1JetLp mu ⊤ p := u.1 with hJdef
  let Jt : E → Sobolev1Jet E := K.indicator J
  have hJt_mem : MemLp Jt p nu := (Lp.memLp J).indicator hK.measurableSet.nullMeasurableSet
  have hJt_cpt : HasCompactSupport Jt :=
    HasCompactSupport.intro hK fun x hx => indicator_of_notMem hx _
  have hJ_eq : hJt_mem.toLp Jt = J := by
    apply Lp.ext
    filter_upwards [hJt_mem.coeFn_toLp, hu] with x hx hux
    rw [hx]
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · simp only [Jt, indicator_of_notMem hxK, hux hxK]
  let conv : E → Sobolev1Jet E := phi.normed nu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, nu] Jt
  have hbridge : ((W1p.normedBumpL hp phi u : W1p mu ⊤ p) : Sobolev1JetLp mu ⊤ p) =ᵐ[nu] conv := by
    rw [W1p.coe_normedBumpL, ← hJdef, ← hJ_eq]
    exact normedBumpLp_ae_eq_convolution hp phi hJt_mem
  have hconv_smooth : ContDiff ℝ (⊤ : ℕ∞) conv :=
    phi.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      phi.contDiff_normed (hJt_mem.locallyIntegrable Fact.out)
  have hconv_cpt : HasCompactSupport conv :=
    phi.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hJt_cpt
  let Phi : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x => WithLp.fstL 2 ℝ ℝ E (conv x), (WithLp.fstL 2 ℝ ℝ E).contDiff.comp hconv_smooth,
      hconv_cpt.comp_left (map_zero _), subset_univ _⟩
  refine ⟨Phi, W1p.ext_value (Lp.ext ?_)⟩
  rw [W1p.value_ofTestFunctionₗ]
  filter_upwards [testFunctionLp_apply_ae (mu := mu) p Phi,
    W1p.value_apply_ae (W1p.normedBumpL hp phi u), hbridge] with x hPhi hvalue hconv
  rw [hPhi, hvalue, hconv]
  rfl

end TauCeti
