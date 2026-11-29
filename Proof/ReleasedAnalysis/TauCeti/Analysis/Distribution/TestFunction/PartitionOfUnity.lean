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

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Proof.ReleasedAnalysis.TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Finite localization of test functions

A test function can be written as a finite sum of tests subordinate to any open cover of its
support. Consequently, an additive map on test functions which vanishes locally vanishes globally;
continuity of the additive map is not required. Every compact subset of the domain also has a
cutoff test function equal to one on a neighbourhood of it, and every point of the domain has a
test function with a prescribed value there, supported in a given neighbourhood of the point.
Near a point where a complex test function `φ` does not vanish, every complex test function
supported close enough to the point is a smooth multiple of `φ`
(`TestFunction.exists_mem_nhds_forall_exists_contDiff_eq_mul`); this is how localization
arguments replace one cutoff by another.
In a finite-dimensional space, a compact set `K` in the interior of a compact set `K'` has a
complex smooth cutoff supported in `K'` and equal to one on `K`
(`ContDiffMapSupportedIn.exists_eqOn_one_of_subset_interior`).

Multiplication by a smooth function `χ` whose closed support meets `Ω` only inside an open set `U`
sends tests on `Ω` to tests on `U`. This is `TestFunction.cutoffCLM`, a continuous linear map
`𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(U, F)` for the LF topologies; it is the localization step used to glue
distributions and currents defined on the members of an open cover.

The decomposition uses Mathlib's `SmoothPartitionOfUnity.exists_isSubordinate`, applied to the
compact support, and the cutoff packages `IsCompact.exists_contDiff_cutoff` as a test function.
This is the partition-of-unity localization of distributions described in Hörmander, *The Analysis
of Linear Partial Differential Operators I*, §2.2 (Localization).
-/

public section

open Set TopologicalSpace Filter
open scoped Distributions ContDiff Manifold Topology

namespace TestFunction

section Cutoff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω U : Opens E} {n : ℕ∞} {χ : E → ℝ}

/-- Multiplication `φ ↦ χ φ` by a `C^n` function `χ` whose topological support meets `Ω` only
inside `U`, as a continuous linear map from tests on `Ω` to tests on `U`. When `U = Ω` this is
`TestFunction.smulLeftCLM`. -/
noncomputable def cutoffCLM (hχ : ContDiff ℝ n χ) (hχU : tsupport χ ∩ Ω ⊆ U) :
    𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(U, F) :=
  TestFunction.limitCLM ℝ
    (fun φ ↦ ⟨fun x ↦ χ x • φ x, hχ.smul φ.contDiff, φ.hasCompactSupport.smul_left,
      (subset_inter (tsupport_smul_subset_left _ _) (tsupport_smul_subset_right _ _)).trans <|
        (inter_subset_inter_right _ φ.tsupport_subset).trans hχU⟩)
    (fun K hKΩ ↦
      -- On tests supported in `K`, the product is supported in the compact set `K ∩ tsupport χ`,
      -- which lies in `U`. Its structure maps are those of the product in `𝓓^{n}_{K}(E, F)`.
      letI K' : Compacts E := ⟨K ∩ tsupport χ, K.isCompact.inter_right (isClosed_tsupport χ)⟩
      haveI hsupp (f : 𝓓^{n}_{K}(E, F)) : Function.support (fun x ↦ χ x • f x) ⊆ (K' : Set E) :=
        fun _ hx ↦ ⟨f.support_subset (Function.support_smul_subset_right _ _ hx),
          subset_tsupport _ (Function.support_smul_subset_left _ _ hx)⟩
      letI M : 𝓓^{n}_{K}(E, F) →L[ℝ] 𝓓^{n}_{K'}(E, F) :=
        { toFun f := .of_support_subset (hχ.smul f.contDiff) (hsupp f)
          map_add' f g := by ext; simp [ContDiffMapSupportedIn.coe_of_support_subset, smul_add]
          map_smul' c f := by
            ext; simp [ContDiffMapSupportedIn.coe_of_support_subset, smul_comm c]
          cont := by
            refine (ContDiffMapSupportedIn.continuous_iff_comp _).2 fun i ↦ ?_
            refine ((ContDiffMapSupportedIn.structureMapCLM ℝ n i).continuous.comp
              (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ).flip hχ
                (K := K)).continuous).congr fun f ↦ ?_
            have hf : ⇑(ContDiffMapSupportedIn.of_support_subset (hχ.smul f.contDiff) (hsupp f)) =
                fun x ↦ χ x • f x :=
              funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
            ext x : 1
            simp [ContDiffMapSupportedIn.structureMapCLM_apply, hf] }
      ofSupportedInCLM ℝ (K := K') (fun _ hx ↦ hχU ⟨hx.2, hKΩ hx.1⟩) ∘L M)
    (fun _ _ _ ↦ rfl)

@[simp]
theorem cutoffCLM_apply (hχ : ContDiff ℝ n χ) (hχU : tsupport χ ∩ Ω ⊆ U) (φ : 𝓓^{n}(Ω, F))
    (x : E) : cutoffCLM hχ hχU φ x = χ x • φ x := by
  -- This is the pointwise formula defining `cutoffCLM`; its body is not exported, so the
  -- definitional unfolding happens inside the proof.
  exact rfl

end Cutoff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {n : ℕ∞}

end TestFunction

namespace ContDiffMapSupportedIn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end ContDiffMapSupportedIn

namespace AddMonoidHom

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [AddCommMonoid G] {Ω : Opens E} {n : ℕ∞}

end AddMonoidHom
