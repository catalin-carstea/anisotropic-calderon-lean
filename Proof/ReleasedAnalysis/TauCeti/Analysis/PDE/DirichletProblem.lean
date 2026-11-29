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

public import Proof.ReleasedAnalysis.TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.EnergyForm.Sobolev

/-! From Proof/TauCeti/Analysis/PDE/DirichletProblem.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {C : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

@[expose] def dirichletForcing (f : Lp ℝ 2 (mu.restrict Omega)) : StrongDual ℝ (W1p0 mu Omega 2) :=
  (innerSL ℝ f).comp W1p0.valueL

@[simp] theorem dirichletForcing_apply (f : Lp ℝ 2 (mu.restrict Omega)) (v : W1p0 mu Omega 2) :
    dirichletForcing f v = ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  rw [dirichletForcing, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p0.valueL_apply]

theorem dirichletForcing_apply_eq_setIntegral (f : Lp ℝ 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) :
    dirichletForcing f v = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  rw [dirichletForcing_apply, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [RCLike.inner_apply, mul_comm])

@[expose] def IsWeakSolutionDirichlet (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2) : Prop :=
  ∀ v : W1p0 mu Omega 2,
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) = dirichletForcing f v

@[simp] theorem isWeakSolutionDirichlet_iff (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2)
          = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  simp only [IsWeakSolutionDirichlet, dirichletForcing_apply_eq_setIntegral]

theorem isWeakSolutionDirichlet_iff_forall_testFunction
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ φ : 𝓓(Omega, ℝ),
        energyFormH1 a b c (u : W1p mu Omega 2) (W1p.ofTestFunctionₗ mu Omega 2 φ)
          = ∫ x in Omega, f x * φ x ∂mu := by
   
  have hforce : ∀ φ : 𝓓(Omega, ℝ), ⟪f, W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ)⟫_ℝ
      = ∫ x in Omega, f x * φ x ∂mu := fun φ => by
    have h := dirichletForcing_apply_eq_setIntegral f
      ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (p := 2) φ⟩
    rw [dirichletForcing_apply] at h
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [testFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
    rw [W1p.value_ofTestFunctionₗ, hx]
  refine ⟨fun h φ => ?_, fun h v => ?_⟩
  · rw [← hforce]
    exact (h ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans (dirichletForcing_apply f _)
  · have hclosed : IsClosed {v : W1p mu Omega 2 |
        energyFormH1L hcoeff (u : W1p mu Omega 2) v = ⟪f, W1p.value v⟫_ℝ} :=
      isClosed_eq (energyFormH1L hcoeff _).continuous
        (((innerSL ℝ f).continuous.comp W1p.valueL.continuous).congr fun v => by
          simp only [Function.comp_apply, innerSL_apply_apply]
          exact congrArg _ (W1p.valueL_apply v))
    have hmem := w1p0Submodule_subset_of_isClosed hclosed
      (fun φ => by simpa only [Set.mem_ofPred_eq, energyFormH1L_apply, hforce] using h φ) v.2
    rw [dirichletForcing_apply, ← energyFormH1L_apply hcoeff]
    exact hmem

theorem isCoercive_energyFormH1L0
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2)) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  refine ⟨C, hC, fun w => ?_⟩
  rw [energyFormH1L0_apply]
  calc C * ‖w‖ * ‖w‖ = C * ‖w‖ ^ 2 := by ring
    _ ≤ _ := hlower w

@[expose] def weakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    W1p0 mu Omega 2 :=
  hcoercive.solutionOfFunctional (dirichletForcing f)

theorem isWeakSolutionDirichlet_weakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    IsWeakSolutionDirichlet a b c f (weakSolutionDirichlet hcoeff hcoercive f) := by
  intro v
  rw [← energyFormH1L0_apply hcoeff]
  exact hcoercive.apply_solutionOfFunctional_eq (dirichletForcing f) v

theorem eq_weakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (hu : IsWeakSolutionDirichlet a b c f u) :
    u = weakSolutionDirichlet hcoeff hcoercive f :=
  hcoercive.eq_solutionOfFunctional fun v => by
    rw [energyFormH1L0_apply hcoeff]; exact hu v

theorem existsUnique_isWeakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a b c f u :=
  ⟨weakSolutionDirichlet hcoeff hcoercive f,
    isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoercive f,
    fun _ hu => eq_weakSolutionDirichlet hcoeff hcoercive hu⟩

theorem existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a b c f u :=
  existsUnique_isWeakSolutionDirichlet hcoeff (isCoercive_energyFormH1L0 hcoeff hC hlower) f

end Domain

section Euclidean

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam beta gamma : ℝ}

namespace UniformlyEllipticOn

theorem existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega)) (hbeta : 0 ≤ beta)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 ≤ R)
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet a b c f u :=
  existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le
    (memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
      (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound)
    (energyFormH1_poincare_constant_pos h.pos hbeta (by linarith) hsmall)
    (fun w => mul_norm_sq_le_energyFormH1_self_of_subset_ball h ha hb hc hb_bound hc_bound
      hc_nonneg hball w.2) f

end UniformlyEllipticOn

end Euclidean

end PDE

end TauCeti
