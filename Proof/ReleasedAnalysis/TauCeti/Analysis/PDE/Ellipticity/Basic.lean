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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Calculus.Gradient
public import Proof.ReleasedAnalysis.TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-! From Proof/TauCeti/Analysis/PDE/Ellipticity/Basic.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

public section

namespace TauCeti

namespace PDE

open Matrix

section SymmetricPart

variable {n : Type*}

end SymmetricPart

section BilinearForm

variable {n : Type*} [Fintype n]

@[expose] noncomputable def matrixBilinearForm (A : Matrix n n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap
    ((Matrix.toBilin'Aux A).comp (EuclideanSpace.equiv n ℝ).toLinearEquiv.toLinearMap
      (EuclideanSpace.equiv n ℝ).toLinearEquiv.toLinearMap)

@[simp]
lemma matrixBilinearForm_apply (A : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A η ξ = η ⬝ᵥ (A *ᵥ ξ) := by
  rw [matrixBilinearForm, LinearMap.toContinuousBilinearMap_apply, LinearMap.BilinForm.comp_apply]
  simp [Matrix.toBilin'Aux, Matrix.toLinearMap₂'Aux, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_left_comm, mul_comm]

lemma matrixBilinearForm_smul_apply (c : ℝ) (A : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm (c • A) η ξ = c * matrixBilinearForm A η ξ := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, smul_mulVec, dotProduct_smul]
  simp [smul_eq_mul]

lemma matrixBilinearForm_add_apply (A B : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm (A + B) η ξ = matrixBilinearForm A η ξ + matrixBilinearForm B η ξ := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, matrixBilinearForm_apply,
    add_mulVec, dotProduct_add]

lemma matrixBilinearForm_transpose_apply (A : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm Aᵀ η ξ = matrixBilinearForm A ξ η := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, Matrix.dotProduct_transpose_mulVec]

@[expose] noncomputable def matrixBilinearFormLinear :
    Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A =>
        matrixBilinearForm A
      map_add' := by
        intro A B
        ext η ξ
        exact matrixBilinearForm_add_apply A B η ξ
      map_smul' := by
        intro r A
        ext η ξ
        exact matrixBilinearForm_smul_apply r A η ξ }

@[simp]
lemma matrixBilinearFormLinear_apply (A : Matrix n n ℝ) :
    matrixBilinearFormLinear (n := n) A = matrixBilinearForm A :=
  by rfl

lemma continuous_matrixBilinearForm :
    Continuous (fun A : Matrix n n ℝ => matrixBilinearForm A) :=
  (matrixBilinearFormLinear (n := n)).continuous.congr fun A =>
    matrixBilinearFormLinear_apply A

section Continuity

variable {X : Type*} [TopologicalSpace X]

namespace Continuous

end Continuous

namespace ContinuousOn

end ContinuousOn

end Continuity

lemma norm_matrixBilinearForm_le_of_upper_bound (A : Matrix n n ℝ) {Lam : ℝ}
    (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (η ξ : EuclideanSpace ℝ n) :
    ‖matrixBilinearForm A η ξ‖ ≤ Lam * ‖η‖ * ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using hA η ξ

end BilinearForm

variable {X n : Type*} [Fintype n] [DecidableEq n]

@[simp]
lemma toQuadraticForm'_one (ξ : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply, one_mulVec]
  simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq ξ).symm

lemma matrixBilinearForm_self (A : Matrix n n ℝ) (ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A ξ ξ = A.toQuadraticForm' ξ := by
  rw [matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply]

@[expose] def UniformlyEllipticOn (Ω : Set X) (a : X → Matrix n n ℝ) (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧
    ∀ ⦃x⦄, x ∈ Ω →
      (∀ ξ : EuclideanSpace ℝ n,
        lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) ∧
        ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖

namespace UniformlyEllipticOn

variable {Ω Ω' : Set X} {a b : X → Matrix n n ℝ}
  {lam Lam lam' Lam' : ℝ}

@[grind →]
lemma pos (h : UniformlyEllipticOn Ω a lam Lam) : 0 < lam :=
  h.1

@[grind →]
lemma le (h : UniformlyEllipticOn Ω a lam Lam) : lam ≤ Lam :=
  h.2.1

lemma upper_nonneg (h : UniformlyEllipticOn Ω a lam Lam) : 0 ≤ Lam :=
  h.pos.le.trans h.le

@[grind =>]
lemma lower_bound (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    (ξ : EuclideanSpace ℝ n) :
    lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ :=
  (h.2.2 hx).1 ξ

@[grind =>]
lemma upper_bound (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    (η ξ : EuclideanSpace ℝ n) :
    |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ :=
  (h.2.2 hx).2 η ξ

lemma of_bounds (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hbounds : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ n,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hupper : ∀ ⦃x⦄, x ∈ Ω → ∀ η ξ : EuclideanSpace ℝ n,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    UniformlyEllipticOn Ω a lam Lam :=
  ⟨hlam, hlamLam, fun {_} hx => ⟨hbounds hx, hupper hx⟩⟩

lemma congr (h : UniformlyEllipticOn Ω a lam Lam) (hab : Set.EqOn b a Ω) :
    UniformlyEllipticOn Ω b lam Lam := by
  refine UniformlyEllipticOn.of_bounds h.pos h.le (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · rw [hab hx]
    exact h.lower_bound hx ξ
  · rw [hab hx]
    exact h.upper_bound hx η ξ

end UniformlyEllipticOn

variable {Ω : Set X} {a b : X → Matrix n n ℝ}
  {lam Lam : ℝ}

lemma uniformlyEllipticOn_const_one (Ω : Set X) {lam Lam : ℝ} (hlam : 0 < lam)
    (hlam_one : lam ≤ 1) (hone_Lam : 1 ≤ Lam) :
    UniformlyEllipticOn Ω (fun _ => (1 : Matrix n n ℝ)) lam Lam := by
  refine UniformlyEllipticOn.of_bounds hlam (hlam_one.trans hone_Lam) (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · have hnorm : 0 ≤ (‖ξ‖ : ℝ) ^ 2 := sq_nonneg ‖ξ‖
    simp only [toQuadraticForm'_one]
    simpa using mul_le_mul_of_nonneg_right hlam_one hnorm
  · rw [one_mulVec]
    calc
      |η ⬝ᵥ ξ| ≤ ‖η‖ * ‖ξ‖ := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
          abs_real_inner_le_norm η ξ
      _ ≤ Lam * ‖η‖ * ‖ξ‖ := by
        have hnorm : 0 ≤ ‖η‖ * ‖ξ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hone_Lam hnorm

lemma uniformlyEllipticOn_const_one_one (Ω : Set X) :
    UniformlyEllipticOn Ω (fun _ => (1 : Matrix n n ℝ)) 1 1 :=
  uniformlyEllipticOn_const_one Ω zero_lt_one le_rfl le_rfl

section Calculus

open Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

variable {n : Type*} [Fintype n]

theorem sum_inner_mul_matrixBilinearForm {A : Matrix n n ℝ} (ξ η : EuclideanSpace ℝ n) :
    ∑ i, ⟪ξ, EuclideanSpace.basisFun n ℝ i⟫_ℝ *
        matrixBilinearForm A (EuclideanSpace.basisFun n ℝ i) η = matrixBilinearForm A ξ η := by
  conv_rhs => rw [← (EuclideanSpace.basisFun n ℝ).sum_repr' ξ]
  simp [map_sum, map_smul]

end Calculus

end PDE

end TauCeti
