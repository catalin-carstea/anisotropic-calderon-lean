module

/- Adopted with module headers from Proposition 5.3 release f308cb9d. -/
/- Adapted from the selected ZIP, lean/Calderon/AngularCoefficient.lean.
   Proof bodies and mathematical declarations are preserved. Local import paths are rewritten. -/
public import Proof.Archive.AngularFunctional
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace OAI.AnisotropicCalderon.AngularPolynomial
open MvPolynomial
variable {σ : Type*} [Fintype σ]

def sphereNormalization (n k : ℕ) : ℝ := ∏ j ∈ Finset.range k, ((n : ℝ) + 2 * (j : ℝ))

@[simp] lemma sphereNormalization_zero (n : ℕ) : sphereNormalization n 0 = 1 := by
  simp [sphereNormalization]

lemma sphereNormalization_succ (n k : ℕ) :
    sphereNormalization n (k + 1) = ((n : ℝ) + 2 * (k : ℝ)) * sphereNormalization n k := by
  simp [sphereNormalization, Finset.prod_range_succ, mul_comm]

lemma sphereNormalization_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < sphereNormalization n k := by
  apply Finset.prod_pos
  intro j hj
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  positivity

def normalizedFischerInner (k : ℕ) (p q : MvPolynomial σ ℝ) : ℝ :=
  fischerInner p q / sphereNormalization (Fintype.card σ) k

def normalizedFischerSquare (k : ℕ) (p : MvPolynomial σ ℝ) : ℝ :=
  normalizedFischerInner k p p

lemma normalizedFischerSquare_eq_zero_iff [Nonempty σ] (k : ℕ) (p : MvPolynomial σ ℝ) :
    normalizedFischerSquare k p = 0 ↔ p = 0 := by
  rw [normalizedFischerSquare, normalizedFischerInner, div_eq_zero_iff]
  simp [ne_of_gt (sphereNormalization_pos Fintype.card_pos k), fischerInner_self_eq_zero_iff]

lemma fischerInner_harmonicRaising_adjoint (k : ℕ) (q : σ → MvPolynomial σ ℝ)
    (h : MvPolynomial σ ℝ) (hΔ : laplacian h = 0) :
    fischerInner (harmonicRaising k q) h = ∑ i : σ, fischerInner (q i) (pderiv i h) := by
  rw [harmonicRaising, mul_assoc, fischerInner_sub_left, fischerInner_C_mul_left,
    fischerInner_radiusSq_mul_left, hΔ, fischerInner_zero_right, mul_zero, sub_zero]
  simp [polynomialRaising, fischerInner_sum_left, fischerInner_X_mul_left]

lemma normalizedFischer_raising_adjoint [Nonempty σ] (k : ℕ)
    (q : σ → MvPolynomial σ ℝ) (h : MvPolynomial σ ℝ) (hΔ : laplacian h = 0) :
    normalizedFischerInner (k + 2)
      (C ((Fintype.card σ : ℝ) + 2 * (k + 1)) * harmonicRaising k q) h =
      ∑ i : σ, normalizedFischerInner (k + 1) (q i) (pderiv i h) := by
  unfold normalizedFischerInner
  rw [fischerInner_C_mul_left, fischerInner_harmonicRaising_adjoint k q h hΔ,
    ← Finset.sum_div, show k + 2 = (k + 1) + 1 by omega, sphereNormalization_succ]
  have hc : (Fintype.card σ : ℝ) + 2 * (k + 1) ≠ 0 := by positivity
  push_cast
  field_simp

lemma normalizedFischer_lowering_eq [Nonempty σ] (k : ℕ) (q : σ → MvPolynomial σ ℝ) :
    normalizedFischerSquare k (polynomialDivergence q) =
      ((Fintype.card σ : ℝ) + 2 * k) *
        fischerInner (polynomialDivergence q) (polynomialDivergence q) /
          sphereNormalization (Fintype.card σ) (k + 1) := by
  unfold normalizedFischerSquare normalizedFischerInner
  rw [sphereNormalization_succ]
  have hc : (Fintype.card σ : ℝ) + 2 * k ≠ 0 := by positivity
  field_simp

lemma normalizedFischer_raising_eq [Nonempty σ] (k : ℕ) (q : σ → MvPolynomial σ ℝ) :
    normalizedFischerSquare (k + 2)
      (C ((Fintype.card σ : ℝ) + 2 * (k + 1)) * harmonicRaising k q) =
      ((Fintype.card σ : ℝ) + 2 * (k + 1)) *
        fischerInner (harmonicRaising k q) (harmonicRaising k q) /
          sphereNormalization (Fintype.card σ) (k + 1) := by
  unfold normalizedFischerSquare normalizedFischerInner
  rw [fischerInner_C_mul_left, fischerInner_C_mul_right,
    show k + 2 = (k + 1) + 1 by omega, sphereNormalization_succ]
  have hc : (Fintype.card σ : ℝ) + 2 * (k + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem normalizedFischer_fock_difference [Nonempty σ] (k : ℕ)
    (qp qm : σ → MvPolynomial σ ℝ) (hqp : ∀ i, (qp i).IsHomogeneous (k + 1))
    (hΔ : ∀ i, laplacian (qp i) = 0) :
    normalizedFischerSquare (k + 2)
      (C ((Fintype.card σ : ℝ) + 2 * (k + 1)) * harmonicRaising k qp) -
      normalizedFischerSquare k (polynomialDivergence qm) =
      (((Fintype.card σ : ℝ) + 2 * (k + 1)) *
        ((∑ i : σ, fischerInner (qp i) (qp i)) +
          (∑ i : σ, ∑ j : σ, fischerInner (pderiv j (qp i)) (pderiv i (qp j))) -
          (4 / (4 * (k : ℝ) + 2 * (Fintype.card σ : ℝ))) *
            fischerInner (polynomialDivergence qp) (polynomialDivergence qp)) -
        ((Fintype.card σ : ℝ) + 2 * k) *
          fischerInner (polynomialDivergence qm) (polynomialDivergence qm)) /
        sphereNormalization (Fintype.card σ) (k + 1) := by
  rw [normalizedFischer_raising_eq, normalizedFischer_lowering_eq, ← sub_div]
  have hc := radiusSq_laplacian_coefficient_pos (σ := σ) k
  have hh := fischerInner_harmonicRaising_self (k := k + 1) qp hqp hΔ
    (by simpa using ne_of_gt hc)
  simpa using congrArg (fun x : ℝ =>
    (((Fintype.card σ : ℝ) + 2 * (k + 1)) * x -
      ((Fintype.card σ : ℝ) + 2 * k) *
        fischerInner (polynomialDivergence qm) (polynomialDivergence qm)) /
      sphereNormalization (Fintype.card σ) (k + 1)) hh

lemma abs_fischerInner_le (p q : MvPolynomial σ ℝ) :
    |fischerInner p q| ≤ (fischerInner p p + fischerInner q q) / 2 := by
  have h1 := two_mul_fischerInner_le p q
  have h2 := two_mul_fischerInner_le p (-q)
  simp only [fischerInner_neg_left, fischerInner_neg_right, neg_neg] at h2
  apply abs_le.mpr
  constructor <;> linarith

end OAI.AnisotropicCalderon.AngularPolynomial
