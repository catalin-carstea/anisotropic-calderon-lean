module

public import Proof.CalderonN.TraceFrameCoefficients
public import Proof.CalderonN.ProfileCovariant
public import Proof.CalderonN.ChartMultilinearBound

import Mathlib.Tactic

/-! # Ordinary jets from covariant jets

Chart components of a covariant derivative are bounded by its orthonormal-frame norm
(`abs_covJet_chart_le`). Weighted bounds on covariant jets then give weighted bounds on ordinary
jets, by induction on the order using the unique top-order term of the coordinate expansion
(`abs_coordinatePartialJet_le_of_covariant_bounds`).

This module merges the former `ProfileCovariantToChart` and `ProfileOrdinaryJetBound`. -/

public section

noncomputable section
open Set
open scoped ContDiff
set_option autoImplicit false
namespace CalderonN

variable {dim : ℕ}

section Frame

variable [NeZero dim]

private theorem traceFrameCoordinate_reconstruct_axis (g : MetricField dim) (e : Frame dim)
    (x : X dim) (he : ∀ i j, metricPair g x (e x i) (e x j) = if i = j then 1 else 0)
    (i j : I dim) :
    (∑ a : I dim, traceFrameCoordinate g e a i x * e x a j) = if i = j then 1 else 0 := by
  have hv := frameVectorL_frameCoordinatesL g x (e x) he (axis i)
  rw [frameVectorL_apply (e x) _ x] at hv
  have hi := congrArg (EuclideanSpace.proj (𝕜 := ℝ) j) hv
  change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ a : I dim,
    (traceFrameCoordinate g e a i x) • e x a) = (EuclideanSpace.proj (𝕜 := ℝ) j) (axis i) at hi
  simpa only [map_sum, map_smul, PiLp.proj_apply, smul_eq_mul, axis, PiLp.single_apply, eq_comm]
    using hi

private theorem abs_traceFrameCoordinate_le {Y : Set (X dim)} {K : ℝ} {g : MetricField dim}
    {e : Frame dim} (hg : Elliptic Y K g) {x : X dim} (hx : x ∈ Y)
    (he : ∀ i j, metricPair g x (e x i) (e x j) = if i = j then 1 else 0) (a i : I dim) :
    |traceFrameCoordinate g e a i x| ≤ Real.sqrt K := by
  refine (PiLp.norm_apply_le (frameCoordinatesL g x (e x) (axis i)) a).trans
    (Real.le_sqrt_of_sq_le ?_)
  rw [frameCoordinatesL_apply, norm_frameCoordinates_sq _ _ _ _ he]
  simpa only [norm_axis, one_pow, mul_one] using (hg.2 x hx).2 (axis i) |>.2

/-- A covariant derivative in chart components, through an orthonormal frame. -/
private theorem covJet_eq_frame_components (g : MetricField dim) (e : Frame dim)
    (x : X dim) (he : ∀ i j, metricPair g x (e x i) (e x j) = if i = j then 1 else 0)
    (f : X dim → ℝ) (n : ℕ) (i : Fin n → I dim) :
    covJet g f n x i = ∑ a : Fin n → I dim,
      (∏ t : Fin n, traceFrameCoordinate g e (a t) (i t) x) *
      (∑ b : Fin n → I dim, covJet g f n x b * ∏ t : Fin n, e x (a t) (b t)) := by
  classical
  have hSum (b : Fin n → I dim) : (∑ a : Fin n → I dim,
      ∏ t : Fin n, traceFrameCoordinate g e (a t) (i t) x * e x (a t) (b t)) =
        if i = b then 1 else 0 := by
    rw [← Fintype.prod_sum (fun t a => traceFrameCoordinate g e a (i t) x * e x a (b t))]
    simp only [traceFrameCoordinate_reconstruct_axis g e x he]
    by_cases h : i = b
    · simp [h]
    · obtain ⟨t, ht⟩ : ∃ t, i t ≠ b t := by by_contra! hAll; exact h (funext hAll)
      rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)]
  simp_rw [Finset.mul_sum, show ∀ a b : Fin n → I dim,
      (∏ t, traceFrameCoordinate g e (a t) (i t) x) * (covJet g f n x b * ∏ t, e x (a t) (b t)) =
        covJet g f n x b * ∏ t, traceFrameCoordinate g e (a t) (i t) x * e x (a t) (b t) from
      fun a b => by rw [Finset.prod_mul_distrib]; ring]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hSum]

theorem abs_covJet_chart_le {Y : Set (X dim)} {K : ℝ} {g : MetricField dim} {e : Frame dim}
    (hg : Elliptic Y K g) {x : X dim} (hx : x ∈ Y)
    (he : ∀ i j, metricPair g x (e x i) (e x j) = if i = j then 1 else 0)
    (f : X dim → ℝ) (n : ℕ) (i : Fin n → I dim) :
    |covJet g f n x i| ≤ ((dim : ℝ) * Real.sqrt K) ^ n * jetNorm g e f n x := by
  have hF (a : Fin n → I dim) :
      |∑ b : Fin n → I dim, covJet g f n x b * ∏ t : Fin n, e x (a t) (b t)| ≤ jetNorm g e f n x := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a : Fin n → I dim =>
      (∑ b : Fin n → I dim, covJet g f n x b * ∏ t : Fin n, e x (a t) (b t)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  have hH (a : Fin n → I dim) : |∏ t : Fin n, traceFrameCoordinate g e (a t) (i t) x| ≤
      Real.sqrt K ^ n := by
    rw [Finset.abs_prod]
    calc _ ≤ ∏ _t : Fin n, Real.sqrt K := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun t _ => abs_traceFrameCoordinate_le hg hx he (a t) (i t))
      _ = _ := by simp
  rw [covJet_eq_frame_components g e x he f n i]
  calc _ ≤ ∑ _a : Fin n → I dim, Real.sqrt K ^ n * jetNorm g e f n x :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
          rw [abs_mul]; exact mul_le_mul (hH a) (hF a) (abs_nonneg _) (by positivity))
    _ = _ := by simp [mul_pow, mul_assoc]

end Frame

namespace ProfileCovariant

@[expose] def profileChartJetGrowth (dim : ℕ) (A D : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => profileChartJetGrowth dim A D n+
      (A+(coordinateExpansionLength dim (n+1):ℝ)*D^(n+1)*profileChartJetGrowth dim A D n)

theorem profileChartJetGrowth_nonneg (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (n : ℕ) :
    0 ≤ profileChartJetGrowth dim A D n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [profileChartJetGrowth]; positivity

theorem profileChartJetGrowth_mono (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    Monotone (profileChartJetGrowth dim A D) :=
  monotone_nat_of_le_succ fun n => le_add_of_nonneg_right <| by
    have := profileChartJetGrowth_nonneg (dim := dim) A D hA hD n
    positivity

theorem abs_coordinatePartialJet_le_of_covariant_bounds
    (Γ : CoordinateConnectionFamily dim) (hΓ : ∀ k i j,ContDiff ℝ ∞ (Γ k i j))
    (x : ℝ × X dim) (M : ℕ) (G : ℝ) (hG : 0 ≤ G)
    (hJ : ∀ k i j,LocalSmoothJetBudget (Γ k i j) x M G)
    (f : X dim → ℝ) (hf : ContDiff ℝ ∞ f) (β A : ℝ) (hβ : 1 ≤ β) (hA : 0 ≤ A)
    (hCov : ∀ n ≤ M,1 ≤ n → ∀ I : Fin n → I dim,
      |covariantCoordinateJet Γ f x.1 n x.2 I| ≤ A*β^n)
    (n : ℕ) (hn : n ≤ M) (hpos : 1 ≤ n) (I : Fin n → I dim) :
    |coordinatePartialJet f n I x.2| ≤
      profileChartJetGrowth dim A (coordinateCoefficientGrowth M G) n*β^n := by
  set D := coordinateCoefficientGrowth M G
  have hD : 0 ≤ D := by simp only [D, coordinateCoefficientGrowth]; positivity
  induction n using Nat.strong_induction_on with
  | h n ih =>
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set L := (covariantCoordinateExpansion Γ (m + 1) I).filter (fun t => !decide (t.order = m + 1))
  set C := profileChartJetGrowth dim A D m
  have hC : 0 ≤ C := profileChartJetGrowth_nonneg A D hA hD _
  -- every lower-order term is bounded by the induction hypothesis
  have hStep : ∀ t ∈ L, |coordinateTermValue t f x| ≤ D ^ (m + 1) * (C * β ^ (m + 1)) := by
    intro t ht
    obtain ⟨hMem, hne⟩ := List.mem_filter.mp ht
    have hLt : t.order < m + 1 := lt_of_le_of_ne
      (covariantCoordinateExpansion_order_le Γ _ I t hMem) (by simpa using hne)
    have hT : |t.coeff x| ≤ D ^ (m + 1) := by
      rw [← Real.norm_eq_abs]
      exact (covariantCoordinateExpansion_coefficient_jets Γ hΓ x M G hG hJ _ 0
        (by omega) I t hMem).value_norm_le
    rw [coordinateTermValue, abs_mul]
    rcases Nat.eq_zero_or_pos t.order with hz | hz
    · rw [covariantCoordinateExpansion_zero_order_coeff Γ _ I hpos t hMem hz]
      simp only [Pi.zero_apply, abs_zero, zero_mul]
      positivity
    · exact mul_le_mul hT ((ih t.order hLt (by omega) hz t.indices).trans (mul_le_mul
        (profileChartJetGrowth_mono A D hA hD (by omega)) (pow_le_pow_right₀ hβ hLt.le)
        (by positivity) hC)) (abs_nonneg _) (by positivity)
  have hLower : |coordinateTermsValue L f x| ≤
      (coordinateExpansionLength dim (m + 1) : ℝ) * (D ^ (m + 1) * (C * β ^ (m + 1))) := by
    refine (abs_list_sum_le L hStep).trans ?_
    have hLen : (L.length : ℝ) ≤ coordinateExpansionLength dim (m + 1) := by
      exact_mod_cast (List.length_filter_le _ _).trans_eq (covariantCoordinateExpansion_length Γ _ I)
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hLen (by positivity)
  rw [eq_sub_of_add_eq (covariantCoordinateJet_eq_partial_add_lower Γ hΓ f hf _ I x).symm]
  refine (abs_sub _ _).trans ((add_le_add (hCov _ hn hpos I) hLower).trans ?_)
  rw [profileChartJetGrowth]
  nlinarith only [mul_nonneg hC (pow_nonneg (zero_le_one.trans hβ) (m + 1))]

end ProfileCovariant

end CalderonN
