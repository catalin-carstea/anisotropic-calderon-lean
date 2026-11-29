module

public import Proof.CalderonN.Chart
public import Proof.CalderonN.LocalSmoothJetBudget

import Proof.CalderonN.ChartGeometry
import Proof.CalderonN.CoordinateJets
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic

/-! # Coordinate expansion of iterated covariant derivatives

`covariantCoordinateJet Γ f lam n` is the `n`-th covariant derivative of `f` in coordinates, for
the Christoffel symbols `Γ · · · (lam, ·)`. It is a finite sum `covariantCoordinateExpansion` of
smooth coefficients times ordinary partial derivatives of order at most `n`. The only top-order
term is the ordinary derivative itself, with coefficient one, and for `n ≥ 1` there is no
zeroth-order term.

Adapted from `Calderon/ProfileCovariantJets.lean` at d6704c49. This module merges the former
`ProfileCovariant`, `ProfileChartJetExpansion` and `ProfileCoordinateCoefficientJets`. -/

@[expose] public section

set_option maxSynthPendingDepth 10
noncomputable section
open scoped ContDiff InnerProductSpace Topology
namespace CalderonN.ProfileCovariant

variable {dim : ℕ}

abbrev CoordinateConnectionFamily (dim : ℕ) := Fin dim → Fin dim → Fin dim → ℝ × (X dim) → ℝ

/-- The ordinary partial derivative `∂_{I 0} ⋯ ∂_{I (n-1)} f`. -/
def coordinatePartialJet (f : (X dim) → ℝ) (n : ℕ) (I : Fin n → Fin dim) (x : (X dim)) : ℝ :=
  iteratedFDeriv ℝ n f x (fun i => axis (I i))

lemma contDiff_coordinatePartialJet {f : X dim → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (I : Fin n → Fin dim) : ContDiff ℝ ∞ (coordinatePartialJet f n I) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => X dim) ℝ _).contDiff.comp
    (hf.iteratedFDeriv_right (by simp))

lemma abs_coordinatePartialJet_le (f : (X dim) → ℝ) (n : ℕ) (I : Fin n → Fin dim) (x : (X dim)) :
    |coordinatePartialJet f n I x| ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  simpa [coordinatePartialJet, norm_axis] using
    (iteratedFDeriv ℝ n f x).le_opNorm (fun i => axis (I i))

lemma fderiv_coordinatePartialJet_apply (f : (X dim) → ℝ) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (I : Fin n → Fin dim) (i : Fin dim) (x : (X dim)) :
    fderiv ℝ (coordinatePartialJet f n I) x (axis i) =
      coordinatePartialJet f (n + 1) (Fin.cons i I) x := by
  have hDn : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := hf.iteratedFDeriv_right (by simp)
  have h := DifferentiableAt.iteratedFDeriv_succ_apply_left' (n := n) (f := f)
    (m := fun j : Fin (n + 1) => axis ((Fin.cons i I : Fin (n + 1) → Fin dim) j))
    (hDn.differentiable (by simp) x)
  change fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (fun k => axis (I k))) x (axis i) = _
  simpa only [coordinatePartialJet, Fin.cons_zero, Fin.tail_cons, Fin.tail_def, Fin.cons_succ]
    using h.symm

/-- The derivative of a coefficient in the spatial direction `i`, at fixed parameter. -/
def baseCoefficientDerivative (a : ℝ × (X dim) → ℝ) (i : Fin dim) (z : ℝ × (X dim)) : ℝ :=
  fderiv ℝ (fun y => a (z.1, y)) z.2 (axis i)

lemma baseCoefficientDerivative_eq_total {a : ℝ × (X dim) → ℝ} (ha : ContDiff ℝ ∞ a)
    (i : Fin dim) : baseCoefficientDerivative a i = fun z => fderiv ℝ a z (0, axis i) := by
  funext z
  rw [baseCoefficientDerivative, show (fun y => a (z.1, y)) = a ∘ fun y => (z.1, y) from rfl,
    ((ha.differentiable (by simp) z).hasFDerivAt.comp z.2
      (hasFDerivAt_prodMk_right z.1 z.2)).fderiv]
  rfl

/-- Actual coordinate covariant derivatives, with one correction per covector slot. -/
def covariantCoordinateJet (Γ : (CoordinateConnectionFamily dim)) (f : (X dim) → ℝ)
    (lam : ℝ) : (n : ℕ) → (X dim) → (Fin n → Fin dim) → ℝ
  | 0, x, _ => f x
  | n + 1, x, I =>
      fderiv ℝ (fun y => covariantCoordinateJet Γ f lam n y (Fin.tail I)) x
        (axis (I 0)) -
      ∑ l : Fin n, ∑ k : Fin dim,
        Γ k (I 0) ((Fin.tail I) l) (lam, x) *
        covariantCoordinateJet Γ f lam n x (Function.update (Fin.tail I) l k)

/-- The finite expansion controls the protected covariant derivatives on
any open slice where the supplied coefficients are its Christoffel symbols. -/
theorem covJet_eq_on {U : Set (X dim)} (hU : IsOpen U) (g : (MetricField dim))
    (Γ : (CoordinateConnectionFamily dim)) (lam : ℝ)
    (hΓ : ∀ y ∈ U, ∀ k i j, Γ k i j (lam, y) = christoffel g y k i j)
    (f : (X dim) → ℝ) (n : ℕ) (idx : Fin n → I dim) :
    Set.EqOn (fun y => covJet g f n y idx) (fun y => covariantCoordinateJet Γ f lam n y idx) U := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro y hy
    change covJet g f (n + 1) y idx = covariantCoordinateJet Γ f lam (n + 1) y idx
    rw [covJet.eq_def, covariantCoordinateJet]
    change coordDeriv (idx 0) (fun x => covJet g f n x (Fin.tail idx)) y - _ =
      coordDeriv (idx 0) (fun x => covariantCoordinateJet Γ f lam n x (Fin.tail idx)) y - _
    rw [eqOn_coordDeriv hU (ih (Fin.tail idx)) (idx 0) hy]
    simp only [hΓ y hy, ih _ hy]
    rfl

/-! ### The expansion -/

/-- The term `coeff · ∂_{indices} f`. -/
structure CoordinateJetTerm (dim : ℕ) where
  coeff : ℝ × (X dim) → ℝ
  order : ℕ
  indices : Fin order → Fin dim

def coordinateTermValue (t : (CoordinateJetTerm dim)) (f : (X dim) → ℝ) (z : ℝ × (X dim)) : ℝ :=
  t.coeff z * coordinatePartialJet f t.order t.indices z.2

/-- Leibniz rule for one term. -/
def coordinateTermDerivative (i : Fin dim) (t : (CoordinateJetTerm dim)) :
    List (CoordinateJetTerm dim) :=
  [⟨baseCoefficientDerivative t.coeff i, t.order, t.indices⟩,
   ⟨t.coeff, t.order + 1, Fin.cons i t.indices⟩]

def coordinateTermMultiply (a : ℝ × (X dim) → ℝ) (t : (CoordinateJetTerm dim)) :
    (CoordinateJetTerm dim) :=
  ⟨fun z => a z * t.coeff z, t.order, t.indices⟩

def covariantCoordinateExpansion (Γ : (CoordinateConnectionFamily dim)) :
    (n : ℕ) → (Fin n → Fin dim) → List (CoordinateJetTerm dim)
  | 0, _ => [⟨fun _ => 1, 0, Fin.elim0⟩]
  | n + 1, I =>
      (covariantCoordinateExpansion Γ n (Fin.tail I)).flatMap
        (coordinateTermDerivative (I 0)) ++
      (List.ofFn (fun l : Fin n => l)).flatMap (fun l =>
        (List.ofFn (fun k : Fin dim => k)).flatMap (fun k =>
          (covariantCoordinateExpansion Γ n (Function.update (Fin.tail I) l k)).map
            (coordinateTermMultiply (fun z => -Γ k (I 0) ((Fin.tail I) l) z))))

/-- The terms of the next expansion: the two Leibniz terms of a previous term, or a previous
term multiplied by a Christoffel symbol. -/
lemma mem_covariantCoordinateExpansion_succ {Γ : CoordinateConnectionFamily dim} {n : ℕ}
    {I : Fin (n + 1) → Fin dim} {t : CoordinateJetTerm dim} :
    t ∈ covariantCoordinateExpansion Γ (n + 1) I ↔
      (∃ s ∈ covariantCoordinateExpansion Γ n (Fin.tail I),
        t = ⟨baseCoefficientDerivative s.coeff (I 0), s.order, s.indices⟩ ∨
        t = ⟨s.coeff, s.order + 1, Fin.cons (I 0) s.indices⟩) ∨
      ∃ l : Fin n, ∃ k : Fin dim,
        ∃ s ∈ covariantCoordinateExpansion Γ n (Function.update (Fin.tail I) l k),
          t = coordinateTermMultiply (fun z => -Γ k (I 0) (Fin.tail I l) z) s := by
  simp [covariantCoordinateExpansion, coordinateTermDerivative, eq_comm]

lemma mem_covariantCoordinateExpansion_zero {Γ : CoordinateConnectionFamily dim}
    {I : Fin 0 → Fin dim} {t : CoordinateJetTerm dim} :
    t ∈ covariantCoordinateExpansion Γ 0 I ↔ t = ⟨fun _ => 1, 0, Fin.elim0⟩ := by
  simp [covariantCoordinateExpansion]

lemma covariantCoordinateExpansion_coeff_smooth (Γ : (CoordinateConnectionFamily dim))
    (hΓ : ∀ k i j, ContDiff ℝ ∞ (Γ k i j)) (n : ℕ) (I : Fin n → Fin dim) :
    ∀ t ∈ covariantCoordinateExpansion Γ n I, ContDiff ℝ ∞ t.coeff := by
  induction n with
  | zero => intro t ht; rw [mem_covariantCoordinateExpansion_zero.1 ht]; exact contDiff_const
  | succ n ih =>
    intro t ht
    rcases mem_covariantCoordinateExpansion_succ.1 ht with ⟨s, hs, rfl | rfl⟩ | ⟨l, k, s, hs, rfl⟩
    · rw [baseCoefficientDerivative_eq_total (ih _ s hs)]
      exact (contDiff_infty_iff_fderiv.mp (ih _ s hs)).2.clm_apply contDiff_const
    · exact ih _ s hs
    · exact (hΓ _ _ _).neg.mul (ih _ s hs)

/-- Orders are at most `n`, and for `n ≥ 1` the zeroth-order coefficients vanish. -/
lemma covariantCoordinateExpansion_order (Γ : (CoordinateConnectionFamily dim))
    (n : ℕ) (I : Fin n → Fin dim) :
    ∀ t ∈ covariantCoordinateExpansion Γ n I,
      t.order ≤ n ∧ (1 ≤ n → t.order = 0 → t.coeff = 0) := by
  induction n with
  | zero => intro t ht; rw [mem_covariantCoordinateExpansion_zero.1 ht]; simp
  | succ n ih =>
    intro t ht
    rcases mem_covariantCoordinateExpansion_succ.1 ht with ⟨s, hs, rfl | rfl⟩ | ⟨l, k, s, hs, rfl⟩
    · refine ⟨by simpa using (ih _ s hs).1.trans n.le_succ, fun _ hz => ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [mem_covariantCoordinateExpansion_zero.1 hs]
        funext z; simp [baseCoefficientDerivative]
      · rw [(ih _ s hs).2 hn hz]
        funext z; simp [baseCoefficientDerivative]
    · exact ⟨by simpa using (ih _ s hs).1, by simp⟩
    · refine ⟨(ih _ s hs).1.trans n.le_succ, fun _ hz => funext fun z => ?_⟩
      simp [coordinateTermMultiply,
        (ih _ s hs).2 l.pos (by simpa [coordinateTermMultiply] using hz)]

lemma covariantCoordinateExpansion_order_le (Γ : (CoordinateConnectionFamily dim))
    (n : ℕ) (I : Fin n → Fin dim) :
    ∀ t ∈ covariantCoordinateExpansion Γ n I, t.order ≤ n :=
  fun t ht => (covariantCoordinateExpansion_order Γ n I t ht).1

lemma covariantCoordinateExpansion_zero_order_coeff (Γ : (CoordinateConnectionFamily dim))
    (n : ℕ) (I : Fin n → Fin dim) (hn : 1 ≤ n) :
    ∀ t ∈ covariantCoordinateExpansion Γ n I, t.order = 0 → t.coeff = 0 :=
  fun t ht => (covariantCoordinateExpansion_order Γ n I t ht).2 hn

/-- The only top-order term is the ordinary derivative, with coefficient one. -/
theorem covariantCoordinateExpansion_top (Γ : CoordinateConnectionFamily dim)
    (n : ℕ) (I : Fin n → Fin dim) :
    (covariantCoordinateExpansion Γ n I).filter (fun t => decide (t.order = n)) =
      [⟨fun _ => 1, n, I⟩] := by
  induction n with
  | zero => simp [covariantCoordinateExpansion, Subsingleton.elim I Fin.elim0]
  | succ n ih =>
    have hmul : ∀ l : Fin n, ∀ k : Fin dim,
        ((covariantCoordinateExpansion Γ n (Function.update (Fin.tail I) l k)).map
          (coordinateTermMultiply (fun z => -Γ k (I 0) ((Fin.tail I) l) z))).filter
            (fun t => decide (t.order = n + 1)) = [] := fun l k => by
      simp only [List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff, Function.comp_apply]
      intro t ht
      have := covariantCoordinateExpansion_order_le Γ n _ t ht
      simp [coordinateTermMultiply]
      omega
    have hder : ∀ L : List (CoordinateJetTerm dim), (∀ t ∈ L, t.order ≤ n) →
        (L.flatMap (coordinateTermDerivative (I 0))).filter (fun t => decide (t.order = n + 1)) =
          (L.filter (fun t => decide (t.order = n))).map
            (fun t => ⟨t.coeff, t.order + 1, Fin.cons (I 0) t.indices⟩) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons t L ihL =>
        have h1 := hL t (by simp)
        rw [List.flatMap_cons, List.filter_append, ihL (fun s hs => hL s (by simp [hs]))]
        by_cases ht : t.order = n <;>
          simp [coordinateTermDerivative, ht, show t.order ≠ n + 1 by omega]
    rw [covariantCoordinateExpansion, List.filter_append, hder _
      (covariantCoordinateExpansion_order_le Γ n _), ih, List.filter_flatMap]
    simp [List.filter_flatMap, hmul, Fin.cons_self_tail]

/-! ### Values of term lists -/

def coordinateTermsValue (ts : List (CoordinateJetTerm dim)) (f : (X dim) → ℝ)
    (z : ℝ × (X dim)) : ℝ :=
  (ts.map (fun t => coordinateTermValue t f z)).sum

@[simp] lemma coordinateTermsValue_nil (f : X dim → ℝ) (z : ℝ × X dim) :
    coordinateTermsValue [] f z = 0 := rfl

@[simp] lemma coordinateTermsValue_cons (t : CoordinateJetTerm dim) (ts : List (CoordinateJetTerm dim))
    (f : X dim → ℝ) (z : ℝ × X dim) :
    coordinateTermsValue (t :: ts) f z = coordinateTermValue t f z + coordinateTermsValue ts f z :=
  List.sum_cons

@[simp] lemma coordinateTermsValue_append (as bs : List (CoordinateJetTerm dim)) (f : (X dim) → ℝ)
    (z : ℝ × (X dim)) : coordinateTermsValue (as ++ bs) f z =
      coordinateTermsValue as f z + coordinateTermsValue bs f z := by
  simp [coordinateTermsValue]

lemma coordinateTermsValue_flatMap {ι : Type*} (xs : List ι)
    (F : ι → List (CoordinateJetTerm dim)) (f : (X dim) → ℝ) (z : ℝ × (X dim)) :
    coordinateTermsValue (xs.flatMap F) f z =
      (xs.map (fun i => coordinateTermsValue (F i) f z)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

lemma coordinateTermsValue_multiply (a : ℝ × (X dim) → ℝ) (ts : List (CoordinateJetTerm dim))
    (f : (X dim) → ℝ) (z : ℝ × (X dim)) :
    coordinateTermsValue (ts.map (coordinateTermMultiply a)) f z =
      a z * coordinateTermsValue ts f z := by
  simp only [coordinateTermsValue, List.map_map, Function.comp_def,
    coordinateTermValue, coordinateTermMultiply, mul_assoc, List.sum_map_mul_left]

/-- Splitting a term list along a predicate. -/
lemma coordinateTermsValue_filter_add (L : List (CoordinateJetTerm dim))
    (f : X dim → ℝ) (x : ℝ × X dim) (p : CoordinateJetTerm dim → Bool) :
    coordinateTermsValue (L.filter p) f x + coordinateTermsValue (L.filter (fun t => !p t)) f x =
      coordinateTermsValue L f x := by
  induction L with
  | nil => simp
  | cons t L ih => cases h : p t <;> simp [h, ← ih] <;> ring

private lemma contDiff_slice {t : CoordinateJetTerm dim} (ht : ContDiff ℝ ∞ t.coeff)
    {f : X dim → ℝ} (hf : ContDiff ℝ ∞ f) (lam : ℝ) :
    ContDiff ℝ ∞ (fun y => coordinateTermValue t f (lam, y)) :=
  (ht.comp (contDiff_const.prodMk contDiff_id)).mul (contDiff_coordinatePartialJet hf _ _)

private lemma contDiff_termsValue_slice {ts : List (CoordinateJetTerm dim)}
    (hcoeff : ∀ t ∈ ts, ContDiff ℝ ∞ t.coeff) {f : X dim → ℝ} (hf : ContDiff ℝ ∞ f) (lam : ℝ) :
    ContDiff ℝ ∞ (fun y => coordinateTermsValue ts f (lam, y)) := by
  induction ts with
  | nil => exact contDiff_const
  | cons t ts ih =>
    simpa using (contDiff_slice (hcoeff t (by simp)) hf lam).add
      (ih fun s hs => hcoeff s (by simp [hs]))

lemma fderiv_coordinateTermsValue_slice_apply (ts : List (CoordinateJetTerm dim))
    (hcoeff : ∀ t ∈ ts, ContDiff ℝ ∞ t.coeff)
    (f : (X dim) → ℝ) (hf : ContDiff ℝ ∞ f) (lam : ℝ) (x : (X dim)) (i : Fin dim) :
    fderiv ℝ (fun y => coordinateTermsValue ts f (lam, y)) x (axis i) =
      coordinateTermsValue (ts.flatMap (coordinateTermDerivative i)) f (lam, x) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht := hcoeff t (by simp)
    have hts : ∀ s ∈ ts, ContDiff ℝ ∞ s.coeff := fun s hs => hcoeff s (by simp [hs])
    simp only [coordinateTermsValue_cons]
    rw [fderiv_fun_add ((contDiff_slice ht hf lam).differentiable (by simp) x)
      ((contDiff_termsValue_slice hts hf lam).differentiable (by simp) x), add_apply, ih hts,
      List.flatMap_cons, coordinateTermsValue_append,
      show (fun y => coordinateTermValue t f (lam, y)) =
        fun y => t.coeff (lam, y) * coordinatePartialJet f t.order t.indices y from rfl,
      fderiv_fun_mul (c := fun y => t.coeff (lam, y))
        ((ht.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x)
        ((contDiff_coordinatePartialJet hf _ _).differentiable (by simp) x)]
    simp [coordinateTermDerivative, coordinateTermValue, baseCoefficientDerivative,
      fderiv_coordinatePartialJet_apply f hf]
    ring

theorem covariantCoordinateJet_eq_expansion (Γ : (CoordinateConnectionFamily dim))
    (hΓ : ∀ k i j, ContDiff ℝ ∞ (Γ k i j)) (f : (X dim) → ℝ) (hf : ContDiff ℝ ∞ f)
    (lam : ℝ) (n : ℕ) (I : Fin n → Fin dim) (x : (X dim)) :
    covariantCoordinateJet Γ f lam n x I =
      coordinateTermsValue (covariantCoordinateExpansion Γ n I) f (lam, x) := by
  induction n generalizing x with
  | zero => simp [covariantCoordinateJet, covariantCoordinateExpansion,
      coordinateTermValue, coordinatePartialJet]
  | succ n ih =>
    rw [covariantCoordinateJet, funext fun y => ih (Fin.tail I) y,
      fderiv_coordinateTermsValue_slice_apply _
        (covariantCoordinateExpansion_coeff_smooth Γ hΓ _ _) f hf, covariantCoordinateExpansion]
    simp only [coordinateTermsValue_append, coordinateTermsValue_flatMap, List.map_ofFn,
      Function.comp_def, List.sum_ofFn, coordinateTermsValue_multiply, ih, neg_mul,
      Finset.sum_neg_distrib]
    ring

theorem covariantCoordinateJet_eq_partial_add_lower (Γ : CoordinateConnectionFamily dim)
    (hΓ : ∀ k i j, ContDiff ℝ ∞ (Γ k i j)) (f : X dim → ℝ) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (I : Fin n → Fin dim) (x : ℝ × X dim) :
    covariantCoordinateJet Γ f x.1 n x.2 I =
      coordinatePartialJet f n I x.2 +
      coordinateTermsValue ((covariantCoordinateExpansion Γ n I).filter
        (fun t => !decide (t.order = n))) f x := by
  rw [covariantCoordinateJet_eq_expansion Γ hΓ f hf, ← coordinateTermsValue_filter_add _ f x
    (fun t => decide (t.order = n)), covariantCoordinateExpansion_top]
  simp [coordinateTermValue]

/-! ### Bounds -/

lemma abs_list_sum_le {ι : Type*} (L : List ι) {u c : ι → ℝ} (h : ∀ t ∈ L, |u t| ≤ c t) :
    |(L.map u).sum| ≤ (L.map c).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simpa using (abs_add_le _ _).trans
      (add_le_add (h t (by simp)) (ih fun s hs => h s (by simp [hs])))

/-- Covariant jets of order `n ≥ 1` are bounded by ordinary jets of orders `1, …, n`, uniformly for
parameters in `[0, 1]` and points of a compact set. -/
theorem exists_covariantCoordinateJet_compact_bound (Γ : (CoordinateConnectionFamily dim))
    (hΓ : ∀ k i j, ContDiff ℝ ∞ (Γ k i j)) (n : ℕ) (hn : 1 ≤ n) (K : Set (X dim)) (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K,
      ∀ I : Fin n → Fin dim, ∀ f : (X dim) → ℝ, ContDiff ℝ ∞ f →
      ∀ beta B J : ℝ, 0 ≤ beta → 1 ≤ B → 1 ≤ B * beta → 0 ≤ J →
      (∀ k : ℕ, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k f x‖ ≤ J * beta ^ k) →
      |covariantCoordinateJet Γ f lam n x I| ≤ A * J * B ^ n * beta ^ n := by
  -- `S z` bounds the sum of the absolute coefficients of every expansion of order `n`.
  let S : ℝ × X dim → ℝ := fun z => ∑ I : Fin n → Fin dim,
    ((covariantCoordinateExpansion Γ n I).map fun t => |t.coeff z|).sum
  have hS : Continuous S := continuous_finsetSum _ fun I _ => continuous_list_sum _ fun t ht =>
    (covariantCoordinateExpansion_coeff_smooth Γ hΓ n I t ht).continuous.abs
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hS.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun lam hlam x hx I f hf beta B J hbeta hB hBa hJ hjets => ?_⟩
  set L := covariantCoordinateExpansion Γ n I
  have hpow : 0 ≤ J * (B * beta) ^ n := mul_nonneg hJ (pow_nonneg (by nlinarith) n)
  have hterm : ∀ t ∈ L, |coordinateTermValue t f (lam, x)| ≤ |t.coeff (lam, x)| * (J * (B * beta) ^ n) := by
    intro t ht
    obtain ⟨hord, hzero⟩ := covariantCoordinateExpansion_order Γ n I t ht
    rcases Nat.eq_zero_or_pos t.order with hz | hz
    · simp [coordinateTermValue, hzero hn hz]
    rw [coordinateTermValue, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_coordinatePartialJet_le f _ _ x).trans
      ((hjets _ hz hord).trans (mul_le_mul_of_nonneg_left ?_ hJ))) (abs_nonneg _)
    exact (pow_le_pow_left₀ hbeta (by nlinarith) _).trans (pow_le_pow_right₀ hBa hord)
  have hsum : (L.map fun t => |t.coeff (lam, x)|).sum ≤ max C 0 :=
    (Finset.single_le_sum (f := fun I => ((covariantCoordinateExpansion Γ n I).map
        fun t => |t.coeff (lam, x)|).sum) (fun _ _ => List.sum_nonneg (by simp)) (Finset.mem_univ I)).trans
      (((le_abs_self _).trans (hC _ ⟨hlam, hx⟩)).trans (le_max_left _ _))
  rw [covariantCoordinateJet_eq_expansion Γ hΓ f hf]
  calc |coordinateTermsValue L f (lam, x)|
      ≤ (L.map fun t => |t.coeff (lam, x)| * (J * (B * beta) ^ n)).sum := abs_list_sum_le L hterm
    _ = (L.map fun t => |t.coeff (lam, x)|).sum * (J * (B * beta) ^ n) := List.sum_map_mul_right ..
    _ ≤ max C 0 * (J * (B * beta) ^ n) := mul_le_mul_of_nonneg_right hsum hpow
    _ = max C 0 * J * B ^ n * beta ^ n := by ring

/-! ### Uniform finite jets of the coefficients -/

private theorem baseCoefficientDerivative_jet_budget {f : ℝ × X dim → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : ℝ × X dim} (i : I dim) {n : ℕ} {B : ℝ} (hJ : LocalSmoothJetBudget f x (n+1) B) :
    LocalSmoothJetBudget (baseCoefficientDerivative f i) x n B := by
  let L := ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),axis i)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    simpa [L, Prod.norm_def, norm_axis] using A.le_opNorm ((0:ℝ),axis i)
  rw [baseCoefficientDerivative_eq_total hf]
  exact (hJ.fderiv.linear_postcomp L).enlarge
    ((mul_le_mul_of_nonneg_right hL hJ.nonneg).trans_eq (one_mul _))

def coordinateCoefficientGrowth (m : ℕ) (C : ℝ) : ℝ :=
  1+(2:ℝ)^m*‖ContinuousLinearMap.mul ℝ ℝ‖*C

theorem covariantCoordinateExpansion_coefficient_jets
    (Γ : CoordinateConnectionFamily dim) (hΓ : ∀ k i j,ContDiff ℝ ∞ (Γ k i j))
    (x : ℝ × X dim) (M : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hJ : ∀ k i j,LocalSmoothJetBudget (Γ k i j) x M C)
    (n N : ℕ) (hN : N+n ≤ M) (I : Fin n → I dim) :
    ∀ t ∈ covariantCoordinateExpansion Γ n I,
      LocalSmoothJetBudget t.coeff x N ((coordinateCoefficientGrowth M C)^n) := by
  set D := coordinateCoefficientGrowth M C
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  induction n generalizing N with
  | zero =>
    intro t ht
    rw [mem_covariantCoordinateExpansion_zero.1 ht]
    simpa using LocalSmoothJetBudget.const (x := x) (N := N) (1 : ℝ)
  | succ n ih =>
    intro t ht
    have hpow := pow_le_pow_right₀ hD n.le_succ
    rcases mem_covariantCoordinateExpansion_succ.1 ht with ⟨s, hs, rfl | rfl⟩ | ⟨l, k, s, hs, rfl⟩
    · exact (baseCoefficientDerivative_jet_budget
        (covariantCoordinateExpansion_coeff_smooth Γ hΓ n _ s hs) (I 0)
        (ih (N + 1) (by omega) _ s hs)).enlarge hpow
    · exact (ih N (by omega) _ s hs).enlarge hpow
    · -- multiplication by a Christoffel symbol costs one factor `D`
      let G := Γ k (I 0) (Fin.tail I l)
      have hG : LocalSmoothJetBudget (fun z => -G z) x N C := by
        refine ⟨(hJ k _ _).smooth.neg, fun j hj => ?_⟩
        change ‖iteratedFDeriv ℝ j (-G) x‖ ≤ C
        rw [iteratedFDeriv_neg_apply, norm_neg]
        exact (hJ k _ _).bound j (by omega)
      change LocalSmoothJetBudget (fun z => -G z * s.coeff z) x N (D ^ (n + 1))
      refine (hG.bilinear (ih N (by omega) _ s hs) (ContinuousLinearMap.mul ℝ ℝ)).enlarge ?_
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (by omega)) (norm_nonneg _)) hC).trans
          (le_add_of_nonneg_left zero_le_one)) (by positivity)

def coordinateExpansionLength (dim : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (2+n*dim)*coordinateExpansionLength dim n

theorem covariantCoordinateExpansion_length (Γ : CoordinateConnectionFamily dim)
    (n : ℕ) (I : Fin n → I dim) :
    (covariantCoordinateExpansion Γ n I).length = coordinateExpansionLength dim n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [covariantCoordinateExpansion, coordinateTermDerivative, List.length_flatMap, ih,
      coordinateExpansionLength, Function.comp_def]
    ring

end CalderonN.ProfileCovariant
