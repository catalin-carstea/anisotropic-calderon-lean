module

public import Proof.CalderonN.StrictCarlemanEstimate
public import Proof.CalderonN.CarlemanWeight
import Proof.CalderonN.CompactBounds
import Mathlib.Tactic

/-! Adapted from `Calderon/MixedKernelConstruction/MixedKernelConstructionC3SupportV015.lean`
at d6704c49395a38eb07e0249afeb8ea83d67971cc. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace CalderonN.Carleman.Strict

variable {d : ℕ} [NeZero d]

section StrictMargins

/-- Sup-norm to Euclidean sum of squares on `Fin d → ℝ`. -/
theorem sum_sq_le_card_add_one_norm_sq (ξ : Fin d → ℝ) : ∑ i, ξ i ^ 2 ≤ ((d : ℝ) + 1) * ‖ξ‖ ^ 2 := by
  have h : ∀ i, ξ i ^ 2 ≤ ‖ξ‖ ^ 2 := by
    intro i
    have h1 : ‖ξ i‖ ≤ ‖ξ‖ := norm_le_pi_norm ξ i
    rw [Real.norm_eq_abs] at h1
    calc ξ i ^ 2 = |ξ i| ^ 2 := (sq_abs _).symm
      _ ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc
    _ ≤ ∑ _i : Fin d, ‖ξ‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = (d : ℝ) * ‖ξ‖ ^ 2 := by simp
    _ ≤ _ := by gcongr; linarith

/-- A compact family of quadratic forms positive on the given kernels has a uniform rank-one bound. -/
theorem uniform_rank_one_coercivity_on_compact_parameter_space
    {dim : ℕ} [NeZero dim] {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K)
    (Q ℓ : X → (Fin dim → ℝ) → ℝ)
    (hQc : Continuous (fun p : X × (Fin dim → ℝ) => Q p.1 p.2))
    (hℓc : Continuous (fun p : X × (Fin dim → ℝ) => ℓ p.1 p.2))
    (hQh : ∀ x (c : ℝ) ξ, Q x (c • ξ) = c ^ 2 * Q x ξ)
    (hℓh : ∀ x (c : ℝ) ξ, ℓ x (c • ξ) = c * ℓ x ξ)
    (hpos : ∀ x ∈ K, ∀ ξ, ξ ≠ 0 → ℓ x ξ = 0 → 0 < Q x ξ) :
    ∃ D α : ℝ, 0 ≤ D ∧ 0 < α ∧ ∀ x ∈ K, ∀ ξ : Fin dim → ℝ,
      α * ∑ i, ξ i ^ 2 ≤ Q x ξ + D * ℓ x ξ ^ 2 := by
  set S : Set (Fin dim → ℝ) := Metric.sphere 0 1 with hSdef
  set T : Set (X × (Fin dim → ℝ)) := K ×ˢ S with hTdef
  have hT : IsCompact T := hK.prod (isCompact_sphere 0 1)
  set F : ℕ → X × (Fin dim → ℝ) → ℝ := fun n p => Q p.1 p.2 + (n : ℝ) * ℓ p.1 p.2 ^ 2 with hF
  have hFc : ∀ n, Continuous (F n) := fun n => hQc.add (continuous_const.mul (hℓc.pow 2))
  set C : ℕ → Set (X × (Fin dim → ℝ)) := fun n => T ∩ F n ⁻¹' Set.Iic 0 with hC
  have hCcl : ∀ n, IsClosed (C n) := fun n =>
    hT.isClosed.inter (isClosed_Iic.preimage (hFc n))
  have hCc : ∀ n, IsCompact (C n) := fun n => hT.of_isClosed_subset (hCcl n) Set.inter_subset_left
  have hmono : ∀ n n', n ≤ n' → C n' ⊆ C n := by
    intro n n' hnn p hp
    refine ⟨hp.1, ?_⟩
    have h1 : F n' p ≤ 0 := hp.2
    have h2 : F n p ≤ F n' p := by
      simp only [hF]
      have : (n : ℝ) ≤ n' := by exact_mod_cast hnn
      nlinarith [sq_nonneg (ℓ p.1 p.2)]
    exact le_trans h2 h1
  have hempty : ∃ n, C n = ∅ := by
    by_contra hne
    push Not at hne
    have hdir : Directed (· ⊇ ·) C := fun n n' =>
      ⟨max n n', hmono n _ (le_max_left _ _), hmono n' _ (le_max_right _ _)⟩
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir
      (fun n => hne n) hCc hCcl
    rw [Set.mem_iInter] at hp
    have hpT : p ∈ T := (hp 0).1
    have hle : ∀ n : ℕ, Q p.1 p.2 + (n : ℝ) * ℓ p.1 p.2 ^ 2 ≤ 0 := fun n => (hp n).2
    have hℓ0 : ℓ p.1 p.2 = 0 := by
      by_contra hℓ
      have hsq : 0 < ℓ p.1 p.2 ^ 2 := by positivity
      obtain ⟨n, hn⟩ := exists_nat_gt (-Q p.1 p.2 / ℓ p.1 p.2 ^ 2)
      have h1 := hle n
      rw [div_lt_iff₀ hsq] at hn
      linarith
    have hξ : p.2 ≠ 0 := by aesop
    have hQ := hpos p.1 hpT.1 p.2 hξ hℓ0
    have h0 := hle 0
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    linarith
  obtain ⟨n, hn⟩ := hempty
  have hFpos : ∀ p ∈ T, 0 < F n p := by
    intro p hp
    by_contra h
    push Not at h
    have : p ∈ C n := ⟨hp, h⟩
    rw [hn] at this
    exact this
  obtain ⟨γ, hγ, hmin⟩ := exists_pos_lower_of_compact hT (hFc n).continuousOn hFpos
  have hα3 : 0 < γ / ((dim : ℝ) + 1) := div_pos hγ (by positivity)
  refine ⟨n, γ / ((dim : ℝ) + 1), Nat.cast_nonneg n, hα3, ?_⟩
  intro x hx ξ
  have hQ0 : Q x 0 = 0 := by
    have := hQh x 0 0
    rw [smul_zero] at this
    rw [this]; ring
  have hℓ0 : ℓ x 0 = 0 := by
    have := hℓh x 0 0
    rw [smul_zero] at this
    rw [this]; ring
  by_cases hξ : ξ = 0
  · subst hξ
    simp [hQ0, hℓ0]
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set η : Fin dim → ℝ := ‖ξ‖⁻¹ • ξ with hη
  have hηS : (x, η) ∈ T := by
    refine ⟨hx, ?_⟩
    show η ∈ Metric.sphere (0 : Fin dim → ℝ) 1
    rw [mem_sphere_zero_iff_norm, hη, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hmin' : γ ≤ F n (x, η) := hmin _ hηS
  have hξη : ξ = ‖ξ‖ • η := by
    rw [hη, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hFξ : Q x ξ + (n : ℝ) * ℓ x ξ ^ 2 = ‖ξ‖ ^ 2 * F n (x, η) := by
    conv_lhs => rw [hξη, hQh, hℓh]
    simp only [hF]
    ring
  have h3 := sum_sq_le_card_add_one_norm_sq ξ
  have hfin : γ / ((dim : ℝ) + 1) * ∑ i, ξ i ^ 2 ≤ γ * ‖ξ‖ ^ 2 := by
    calc
      _ ≤ (γ / ((dim : ℝ) + 1)) * (((dim : ℝ) + 1) * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hα3.le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have hfin2 : γ * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 * F n (x, η) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hmin' (sq_nonneg _)
  rw [hFξ]
  linarith

variable {a : Fin d → Fin d → (CalderonN.X d) → ℝ}

theorem Mgrad_smul (W : Fin d → (CalderonN.X d) → ℝ) (x : CalderonN.X d)
    (c : ℝ) (ξ : Fin d → ℝ) :
    Mgrad a W x (c • ξ) = c ^ 2 * Mgrad a W x ξ := by
  have h₁ : (∑ i, ∑ j, ∑ k, a i k x * (c * ξ k) * pd i (W j) x * (c * ξ j)) =
      c ^ 2 * ∑ i, ∑ j, ∑ k, a i k x * ξ k * pd i (W j) x * ξ j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have h₂ : (∑ j, W j x * ∑ i, ∑ k, pd j (a i k) x * (c * ξ i) * (c * ξ k)) =
      c ^ 2 * ∑ j, W j x * ∑ i, ∑ k, pd j (a i k) x * ξ i * ξ k := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => by ring
  simp only [Mgrad, Pi.smul_apply, smul_eq_mul, h₁, h₂]
  ring

theorem quad_smul (x : CalderonN.X d) (c : ℝ) (ξ : Fin d → ℝ) :
    quad a x (c • ξ) = c ^ 2 * quad a x ξ := by
  simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem lin_smul (W : Fin d → (CalderonN.X d) → ℝ)
    (x : CalderonN.X d) (c : ℝ) (ξ : Fin d → ℝ) :
    ∑ j, W j x * (c • ξ) j = c * ∑ j, W j x * ξ j := by
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_sq_pos_of_ne_zero {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) : 0 < ∑ i, ξ i ^ 2 := by
  by_contra hle
  push_neg at hle
  apply hξ
  funext i
  have hi : ξ i ^ 2 ≤ 0 := by
    have := Finset.single_le_sum (f := fun i => ξ i ^ 2) (fun j _ => sq_nonneg (ξ j))
      (Finset.mem_univ i)
    linarith
  exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm hi (sq_nonneg _))

/-- A signed shift gives positive tangential and normal margins at the strict point. -/
theorem exists_carleman_shift_at_point
    (a : Fin d → Fin d → CalderonN.X d → ℝ) {ϑ : CalderonN.X d → ℝ} (p : CalderonN.X d)
    (hN : 0 < phaseNorm a ϑ p)
    (hstrict : ∀ ξ : Fin d → ℝ, ξ ≠ 0 → ∑ j, phaseField a ϑ j p * ξ j = 0 →
      0 < Mgrad a (phaseField a ϑ) p ξ +
        4 * ((∑ j, phaseField a ϑ j p * pd j (phaseNorm a ϑ) p) / (2 * phaseNorm a ϑ p)) *
          quad a p ξ) :
    ∃ m : ℝ,
      (∀ xi : Fin d → ℝ, xi ≠ 0 → ∑ j, phaseField a ϑ j p*xi j=0 →
        0 < Mgrad a (phaseField a ϑ) p xi+4*m*quad a p xi) ∧
      0 < 2*∑ j,phaseField a ϑ j p*pd j (phaseNorm a ϑ) p-4*m*phaseNorm a ϑ p := by
  set W := phaseField a ϑ with hWdef
  set N := phaseNorm a ϑ with hNdef
  set h : ℝ := (∑ j, W j p * pd j N p) / (2 * N p) with hhdef
  set Sg : Set (Fin d → ℝ) := Metric.sphere 0 1 ∩ {ξ | ∑ j, W j p * ξ j = 0} with hSg
  have hSgc : IsCompact Sg := (isCompact_sphere 0 1).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hfc : Continuous (fun ξ : Fin d → ℝ => Mgrad a W p ξ + 4 * h * quad a p ξ) := by
    simp only [Mgrad, quad]; fun_prop
  have hqc : Continuous (fun ξ : Fin d → ℝ => quad a p ξ) := by
    simp only [quad]; fun_prop
  obtain ⟨μ, hμ, hμf⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ ξ ∈ Sg, μ ≤ Mgrad a W p ξ + 4 * h * quad a p ξ := by
    rcases Sg.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, by simp [h0]⟩
    obtain ⟨ξ0, hξ0, hmin⟩ := hSgc.exists_isMinOn hne hfc.continuousOn
    refine ⟨_, hstrict ξ0 ?_ hξ0.2, fun ξ hξ => hmin hξ⟩
    intro h0
    have h1 : ‖ξ0‖ = 1 := mem_sphere_zero_iff_norm.mp hξ0.1
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨B, hB⟩ := hSgc.exists_bound_of_continuousOn hqc.continuousOn
  set Λ : ℝ := max B 1 with hΛ
  have hΛpos : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΛne : Λ ≠ 0 := hΛpos.ne'
  have hc0 : 0 < μ / (2 * Λ) := div_pos hμ (mul_pos two_pos hΛpos)
  set m : ℝ := h - μ / (8 * Λ) with hm

  have htanp : ∀ ξ : Fin d → ℝ, ξ ≠ 0 → ∑ j, W j p * ξ j = 0 →
      0 < Mgrad a W p ξ + 4 * m * quad a p ξ := by
    intro ξ hξ hker
    have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    set η : Fin d → ℝ := ‖ξ‖⁻¹ • ξ with hη
    have hηS : η ∈ Sg := by
      refine ⟨?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, hη, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
      · show ∑ j, W j p * η j = 0
        rw [hη, lin_smul, hker, mul_zero]
    have h1 := hμf η hηS
    have h2 : quad a p η ≤ Λ := by
      have := hB η hηS
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    have hη' : 0 < Mgrad a W p η + 4 * m * quad a p η := by
      have e : Mgrad a W p η + 4 * m * quad a p η =
          (Mgrad a W p η + 4 * h * quad a p η) - μ / (2 * Λ) * quad a p η := by
        rw [hm]; ring
      have h3 : μ / (2 * Λ) * quad a p η ≤ μ / (2 * Λ) * Λ :=
        mul_le_mul_of_nonneg_left h2 hc0.le
      have h4 : μ / (2 * Λ) * Λ = μ / 2 := by
        rw [div_mul_eq_mul_div]; exact mul_div_mul_right μ 2 hΛne
      rw [e]; linarith
    have hξη : ξ = ‖ξ‖ • η := by rw [hη, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hξη, Mgrad_smul, quad_smul]
    have : 0 < ‖ξ‖ ^ 2 := by positivity
    nlinarith

  have hZp : 0 < 2 * ∑ j, W j p * pd j N p - 4 * m * N p := by
    have e : 2 * ∑ j, W j p * pd j N p - 4 * m * N p = μ / (2 * Λ) * N p := by
      have hNne : N p ≠ 0 := hN.ne'
      have hsN : (∑ j, W j p * pd j N p) / (2 * N p) * N p = (∑ j, W j p * pd j N p) / 2 := by
        rw [div_mul_eq_mul_div]; exact mul_div_mul_right _ 2 hNne
      rw [hm, hhdef]
      linear_combination (-4) * hsN
    rw [e]; exact mul_pos hc0 hN

  exact ⟨m, htanp, hZp⟩

/-- J3.a: the phase field of a scalar-rescaled coefficient. -/
theorem phaseField_smul_coeff {ρ ϑ : (CalderonN.X d) → ℝ} (j : Fin d) (y : (CalderonN.X d)) :
    phaseField (fun i k z => ρ z * a i k z) ϑ j y = ρ y * phaseField a ϑ j y := by
  simp only [phaseField, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- J3.a: the phase norm of a scalar-rescaled coefficient. -/
theorem phaseNorm_smul_coeff {ρ ϑ : (CalderonN.X d) → ℝ} (y : (CalderonN.X d)) :
    phaseNorm (fun i k z => ρ z * a i k z) ϑ y = ρ y * phaseNorm a ϑ y := by
  simp only [phaseNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- J3.a: the quadratic form of a scalar-rescaled coefficient. -/
theorem quad_smul_coeff {ρ : (CalderonN.X d) → ℝ} (x : (CalderonN.X d)) (ξ : Fin d → ℝ) :
    quad (fun i k z => ρ z * a i k z) x ξ = ρ x * quad a x ξ := by
  simp only [quad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- J3.b: exact `Mgrad` rescaling for `a' = ρa`, `W' = ρW` (any smooth `W`). -/
theorem Mgrad_smul_coeff {ρ : (CalderonN.X d) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    {W : Fin d → (CalderonN.X d) → ℝ} (hW : ∀ j, ContDiff ℝ ∞ (W j)) (x : (CalderonN.X d)) (ξ : Fin d → ℝ) :
    Mgrad (fun i k z => ρ z * a i k z) (fun j y => ρ y * W j y) x ξ =
      ρ x ^ 2 * Mgrad a W x ξ +
      4 * ρ x * (∑ i, ∑ l, a i l x * ξ l * pd i ρ x) * (∑ j, W j x * ξ j) -
      2 * ρ x * (∑ j, W j x * pd j ρ x) * quad a x ξ := by
  have h1 : ∀ i j, pd i (fun y => ρ y * W j y) x = pd i ρ x * W j x + ρ x * pd i (W j) x :=
    fun i j => pd_mul hρ (hW j) x
  have h2 : ∀ j i k, pd j (fun z => ρ z * a i k z) x =
      pd j ρ x * a i k x + ρ x * pd j (a i k) x :=
    fun j i k => pd_mul hρ (ha i k) x
  let U := ∑ i, ∑ j, ∑ l, a i l x * ξ l * pd i (W j) x * ξ j
  let V := ∑ j, W j x * ∑ i, ∑ k, pd j (a i k) x * ξ i * ξ k
  let A := ∑ i, ∑ l, a i l x * ξ l * pd i ρ x
  let B := ∑ j, W j x * ξ j
  let C := ∑ j, W j x * pd j ρ x
  have hA (i : Fin d) :
      (∑ j, ∑ l, ρ x * a i l x * ξ l * (pd i ρ x * W j x) * ξ j) =
        ρ x * ((∑ l, a i l x * ξ l * pd i ρ x) * B) := by
    simp only [B, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hU : (∑ i, ∑ j, ∑ l, ρ x * a i l x * ξ l * (pd i ρ x * W j x + ρ x * pd i (W j) x) * ξ j) =
      ρ x * A * B + ρ x ^ 2 * U := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    have hA' : (∑ i, ∑ j, ∑ l, ρ x * a i l x * ξ l * (pd i ρ x * W j x) * ξ j) =
        ρ x * A * B := by
      simp_rw [hA, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [A, mul_assoc, Finset.sum_mul]
    rw [hA']
    congr 1
    simp only [U, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have hV : (∑ j, (ρ x * W j x) * ∑ i, ∑ k,
      (pd j ρ x * a i k x + ρ x * pd j (a i k) x) * ξ i * ξ k) =
      ρ x * C * quad a x ξ + ρ x ^ 2 * V := by
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
    congr 1
    · calc
        _ = ∑ j, (ρ x * (W j x * pd j ρ x)) * quad a x ξ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [quad, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by
          simp only [C, Finset.sum_mul, Finset.mul_sum]
    · simp only [V, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by ring
  simp only [Mgrad, h1, h2, hU,hV]
  change 4 * (ρ x * A * B + ρ x ^ 2 * U) - 2 * (ρ x * C * quad a x ξ + ρ x ^ 2 * V) =
    ρ x ^ 2 * (4 * U - 2 * V) + 4 * ρ x * A * B - 2 * ρ x * C * quad a x ξ
  ring

/-- J3.d: the T9 point criterion transports EXACTLY from `a` to `b = ρa` for a smooth `ρ` with
`ρ(p) > 0` (the `∓2ρ(W·∇ρ)Q` terms cancel; the mixed term dies on the kernel). Phase unchanged,
no sign condition on `h` or `∇ρ`. -/
theorem point_strictness_smul {b a : Fin d → Fin d → (CalderonN.X d) → ℝ} {ρ ϑ : (CalderonN.X d) → ℝ}
    (hb : ∀ i k z, b i k z = ρ z * a i k z) (hρ : ContDiff ℝ ∞ ρ)
    (ha : ∀ i k, ContDiff ℝ ∞ (a i k)) (hϑ : ContDiff ℝ ∞ ϑ) (p : (CalderonN.X d)) (hρp : 0 < ρ p)
    (hN : 0 < phaseNorm a ϑ p)
    (hstrict : ∀ ξ : Fin d → ℝ, ξ ≠ 0 → ∑ j, phaseField a ϑ j p * ξ j = 0 →
      0 < Mgrad a (phaseField a ϑ) p ξ +
        4 * ((∑ j, phaseField a ϑ j p * pd j (phaseNorm a ϑ) p) / (2 * phaseNorm a ϑ p)) *
          quad a p ξ) :
    0 < phaseNorm b ϑ p ∧
    ∀ ξ : Fin d → ℝ, ξ ≠ 0 → ∑ j, phaseField b ϑ j p * ξ j = 0 →
      0 < Mgrad b (phaseField b ϑ) p ξ +
        4 * ((∑ j, phaseField b ϑ j p * pd j (phaseNorm b ϑ) p) / (2 * phaseNorm b ϑ p)) *
          quad b p ξ := by
  have hb' : b = fun i k z => ρ z * a i k z :=
    funext fun i => funext fun k => funext fun z => hb i k z
  subst hb'
  have hW : ∀ j, ContDiff ℝ ∞ (phaseField a ϑ j) := contDiff_phaseField ha hϑ
  have hNs : ContDiff ℝ ∞ (phaseNorm a ϑ) := contDiff_phaseNorm ha hϑ
  have hF : phaseField (fun i k z => ρ z * a i k z) ϑ = fun j y => ρ y * phaseField a ϑ j y :=
    funext fun j => funext fun y => phaseField_smul_coeff j y
  have hNN : phaseNorm (fun i k z => ρ z * a i k z) ϑ = fun y => ρ y * phaseNorm a ϑ y :=
    funext fun y => phaseNorm_smul_coeff y
  simp only [hF, hNN]
  refine ⟨mul_pos hρp hN, fun ξ hξ hker => ?_⟩
  have hker0 : ∑ j, phaseField a ϑ j p * ξ j = 0 := by
    have e : ∑ j, ρ p * phaseField a ϑ j p * ξ j = ρ p * ∑ j, phaseField a ϑ j p * ξ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e] at hker
    exact (mul_eq_zero.mp hker).resolve_left hρp.ne'
  have hpN : ∀ j, pd j (fun y => ρ y * phaseNorm a ϑ y) p =
      pd j ρ p * phaseNorm a ϑ p + ρ p * pd j (phaseNorm a ϑ) p :=
    fun j => pd_mul hρ hNs p
  rw [Mgrad_smul_coeff hρ ha hW, quad_smul_coeff, hker0]
  simp only [hpN]
  have h0 := hstrict ξ hξ hker0
  have hNne : phaseNorm a ϑ p ≠ 0 := hN.ne'
  have hρne : ρ p ≠ 0 := hρp.ne'
  have e : (∑ j, ρ p * phaseField a ϑ j p *
      (pd j ρ p * phaseNorm a ϑ p + ρ p * pd j (phaseNorm a ϑ) p)) /
      (2 * (ρ p * phaseNorm a ϑ p)) =
      (∑ j, phaseField a ϑ j p * pd j ρ p) / 2 +
      ρ p * ((∑ j, phaseField a ϑ j p * pd j (phaseNorm a ϑ) p) / (2 * phaseNorm a ϑ p)) := by
    have hnum : (∑ j, ρ p * phaseField a ϑ j p *
        (pd j ρ p * phaseNorm a ϑ p + ρ p * pd j (phaseNorm a ϑ) p)) =
        (ρ p * phaseNorm a ϑ p) * (∑ j, phaseField a ϑ j p * pd j ρ p) +
          (ρ p)^2 * ∑ j, phaseField a ϑ j p * pd j (phaseNorm a ϑ) p := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hnum]
    field_simp <;> ring
  rw [e]
  have e2 : ρ p ^ 2 * Mgrad a (phaseField a ϑ) p ξ +
      4 * ρ p * (∑ i, ∑ l, a i l p * ξ l * pd i ρ p) * 0 -
      2 * ρ p * (∑ j, phaseField a ϑ j p * pd j ρ p) * quad a p ξ +
      4 * ((∑ j, phaseField a ϑ j p * pd j ρ p) / 2 +
        ρ p * ((∑ j, phaseField a ϑ j p * pd j (phaseNorm a ϑ) p) / (2 * phaseNorm a ϑ p))) *
        (ρ p * quad a p ξ) =
      ρ p ^ 2 * (Mgrad a (phaseField a ϑ) p ξ +
        4 * ((∑ j, phaseField a ϑ j p * pd j (phaseNorm a ϑ) p) / (2 * phaseNorm a ϑ p)) *
          quad a p ξ) := by ring
  rw [e2]
  exact mul_pos (pow_pos hρp 2) h0

end StrictMargins

end CalderonN.Carleman.Strict
