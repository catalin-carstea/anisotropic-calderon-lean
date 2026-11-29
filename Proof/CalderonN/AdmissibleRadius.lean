module

public import Proof.CalderonN.Coercivity

public section

open Set

namespace CalderonN

variable {dim m : ℕ} {Y Ω : Set (X dim)} {K ρ c₀ floor ε : ℝ}
  {M : Fin (m + 1) → ℝ} {Cj : Fin 9 → ℝ} {d : Data dim}

theorem Admissible.radius_pos (hd : Admissible Y Ω K ρ c₀ M Cj floor ε d)
    {y : X dim} (hy : y ∈ Y) : 0 < d.radius y :=
  (hd.2.2.2.2.1.2 y hy).1

theorem Admissible.beta_floor (hd : Admissible Y Ω K ρ c₀ M Cj floor ε d)
    {y : X dim} (hy : y ∈ Y) : floor ≤ beta d.γ d.radius y :=
  (hd.2.2.2.2.1.2 y hy).2.1

theorem Admissible.radius_mul_beta_sq_le (hd : Admissible Y Ω K ρ c₀ M Cj floor ε d)
    {y : X dim} (hy : y ∈ Y) : d.radius y * (beta d.γ d.radius y)^2 ≤ ε :=
  (hd.2.2.2.2.2 y hy).2

theorem Admissible.radius_mul_beta_le (hd : Admissible Y Ω K ρ c₀ M Cj floor ε d)
    (hFloor : 1 ≤ floor) {y : X dim} (hy : y ∈ Y) :
    d.radius y * beta d.γ d.radius y ≤ ε := by
  have hβ := hFloor.trans (hd.beta_floor hy)
  have hβ₀ := zero_le_one.trans hβ
  have hSq : beta d.γ d.radius y ≤ (beta d.γ d.radius y)^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left hSq (hd.radius_pos hy).le).trans (hd.radius_mul_beta_sq_le hy)

/-- The radius is bounded by the smallness parameter when the profile
has a floor of at least one. -/
theorem Admissible.radius_mem_Icc
    (hd : Admissible Y Ω K ρ c₀ M Cj floor ε d) (hFloor : 1 ≤ floor)
    {y : X dim} (hy : y ∈ Y) : d.radius y ∈ Icc (0 : ℝ) ε :=
  ⟨(hd.radius_pos hy).le, (le_mul_of_one_le_right (hd.radius_pos hy).le
    (hFloor.trans (hd.beta_floor hy))).trans (hd.radius_mul_beta_le hFloor hy)⟩

end CalderonN
