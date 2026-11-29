module

public import Proof.AnisotropicCalderonN.Defs
public import Proof.CalderonN.Chart

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace OAI.AnisotropicCalderonN

@[expose] def outerBall (n : ℕ) : Set (Rn n) := ball 0 2

@[expose] def exteriorAnnulus (n : ℕ) : Set (Rn n) :=
  {x | 1 < ‖x‖ ∧ ‖x‖ < 2}

/-- The source shell has closure inside the region where the isometry
is already known. Thus every source is harmonic near a matching frontier. -/
@[expose] def sourceShell (n : ℕ) : Set (Rn n) :=
  {x | (4 : ℝ) / 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 3}

theorem isClosed_sourceShell (n : ℕ) : IsClosed (sourceShell n) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem sourceShell_subset_exteriorAnnulus (n : ℕ) :
    sourceShell n ⊆ exteriorAnnulus n := by
  intro x hx
  obtain ⟨hl, hr⟩ := hx
  exact ⟨lt_of_lt_of_le (by norm_num) hl, lt_of_le_of_lt hr (by norm_num)⟩

/-- Smooth sources supported in the fixed shell. The same source labels are
used for both metrics and all subsequent coordinate changes. -/
@[expose] def annulusSources (n : ℕ) : Submodule ℝ (Rn n → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ EqOn φ 0 (sourceShell n)ᶜ}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  add_mem' := by
    intro f k hf hk
    exact ⟨hf.1.add hk.1, fun x hx => by
      have hf₀ : f x = 0 := hf.2 hx
      have hk₀ : k x = 0 := hk.2 hx
      simp [hf₀, hk₀]⟩
  smul_mem' a f hf := ⟨contDiff_const.smul hf.1, fun x hx => by
    have hf₀ : f x = 0 := hf.2 hx
    simp [hf₀]⟩

abbrev AnnulusSource (n : ℕ) := ↥(annulusSources n)

/-- Radius-two Dirichlet Green kernel and its responses to the fixed
exterior sources. The sign is that of the inverse of `-Δ_g`, as in
`CalderonN.GreenGerm`. -/
structure BallDirichlet {n : ℕ} (g : MatrixField n) where
  green : Rn n × Rn n → ℝ
  green_germ : CalderonN.GreenGerm (outerBall n) g green
  solve : AnnulusSource n →ₗ[ℝ] (Rn n → ℝ)
  smooth_extension : ∀ f, ∃ u, ContDiff ℝ ∞ u ∧ EqOn u (solve f) (closedBall 0 2)
  zero_trace : ∀ f, EqOn (solve f) 0 (sphere 0 2)
  equation : ∀ f, EqOn (fun x => -CalderonN.laplace g (solve f) x) f.val (outerBall n)
  representation : ∀ f x, x ∈ outerBall n →
    solve f x = ∫ y in outerBall n, green (y, x) * f.val y * vol g y

theorem BallDirichlet.smooth {n : ℕ} {g : MatrixField n} (T : BallDirichlet g)
    (f : AnnulusSource n) : ContDiffOn ℝ ∞ (T.solve f) (outerBall n) := by
  obtain ⟨u, hu, he⟩ := T.smooth_extension f
  exact hu.contDiffOn.congr (he.symm.mono ball_subset_closedBall)

theorem BallDirichlet.continuous {n : ℕ} {g : MatrixField n} (T : BallDirichlet g)
    (f : AnnulusSource n) : ContinuousOn (T.solve f) (closedBall 0 2) := by
  obtain ⟨u, hu, he⟩ := T.smooth_extension f
  exact hu.continuous.continuousOn.congr he.symm

theorem BallDirichlet.harmonic_away_sources {n : ℕ} {g : MatrixField n} (T : BallDirichlet g)
    (f : AnnulusSource n) : CalderonN.Harmonic (outerBall n \ sourceShell n) g (T.solve f) := by
  refine ⟨(T.smooth f).mono sdiff_subset, fun x hx => ?_⟩
  have he := T.equation f hx.1
  rw [f.property.2 hx.2] at he
  exact neg_eq_zero.mp he

/-- The common measurements determine every exterior response and hence the
Green kernel on the off-diagonal of the exterior annulus. -/
structure CommonExterior {n : ℕ} {g₁ g₂ : MatrixField n}
    (T₁ : BallDirichlet g₁) (T₂ : BallDirichlet g₂) : Prop where
  response : ∀ f, EqOn (T₁.solve f) (T₂.solve f) (exteriorAnnulus n)
  green : EqOn T₁.green T₂.green (CalderonN.OffDiagonal (exteriorAnnulus n))

/-- Source evaluations separate interior points from every other point of
the closed ball. Away from the source shell, the gradients are surjective
and the Hessian span is the trace-free symmetric space in harmonic coordinates. -/
structure SourceJets {n : ℕ} {g : MatrixField n} (T : BallDirichlet g) : Prop where
  separates : ∀ p ∈ outerBall n, ∀ q ∈ closedBall (0 : Rn n) 2,
    (∀ f, T.solve f p = T.solve f q) → p = q
  first : ∀ p ∈ outerBall n \ sourceShell n, ∀ A : Rn n →L[ℝ] ℝ,
    ∃ f, fderiv ℝ (T.solve f) p = A
  hessian_span : ∀ e : OpenPartialHomeomorph (Rn n) (Rn n),
    e.source ⊆ outerBall n \ sourceShell n →
    ContDiffOn ℝ ∞ e e.source → ContDiffOn ℝ ∞ e.symm e.target →
    let γ : MatrixField n := fun z =>
      (D e.symm z).transpose * g (e.symm z) * D e.symm z
    CalderonN.HarmonicCoordinates e.target γ →
    ∀ x ∈ e.target, ∀ A : CalderonN.Mat n,
      A ∈ Submodule.span ℝ (range fun f => CalderonN.hessian (T.solve f ∘ e.symm) x) ↔
        A.transpose = A ∧ ((γ x)⁻¹ * A).trace = 0

end OAI.AnisotropicCalderonN
