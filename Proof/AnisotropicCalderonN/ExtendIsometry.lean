module

public import Proof.AnisotropicCalderonN.Defs

/- The gluing argument is adapted from Calderon/ExteriorIdentityHomeomorphExtension.lean
   in the 3D comparator proof at 0f09786. -/

public section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ}

private noncomputable def extendById (s : Set (Rn n)) (f : Rn n → Rn n) : Rn n → Rn n := by
  classical
  exact s.piecewise f id

private theorem extendById_apply (s : Set (Rn n)) (f : Rn n → Rn n) (x : Rn n) :
    extendById s f x = @ite _ (x ∈ s) (Classical.propDecidable _) (f x) x := rfl

private theorem leftInverse_extendById
    {s : Set (Rn n)} {e : OpenPartialHomeomorph (Rn n) (Rn n)}
    (hsource : e.source = s) (htarget : e.target = s) :
    Function.LeftInverse (extendById s e.symm) (extendById s e) := by
  intro x
  classical
  by_cases hx : x ∈ s
  · have hx' : x ∈ e.source := hsource ▸ hx
    have he : e x ∈ s := htarget ▸ e.map_source hx'
    simp only [extendById_apply, ite_eq_left hx, ite_eq_left he]
    exact e.left_inv hx'
  · simp only [extendById_apply, ite_eq_right hx]

private theorem extendById_eventuallyEq
    {s : Set (Rn n)} (hs : IsOpen s) (f : Rn n → Rn n) {x : Rn n} (hx : x ∈ s) :
    extendById s f =ᶠ[𝓝 x] f := by
  filter_upwards [hs.mem_nhds hx] with y hy
  simp [extendById_apply, hy]

private theorem extendById_eqOn_exterior {s : Set (Rn n)} {f : Rn n → Rn n}
    (hfix : ∀ x ∈ s, 1 < ‖x‖ → f x = x) :
    EqOn (extendById s f) id {x | 1 < ‖x‖} := by
  intro x hx
  classical
  by_cases hx' : x ∈ s
  · simpa [extendById_apply, hx'] using hfix x hx' hx
  · simp [extendById_apply, hx']

private theorem contDiff_extendById {R : ℝ} (hR : 1 < R) {f : Rn n → Rn n}
    (hf : ContDiffOn ℝ ∞ f (ball 0 R))
    (hfix : ∀ x ∈ ball 0 R, 1 < ‖x‖ → f x = x) :
    ContDiff ℝ ∞ (extendById (ball 0 R) f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ ball (0 : Rn n) R
  · exact (hf.contDiffAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq
      (extendById_eventuallyEq isOpen_ball f hx)
  · have hnorm : R ≤ ‖x‖ := le_of_not_gt (hx ∘ mem_ball_zero_iff.mpr)
    exact contDiffAt_id.congr_of_eventuallyEq
      ((extendById_eqOn_exterior hfix).eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (hR.trans_le hnorm)))

theorem jacobian_id (x : Rn n) : D (id : Rn n → Rn n) x = 1 := by
  ext i j
  simp [D, EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply]

/-- Extend a smooth isometry of a larger ball by the identity. Agreement on the
open annulus gives smoothness of both maps across the outer sphere. -/
theorem exists_isometryFixingExterior_of_ball
    {g₁ g₂ : MatrixField n} (hg₁ : IsAdmissibleMetric g₁) (hg₂ : IsAdmissibleMetric g₂)
    {R : ℝ} (hR : 1 < R) (e : OpenPartialHomeomorph (Rn n) (Rn n))
    (hsource : e.source = ball 0 R) (htarget : e.target = ball 0 R)
    (he : ContDiffOn ℝ ∞ e (ball 0 R)) (hes : ContDiffOn ℝ ∞ e.symm (ball 0 R))
    (hfix : ∀ x ∈ ball 0 R, 1 < ‖x‖ → e x = x)
    (hmetric : ∀ x ∈ ball 0 R, g₂ x = (D e x)ᵀ * g₁ (e x) * D e x) :
    ∃ Φ : Rn n ≃ Rn n, IsIsometryFixingExterior Φ g₁ g₂ := by
  let s := ball (0 : Rn n) R
  let Φ : Rn n ≃ Rn n :=
    { toFun := extendById s e
      invFun := extendById s e.symm
      left_inv := leftInverse_extendById hsource htarget
      right_inv := leftInverse_extendById (e := e.symm) htarget hsource }
  have hfixInv : ∀ x ∈ s, 1 < ‖x‖ → e.symm x = x := by
    intro x hx h₁
    conv_lhs => rw [← hfix x hx h₁]
    exact e.left_inv (hsource ▸ hx)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_extendById hR he hfix
  have hΦinv : ContDiff ℝ ∞ Φ.symm := contDiff_extendById hR hes hfixInv
  have hEq : EqOn (Φ : Rn n → Rn n) id {x | 1 < ‖x‖} := extendById_eqOn_exterior hfix
  refine ⟨Φ, hΦ, hΦinv, ?_, ?_⟩
  · intro x hx
    apply hEq.closure hΦ.continuous continuous_id
    have hExterior : {y : Rn n | 1 < ‖y‖} = (closedBall 0 1)ᶜ := by aesop
    rw [hExterior, closure_compl, interior_closedBall _ one_ne_zero]
    exact fun h => (not_lt_of_ge hx) (mem_ball_zero_iff.mp h)
  · intro x
    by_cases hx : x ∈ s
    · have hloc : (Φ : Rn n → Rn n) =ᶠ[𝓝 x] e :=
        extendById_eventuallyEq isOpen_ball e hx
      have hD : D Φ x = D e x := by simp only [D, hloc.fderiv_eq]
      simpa only [hD, hloc.self_of_nhds] using hmetric x hx
    · have h₁ : 1 < ‖x‖ := hR.trans_le (le_of_not_gt (hx ∘ mem_ball_zero_iff.mpr))
      have hloc : (Φ : Rn n → Rn n) =ᶠ[𝓝 x] id :=
        hEq.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds h₁)
      have hD : D Φ x = 1 := by
        simpa only [D, hloc.fderiv_eq] using jacobian_id x
      have hfixx : Φ x = x := hEq h₁
      rw [hD, hfixx, hg₁.euclidean_exterior x h₁.le, hg₂.euclidean_exterior x h₁.le]
      simp

end OAI.AnisotropicCalderonN
