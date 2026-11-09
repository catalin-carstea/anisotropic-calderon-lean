import Calderon.SupportedDriftInverse

set_option autoImplicit false
set_option maxSynthPendingDepth 10
noncomputable section
open Set MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise ENNReal
namespace OAI.AnisotropicCalderon.DirichletFamily
open EnergyBridge

/-- Correct a full native Sobolev extension by the actual zero-boundary inverse. -/
def strongHarmonicProjectionL (s : ℕ)
    (A : BallSobolev (s+2) →L[ℝ] BallSobolev s) :
    BallSobolev (s+2) →L[ℝ] BallSobolev (s+2) :=
  ContinuousLinearMap.id ℝ _ - (strongDirichletSubmodule s).toSubmodule.subtypeL.comp
    (((A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse).comp A)

theorem strongHarmonicProjectionL_apply (s : ℕ)
    (A : BallSobolev (s+2) →L[ℝ] BallSobolev s) (u : BallSobolev (s+2)) :
    strongHarmonicProjectionL s A u = u -
      ((A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse (A u) :
        BallSobolev (s+2)) := rfl

theorem strongHarmonicProjectionL_equation (s : ℕ)
    (A : BallSobolev (s+2) →L[ℝ] BallSobolev s)
    (hi : (A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).IsInvertible)
    (u : BallSobolev (s+2)) : A (strongHarmonicProjectionL s A u) = 0 := by
  rw [strongHarmonicProjectionL_apply,map_sub]
  have h := hi.self_apply_inverse (A u)
  change A ((A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse (A u) :
    BallSobolev (s+2)) = A u at h
  rw [h,sub_self]

theorem sub_strongHarmonicProjectionL_mem (s : ℕ)
    (A : BallSobolev (s+2) →L[ℝ] BallSobolev s) (u : BallSobolev (s+2)) :
    u - strongHarmonicProjectionL s A u ∈ strongDirichletSubmodule s := by
  rw [strongHarmonicProjectionL_apply,sub_sub_cancel]
  exact ((A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse (A u)).property

theorem strongHarmonicProjectionL_subtype (s : ℕ)
    (A : BallSobolev (s+2) →L[ℝ] BallSobolev s)
    (hi : (A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).IsInvertible)
    (u : StrongDirichletSpace s) :
    strongHarmonicProjectionL s A (u : BallSobolev (s+2)) = 0 := by
  rw [strongHarmonicProjectionL_apply]
  have h := hi.inverse_apply_self u
  change (A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse
    (A (u : BallSobolev (s+2))) = u at h
  rw [h,sub_self]

theorem strongHarmonicProjectionL_eq_self (s : ℕ)
    (A : BallSobolev (s+2) →L[ℝ] BallSobolev s) (u : BallSobolev (s+2))
    (hu : A u = 0) : strongHarmonicProjectionL s A u = u := by
  rw [strongHarmonicProjectionL_apply,hu,map_zero]
  change u - (0 : BallSobolev (s+2)) = u
  exact sub_zero u



theorem eq_of_strong_harmonic_sub_mem (s : ℕ)
    (A : BallSobolev (s+2) →L[ℝ] BallSobolev s)
    (hi : (A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).IsInvertible)
    (u v : BallSobolev (s+2)) (hu : A u = 0) (hv : A v = 0)
    (hm : u-v ∈ strongDirichletSubmodule s) : u = v := by
  let z : StrongDirichletSpace s := ⟨u-v,hm⟩
  have hz : (A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL) z = 0 := by
    change A (u-v) = 0
    rw [map_sub,hu,hv,sub_self]
  have he : z = 0 := hi.injective (hz.trans (map_zero _).symm)
  have he' := congrArg (fun w : StrongDirichletSpace s => (w : BallSobolev (s+2))) he
  exact sub_eq_zero.mp he'

theorem strongHarmonicProjectionL_eq_of_sub_mem (s : ℕ)
    (A : BallSobolev (s+2) →L[ℝ] BallSobolev s)
    (hi : (A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).IsInvertible)
    (u v : BallSobolev (s+2)) (hv : A v = 0)
    (hm : u-v ∈ strongDirichletSubmodule s) : strongHarmonicProjectionL s A u = v := by
  apply eq_of_strong_harmonic_sub_mem s A hi _ v
    (strongHarmonicProjectionL_equation s A hi u) hv
  have he : strongHarmonicProjectionL s A u - v =
      (u-v) - (u-strongHarmonicProjectionL s A u) := by abel
  rw [he]
  exact (strongDirichletSubmodule s).sub_mem hm (sub_strongHarmonicProjectionL_mem s A u)


theorem norm_strongHarmonicProjectionL_apply_le (s : ℕ)
    (A : BallSobolev (s+2) →L[ℝ] BallSobolev s) (u : BallSobolev (s+2)) :
    ‖strongHarmonicProjectionL s A u‖ ≤
      (1 + ‖(A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse‖ * ‖A‖) * ‖u‖ := by
  rw [strongHarmonicProjectionL_apply]
  calc
    _ ≤ ‖u‖ + ‖(A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse (A u)‖ :=
      norm_sub_le _ _
    _ ≤ ‖u‖ + ‖(A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse‖ * ‖A u‖ :=
      add_le_add (le_refl ‖u‖)
        (((A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse).le_opNorm (A u))
    _ ≤ ‖u‖ + ‖(A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse‖ * (‖A‖ * ‖u‖) :=
      add_le_add (le_refl ‖u‖) (mul_le_mul_of_nonneg_left (A.le_opNorm u)
        (norm_nonneg (A.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).inverse))
    _ = _ := by ring


variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem contDiffOn_strongHarmonicProjectionL {n : WithTop ℕ∞} (s : ℕ)
    (A : H → BallSobolev (s+2) →L[ℝ] BallSobolev s) (q : Set H)
    (hA : ContDiffOn ℝ n A q)
    (hi : ∀ p ∈ q, (A p |>.comp (strongDirichletSubmodule s).toSubmodule.subtypeL).IsInvertible) :
    ContDiffOn ℝ n (fun p => strongHarmonicProjectionL s (A p)) q := by
  have hR : ContDiffOn ℝ n (fun p => (A p).comp
      (strongDirichletSubmodule s).toSubmodule.subtypeL) q := hA.clm_comp contDiffOn_const
  letI : CompleteSpace (StrongDirichletSpace s) := instCompleteSpaceStrongDirichletSpace s
  have hI := contDiffOn_banachInverseFamily (X := StrongDirichletSpace s) _ q hR hi
  unfold strongHarmonicProjectionL
  exact contDiffOn_const.sub (contDiffOn_const.clm_comp (hI.clm_comp hA))



end OAI.AnisotropicCalderon.DirichletFamily
