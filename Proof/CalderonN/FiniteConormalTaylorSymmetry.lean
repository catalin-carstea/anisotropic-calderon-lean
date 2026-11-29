module

public import Proof.CalderonN.FiniteSmoothDegreeForm
public import Proof.CalderonN.BallRotationConormal

import Mathlib.Tactic

/-! Green's identity makes the actual conormal map and both retained
Taylor coefficients symmetric in the same real sphere pairing. -/

public section

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

open BallDirichlet TauCeti PDE OAI.AnisotropicCalderon SphereHarmonic
variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

theorem integral_smoothBallConormal_symm {A : X dim → Mat dim} (hA : ContDiff ℝ ∞ A)
    (hSym : ∀ z ∈ ball (0 : X dim) 1, (A z).IsSymm)
    (u v b c : SmoothData dim)
    (hb : EqOn (negativeBallDivergence A b.1) 0 (ball (0 : X dim) 1))
    (hc : EqOn (negativeBallDivergence A c.1) 0 (ball (0 : X dim) 1))
    (hu : EqOn b.1 u.1 (standardSphere dim)) (hv : EqOn c.1 v.1 (standardSphere dim)) :
    (∫ z : ↥(standardSphere dim), smoothBallConormal A b.1 z*v.1 z ∂(sphereProbability dim)) =
    ∫ z : ↥(standardSphere dim), u.1 z*smoothBallConormal A c.1 z ∂(sphereProbability dim) := by
  have hSymAE : ∀ᵐ z ∂(volume : Measure (X dim)).restrict (fixedBallOpens dim : Set (X dim)), (A z).IsSymm := by
    filter_upwards [ae_restrict_mem (fixedBallOpens dim).isOpen.measurableSet] with z hz
    exact hSym z hz
  have hE := energyFormH1_comm_of_isSymm_ae (c:=0) hSymAE (smoothSobolev b) (smoothSobolev c)
  rw [energyFormH1_smooth_eq_boundary_flux hA b c hb, energyFormH1_smooth_eq_boundary_flux hA c b hc] at hE
  apply (mul_right_inj' (unitSphereArea_pos (dim:=dim)).ne').mp
  refine (?_ : _ = _).trans (hE.trans ?_)
  · congr 1
    apply integral_congr_ae
    filter_upwards with z
    rw [hv z.2,mul_comm]
    rfl
  · congr 1
    apply integral_congr_ae
    filter_upwards with z
    rw [hu z.2]
    rfl

end CalderonN
