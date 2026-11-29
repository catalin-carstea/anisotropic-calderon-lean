module

public import Proof.CalderonN.CoordinateSpraySecondBounds

import Mathlib.Tactic

/-! Adapted from the checked Proposition 5.3 release, Proof/SprayMixedParallelBounds.lean. -/

public section

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 15
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
namespace CalderonN

variable {dim : ℕ} [NeZero dim]

/-- If one variation is parallel in the center, its velocity is small. Hence
    its mixed forcing with an ordinary initial-velocity variation is small too. -/
theorem Elliptic.norm_second_spray_parallel_le {Ω : Set (X dim)} (hΩ : IsOpen Ω) {K : ℝ}
    {g : (MetricField dim)} (hg : Elliptic Ω K g) (hK : 0 < K) (p J L : (X dim) × (X dim)) (hp : p.1 ∈ Ω)
    (a b : (X dim)) (s C D E P V Q : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hP : 0 ≤ P) (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (hΓ0 : ‖connectionBilinear g p.1‖ ≤ C)
    (hΓ1 : ‖fderiv ℝ (connectionBilinear g) p.1‖ ≤ D)
    (hΓ2 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1‖ ≤ E)
    (hSpeed : ‖p.2‖ ≤ K*s) (hJ : ‖J‖ ≤ P*‖a‖)
    (hJv : ‖J.2‖ ≤ V*s*‖a‖) (hL : ‖L‖ ≤ Q*‖b‖) :
    ‖fderiv ℝ (fderiv ℝ (coordinateGeodesicSpray g)) p L J‖ ≤
      (2*C*Q*V+2*D*Q*K*V+2*D*P*Q*K+E*Q*P*K^2)*s*‖a‖*‖b‖ := by
  have hJp := (norm_fst_le J).trans hJ
  have hLp := (norm_fst_le L).trans hL
  have hLv := (norm_snd_le L).trans hL
  have hsSq : s^2 ≤ s := by nlinarith
  have hb := hg.norm_second_spray_separated hΩ hK p J L hp C D E hC hD hE hΓ0 hΓ1 hΓ2
  calc
    _ ≤ 2*C*(Q*‖b‖)*(V*s*‖a‖)+2*D*(Q*‖b‖)*(K*s)*(V*s*‖a‖)+
        2*D*(P*‖a‖)*(Q*‖b‖)*(K*s)+E*(Q*‖b‖)*(P*‖a‖)*(K*s)^2 := by
      exact hb.trans (by gcongr)
    _ = (2*C*Q*V+2*D*P*Q*K)*s*‖a‖*‖b‖+
        (2*D*Q*K*V+E*Q*P*K^2)*‖a‖*‖b‖*s^2 := by ring
    _ ≤ (2*C*Q*V+2*D*P*Q*K)*s*‖a‖*‖b‖+
        (2*D*Q*K*V+E*Q*P*K^2)*‖a‖*‖b‖*s := by gcongr
    _ = _ := by ring

end CalderonN
