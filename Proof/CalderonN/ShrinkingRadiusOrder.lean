module

public import Proof.CalderonN.Radius

public section

open Set

namespace CalderonN

theorem shrinkingRadius_strictMonoOn {E : Type*} {R : ℝ} (hR : 0 < R)
    {p : ℕ} (hp : 0 < p) (depth : E → ℝ) (y : E) :
    StrictMonoOn (fun δ => shrinkingRadius R p depth δ y) (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (strictMonoOn_softplus_scale (depth y) ha hb hab) (softplus_pos ha _).le hp.ne') hR

end CalderonN
