import Calderon.ReferenceProfileBounds

set_option maxSynthPendingDepth 10
noncomputable section
open scoped ContDiff InnerProductSpace Gradient Topology
namespace OAI.AnisotropicCalderon.ConformalDepth
open AngularPolynomial MetricOperator ConnectionError RadiusProfile

/-- The actual manuscript radius from the integrated reference depth. -/
def referenceRadius (δ R : ℝ) (p : ℕ) (L : ℝ) (x : R3) : ℝ :=
  R * (softplus δ (referenceDepth L x)) ^ p

lemma referenceRadius_pos (δ R : ℝ) (p : ℕ) (L : ℝ) (x : R3)
    (hδ : 0 < δ) (hR : 0 < R) : 0 < referenceRadius δ R p L x :=
  mul_pos hR (pow_pos (softplus_pos δ _ hδ) p)

lemma log_referenceRadius (δ R : ℝ) (p : ℕ) (L : ℝ) (hδ : 0 < δ) (hR : 0 < R) :
    (fun x => Real.log (referenceRadius δ R p L x)) =
      logProfile δ (Real.log R) p (referenceDepth L) := by
  funext x
  unfold referenceRadius logProfile
  rw [Real.log_mul (ne_of_gt hR) (pow_ne_zero p (ne_of_gt (softplus_pos δ _ hδ))),
    Real.log_pow]

lemma radius_gradient_power_scale_bound (δ t R C b : ℝ) (p j : ℕ)
    (hδ : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : 0 ≤ b) (hj : j ≤ p)
    (hbound : b ≤ (p : ℝ) * C * logSlope δ t) :
    (R * (softplus δ t) ^ p) * b ^ j ≤
      R * (p : ℝ) ^ j * C ^ j * (softplus δ t) ^ (p - j) := by
  have hs := softplus_pos δ t hδ
  have ha := logSlope_pos δ t hδ
  have hm : 0 ≤ logSlope δ t * softplus δ t := mul_nonneg ha.le hs.le
  have hm1 : logSlope δ t * softplus δ t ≤ 1 := by
    rw [logSlope_mul_softplus δ t hδ]
    exact (softplus_derivative_lt_one δ t).le
  have hpwr : (logSlope δ t * softplus δ t) ^ j ≤ 1 := pow_le_one₀ hm hm1
  have hpow : (softplus δ t) ^ p = (softplus δ t) ^ (p - j) * (softplus δ t) ^ j := by
    rw [← pow_add]
    congr 1
    omega
  calc
    (R * (softplus δ t) ^ p) * b ^ j ≤
        (R * (softplus δ t) ^ p) * ((p : ℝ) * C * logSlope δ t) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbound j) (by positivity)
    _ = (R * (p : ℝ) ^ j * C ^ j * (softplus δ t) ^ (p - j)) *
        (logSlope δ t * softplus δ t) ^ j := by
      rw [hpow]
      simp only [mul_pow]
      ring
    _ ≤ (R * (p : ℝ) ^ j * C ^ j * (softplus δ t) ^ (p - j)) * 1 :=
      mul_le_mul_of_nonneg_left hpwr (by positivity)
    _ = R * (p : ℝ) ^ j * C ^ j * (softplus δ t) ^ (p - j) := mul_one _

lemma radius_gradient_power_uniform_scale_bound (δ t T R C b : ℝ) (p j : ℕ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : t ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hj : j ≤ p) (hbound : b ≤ (p : ℝ) * C * logSlope δ t) :
    (R * (softplus δ t) ^ p) * b ^ j ≤
      R * (p : ℝ) ^ j * C ^ j * (Real.log (1 + Real.exp T)) ^ (p - j) := by
  have hbase := radius_gradient_power_scale_bound δ t R C b p j hδ hR hC hb hj hbound
  have hpow := pow_le_pow_left₀ (softplus_pos δ t hδ).le
    (softplus_le_log_exp_upper δ t T hδ hδ1 ht) (p - j)
  exact hbase.trans (mul_le_mul_of_nonneg_left hpow (by positivity))



end OAI.AnisotropicCalderon.ConformalDepth
