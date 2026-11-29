module

public import Proof.CalderonN.CoordinateSpraySecondBounds

import Mathlib.Tactic

/-! Adapted from `CoordinateSprayThirdBounds` in the checked Proposition 5.3 release. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped ContDiff Topology
namespace CalderonN

variable {dim : ℕ} [NeZero dim]

/-- The actual third derivative of the coordinate spray, with joint position
    and velocity directions kept separate. -/
lemma Elliptic.third_fderiv_coordinateGeodesicSpray {Ω : Set (X dim)} (hΩ : IsOpen Ω) {K : ℝ}
    {g : (MetricField dim)} (hg : Elliptic Ω K g) (hK : 0 < K) (p : (X dim) × (X dim)) (hp : p.1 ∈ Ω)
    (a b c d e f : (X dim)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (coordinateGeodesicSpray g))) p (e,f) (c,d) (a,b) =
      (0,-((fderiv ℝ (connectionBilinear g) p.1 e d b+
          (fderiv ℝ (connectionBilinear g) p.1 c f b+
            fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 e c p.2 b))+
        ((fderiv ℝ (connectionBilinear g) p.1 e b d+
          (fderiv ℝ (connectionBilinear g) p.1 c b f+
            fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 e c b p.2))+
        ((fderiv ℝ (connectionBilinear g) p.1 a f d+
            fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 e a p.2 d)+
          ((fderiv ℝ (connectionBilinear g) p.1 a d f+
            fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 e a d p.2)+
            (fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 c a p.2 f+
              (fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 c a f p.2+
                fderiv ℝ (fderiv ℝ (fderiv ℝ (connectionBilinear g))) p.1 e c a p.2 p.2))))))) := by
  have hΓ := (hg.contDiffOn_connectionBilinear hΩ hK).contDiffAt (hΩ.mem_nhds hp)
  have hDΓ := hΓ.fderiv_right (m:=∞) (by simp)
  have hDDΓ := hDΓ.fderiv_right (m:=∞) (by simp)
  have hFst := hasFDerivAt_fst (𝕜:=ℝ) (p:=p)
  have hV := hasFDerivAt_snd (𝕜:=ℝ) (p:=p)
  have hA := (hΓ.differentiableAt (by simp)).hasFDerivAt.comp p hFst
  have hDA := (hDΓ.differentiableAt (by simp)).hasFDerivAt.comp p hFst
  have hDDA := (hDDΓ.differentiableAt (by simp)).hasFDerivAt.comp p hFst
  have hT1 := (hA.clm_apply (hasFDerivAt_const d p)).clm_apply (hasFDerivAt_const b p)
  have hT2 := ((hDA.clm_apply (hasFDerivAt_const c p)).clm_apply hV).clm_apply (hasFDerivAt_const b p)
  have hT3 := (hA.clm_apply (hasFDerivAt_const b p)).clm_apply (hasFDerivAt_const d p)
  have hT4 := ((hDA.clm_apply (hasFDerivAt_const c p)).clm_apply (hasFDerivAt_const b p)).clm_apply hV
  have hT5 := ((hDA.clm_apply (hasFDerivAt_const a p)).clm_apply hV).clm_apply (hasFDerivAt_const d p)
  have hT6 := ((hDA.clm_apply (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const d p)).clm_apply hV
  have hT7 := (((hDDA.clm_apply (hasFDerivAt_const c p)).clm_apply (hasFDerivAt_const a p)).clm_apply hV).clm_apply hV
  have hR := (hasFDerivAt_const (0:(X dim)) p).prodMk ((hT1.add hT2).add
    ((hT3.add hT4).add (hT5.add (hT6.add hT7)))).neg
  let G : (X dim) × (X dim) → (X dim) × (X dim) := fun q =>
    (0,-((connectionBilinear g q.1 d b+fderiv ℝ (connectionBilinear g) q.1 c q.2 b)+
      ((connectionBilinear g q.1 b d+fderiv ℝ (connectionBilinear g) q.1 c b q.2)+
        (fderiv ℝ (connectionBilinear g) q.1 a q.2 d+
          (fderiv ℝ (connectionBilinear g) q.1 a d q.2+
            fderiv ℝ (fderiv ℝ (connectionBilinear g)) q.1 c a q.2 q.2)))))
  have hNear : (fun q => fderiv ℝ (fderiv ℝ (coordinateGeodesicSpray g)) q (c,d) (a,b)) =ᶠ[𝓝 p] G := by
    filter_upwards [(hΩ.preimage continuous_fst).mem_nhds hp] with q hq
    exact hg.second_fderiv_coordinateGeodesicSpray hΩ hK q hq a b c d
  have hSpray := hg.contDiffAt_coordinateGeodesicSpray hΩ hK p hp
  rw [← fderiv_second_apply_const_of_contDiffAt _ p (a,b) (c,d) (e,f) hSpray,
    hNear.fderiv_eq]
  have hRG : HasFDerivAt G _ p := hR
  rw [hRG.fderiv]
  simp only [ContinuousLinearMap.prod_apply,_root_.neg_apply,_root_.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.fst,ContinuousLinearMap.snd,
    Function.comp_def,map_zero,zero_add,zero_apply]
  rfl

lemma norm_quintilinear_apply_le
    (L : (X dim) →L[ℝ] (X dim) →L[ℝ] (X dim) →L[ℝ] (X dim) →L[ℝ] (X dim) →L[ℝ] (X dim)) (a b c d e : (X dim)) :
    ‖L a b c d e‖ ≤ ‖L‖*‖a‖*‖b‖*‖c‖*‖d‖*‖e‖ :=
  (norm_quadrilinear_apply_le (L a) b c d e).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (L.le_opNorm a) (norm_nonneg b)) (norm_nonneg c))
      (norm_nonneg d)) (norm_nonneg e))

/-- The third spray derivative has a uniform trilinear bound from connection
    jets through three and a speed bound. -/
theorem Elliptic.norm_third_coordinateGeodesicSpray_apply_le {Ω : Set (X dim)} (hΩ : IsOpen Ω) {K : ℝ}
    {g : (MetricField dim)} (hg : Elliptic Ω K g) (hK : 0 < K) (p J L M : (X dim) × (X dim)) (hp : p.1 ∈ Ω)
    (D E F V : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hΓ1 : ‖fderiv ℝ (connectionBilinear g) p.1‖ ≤ D)
    (hΓ2 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1‖ ≤ E)
    (hΓ3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (connectionBilinear g))) p.1‖ ≤ F)
    (hSpeed : ‖p.2‖ ≤ V) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (coordinateGeodesicSpray g))) p M L J‖ ≤
      (6*D+6*E*V+F*V^2)*‖J‖*‖L‖*‖M‖ := by
  rcases J with ⟨a,b⟩
  rcases L with ⟨c,d⟩
  rcases M with ⟨e,f⟩
  let j := ‖((a, b) : X dim × X dim)‖
  let l := ‖((c, d) : X dim × X dim)‖
  let m := ‖((e, f) : X dim × X dim)‖
  have ha : ‖a‖ ≤ j := norm_fst_le (a, b)
  have hb : ‖b‖ ≤ j := norm_snd_le (a, b)
  have hc : ‖c‖ ≤ l := norm_fst_le (c, d)
  have hd : ‖d‖ ≤ l := norm_snd_le (c, d)
  have he : ‖e‖ ≤ m := norm_fst_le (e, f)
  have hf : ‖f‖ ≤ m := norm_snd_le (e, f)
  have hFirst {u v w : X dim} {A B C : ℝ} (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ C) :
      ‖fderiv ℝ (connectionBilinear g) p.1 u v w‖ ≤ D * A * B * C := by
    have hA := (norm_nonneg u).trans hu
    have hB := (norm_nonneg v).trans hv
    exact (norm_trilinear_apply_le _ u v w).trans (by gcongr)
  have hSecond {u v w z : X dim} {A B C D' : ℝ} (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B)
      (hw : ‖w‖ ≤ C) (hz : ‖z‖ ≤ D') :
      ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 u v w z‖ ≤ E * A * B * C * D' := by
    have hA := (norm_nonneg u).trans hu
    have hB := (norm_nonneg v).trans hv
    have hC := (norm_nonneg w).trans hw
    exact (norm_quadrilinear_apply_le _ u v w z).trans (by gcongr)
  have hT1 : ‖fderiv ℝ (connectionBilinear g) p.1 e d b‖ ≤ D * j * l * m :=
    (hFirst he hd hb).trans_eq (by ac_rfl)
  have hT2 : ‖fderiv ℝ (connectionBilinear g) p.1 c f b‖ ≤ D * j * l * m :=
    (hFirst hc hf hb).trans_eq (by ac_rfl)
  have hT3 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 e c p.2 b‖ ≤ E * V * j * l * m :=
    (hSecond he hc hSpeed hb).trans_eq (by ac_rfl)
  have hT4 : ‖fderiv ℝ (connectionBilinear g) p.1 e b d‖ ≤ D * j * l * m :=
    (hFirst he hb hd).trans_eq (by ac_rfl)
  have hT5 : ‖fderiv ℝ (connectionBilinear g) p.1 c b f‖ ≤ D * j * l * m :=
    (hFirst hc hb hf).trans_eq (by ac_rfl)
  have hT6 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 e c b p.2‖ ≤ E * V * j * l * m :=
    (hSecond he hc hb hSpeed).trans_eq (by ac_rfl)
  have hT7 : ‖fderiv ℝ (connectionBilinear g) p.1 a f d‖ ≤ D * j * l * m :=
    (hFirst ha hf hd).trans_eq (by ac_rfl)
  have hT8 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 e a p.2 d‖ ≤ E * V * j * l * m :=
    (hSecond he ha hSpeed hd).trans_eq (by ac_rfl)
  have hT9 : ‖fderiv ℝ (connectionBilinear g) p.1 a d f‖ ≤ D * j * l * m :=
    (hFirst ha hd hf).trans_eq (by ac_rfl)
  have hT10 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 e a d p.2‖ ≤ E * V * j * l * m :=
    (hSecond he ha hd hSpeed).trans_eq (by ac_rfl)
  have hT11 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 c a p.2 f‖ ≤ E * V * j * l * m :=
    (hSecond hc ha hSpeed hf).trans_eq (by ac_rfl)
  have hT12 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 c a f p.2‖ ≤ E * V * j * l * m :=
    (hSecond hc ha hf hSpeed).trans_eq (by ac_rfl)
  have hT13 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (connectionBilinear g))) p.1 e c a p.2 p.2‖ ≤
      F * V^2 * j * l * m := by
    have h := (norm_quintilinear_apply_le (fderiv ℝ (fderiv ℝ (fderiv ℝ (connectionBilinear g))) p.1)
      e c a p.2 p.2).trans (show _ ≤ F * m * l * j * V * V from by gcongr)
    exact h.trans_eq (by rw [pow_two]; ac_rfl)
  rw [hg.third_fderiv_coordinateGeodesicSpray hΩ hK p hp a b c d e f,
    Prod.norm_mk,norm_zero,norm_neg]
  apply max_le (by positivity)
  have hLeft := norm_add_le_of_le hT1 (norm_add_le_of_le hT2 hT3)
  have hMiddle := norm_add_le_of_le hT4 (norm_add_le_of_le hT5 hT6)
  have hRight := norm_add_le_of_le (norm_add_le_of_le hT7 hT8)
    (norm_add_le_of_le (norm_add_le_of_le hT9 hT10) (norm_add_le_of_le hT11 (norm_add_le_of_le hT12 hT13)))
  change _ ≤ (6 * D + 6 * E * V + F * V^2) * j * l * m
  exact (norm_add_le_of_le hLeft (norm_add_le_of_le hMiddle hRight)).trans_eq (by ring)

end CalderonN
