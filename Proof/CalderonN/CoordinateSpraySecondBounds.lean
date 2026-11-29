module

public import Proof.CalderonN.ConnectionSecondBounds
public import Proof.CalderonN.LocalFlowVariation
public import Proof.CalderonN.CoordinateSprayBounds

import Mathlib.Tactic

/-! Adapted from `CoordinateSpraySecondBounds` in the checked Proposition 5.3 release. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 15
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped ContDiff Topology
namespace CalderonN

variable {dim : ℕ} [NeZero dim]

/-- The exact second derivative of the genuine coordinate geodesic spray. -/
lemma Elliptic.second_fderiv_coordinateGeodesicSpray {Ω : Set (X dim)} (hΩ : IsOpen Ω) {K : ℝ}
    {g : (MetricField dim)} (hg : Elliptic Ω K g) (hK : 0 < K) (p : (X dim) × (X dim)) (hp : p.1 ∈ Ω)
    (a b c d : (X dim)) :
    fderiv ℝ (fderiv ℝ (coordinateGeodesicSpray g)) p (c,d) (a,b) =
      (0,-((connectionBilinear g p.1 d b+
          fderiv ℝ (connectionBilinear g) p.1 c p.2 b)+
        ((connectionBilinear g p.1 b d+
          fderiv ℝ (connectionBilinear g) p.1 c b p.2)+
        (fderiv ℝ (connectionBilinear g) p.1 a p.2 d+
          (fderiv ℝ (connectionBilinear g) p.1 a d p.2+
            fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 c a p.2 p.2))))) := by
  have hΓ := (hg.contDiffOn_connectionBilinear hΩ hK).contDiffAt (hΩ.mem_nhds hp)
  have hDΓ := hΓ.fderiv_right (m:=∞) (by simp)
  have hdΓ := hΓ.differentiableAt (by simp)
  have hddΓ := hDΓ.differentiableAt (by simp)
  have hFst := hasFDerivAt_fst (𝕜:=ℝ) (p:=p)
  have hV := hasFDerivAt_snd (𝕜:=ℝ) (p:=p)
  have hA := hdΓ.hasFDerivAt.comp p hFst
  have hDA := hddΓ.hasFDerivAt.comp p hFst
  have hT1 := (hA.clm_apply hV).clm_apply (hasFDerivAt_const b p)
  have hT2 := (hA.clm_apply (hasFDerivAt_const b p)).clm_apply hV
  have hT3 := ((hDA.clm_apply (hasFDerivAt_const a p)).clm_apply hV).clm_apply hV
  have hR := (hasFDerivAt_const b p).prodMk ((hT1.add (hT2.add hT3)).neg)
  let G : (X dim) × (X dim) → (X dim) × (X dim) := fun q =>
    (b,-(connectionBilinear g q.1 q.2 b+
      (connectionBilinear g q.1 b q.2+fderiv ℝ (connectionBilinear g) q.1 a q.2 q.2)))
  have hNear : (fun q => fderiv ℝ (coordinateGeodesicSpray g) q (a,b)) =ᶠ[𝓝 p] G := by
    filter_upwards [(hΩ.preimage continuous_fst).mem_nhds hp] with q hq
    exact fderiv_coordinateGeodesicSpray g q
      (((hg.contDiffOn_connectionBilinear hΩ hK).contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)) a b
  have hSpray := hg.contDiffAt_coordinateGeodesicSpray hΩ hK p hp
  rw [← fderiv_apply_const_of_contDiffAt (coordinateGeodesicSpray g) p (a,b) (c,d) hSpray,
    hNear.fderiv_eq]
  have hRG : HasFDerivAt G _ p := hR
  rw [hRG.fderiv]
  simp only [ContinuousLinearMap.prod_apply,_root_.neg_apply,_root_.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.fst,ContinuousLinearMap.snd,
    Function.comp_def,map_zero,zero_add,zero_apply]
  rfl

lemma norm_quadrilinear_apply_le (L : (X dim) →L[ℝ] (X dim) →L[ℝ] (X dim) →L[ℝ] (X dim) →L[ℝ] (X dim)) (a b c d : (X dim)) :
    ‖L a b c d‖ ≤ ‖L‖*‖a‖*‖b‖*‖c‖*‖d‖ :=
  (norm_trilinear_apply_le (L a) b c d).trans (by gcongr; exact L.le_opNorm a)

/-- The mixed spray forcing remembers the separate position and velocity
    components of the two variations. -/
theorem Elliptic.norm_second_spray_separated {Ω : Set (X dim)} (hΩ : IsOpen Ω) {K : ℝ}
    {g : (MetricField dim)} (hg : Elliptic Ω K g) (hK : 0 < K) (p J L : (X dim) × (X dim)) (hp : p.1 ∈ Ω)
    (C D E : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hΓ0 : ‖connectionBilinear g p.1‖ ≤ C)
    (hΓ1 : ‖fderiv ℝ (connectionBilinear g) p.1‖ ≤ D)
    (hΓ2 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1‖ ≤ E) :
    ‖fderiv ℝ (fderiv ℝ (coordinateGeodesicSpray g)) p L J‖ ≤
      2*C*‖L.2‖*‖J.2‖+2*D*‖L.1‖*‖p.2‖*‖J.2‖+
        2*D*‖J.1‖*‖L.2‖*‖p.2‖+E*‖L.1‖*‖J.1‖*‖p.2‖^2 := by
  have h1 : ‖connectionBilinear g p.1 L.2 J.2‖ ≤ C*‖L.2‖*‖J.2‖ :=
    (norm_bilinear_apply_le _ _ _).trans (by gcongr)
  have h2 : ‖fderiv ℝ (connectionBilinear g) p.1 L.1 p.2 J.2‖ ≤ D*‖L.1‖*‖p.2‖*‖J.2‖ :=
    (norm_trilinear_apply_le _ _ _ _).trans (by gcongr)
  have h3 : ‖connectionBilinear g p.1 J.2 L.2‖ ≤ C*‖L.2‖*‖J.2‖ := by
    exact ((norm_bilinear_apply_le _ _ _).trans (by gcongr :
      ‖connectionBilinear g p.1‖*‖J.2‖*‖L.2‖ ≤ C*‖J.2‖*‖L.2‖)).trans_eq (by ring)
  have h4 : ‖fderiv ℝ (connectionBilinear g) p.1 L.1 J.2 p.2‖ ≤ D*‖L.1‖*‖p.2‖*‖J.2‖ := by
    exact ((norm_trilinear_apply_le _ _ _ _).trans (by gcongr :
      ‖fderiv ℝ (connectionBilinear g) p.1‖*‖L.1‖*‖J.2‖*‖p.2‖ ≤
        D*‖L.1‖*‖J.2‖*‖p.2‖)).trans_eq (by ring)
  have h5 : ‖fderiv ℝ (connectionBilinear g) p.1 J.1 p.2 L.2‖ ≤ D*‖J.1‖*‖L.2‖*‖p.2‖ := by
    exact ((norm_trilinear_apply_le _ _ _ _).trans (by gcongr :
      ‖fderiv ℝ (connectionBilinear g) p.1‖*‖J.1‖*‖p.2‖*‖L.2‖ ≤
        D*‖J.1‖*‖p.2‖*‖L.2‖)).trans_eq (by ring)
  have h6 : ‖fderiv ℝ (connectionBilinear g) p.1 J.1 L.2 p.2‖ ≤ D*‖J.1‖*‖L.2‖*‖p.2‖ :=
    (norm_trilinear_apply_le _ _ _ _).trans (by gcongr)
  have h7 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1 L.1 J.1 p.2 p.2‖ ≤
      E*‖L.1‖*‖J.1‖*‖p.2‖^2 := by
    exact ((norm_quadrilinear_apply_le _ _ _ _ _).trans (by gcongr :
      ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1‖*‖L.1‖*‖J.1‖*‖p.2‖*‖p.2‖ ≤
        E*‖L.1‖*‖J.1‖*‖p.2‖*‖p.2‖)).trans_eq (by ring)
  rw [hg.second_fderiv_coordinateGeodesicSpray hΩ hK p hp J.1 J.2 L.1 L.2,
    Prod.norm_mk,norm_zero,norm_neg]
  apply max_le (by positivity)
  have hLeft := norm_add_le_of_le h1 h2
  have hMiddle := norm_add_le_of_le h3 h4
  have hRight := norm_add_le_of_le h5 (norm_add_le_of_le h6 h7)
  exact (norm_add_le_of_le hLeft (norm_add_le_of_le hMiddle hRight)).trans_eq (by ring)

/-- A pointwise second-spray bound using only the actual connection jets and speed. -/
theorem Elliptic.norm_second_coordinateGeodesicSpray_apply_le {Ω : Set (X dim)} (hΩ : IsOpen Ω) {K : ℝ}
    {g : (MetricField dim)} (hg : Elliptic Ω K g) (hK : 0 < K) (p J L : (X dim) × (X dim)) (hp : p.1 ∈ Ω)
    (C D E V : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hΓ0 : ‖connectionBilinear g p.1‖ ≤ C)
    (hΓ1 : ‖fderiv ℝ (connectionBilinear g) p.1‖ ≤ D)
    (hΓ2 : ‖fderiv ℝ (fderiv ℝ (connectionBilinear g)) p.1‖ ≤ E)
    (hSpeed : ‖p.2‖ ≤ V) :
    ‖fderiv ℝ (fderiv ℝ (coordinateGeodesicSpray g)) p L J‖ ≤
      (2*C+4*D*V+E*V^2)*‖J‖*‖L‖ := by
  have h := hg.norm_second_spray_separated hΩ hK p J L hp C D E hC hD hE hΓ0 hΓ1 hΓ2
  have hJ₁ : ‖J.1‖ ≤ ‖J‖ := norm_fst_le J
  have hJ₂ : ‖J.2‖ ≤ ‖J‖ := norm_snd_le J
  have hL₁ : ‖L.1‖ ≤ ‖L‖ := norm_fst_le L
  have hL₂ : ‖L.2‖ ≤ ‖L‖ := norm_snd_le L
  calc
    _ ≤ _ := h
    _ ≤ 2*C*‖L‖*‖J‖+2*D*‖L‖*V*‖J‖+2*D*‖J‖*‖L‖*V+E*‖L‖*‖J‖*V^2 := by gcongr
    _ = _ := by ring

end CalderonN
