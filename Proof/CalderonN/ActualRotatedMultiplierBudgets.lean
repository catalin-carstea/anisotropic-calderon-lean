module

public import Proof.CalderonN.RotatedMultiplierBulkBounds
public import Proof.CalderonN.NormalizedAngularFluxBudgets
public import Proof.CalderonN.ActualAngularRadialWeights

import Proof.CalderonN.MatrixFieldJetNorms
import Proof.CalderonN.ActualRelativeWeakEnergyGerm
import Mathlib.Tactic
import Proof.CalderonN.AdmissibleRadius

/-! Supply both Dirichlet estimates and the Gauss-weight estimates for the
same normalized coefficient extension. -/

public section

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology ENNReal Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

open BallDirichlet TauCeti PDE OAI.AnisotropicCalderon.SmoothSphereRotation
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

theorem SmoothCoefficientC1Bound.of_native
    {A : X dim → Mat dim} (hA : ContDiff ℝ ∞ A) (F : SmoothCoefficientMatrix dim 2)
    (Q : ℝ) (hQ : ‖F‖ ≤ Q)
    (hEq : EqOn (coefficientMatrixField 2 F) A (ball (0:X dim) 1)) :
    SmoothCoefficientC1Bound A Q := by
  intro z hz
  let h := coefficientEntry_bounds_of_eqOn_native F Q hQ hEq z hz
  have hQ₀ := (norm_nonneg F).trans hQ
  exact ⟨(Matrix.norm_le_iff hQ₀).mpr (fun i j => by simpa only [Real.norm_eq_abs] using (h i j).1),
    norm_fderiv_matrix_le_of_entries A z (hA.differentiable (by simp) z) Q hQ₀ (fun i j => (h i j).2)⟩

theorem DirichletMultiplierForcingBudget.enlarge
    {A : X dim → Mat dim} {m : SmoothData dim} {J C C' : ℝ} (hJ : 0 ≤ J)
    (h : DirichletMultiplierForcingBudget A m J C) (hCC' : C ≤ C') :
    DirichletMultiplierForcingBudget A m J C' := by
  intro n l a b ha hb u w s q t p hs hq ht hp hA hB v hv hV
  refine (h a b ha hb u w s q t p hs hq ht hp hA hB v hv hV).trans (mul_le_mul_of_nonneg_right hCC' ?_)
  exact add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hs i) (hq i)) (norm_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (mul_nonneg (ht i) (hp i)) hJ) (norm_nonneg _))

/-- Divergence and Gauss-weight estimates for one coefficient extension,
    with their common radius and angular bounds. -/
structure RotatedMultiplierPointBounds (d : Data dim) (y : X dim)
    (A : X dim → Mat dim) (W D : SmoothData dim) (C G F : ℝ) : Prop where
  coefficient_eq : EqOn A
    (fun z => firstNormalVelocityCoefficient d y (d.radius y • frameVector d.frame y z))
    (ball (0 : X dim) (5/4))
  radius_pos : 0 < d.radius y
  radius_le_one : d.radius y ≤ 1
  symmetric : ∀ z ∈ ball (0 : X dim) 1, (A z).IsSymm
  flat_divergence : SmoothDirichletDivergenceBudget (fun _ => (1 : Mat dim)) (fun v => ‖smoothSobolev v‖) C
  divergence : SmoothDirichletDivergenceBudget A (fun v => ‖smoothSobolev v‖) C
  forcing : ∀ (b : SmoothData dim) (J : ℝ), 0 ≤ J → SmoothMultiplierJetBound b J →
    DirichletMultiplierForcingBudget (fun _ => 1) b J C ∧ DirichletMultiplierForcingBudget A b J C
  coefficient_bound : SmoothCoefficientC1Bound A G
  difference_bound : SmoothCoefficientC1Bound (A - (fun _ => 1)) (G*d.radius y)
  conormal_weight : ∀ v : SmoothData dim, EqOn (smoothBallConormal A v.1)
    (fun z => W.1 z*fderiv ℝ v.1 z z) (standardSphere dim)
  weight_eq : ∀ z, W.1 z = 1+D.1 z
  weight_jets : ∀ z ∈ ball (0 : X dim) 1, (|W.1 z| ≤ F ∧ ‖fderiv ℝ W.1 z‖ ≤ F) ∧
    (|D.1 z| ≤ F*d.radius y ∧ ‖fderiv ℝ D.1 z‖ ≤ F*d.radius y)
  rotation : ∀ i j : I dim,
    let r := d.radius y
    let B := ballRotationCoefficient i j A
    let ell' := (firstDensityCenterLinear d y).comp (ballRotationGeneratorL i j)
    let L : X dim → Mat dim := fun z => ell' z • 1
    SmoothCoefficientC1Bound B (G*r) ∧ SmoothCoefficientC1Bound (B-r • L) (G*r^2) ∧
    SmoothCoefficientC1Bound L G ∧ ∃ V E : SmoothData dim,
      EqOn V.1 (sphereRotationDerivative i j W.1) (standardSphere dim) ∧
      (∀ z, V.1 z = r*ell' z+E.1 z) ∧
      (∀ z ∈ ball (0 : X dim) 1, (|V.1 z| ≤ F*r ∧ ‖fderiv ℝ V.1 z‖ ≤ F*r) ∧
        (|E.1 z| ≤ F*r^2 ∧ ‖fderiv ℝ E.1 z‖ ≤ F*r^2))

theorem uniform_actual_rotated_multiplier_point_bounds (hn : 2 ≤ dim)
    {Y Ω : Set (X dim)} (hΩ : IsOpen Ω) {m : ℕ} (hm : 4 ≤ m)
    (K ρ c₀ : ℝ) (M : Fin (m+1) → ℝ) (Cj : Fin 9 → ℝ)
    (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ η C G F : ℝ, 0 < η ∧ 0 ≤ C ∧ 1 ≤ G ∧ 0 ≤ F ∧
      ∀ floor ≥ 1,∀ ε,0 ≤ ε → ε ≤ η → ∀ d,
      Admissible Y Ω K ρ c₀ M Cj floor ε d → ∀ y ∈ Y,
      ∃ (A : X dim → Mat dim) (hA : ContDiff ℝ ∞ A)
        (S : ∀ f : SmoothData dim, ConormalTaylorSolutions A (firstDensityCenterLinear d y) f)
        (W D : SmoothData dim), RotatedMultiplierPointBounds d y A W D C G F := by
  obtain ⟨F₀,η_B,P,Q,Inv,hF₀,hη_B,hP,hQ,hInv,hInv₀,hBall⟩ :=
    uniform_normalized_ballTaylor_point_data (Y:=Y) hn hΩ hm K ρ c₀ M Cj hK hρ
  obtain ⟨η_A,P_A,Q_A,hη_A,hP_A,hQ_A,hAng⟩ :=
    uniform_actual_angular_coefficient_jets (Y:=Y) hn hΩ hm K ρ c₀ M Cj hK hρ
  obtain ⟨η_W,F_W,hη_W,hF_W,hWeight⟩ :=
    uniform_actual_angular_radial_weights (Y:=Y) hn hΩ hm K ρ c₀ M Cj hK hρ
  let a := max (fullC1OperatorBudget (dim:=dim)) (4*(dim:ℝ)^2)
  let c := (1/10:ℝ)
  let C := max (Inv*a) ((dim:ℝ)^2/c)
  let G := 1+P+Q+4*P_A+Q_A
  let F := 1+F_W
  let A₀ : X dim → Mat dim := fun _ => 1
  have hc : 0 < c := by norm_num [c]
  have hG : 1 ≤ G := by dsimp [G]; linarith only [hP,hQ,hP_A,hQ_A]
  have hC : 0 ≤ C := le_trans (by positivity : 0 ≤ (dim:ℝ)^2/c) (le_max_right _ _)
  have hCompat : Inv*fullC1OperatorBudget (dim:=dim) ≤ C ∧ (dim:ℝ)^2/c ≤ C :=
    ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) hInv).trans (le_max_left _ _),le_max_right _ _⟩
  have hF₀unit : EqOn (coefficientMatrixField 2 F₀) A₀ (ball (0:X dim) 1) :=
    fun z hz => hF₀ z (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) (ball_subset_closedBall hz))
  have hFlat := uniformlyEllipticOn_const_one_one (n:=Fin dim) (fixedBallOpens dim : Set (X dim))
  have hEll₀ : UniformlyEllipticOn (fixedBallOpens dim : Set (X dim)) (coefficientMatrixField 2 F₀) 1 1 :=
    ⟨hFlat.1,hFlat.2.1,fun z hz => hF₀unit hz ▸ hFlat.2.2 hz⟩
  have hCoer₀ (v : FixedBallH1Zero dim) :
      c*‖v‖^2 ≤ fixedBallSmoothEnergyL (contDiff_coefficientMatrixField 2 F₀).continuous
        (v : FixedBallH1 dim) (v : FixedBallH1 dim) := by
    rw [fixedBallSmoothEnergyL_eq_flat_of_eqOn _ hF₀unit]
    exact fixedBallFlatEnergyL_zero_coercive_le c (by norm_num [c]) v
  have hWeak₀ := smoothDirichletDivergenceBudget_congr hF₀unit
    (smoothDirichletDivergenceBudget_native F₀ hEll₀ Inv c C hInv₀ hc hCoer₀ hCompat).2
  have hInverse₀ (v g : SmoothData dim) (hv : EqOn v.1 0 (standardSphere dim))
      (hg : EqOn (negativeBallDivergence A₀ v.1) g.1 (ball (0:X dim) 1)) :
      ‖smoothBallSobolev 2 v‖ ≤ Inv*‖smoothBallSobolev 0 g‖ := by
    have hEq : EqOn (negativeBallDivergence (coefficientMatrixField 2 F₀) v.1) g.1 (ball (0:X dim) 1) := by
      intro z hz
      have hGerm : coefficientMatrixField 2 F₀ =ᶠ[𝓝 z] A₀ := by
        filter_upwards [isOpen_ball.mem_nhds hz] with x hx using hF₀unit hx
      exact (negativeBallDivergence_congr_germ hGerm EventuallyEq.rfl).trans (hg hz)
    exact (norm_smooth_zeroDirichlet_le_of_forcing F₀ hEll₀ v g hv hEq).trans
      (mul_le_mul_of_nonneg_right hInv₀ (norm_nonneg _))
  let η := min η_B (min η_A (min η_W 1))
  refine ⟨η,C,G,F,lt_min hη_B (lt_min hη_A (lt_min hη_W zero_lt_one)),hC,hG,by dsimp [F]; positivity,?_⟩
  intro floor hf ε he hs d hd y hy
  let r := d.radius y
  let ell := firstDensityCenterLinear d y
  have hr : 0 < r := (hd.2.2.2.2.1.2 y hy).1
  have hrε : r ≤ ε := (hd.radius_mem_Icc hf hy).2
  have htail := hs.trans (min_le_right _ _)
  have htail' := htail.trans (min_le_right _ _)
  have hr₁ := hrε.trans (htail'.trans (min_le_right _ _))
  obtain ⟨ballData⟩ := hBall floor hf ε he (hs.trans (min_le_left _ _)) d hd y hy
  let Fn := ballData.coefficient
  let lo := ballData.lo
  let hi := ballData.hi
  have hFA := ballData.coefficient_eq
  have hEll := ballData.elliptic
  have hNear := ballData.coefficient_difference
  have hInvA := ballData.inverse_norm
  have hCoerA := ballData.weak_coercivity
  let A := coefficientMatrixField 2 Fn
  let hA := contDiff_coefficientMatrixField 2 Fn
  let S (f : SmoothData dim) := Classical.choice
    (exists_conormalTaylorSolutions_of_extension Fn F₀ hF₀ (fun _ _ => rfl) hEll ell f)
  obtain ⟨_,W,D,_,hW,hWD,hDW,hRotW⟩ :=
    hWeight floor hf ε he (htail'.trans (min_le_left _ _)) d hd y hy A hA hFA
  obtain ⟨hPos,hRot⟩ := (hAng floor hf ε he (htail.trans (min_le_left _ _)) d hd y hy).2 A hA hFA
  have hDiffEq : EqOn (coefficientMatrixField 2 (Fn-F₀)) (A-A₀) (ball (0:X dim) 1) := by
    intro z hz
    rw [coefficientMatrixField_two_sub]
    change A z-coefficientMatrixField 2 F₀ z = A z-A₀ z
    rw [hF₀unit hz]
  have hAA₀ : ContDiff ℝ ∞ (A-A₀) := hA.sub contDiff_const
  have hCA₀ := SmoothCoefficientC1Bound.of_native hAA₀ (Fn-F₀) ((P+Q)*r) hNear hDiffEq
  have hCG : P+Q ≤ G := by dsimp [G]; linarith only [hP_A,hQ_A]
  have hA_G : SmoothCoefficientC1Bound A G := by
    have h := hCA₀.add (smoothCoefficientC1Bound_flat (dim:=dim) 1 le_rfl) hAA₀ contDiff_const
    rw [show A-A₀+A₀ = A by abel] at h
    exact h.enlarge (by dsimp [G]; nlinarith only
      [hP_A,hQ_A,mul_le_mul_of_nonneg_left hr₁ (add_nonneg hP hQ)])
  refine ⟨A,hA,S,W,D,⟨hFA,hr,hr₁,fun z hz => (hPos z (ball_subset_closedBall hz)).isHermitian.isSymm,
    hWeak₀,(smoothDirichletDivergenceBudget_native Fn hEll Inv c C hInvA hc hCoerA hCompat).2,
    ?_,hA_G,hCA₀.enlarge (mul_le_mul_of_nonneg_right hCG hr.le),hW,hWD,?_,?_⟩⟩
  · intro b J hJ hm'
    constructor
    · exact DirichletMultiplierForcingBudget.enlarge hJ
        (dirichletMultiplierForcingBudget_of_inverse b J Inv hJ hInv hm' hInverse₀) (le_max_left _ _)
    · have hIA (v g : SmoothData dim) (hv : EqOn v.1 0 (standardSphere dim))
          (hg : EqOn (negativeBallDivergence A v.1) g.1 (ball (0:X dim) 1)) :
          ‖smoothBallSobolev 2 v‖ ≤ Inv*‖smoothBallSobolev 0 g‖ :=
        (norm_smooth_zeroDirichlet_le_of_forcing Fn hEll v g hv hg).trans
          (mul_le_mul_of_nonneg_right hInvA (norm_nonneg _))
      have hI : DirichletMultiplierForcingBudget A b J (Inv*a) :=
        dirichletMultiplierForcingBudget_of_inverse b J Inv hJ hInv hm' hIA
      have hI' : DirichletMultiplierForcingBudget A b J C :=
        DirichletMultiplierForcingBudget.enlarge hJ hI (le_max_left _ _)
      exact @hI'
  · intro z hz
    obtain ⟨_,_,_,hD₀,hD₁⟩ := hDW z (ball_subset_closedBall hz)
    have hD' : fderiv ℝ W.1 z = fderiv ℝ D.1 z := by
      rw [show W.1 = fun x => 1+D.1 x from funext hWD,
        fderiv_fun_add (differentiableAt_const (1:ℝ)) (D.2.differentiable (by simp) z)]
      simp
    have hD'' : F_W*r ≤ F_W := by
      simpa using mul_le_mul_of_nonneg_left hr₁ hF_W
    have hNum : F_W*r ≤ F*r := mul_le_mul_of_nonneg_right (by dsimp [F]; linarith) hr.le
    refine ⟨⟨?_,?_⟩,hD₀.trans hNum,hD₁.trans hNum⟩
    · rw [hWD z]
      exact (abs_add_le _ _).trans (by rw [abs_one]; exact add_le_add le_rfl (hD₀.trans hD''))
    · rw [hD']
      exact hD₁.trans (hD''.trans (by dsimp [F]; linarith))
  · intro i j
    let B := ballRotationCoefficient i j A
    let ell' := ell.comp (ballRotationGeneratorL i j)
    let L : X dim → Mat dim := fun z => ell' z • 1
    let R := B-r • L
    let hL : ContDiff ℝ ∞ L := ell'.contDiff.smul contDiff_const
    have hBound_R : SmoothCoefficientC1Bound R (Q_A*r^2) :=
      fun z hz => (hRot i j).2 z (ball_subset_closedBall hz)
    have hBound_L : SmoothCoefficientC1Bound L (4*P_A) :=
      SmoothCoefficientC1Bound.of_linear_scalar ell' (by linarith only [(hRot i j).1,hP_A])
    have hBound_B := SmoothCoefficientC1Bound.of_affine_remainder hr.le hr₁ hQ_A
      (contDiff_ballRotationCoefficient i j hA) hL hBound_L hBound_R
    have hG' : 4*P_A+Q_A ≤ G := by dsimp [G]; linarith only [hP,hQ]
    have hLG : 4*P_A ≤ G := by linarith only [hG',hQ_A]
    have hQG : Q_A ≤ G := by linarith only [hG',hP_A]
    refine ⟨hBound_B.enlarge (mul_le_mul_of_nonneg_right hG' hr.le),
      hBound_R.enlarge (mul_le_mul_of_nonneg_right hQG (sq_nonneg r)),hBound_L.enlarge hLG,?_⟩
    obtain ⟨_,V,E,hV,hE,hJets⟩ := hRotW i j
    refine ⟨V,E,hV,hE,fun z hz => ?_⟩
    obtain ⟨hV₀,hV₁,hE₀,hE₁⟩ := hJets z (ball_subset_closedBall hz)
    exact ⟨⟨hV₀.trans (by gcongr; dsimp [F]; linarith),hV₁.trans (by gcongr; dsimp [F]; linarith)⟩,
        hE₀.trans (by gcongr; dsimp [F]; linarith),hE₁.trans (by gcongr; dsimp [F]; linarith)⟩

end CalderonN
