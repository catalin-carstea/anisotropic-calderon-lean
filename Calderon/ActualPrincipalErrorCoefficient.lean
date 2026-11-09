import Calderon.ActualDefectNorm
import Calderon.BalancedAngularShift
import Calderon.NaturalAngularAdjointIntegration

set_option autoImplicit false
noncomputable section
open Filter
open scoped ContDiff Topology InnerProductSpace
namespace OAI.AnisotropicCalderon.ActualPrincipalErrorCoefficient
open PrincipalCommutator ScalarBaseAdjoint ReferenceDensityBounds PerturbedDensityAdjoint
  ConformalDepth ActualScalarPrincipalAdjoint ActualPerturbedDefect SmoothMetricFrame
  NaturalAngularAdjoint

/-- Actual orthonormal-frame coefficient, with physical coordinate k. -/
def referenceFrameEntryFamily (g : MatrixField) (L : ℝ) (l k : Fin 3)
    (z : ℝ × R3) : ℝ := referenceMetricGramFrame g L z l k

lemma contDiff_referenceFrameEntryFamily (g : MatrixField) (hg : IsAdmissibleMetric g)
    (L : ℝ) (l k : Fin 3) : ContDiff ℝ ∞ (referenceFrameEntryFamily g L l k) :=
  (contDiff_piLp_apply (p := 2) (i := k) :
    ContDiff ℝ ∞ (fun v : R3 => v k)).comp (contDiff_referenceMetricGramFrame g hg L l)


/-- Unweighted actual a=rQ jets, derived using the actual radius and q=gamma inverse. -/
theorem exists_actual_principal_uniform_two_jet_bound (g : MatrixField)
    (hg : IsAdmissibleMetric g) (L : ℝ) (hL : 0 < L)
    (K : Set R3) (hK : IsCompact K) :
    ∃ C0 C1 C2 : ℝ, 0 < C0 ∧ 0 < C1 ∧ 0 < C2 ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ R : ℝ, 0 < R → ∀ p : ℕ, 1 ≤ p → ∀ x ∈ K,
      ∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 → ∀ h : MatrixField,
      (∀ i j, ContDiff ℝ ∞ (fun y => h y i j)) →
      (∀ i j k l, TwoJetBound (coordinateDirection k) (coordinateDirection l)
        (fun y => h y i j) x (eps * referenceRadius δ R p L x)) →
      let beta := metricDifferentialNorm (referenceMetric (dilatedMetric g lam) L)
        (fun y => Real.log (referenceRadius δ R p L y)) x
      1 ≤ beta → referenceRadius δ R p L x * beta^2 ≤ eps →
      ∀ i j k l,
        |actualPrincipalMatrix g L lam δ R p h x i j| ≤ C0 * eps / beta^2 ∧
        |directionalFDeriv (coordinateDirection k)
          (fun y => actualPrincipalMatrix g L lam δ R p h y i j) x| ≤ C1 * eps / beta ∧
        |directionalFDeriv (coordinateDirection l) (directionalFDeriv (coordinateDirection k)
          (fun y => actualPrincipalMatrix g L lam δ R p h y i j)) x| ≤ C2 * eps := by
  obtain ⟨M,hM,hbackground⟩ := exists_referenceBackground_uniform_two_jet_bound g hg L K hK
  obtain ⟨J1,hJ1,hjet1⟩ := exists_dilated_referenceRadius_fixed_uniform_radius_jet_bounds
    g hg L hL K hK 1
  obtain ⟨J2,hJ2,hjet2⟩ := exists_dilated_referenceRadius_fixed_uniform_radius_jet_bounds
    g hg L hL K hK 2
  refine ⟨M+1,(J1+2)*M*(M+1),(J2+4*J1+4)*M*(M+1),
    by positivity,by positivity,by positivity,?_⟩
  intro lam hlam δ hδ hδ1 R hR p hp x hx eps heps heps1 h hh hhjet beta hb hsmall i j k l
  let r : R3 → ℝ := referenceRadius δ R p L
  let q : R3 → ℝ := fun y => referenceInverseEntryFamily g L i j (lam,y)
  have hslice : ContDiff ℝ ∞ (fun y : R3 => (lam,y)) := contDiff_const.prodMk contDiff_id
  have hq : ContDiff ℝ ∞ q := (contDiff_referenceInverseEntryFamily g hg L i j).comp hslice
  have hqq : TwoJetBound (coordinateDirection k) (coordinateDirection l) q x M := by
    refine ⟨?_,?_,?_,?_⟩
    · exact hbackground lam hlam x hx (.inr (i,j)) (.inl ())
    · exact hbackground lam hlam x hx (.inr (i,j)) (.inr (.inl k))
    · exact hbackground lam hlam x hx (.inr (i,j)) (.inr (.inl l))
    · exact hbackground lam hlam x hx (.inr (i,j)) (.inr (.inr (k,l)))
  have hr : ContDiff ℝ ∞ r := contDiff_referenceRadius_actual δ R p L hδ hR
  have hrpos : 0 < r x := referenceRadius_pos δ R p L x hδ hR
  have hbeta : 0 < beta := by linarith
  have hre : r x ≤ eps := by nlinarith [sq_nonneg (beta-1)]
  have hepr : eps*r x ≤ 1 := by nlinarith
  have hsum : |q x+h x i j| ≤ M+1 :=
    (abs_add_le _ _).trans (add_le_add hqq.1 ((hhjet i j k l).1.trans hepr))
  have ha0 : |actualPrincipalMatrix g L lam δ R p h x i j| ≤ (M+1)*eps/beta^2 := by
    have hrsmall : r x ≤ eps/beta^2 := (le_div_iff₀ (sq_pos_of_pos hbeta)).mpr hsmall
    calc
      _ = r x * |q x+h x i j| := by
        change |r x * (q x+h x i j)| = _
        rw [abs_mul,abs_of_pos hrpos]
      _ ≤ r x*(M+1) := mul_le_mul_of_nonneg_left hsum hrpos.le
      _ ≤ (eps/beta^2)*(M+1) := mul_le_mul_of_nonneg_right hrsmall (by positivity)
      _ = _ := by ring
  have h1 := (hjet1 lam hlam δ hδ hδ1 R hR p hp x hx).1
  have h2 := (hjet2 lam hlam δ hδ hδ1 R hR p hp x hx).1
  have h1k := (abs_coordinate_first_le k r x).trans h1
  have h1l := (abs_coordinate_first_le l r x).trans h1
  have h2kl := (abs_coordinate_second_le k l r hr x).trans h2
  have hm : TwoJetBound (coordinateDirection k) (coordinateDirection l)
      (fun _ : R3 => (1 : ℝ)) x M := by
    unfold TwoJetBound directionalFDeriv
    simp only [fderiv_const_apply,ContinuousLinearMap.zero_apply,abs_zero,abs_one]
    exact ⟨hM,by linarith,by linarith,by linarith⟩
  have ht := density_principal_first_second_bounds (coordinateDirection k) (coordinateDirection l)
    (fun _ : R3 => (1:ℝ)) r q (fun y => h y i j) contDiff_const hr hq (hh i j) x
    M J1 J2 beta eps hM hJ1.le hJ2.le hb heps heps1 hrpos hsmall hm hqq (hhjet i j k l)
    (by simpa only [pow_one] using h1k) (by simpa only [pow_one] using h1l) h2kl
  have he : densityPrincipalEntry (fun _ : R3 => (1 : ℝ)) r q (fun y => h y i j) =
      (fun y => actualPrincipalMatrix g L lam δ R p h y i j) := by
    funext y
    simp only [densityPrincipalEntry,principalEntry,one_mul,r,q,actualPrincipalMatrix]
  rw [he] at ht
  exact ⟨ha0,ht.1,ht.2⟩

/-- Symmetric coefficient p_ij of [S,a partial^2], with s^k=-sum_l c_l^k A_l. -/
def principalSecondFrameCoefficient (a : MatrixField) (c : Fin 3 → Fin 3 → R3 → ℝ)
    (i j l : Fin 3) (x : R3) : ℝ :=
  ∑ k, (-(c l k x * directionalFDeriv (coordinateDirection k) (fun y => a y i j) x) +
    a x k i * directionalFDeriv (coordinateDirection k) (c l j) x +
    a x k j * directionalFDeriv (coordinateDirection k) (c l i) x)

def principalSecondFrameCoefficientDerivative (a : MatrixField)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (i j l m : Fin 3) (x : R3) : ℝ :=
  ∑ k, (-(directionalFDeriv (coordinateDirection m) (c l k) x *
      directionalFDeriv (coordinateDirection k) (fun y => a y i j) x +
    c l k x * directionalFDeriv (coordinateDirection m)
      (directionalFDeriv (coordinateDirection k) (fun y => a y i j)) x) +
    (directionalFDeriv (coordinateDirection m) (fun y => a y k i) x *
      directionalFDeriv (coordinateDirection k) (c l j) x +
      a x k i * directionalFDeriv (coordinateDirection m)
        (directionalFDeriv (coordinateDirection k) (c l j)) x) +
    (directionalFDeriv (coordinateDirection m) (fun y => a y k j) x *
      directionalFDeriv (coordinateDirection k) (c l i) x +
      a x k j * directionalFDeriv (coordinateDirection m)
        (directionalFDeriv (coordinateDirection k) (c l i)) x))

lemma directional_neg (X : R3) (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (x : R3) :
    directionalFDeriv X (fun y => -f y) x = -directionalFDeriv X f x := by
  have h := directionalFDeriv_smul X (fun _ : R3 => (-1 : ℝ)) f contDiff_const hf x
  simpa [directionalFDeriv,smul_eq_mul] using h


lemma abs_three_add_le (u v w : ℝ) : |u+v+w| ≤ |u|+|v|+|w| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)



/-- The exact actual source principal coefficient; no operator-order placeholder occurs. -/
def actualPrincipalSecondFrameCoefficient (g : MatrixField) (L lam δ R : ℝ) (p : ℕ)
    (h : MatrixField) (i j l : Fin 3) : R3 → ℝ :=
  principalSecondFrameCoefficient (actualPrincipalMatrix g L lam δ R p h)
    (fun l k x => referenceFrameEntryFamily g L l k (lam,x)) i j l



end OAI.AnisotropicCalderon.ActualPrincipalErrorCoefficient
