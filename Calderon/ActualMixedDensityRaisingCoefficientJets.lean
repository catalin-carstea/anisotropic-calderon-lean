import Calderon.ActualMixedDensityHigherCoefficientJets

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology InnerProductSpace
namespace OAI.AnisotropicCalderon.ActualMixedDensityRaisingCoefficientJets
open SphereHarmonic SphereHilbertDecomposition SmoothSphereFields SmoothAngularApplication
  SmoothMetricFrame ReferenceDensityBounds PrincipalCommutator ActualPhysicalMixedFirst ActualHorizontalNormBridge
  ActualReferenceDDHigherGeometryJets ActualCoordinateOrderedH8 CoordinateBootstrapJets
  ActualMixedDensityHigherCoefficientJets ActualNormalizedSecondModelErrorAssembly
  ActualRawMixedPrincipalCollection NormalizedPrincipalMetric NormalizedPrincipalMetricSmooth

/-- The actual W-density lowering coefficient against B_i+2t_i raising.
The sign in physicalMixedDensityCorrection and the ordered mixed factor are retained. -/
def mixedDensityRaisingCoefficient (g1 g2 : MatrixField) (L lam : ℝ)
    (i a b : Fin 3) (x : R3) : ℝ :=
  physicalMixedDensityCorrection g1 L lam (referenceNormalizedPrincipalDifference g1 g2 L lam) a x *
    (physicalMixedFirstCoefficient g1 L lam (referenceNormalizedPrincipalDifference g1 g2 L lam) b i x +
      2*referenceMetricGramFrame g1 L (lam,x) b i)

def mixedDensityCorrectionJetConstant (N : ℕ) : ℝ :=
  18*(2 : ℝ)^N*((2 : ℝ)^(N+1))^2

def mixedDensityRaisingCoefficientJetConstant (N : ℕ) : ℝ :=
  18*((2 : ℝ)^N)^2*((2 : ℝ)^(N+1))^2*(6*(2 : ℝ)^N+2)

/-- Exact native density correction; the whole mu derivative remains in every term. -/
lemma physicalMixedDensityCorrection_eq_weighted_divergence
    (g1 g2 : MatrixField) (L lam : ℝ) (a : Fin 3) :
    physicalMixedDensityCorrection g1 L lam (referenceNormalizedPrincipalDifference g1 g2 L lam) a =
      fun x => -(∑ j : Fin 3, (referenceDensityFamily g1 L (lam,x))⁻¹ *
        directionalFDeriv (coordinateDirection j)
          (fun y => referenceDensityFamily g1 L (lam,y) *
            physicalMixedFirstCoefficient g1 L lam (referenceNormalizedPrincipalDifference g1 g2 L lam) a j y) x) := by
  funext x
  unfold physicalMixedDensityCorrection frameDensityCorrection
  simp only [neg_mul,Finset.mul_sum,← Finset.sum_neg_distrib]


/-- Higher actual W-density scalar jets, derived from H8 and genuine actual
mu/mu-inverse/coframe words. No density derivative is dropped. -/
theorem abs_physicalMixedDensityCorrection_coordinate_word_le
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1) (hg2 : IsAdmissibleMetric g2)
    (L lam : ℝ) (x : R3) (eps radius M : ℝ) (N : ℕ) (hN : N+1 ≤ 8)
    (heps : 0 ≤ eps) (hradius : 0 ≤ radius) (hM : 0 ≤ M)
    (hgeom : MixedBackgroundCoordinateJetBound g1 L lam x M (N+1))
    (hH8 : coordinateH8 (referenceNormalizedPrincipalDifference g1 g2 L lam) x ≤ eps*radius)
    (w : List (Fin 3)) (hw : w.length ≤ N) (a : Fin 3) :
    |coordinateFieldWordPartial w
      (physicalMixedDensityCorrection g1 L lam (referenceNormalizedPrincipalDifference g1 g2 L lam) a) x| ≤
      mixedDensityCorrectionJetConstant N*M^3*eps*radius := by
  let mu : R3 → ℝ := fun y => referenceDensityFamily g1 L (lam,y)
  let mui : R3 → ℝ := fun y => (referenceDensityFamily g1 L (lam,y))⁻¹
  let m : Fin 3 → R3 → ℝ := fun j => physicalMixedFirstCoefficient g1 L lam
    (referenceNormalizedPrincipalDifference g1 g2 L lam) a j
  let dm : Fin 3 → R3 → ℝ := fun j => directionalFDeriv (coordinateDirection j) (fun y => mu y*m j y)
  let q : Fin 3 → R3 → ℝ := fun j y => mui y*dm j y
  let B : ℝ := 6*(2 : ℝ)^(N+1)*M*eps*radius
  let A : ℝ := (2 : ℝ)^(N+1)*M*B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm : ContDiff ℝ ∞ mu :=
    (contDiff_referenceDensityFamily g1 hg1 L).comp (contDiff_const.prodMk contDiff_id)
  have hmi : ContDiff ℝ ∞ mui :=
    (contDiff_referenceDensityFamily_inv g1 hg1 L).comp (contDiff_const.prodMk contDiff_id)
  have hmc (j : Fin 3) : ContDiff ℝ ∞ (m j) := contDiff_physicalMixedFirstCoefficient g1 hg1 L lam _
    (fun u v => contDiff_referenceNormalizedPrincipalDifference_entry g1 g2 hg1 hg2 L lam u v) a j
  have hdm (j : Fin 3) : ContDiff ℝ ∞ (dm j) :=
    contDiff_directionalFDeriv (coordinateDirection j) _ (hm.mul (hmc j))
  have hq (j : Fin 3) : ContDiff ℝ ∞ (q j) := hmi.mul (hdm j)
  have hprod (j : Fin 3) (v : List (Fin 3)) (hv : v.length ≤ N+1) :
      |coordinateFieldWordPartial v (fun y => mu y*m j y) x| ≤ A := by
    have h := abs_coordinateFieldWordPartial_mul_le v mu (m j) hm (hmc j) x M B hM hB
      (fun z hz => hgeom.2.2.1 z (le_trans hz hv))
      (fun z hz => abs_physicalMixedFirstCoefficient_coordinate_word_le g1 g2 hg1 hg2 L lam x
        eps radius M (N+1) hN heps hradius hM hgeom hH8 z (le_trans hz hv) a j)
    have hpow : (2 : ℝ)^v.length ≤ (2 : ℝ)^(N+1) := pow_le_pow_right₀ (by norm_num) hv
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hM) hB)
  have ht (j : Fin 3) : |coordinateFieldWordPartial w (q j) x| ≤ (2 : ℝ)^N*M*A := by
    have hdj (v : List (Fin 3)) (hv : v.length ≤ w.length) :
        |coordinateFieldWordPartial v (dm j) x| ≤ A := by
      have h := hprod j (v++[j]) (by simp only [List.length_append,List.length_singleton]; omega)
      simpa only [coordinateFieldWordPartial_append,coordinateFieldWordPartial,dm] using h
    have h := abs_coordinateFieldWordPartial_mul_le w mui (dm j) hmi (hdm j) x M A hM hA
      (fun v hv => hgeom.2.2.2 v (by omega)) hdj
    have hpow : (2 : ℝ)^w.length ≤ (2 : ℝ)^N := pow_le_pow_right₀ (by norm_num) hw
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hM) hA)
  have hdEq : physicalMixedDensityCorrection g1 L lam (referenceNormalizedPrincipalDifference g1 g2 L lam) a =
      fun y => (-1 : ℝ)*(∑ j : Fin 3, q j y) := by
    rw [physicalMixedDensityCorrection_eq_weighted_divergence]
    funext y
    dsimp [q,dm,mui,mu,m]
    ring
  rw [hdEq,coordinateFieldWordPartial_const_mul w (-1) _ (ContDiff.sum (fun j _ => hq j)),
    coordinateFieldWordPartial_sum w q hq,abs_mul]
  rw [show |(-1 : ℝ)|=1 by norm_num,one_mul]
  calc
    _ ≤ ∑ j : Fin 3, |coordinateFieldWordPartial w (q j) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (2 : ℝ)^N*M*A := Finset.sum_le_sum (fun j _ => ht j)
    _ = _ := by simp only [Fin.sum_univ_three]; dsimp [A,B,mixedDensityCorrectionJetConstant]; ring


end OAI.AnisotropicCalderon.ActualMixedDensityRaisingCoefficientJets
