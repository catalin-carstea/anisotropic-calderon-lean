import Calderon.ActualMixedDensityRaisingCoefficientJets
import Calderon.ActualScalarPrincipalAdjoint

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology
namespace OAI.AnisotropicCalderon.ActualMixedDensityScalarZeroForm
open SphereHarmonic SphereHilbertDecomposition SmoothSphereFields SmoothAngularApplication
  ReferenceDensityBounds PrincipalCommutator ActualPhysicalMixedFirst ActualHorizontalNormBridge
  ActualReferenceDDHigherGeometryJets CoordinateBootstrapJets ActualMixedDensityHigherCoefficientJets
  ActualMixedDensityRaisingCoefficientJets
  AmbientAngularShift BoundedAngularShift SpectralWeightedGraph SpectralWeightComparison SectionFiveErrorForms
  NormalizedPrincipalMetric NormalizedPrincipalMetricSmooth ConformalDepth RadiusProfile ReferenceWeightedApproximation

/-- Actual inverse-metric words are included with the same compact background
frame/coframe/density/inverse-density word budget; no free principal field is used. -/
def MixedPrincipalDensityBackgroundJetBound (g : MatrixField) (L lam : ℝ)
    (x : R3) (M : ℝ) (N : ℕ) : Prop :=
  MixedBackgroundCoordinateJetBound g L lam x M N ∧
    (∀ w : List (Fin 3), w.length ≤ N → ∀ i j : Fin 3,
      |coordinateFieldWordPartial w (fun y => referenceInverseEntryFamily g L i j (lam,y)) x| ≤ M)

/-- Concrete ordered E0 scalar/density word from -a_ij partial_i partial_j
of the W-density lowering coefficient, with literal a=rQ and native A_aG. -/
def mixedDensityScalarZeroField
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (x : R3) : SphereL2 :=
  -(∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
    (referenceRadius δ R p L x * referenceNormalizedPrincipalMatrix g1 g2 L lam x i j *
      directionalFDeriv (coordinateDirection i) (directionalFDeriv (coordinateDirection j)
        (physicalMixedDensityCorrection g1 L lam (referenceNormalizedPrincipalDifference g1 g2 L lam) a)) x) •
      ambientDerivativeField hF hO hD a G hG x)

def mixedDensityScalarZeroDensity
    (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g1 g2 : MatrixField) (L lam δ R : ℝ) (p : ℕ)
    (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (x : R3) : ℝ :=
  referenceDensityFamily g1 L (lam,x) *
    ⟪mixedDensityScalarZeroField hF hO hD g1 g2 L lam δ R p G hG x,ambientSphereL2 G hG x⟫_ℝ

theorem exists_mixed_principal_density_background_jet_bound
    (g : MatrixField) (hg : IsAdmissibleMetric g) (L : ℝ)
    (K : Set R3) (hK : IsCompact K) (N : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K,
      MixedPrincipalDensityBackgroundJetBound g L lam x M N := by
  obtain ⟨MB,hMB,hB⟩ := exists_mixed_background_coordinate_jet_bound g hg L K hK N
  obtain ⟨MI,hMI,hI⟩ := exists_parameter_coordinate_word_uniform_bound
    (fun t : Fin 3 × Fin 3 => referenceInverseEntryFamily g L t.1 t.2)
    (fun t => contDiff_referenceInverseEntryFamily g hg L t.1 t.2) K hK N
  let M : ℝ := MB+MI
  have hBM : MB ≤ M := by dsimp [M]; linarith
  have hIM : MI ≤ M := by dsimp [M]; linarith
  refine ⟨M,by dsimp [M]; linarith,?_⟩
  intro lam hlam x hx
  obtain ⟨hFrame,hCoFrame,hDensity,hInverseDensity⟩ := hB lam hlam x hx
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro w hw a i
    exact (hFrame w hw a i).trans hBM
  · intro w hw u a
    exact (hCoFrame w hw u a).trans hBM
  · intro w hw
    exact (hDensity w hw).trans hBM
  · intro w hw
    exact (hInverseDensity w hw).trans hBM
  · intro w hw i j
    have h := (hI lam hlam x hx (i,j) w hw).trans hIM
    simpa only [Real.norm_eq_abs] using h

/-- Actual Q words are bounded by the genuine reference inverse plus actual h.
The source H8 convention and ordinary coordinate order are retained literally. -/
lemma abs_referenceNormalizedPrincipalMatrix_coordinate_word_le
    (g1 g2 : MatrixField) (hg1 : IsAdmissibleMetric g1) (hg2 : IsAdmissibleMetric g2)
    (L lam : ℝ) (x : R3) (eps radius M : ℝ) (N : ℕ) (hN : N ≤ 8)
    (hM : 1 ≤ M) (hsmall : eps*radius ≤ 1)
    (hgeom : MixedPrincipalDensityBackgroundJetBound g1 L lam x M N)
    (hH8 : coordinateH8 (referenceNormalizedPrincipalDifference g1 g2 L lam) x ≤ eps*radius)
    (w : List (Fin 3)) (hw : w.length ≤ N) (i j : Fin 3) :
    |coordinateFieldWordPartial w (fun y => referenceNormalizedPrincipalMatrix g1 g2 L lam y i j) x| ≤ 2*M := by
  let inv : R3 → ℝ := fun y => referenceInverseEntryFamily g1 L i j (lam,y)
  let hh : R3 → ℝ := fun y => referenceNormalizedPrincipalDifference g1 g2 L lam y i j
  have hi : ContDiff ℝ ∞ inv :=
    (contDiff_referenceInverseEntryFamily g1 hg1 L i j).comp (contDiff_const.prodMk contDiff_id)
  have hd : ContDiff ℝ ∞ hh := contDiff_referenceNormalizedPrincipalDifference_entry g1 g2 hg1 hg2 L lam i j
  have hQ : (fun y => referenceNormalizedPrincipalMatrix g1 g2 L lam y i j) =
      fun y => inv y+hh y := by
    funext y
    dsimp [inv,hh]
    simp only [referenceNormalizedPrincipalDifference,normalizedPrincipalDifference,
      referenceNormalizedPrincipalMatrix,referenceInverseEntryFamily,Matrix.sub_apply]
    ring
  have hInv : |coordinateFieldWordPartial w inv x| ≤ M := hgeom.2 w hw i j
  have hDiff : |coordinateFieldWordPartial w hh x| ≤ eps*radius :=
    abs_actual_h_coordinateFieldWordPartial_le_of_H8 g1 g2 hg1 hg2 L lam x _ hH8 w (le_trans hw hN) i j
  rw [hQ,coordinateFieldWordPartial_add w inv hh hi hd]
  calc
    _ ≤ |coordinateFieldWordPartial w inv x|+|coordinateFieldWordPartial w hh x| := abs_add_le _ _
    _ ≤ M+eps*radius := add_le_add hInv hDiff
    _ ≤ 2*M := by linarith


end OAI.AnisotropicCalderon.ActualMixedDensityScalarZeroForm
