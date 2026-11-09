import Calderon.ActualPrincipalErrorCoefficient
import Calderon.SectionFiveNormalizedSecondForm
import Calderon.AmbientAngularShift

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff Topology
namespace OAI.AnisotropicCalderon.ActualPrincipalSecondIntegration
open SphereHarmonic SphereHilbertDecomposition SpectralCoreRegularity SpectralWeightedGraph
  BaseDensityAdjoint ReferenceDensityBounds PrincipalCommutator NaturalAngularAdjoint
  AngularShiftGraph HarmonicDerivativeOperator BalancedAngularShift
  ActualPrincipalErrorCoefficient ActualScalarPrincipalAdjoint
  ActualPerturbedDefect PerturbedDensityAdjoint ConformalDepth
  SectionFiveErrorForms

lemma contDiff_principalSecondFrameCoefficient (a : MatrixField)
    (c : Fin 3 → Fin 3 → R3 → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hc : ∀ l k, ContDiff ℝ ∞ (c l k)) (i j l : Fin 3) :
    ContDiff ℝ ∞ (principalSecondFrameCoefficient a c i j l) := by
  unfold principalSecondFrameCoefficient
  apply ContDiff.sum
  intro k hk
  exact (((hc l k).mul (contDiff_directionalFDeriv (coordinateDirection k) _ (ha i j))).neg.add
    ((ha k i).mul (contDiff_directionalFDeriv (coordinateDirection k) _ (hc l j)))).add
    ((ha k j).mul (contDiff_directionalFDeriv (coordinateDirection k) _ (hc l i)))

lemma contDiff_actualPrincipalSecondFrameCoefficient (g : MatrixField)
    (hg : IsAdmissibleMetric g) (L lam δ R : ℝ) (p : ℕ) (h : MatrixField)
    (hδ : 0 < δ) (hR : 0 < R) (hh : ∀ i j, ContDiff ℝ ∞ (fun x => h x i j))
    (i j l : Fin 3) : ContDiff ℝ ∞ (actualPrincipalSecondFrameCoefficient g L lam δ R p h i j l) :=
  contDiff_principalSecondFrameCoefficient _ _
    (contDiff_actualPrincipalMatrix_entry g hg L lam δ R p h hδ hR hh)
    (fun l k => (contDiff_referenceFrameEntryFamily g hg L l k).comp
      (contDiff_const.prodMk contDiff_id)) i j l


/-- The adjoint output is explicitly constructed from genuine raising fields. -/
def actualPrincipalSecondAdjointField (g : MatrixField) (L lam δ R : ℝ) (p : ℕ)
    (h : MatrixField) (raising : Fin 3 → R3 → SphereL2) (i j : Fin 3) : R3 → SphereL2 :=
  fun x => ∑ l, actualPrincipalSecondFrameCoefficient g L lam δ R p h i j l x • raising l x



lemma directionalDeriv_fixed_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (X : R3) (u : R3 → E) (hu : ContDiff ℝ ∞ u) (x : R3) :
    fderiv ℝ (fun y => T (u y)) x X = T (fderiv ℝ u x X) := by
  have hd := T.hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt
  change (fderiv ℝ (T ∘ u) x) X = _
  rw [hd.fderiv]
  rfl

/-- Differentiation in a fixed base direction preserves the actual unbounded angular graph. -/
lemma directionalDeriv_sphereDerivativeGraph (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (l : Fin 3)
    (X : R3) (u d : R3 → SphereL2) (hu : ContDiff ℝ ∞ u) (hd : ContDiff ℝ ∞ d)
    (hgraph : ∀ x, (u x,d x) ∈ sphereDerivativeGraph hF hO hD l) (x : R3) :
    (directionalDeriv X u x,directionalDeriv X d x) ∈ sphereDerivativeGraph hF hO hD l := by
  intro k
  have he : (fun y => sphereHarmonicCoordinate hO hD k (d y)) =
      fun y => harmonicDerivative hF k l (sphereHarmonicCoordinate hO hD (k+1) (u y)) :=
    funext (fun y => hgraph y k)
  have hdiff := congrArg (fun f => fderiv ℝ f x X) he
  rw [directionalDeriv_fixed_clm _ X d hd x,
    directionalDeriv_fixed_clm (harmonicDerivative hF k l) X
      (fun y => sphereHarmonicCoordinate hO hD (k+1) (u y))
      ((sphereHarmonicCoordinate hO hD (k+1)).contDiff.comp hu) x,
    directionalDeriv_fixed_clm _ X u hu x] at hdiff
  exact hdiff

lemma second_directionalDeriv_sphereDerivativeGraph (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (l : Fin 3)
    (X Y : R3) (u d : R3 → SphereL2) (hu : ContDiff ℝ ∞ u) (hd : ContDiff ℝ ∞ d)
    (hgraph : ∀ x, (u x,d x) ∈ sphereDerivativeGraph hF hO hD l) (x : R3) :
    (directionalDeriv X (directionalDeriv Y u) x,
      directionalDeriv X (directionalDeriv Y d) x) ∈ sphereDerivativeGraph hF hO hD l :=
  directionalDeriv_sphereDerivativeGraph hF hO hD l X _ _
    (contDiff_directionalDeriv Y u hu) (contDiff_directionalDeriv Y d hd)
    (directionalDeriv_sphereDerivativeGraph hF hO hD l Y u d hu hd hgraph) x

/-- Exact transpose of the actual p angular term, with every ordered tensor slot retained. -/
lemma actual_principal_second_transpose (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (g : MatrixField) (L lam δ R : ℝ) (p : ℕ) (h : MatrixField)
    (phi : R3 → SphereL2) (derivative raising : Fin 3 → R3 → SphereL2)
    (hphi : ContDiff ℝ ∞ phi) (hd : ∀ l, ContDiff ℝ ∞ (derivative l))
    (hdgraph : ∀ l x, (phi x,derivative l x) ∈ sphereDerivativeGraph hF hO hD l)
    (hrgraph : ∀ l x, (phi x,raising l x) ∈ sphereRaisingGraph hF hO hD l)
    (i j : Fin 3) (x : R3) :
    ⟪∑ l, actualPrincipalSecondFrameCoefficient g L lam δ R p h i j l x •
        directionalDeriv (coordinateDirection i) (directionalDeriv (coordinateDirection j)
          (derivative l)) x,phi x⟫_ℝ =
      ⟪directionalDeriv (coordinateDirection i) (directionalDeriv (coordinateDirection j) phi) x,
        actualPrincipalSecondAdjointField g L lam δ R p h raising i j x⟫_ℝ := by
  simp only [actualPrincipalSecondAdjointField,inner_sum, sum_inner,
    real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro l hl
  rw [sphereDerivativeGraph_inner_adjoint hF hO hD l _ _ _ _
    (second_directionalDeriv_sphereDerivativeGraph hF hO hD l
      (coordinateDirection i) (coordinateDirection j) phi (derivative l) hphi (hd l) (hdgraph l) x)
    (hrgraph l x)]

/-- The raw, unnormalized actual principal contribution, before the source factor two. -/
def actualPrincipalSecondForm (g : MatrixField) (L lam δ R : ℝ) (p : ℕ) (h : MatrixField)
    (phi : R3 → SphereL2) (derivative : Fin 3 → R3 → SphereL2) (i j : Fin 3) : ℝ :=
  ∫ x, referenceDensityFamily g L (lam,x) *
    ⟪∑ l, actualPrincipalSecondFrameCoefficient g L lam δ R p h i j l x •
      directionalDeriv (coordinateDirection i) (directionalDeriv (coordinateDirection j)
        (derivative l)) x,phi x⟫_ℝ



end OAI.AnisotropicCalderon.ActualPrincipalSecondIntegration
