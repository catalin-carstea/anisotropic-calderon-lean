import Calderon.ActualScalarPrincipalSelfCommutator
import Calderon.ActualPrincipalSecondIntegration

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace
namespace OAI.AnisotropicCalderon.ActualRawMixedPrincipalCollection
open PrincipalCommutator ScalarBaseAdjoint ReferenceDensityBounds ActualScalarPrincipalAdjoint
  ActualPerturbedDefect ActualPrincipalErrorCoefficient ActualScalarPrincipalSelfCommutator
  ActualPrincipalSecondIntegration NaturalAngularAdjoint
  SmoothAngularApplication

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Literal coordinate first-base part of T0 dagger, on constructed angular derivative outputs. -/
def frameLoweringFirst (c : Fin 3 → Fin 3 → R3 → ℝ) (d : Fin 3 → R3 → E)
    (x : R3) : E :=
  ∑ l, ∑ k, (-c l k x) • directionalFDeriv (coordinateDirection k) (d l) x

/-- The raw first-base/principal commutator, before source factors or estimates. -/
def frameLoweringFirstPrincipalCommutator (a : MatrixField)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (d : Fin 3 → R3 → E) (x : R3) : E :=
  frameLoweringFirst c (fun l => scalarSecondBase coordinateDirection a (d l)) x-
    scalarSecondBase coordinateDirection a (frameLoweringFirst c d) x

def framePrincipalSecondPart (a : MatrixField) (c : Fin 3 → Fin 3 → R3 → ℝ)
    (d : Fin 3 → R3 → E) (x : R3) : E :=
  ∑ i, ∑ j, ∑ l, principalSecondFrameCoefficient a c i j l x •
    directionalFDeriv (coordinateDirection i) (directionalFDeriv (coordinateDirection j) (d l)) x

/-- Literal remaining first-base term. It is not supplied with a desired form bound. -/
def framePrincipalFirstRemainder (a : MatrixField) (c : Fin 3 → Fin 3 → R3 → ℝ)
    (d : Fin 3 → R3 → E) (x : R3) : E :=
  ∑ l, ∑ k, ∑ i, ∑ j,
    (a x i j*directionalFDeriv (coordinateDirection i)
      (directionalFDeriv (coordinateDirection j) (c l k)) x) •
        directionalFDeriv (coordinateDirection k) (d l) x







/-- Coordinate raising first part T0. Angular outputs are constructed separately. -/
def frameRaisingFirst (c : Fin 3 → Fin 3 → R3 → ℝ) (r : Fin 3 → R3 → E)
    (x : R3) : E :=
  ∑ l, ∑ k, c l k x • directionalFDeriv (coordinateDirection k) (r l) x

/-- Density remains inside every base derivative of the natural coordinate T0 adjoint. -/
def frameRaisingFirstAdjoint (mu : R3 → ℝ) (c : Fin 3 → Fin 3 → R3 → ℝ)
    (d : Fin 3 → R3 → E) (x : R3) : E :=
  ∑ l, ∑ k, (-((mu x)⁻¹)) • directionalFDeriv (coordinateDirection k)
    (fun y => (mu y*c l k y) • d l y) x

/-- Actual density/frame correction, distinct from scalar adjointZeroCoefficient. -/
def frameDensityCorrection (mu : R3 → ℝ) (c : Fin 3 → Fin 3 → R3 → ℝ)
    (l : Fin 3) (x : R3) : ℝ :=
  (-((mu x)⁻¹)) * ∑ k, directionalFDeriv (coordinateDirection k) (fun y => mu y*c l k y) x

def frameDensityZero (mu : R3 → ℝ) (c : Fin 3 → Fin 3 → R3 → ℝ)
    (d : Fin 3 → R3 → E) (x : R3) : E := ∑ l, frameDensityCorrection mu c l x • d l x

/-- Literal one-sided [T0 dagger,U2] on angular derivative outputs. -/
def rawCoordinateMixedLeft (mu : R3 → ℝ) (a : MatrixField)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (d : Fin 3 → R3 → E) (x : R3) : E :=
  frameRaisingFirstAdjoint mu c (fun l => scalarSecondBase coordinateDirection a (d l)) x-
    scalarSecondBase coordinateDirection a (frameRaisingFirstAdjoint mu c d) x

/-- Literal adjoint partner [U2 dagger,T0] on angular raising outputs. -/
def rawCoordinateMixedRight (mu : R3 → ℝ) (a : MatrixField)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (r : Fin 3 → R3 → E) (x : R3) : E :=
  scalarSecondBaseAdjoint coordinateDirection mu a (frameRaisingFirst c r) x-
    frameRaisingFirst c (fun l => scalarSecondBaseAdjoint coordinateDirection mu a (r l)) x

lemma frame_adjoint_term_coefficient (mu c : R3 → ℝ) (d : R3 → E)
    (hm : ContDiff ℝ ∞ mu) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (hp : ∀ y, mu y ≠ 0) (k : Fin 3) (x : R3) :
    (-((mu x)⁻¹)) • directionalFDeriv (coordinateDirection k)
      (fun y => (mu y*c y) • d y) x =
      (-c x) • directionalFDeriv (coordinateDirection k) d x+
      ((-((mu x)⁻¹))*directionalFDeriv (coordinateDirection k) (fun y => mu y*c y) x) • d x := by
  rw [directionalFDeriv_smul _ _ _ (hm.mul hc) hd,smul_add,smul_smul,smul_smul]
  have he : -((mu x)⁻¹)*(mu x*c x) = -c x := by
    field_simp [hp x]
  rw [he]
  exact add_comm _ _

lemma frameRaisingFirstAdjoint_coefficient_form (mu : R3 → ℝ)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (d : Fin 3 → R3 → E)
    (hm : ContDiff ℝ ∞ mu) (hc : ∀ l k, ContDiff ℝ ∞ (c l k))
    (hd : ∀ l, ContDiff ℝ ∞ (d l)) (hp : ∀ y, mu y ≠ 0) (x : R3) :
    frameRaisingFirstAdjoint mu c d x = frameLoweringFirst c d x+frameDensityZero mu c d x := by
  have ht (l k : Fin 3) := frame_adjoint_term_coefficient mu (c l k) (d l) hm (hc l k) (hd l) hp k x
  simp only [frameRaisingFirstAdjoint,ht,Finset.sum_add_distrib]
  simp only [frameLoweringFirst,frameDensityZero,frameDensityCorrection,
    Finset.mul_sum,Finset.sum_smul]

lemma contDiff_frameRaisingFirst (c : Fin 3 → Fin 3 → R3 → ℝ)
    (r : Fin 3 → R3 → E) (hc : ∀ l k, ContDiff ℝ ∞ (c l k))
    (hr : ∀ l, ContDiff ℝ ∞ (r l)) : ContDiff ℝ ∞ (frameRaisingFirst c r) :=
  ContDiff.sum (fun l _ => ContDiff.sum (fun k _ =>
    (hc l k).smul (contDiff_directionalFDeriv _ _ (hr l))))

lemma contDiff_frameRaisingFirstAdjoint (mu : R3 → ℝ)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (d : Fin 3 → R3 → E)
    (hm : ContDiff ℝ ∞ mu) (hc : ∀ l k, ContDiff ℝ ∞ (c l k))
    (hd : ∀ l, ContDiff ℝ ∞ (d l)) (hp : ∀ y, mu y ≠ 0) :
    ContDiff ℝ ∞ (frameRaisingFirstAdjoint mu c d) :=
  ContDiff.sum (fun l _ => ContDiff.sum (fun k _ =>
    (hm.inv hp).neg.smul (contDiff_directionalFDeriv _ _ ((hm.mul (hc l k)).smul (hd l)))))

lemma hasCompactSupport_frameRaisingFirst (c : Fin 3 → Fin 3 → R3 → ℝ)
    (r : Fin 3 → R3 → E) (hr : ∀ l, HasCompactSupport (r l)) :
    HasCompactSupport (frameRaisingFirst c r) := by
  have ht := HasCompactSupport.finset_sum (s := Finset.univ) (fun l _ =>
    HasCompactSupport.finset_sum (s := Finset.univ) (fun k _ =>
      ((hr l).fderiv_apply (𝕜 := ℝ) (coordinateDirection k)).smul_left (f := c l k)))
  convert ht using 1
  funext x
  simp only [frameRaisingFirst,directionalFDeriv,Finset.sum_apply,Pi.smul_apply']

lemma hasCompactSupport_frameRaisingFirstAdjoint (mu : R3 → ℝ)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (d : Fin 3 → R3 → E)
    (hd : ∀ l, HasCompactSupport (d l)) :
    HasCompactSupport (frameRaisingFirstAdjoint mu c d) := by
  have ht := HasCompactSupport.finset_sum (s := Finset.univ) (fun l _ =>
    HasCompactSupport.finset_sum (s := Finset.univ) (fun k _ =>
      (((hd l).smul_left (f := fun y => mu y*c l k y)).fderiv_apply
        (𝕜 := ℝ) (coordinateDirection k)).smul_left (f := fun y => -((mu y)⁻¹))))
  convert ht using 1
  funext x
  simp only [frameRaisingFirstAdjoint,directionalFDeriv,Finset.sum_apply,Pi.smul_apply',Pi.smul_def']


open SphereHarmonic SphereHilbertDecomposition SpectralCoreRegularity SpectralWeightedGraph
  AngularShiftGraph HarmonicDerivativeOperator BaseDensityAdjoint

/-- Fixed base differentiation preserves the genuine maximal raising graph. -/
lemma directionalFDeriv_sphereRaisingGraph (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (l : Fin 3)
    (X : R3) (u r : R3 → SphereL2) (hu : ContDiff ℝ ∞ u) (hr : ContDiff ℝ ∞ r)
    (hgraph : ∀ y, (u y,r y) ∈ sphereRaisingGraph hF hO hD l) (x : R3) :
    (directionalFDeriv X u x,directionalFDeriv X r x) ∈ sphereRaisingGraph hF hO hD l := by
  constructor
  · have he : (fun y => sphereHarmonicCoordinate hO hD 0 (r y)) = fun _ : R3 => 0 :=
      funext (fun y => (hgraph y).1)
    have hdiff := congrArg (fun f => fderiv ℝ f x X) he
    rw [directionalDeriv_fixed_clm _ X r hr x] at hdiff
    simpa only [fderiv_const_apply,ContinuousLinearMap.zero_apply,directionalFDeriv] using hdiff
  · intro m
    have he : (fun y => sphereHarmonicCoordinate hO hD (m+1) (r y)) =
        fun y => harmonicDerivativeAdjoint hF m l (sphereHarmonicCoordinate hO hD m (u y)) :=
      funext (fun y => (hgraph y).2 m)
    have hdiff := congrArg (fun f => fderiv ℝ f x X) he
    rw [directionalDeriv_fixed_clm _ X r hr x,
      directionalDeriv_fixed_clm (harmonicDerivativeAdjoint hF m l) X
        (fun y => sphereHarmonicCoordinate hO hD m (u y))
        ((sphereHarmonicCoordinate hO hD m).contDiff.comp hu) x,
      directionalDeriv_fixed_clm _ X u hu x] at hdiff
    exact hdiff

lemma second_directionalFDeriv_sphereRaisingGraph (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (l : Fin 3)
    (X Y : R3) (u r : R3 → SphereL2) (hu : ContDiff ℝ ∞ u) (hr : ContDiff ℝ ∞ r)
    (hgraph : ∀ y, (u y,r y) ∈ sphereRaisingGraph hF hO hD l) (x : R3) :
    (directionalFDeriv X (directionalFDeriv Y u) x,
      directionalFDeriv X (directionalFDeriv Y r) x) ∈ sphereRaisingGraph hF hO hD l :=
  directionalFDeriv_sphereRaisingGraph hF hO hD l X _ _
    (contDiff_directionalFDeriv Y u hu) (contDiff_directionalFDeriv Y r hr)
    (directionalFDeriv_sphereRaisingGraph hF hO hD l Y u r hu hr hgraph) x

lemma scalarSecondBase_sphereDerivativeGraph (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (l : Fin 3)
    (a : MatrixField) (u d : R3 → SphereL2) (hu : ContDiff ℝ ∞ u) (hd : ContDiff ℝ ∞ d)
    (hgraph : ∀ y, (u y,d y) ∈ sphereDerivativeGraph hF hO hD l) (x : R3) :
    (scalarSecondBase coordinateDirection a u x,scalarSecondBase coordinateDirection a d x) ∈
      sphereDerivativeGraph hF hO hD l := by
  intro m
  simp only [scalarSecondBase,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z => (a x i j) • z)
    (second_directionalDeriv_sphereDerivativeGraph hF hO hD l
      (coordinateDirection i) (coordinateDirection j) u d hu hd hgraph x m)

/-- The actual density adjoint also preserves the genuine raising graph. -/
lemma scalarSecondBaseAdjoint_sphereRaisingGraph (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (l : Fin 3)
    (mu : R3 → ℝ) (a : MatrixField) (u r : R3 → SphereL2)
    (hm : ContDiff ℝ ∞ mu) (ha : ∀ i j, ContDiff ℝ ∞ (fun y => a y i j))
    (hu : ContDiff ℝ ∞ u) (hr : ContDiff ℝ ∞ r)
    (hgraph : ∀ y, (u y,r y) ∈ sphereRaisingGraph hF hO hD l) (x : R3) :
    (scalarSecondBaseAdjoint coordinateDirection mu a u x,
      scalarSecondBaseAdjoint coordinateDirection mu a r x) ∈ sphereRaisingGraph hF hO hD l := by
  have hweighted (i j : Fin 3) (y : R3) :
      ((mu y*a y i j) • u y,(mu y*a y i j) • r y) ∈ sphereRaisingGraph hF hO hD l :=
    (sphereRaisingGraph hF hO hD l).smul_mem _ (hgraph y)
  have hsecond (i j : Fin 3) := second_directionalFDeriv_sphereRaisingGraph hF hO hD l
    (coordinateDirection j) (coordinateDirection i)
    (fun y => (mu y*a y i j) • u y) (fun y => (mu y*a y i j) • r y)
    ((hm.mul (ha i j)).smul hu) ((hm.mul (ha i j)).smul hr) (hweighted i j) x
  have hzero (i j : Fin 3) : sphereHarmonicCoordinate hO hD 0
      (directionalFDeriv (coordinateDirection j) (directionalFDeriv (coordinateDirection i)
        (fun y => (mu y*a y i j) • r y)) x) = 0 := (hsecond i j).1
  constructor
  · simp only [scalarSecondBaseAdjoint,map_smul,map_sum,hzero,Finset.sum_const_zero,smul_zero]
  · intro m
    simp only [scalarSecondBaseAdjoint,map_smul,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact (hsecond i j).2 m

lemma raising_derivative_inner_transport (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (l : Fin 3)
    (X : R3) (u r w d : R3 → SphereL2)
    (hu : ContDiff ℝ ∞ u) (hr : ContDiff ℝ ∞ r)
    (hru : ∀ y, (u y,r y) ∈ sphereRaisingGraph hF hO hD l)
    (hdw : ∀ y, (w y,d y) ∈ sphereDerivativeGraph hF hO hD l) (x : R3) :
    ⟪directionalFDeriv X r x,w x⟫_ℝ = ⟪directionalFDeriv X u x,d x⟫_ℝ := by
  calc
    _ = ⟪w x,directionalFDeriv X r x⟫_ℝ := real_inner_comm _ _
    _ = ⟪d x,directionalFDeriv X u x⟫_ℝ :=
      (sphereDerivativeGraph_inner_adjoint hF hO hD l _ _ _ _ (hdw x)
        (directionalFDeriv_sphereRaisingGraph hF hO hD l X u r hu hr hru x)).symm
    _ = _ := real_inner_comm _ _

/-- Genuine compact adjunction of one coordinate raising term. -/
lemma compact_frameRaisingFirst_term_adjoint (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (l k : Fin 3)
    (mu c : R3 → ℝ) (u r w d : R3 → SphereL2)
    (hm : ContDiff ℝ ∞ mu) (hc : ContDiff ℝ ∞ c)
    (hu : ContDiff ℝ ∞ u) (hr : ContDiff ℝ ∞ r) (hd : ContDiff ℝ ∞ d)
    (hcu : HasCompactSupport u) (hp : ∀ y, 0 < mu y)
    (hru : ∀ y, (u y,r y) ∈ sphereRaisingGraph hF hO hD l)
    (hdw : ∀ y, (w y,d y) ∈ sphereDerivativeGraph hF hO hD l) :
    (∫ x : R3, mu x*c x*⟪directionalFDeriv (coordinateDirection k) r x,w x⟫_ℝ) =
      ∫ x : R3, mu x*⟪u x,(-((mu x)⁻¹)) • directionalFDeriv (coordinateDirection k)
        (fun y => (mu y*c y) • d y) x⟫_ℝ := by
  have he : (fun x => mu x*c x*⟪directionalFDeriv (coordinateDirection k) r x,w x⟫_ℝ) =
      fun x => mu x*c x*⟪directionalFDeriv (coordinateDirection k) u x,d x⟫_ℝ :=
    funext (fun x => congrArg (fun t => mu x*c x*t)
      (raising_derivative_inner_transport hF hO hD l (coordinateDirection k) u r w d hu hr hru hdw x))
  rw [he]
  have h := compact_weighted_first_adjoint (coordinateDirection k) mu c u d hm hc hu hd hcu
  change (∫ x : R3, mu x*c x*⟪directionalFDeriv (coordinateDirection k) u x,d x⟫_ℝ) = _ at h
  rw [h,← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [real_inner_smul_right,real_inner_comm,mul_neg,← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt (hp x)),one_mul,neg_one_mul,
    BaseDensityAdjoint.directionalDeriv,directionalFDeriv]

/-- Genuine compact adjunction of constructed coordinate T0 and its density adjoint. -/
theorem compact_frameRaisingFirst_adjoint (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (mu : R3 → ℝ) (c : Fin 3 → Fin 3 → R3 → ℝ)
    (u w : R3 → SphereL2) (r d : Fin 3 → R3 → SphereL2)
    (hm : ContDiff ℝ ∞ mu) (hc : ∀ l k, ContDiff ℝ ∞ (c l k))
    (hu : ContDiff ℝ ∞ u) (hr : ∀ l, ContDiff ℝ ∞ (r l))
    (hd : ∀ l, ContDiff ℝ ∞ (d l)) (hcu : HasCompactSupport u) (hp : ∀ y, 0 < mu y)
    (hru : ∀ l y, (u y,r l y) ∈ sphereRaisingGraph hF hO hD l)
    (hdw : ∀ l y, (w y,d l y) ∈ sphereDerivativeGraph hF hO hD l) :
    (∫ x : R3, mu x*⟪frameRaisingFirst c r x,w x⟫_ℝ) =
      ∫ x : R3, mu x*⟪u x,frameRaisingFirstAdjoint mu c d x⟫_ℝ := by
  have hl (l k : Fin 3) : Integrable (fun x => mu x*c l k x*
      ⟪directionalFDeriv (coordinateDirection k) (r l) x,w x⟫_ℝ) := by
    have he : (fun x => mu x*c l k x*⟪directionalFDeriv (coordinateDirection k) (r l) x,w x⟫_ℝ) =
        fun x => ⟪(mu x*c l k x) • d l x,directionalFDeriv (coordinateDirection k) u x⟫_ℝ := by
      funext x
      rw [raising_derivative_inner_transport hF hO hD l _ u (r l) w (d l) hu (hr l) (hru l) (hdw l) x]
      simp only [real_inner_smul_left,real_inner_comm]
    rw [he]
    exact compact_inner_integrable _ _ ((hm.mul (hc l k)).smul (hd l)).continuous
      (contDiff_directionalFDeriv _ u hu).continuous (hcu.fderiv_apply (𝕜 := ℝ) _)
  have hrint (l k : Fin 3) : Integrable (fun x => mu x*⟪u x,
      (-((mu x)⁻¹)) • directionalFDeriv (coordinateDirection k)
        (fun y => (mu y*c l k y) • d l y) x⟫_ℝ) := by
    have he : (fun x => mu x*⟪u x,(-((mu x)⁻¹)) • directionalFDeriv (coordinateDirection k)
        (fun y => (mu y*c l k y) • d l y) x⟫_ℝ) =
        fun x => -⟪directionalFDeriv (coordinateDirection k)
          (fun y => (mu y*c l k y) • d l y) x,u x⟫_ℝ := by
      funext x
      simp only [real_inner_smul_right,real_inner_comm,mul_neg,← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt (hp x)),one_mul,neg_one_mul]
    rw [he]
    exact (compact_inner_integrable _ u
      (contDiff_directionalFDeriv _ _ ((hm.mul (hc l k)).smul (hd l))).continuous
      hu.continuous hcu).neg
  simp only [frameRaisingFirst,frameRaisingFirstAdjoint,sum_inner,inner_sum,
    real_inner_smul_left,Finset.mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun k _ => hl l k)),
    integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun k _ => hrint l k))]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_finsetSum _ (fun k _ => hl l k),integral_finsetSum _ (fun k _ => hrint l k)]
  apply Finset.sum_congr rfl
  intro k _
  exact compact_frameRaisingFirst_term_adjoint hF hO hD l k mu (c l k) u (r l) w (d l)
    hm (hc l k) hu (hr l) (hd l) hcu hp (hru l) (hdw l)


lemma contDiff_frameDensityCorrection (mu : R3 → ℝ)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (hm : ContDiff ℝ ∞ mu)
    (hc : ∀ l k, ContDiff ℝ ∞ (c l k)) (hp : ∀ y, mu y ≠ 0) (l : Fin 3) :
    ContDiff ℝ ∞ (frameDensityCorrection mu c l) :=
  (hm.inv hp).neg.mul (ContDiff.sum (fun k _ =>
    contDiff_directionalFDeriv _ _ (hm.mul (hc l k))))



/-- The remaining density/frame commutator has literal first and zero base terms. -/
def frameDensityPrincipalRemainder (mu : R3 → ℝ) (a : MatrixField)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (d : Fin 3 → R3 → E) (x : R3) : E :=
  ∑ l, ∑ i, ∑ j, (
    -(a x i j*directionalFDeriv (coordinateDirection i)
      (directionalFDeriv (coordinateDirection j) (frameDensityCorrection mu c l)) x) • d l x-
    (a x i j*directionalFDeriv (coordinateDirection j) (frameDensityCorrection mu c l) x) •
      directionalFDeriv (coordinateDirection i) (d l) x-
    (a x i j*directionalFDeriv (coordinateDirection i) (frameDensityCorrection mu c l) x) •
      directionalFDeriv (coordinateDirection j) (d l) x)


lemma weighted_compact_pair_integrable (mu : R3 → ℝ) (F u : R3 → E)
    (hm : ContDiff ℝ ∞ mu) (hF : ContDiff ℝ ∞ F) (hu : ContDiff ℝ ∞ u)
    (hcu : HasCompactSupport u) : Integrable (fun x => mu x*⟪F x,u x⟫_ℝ) := by
  simpa only [real_inner_smul_left] using
    compact_inner_integrable (fun x => mu x • F x) u (hm.smul hF).continuous hu.continuous hcu

lemma contDiff_rawCoordinateMixedLeft (mu : R3 → ℝ) (a : MatrixField)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (d : Fin 3 → R3 → E)
    (hm : ContDiff ℝ ∞ mu) (ha : ∀ i j, ContDiff ℝ ∞ (fun y => a y i j))
    (hc : ∀ l k, ContDiff ℝ ∞ (c l k)) (hd : ∀ l, ContDiff ℝ ∞ (d l))
    (hp : ∀ y, mu y ≠ 0) : ContDiff ℝ ∞ (rawCoordinateMixedLeft mu a c d) :=
  (contDiff_frameRaisingFirstAdjoint mu c _ hm hc
    (fun l => contDiff_scalarSecondBase _ _ _ ha (hd l)) hp).sub
    (contDiff_scalarSecondBase _ _ _ ha (contDiff_frameRaisingFirstAdjoint mu c d hm hc hd hp))

lemma contDiff_rawCoordinateMixedRight (mu : R3 → ℝ) (a : MatrixField)
    (c : Fin 3 → Fin 3 → R3 → ℝ) (r : Fin 3 → R3 → E)
    (hm : ContDiff ℝ ∞ mu) (ha : ∀ i j, ContDiff ℝ ∞ (fun y => a y i j))
    (hc : ∀ l k, ContDiff ℝ ∞ (c l k)) (hr : ∀ l, ContDiff ℝ ∞ (r l))
    (hp : ∀ y, mu y ≠ 0) : ContDiff ℝ ∞ (rawCoordinateMixedRight mu a c r) :=
  (contDiff_scalarSecondBaseAdjoint _ _ _ _ hm ha (contDiff_frameRaisingFirst c r hc hr) hp).sub
    (contDiff_frameRaisingFirst c _ hc (fun l =>
      contDiff_scalarSecondBaseAdjoint _ _ _ _ hm ha (hr l) hp))

/-- The genuine compact adjoint partner has the same real quadratic form. -/
theorem compact_rawCoordinateMixed_adjoint_partner (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (mu : R3 → ℝ) (a : MatrixField) (c : Fin 3 → Fin 3 → R3 → ℝ)
    (u : R3 → SphereL2) (d r : Fin 3 → R3 → SphereL2)
    (hm : ContDiff ℝ ∞ mu) (ha : ∀ i j, ContDiff ℝ ∞ (fun y => a y i j))
    (hc : ∀ l k, ContDiff ℝ ∞ (c l k)) (hu : ContDiff ℝ ∞ u)
    (hd : ∀ l, ContDiff ℝ ∞ (d l)) (hr : ∀ l, ContDiff ℝ ∞ (r l))
    (hcu : HasCompactSupport u) (hcd : ∀ l, HasCompactSupport (d l))
    (hp : ∀ y, 0 < mu y)
    (hdgraph : ∀ l y, (u y,d l y) ∈ sphereDerivativeGraph hF hO hD l)
    (hrgraph : ∀ l y, (u y,r l y) ∈ sphereRaisingGraph hF hO hD l) :
    (∫ x : R3, mu x*⟪rawCoordinateMixedRight mu a c r x,u x⟫_ℝ) =
      ∫ x : R3, mu x*⟪rawCoordinateMixedLeft mu a c d x,u x⟫_ℝ := by
  let S := scalarSecondBase coordinateDirection a u
  let SA := scalarSecondBaseAdjoint coordinateDirection mu a u
  let T := frameRaisingFirst c r
  let TA := frameRaisingFirstAdjoint mu c d
  let Sd := fun l => scalarSecondBase coordinateDirection a (d l)
  let SAr := fun l => scalarSecondBaseAdjoint coordinateDirection mu a (r l)
  have hp0 (y : R3) : mu y ≠ 0 := ne_of_gt (hp y)
  have hS : ContDiff ℝ ∞ S := contDiff_scalarSecondBase _ _ _ ha hu
  have hSA : ContDiff ℝ ∞ SA := contDiff_scalarSecondBaseAdjoint _ _ _ _ hm ha hu hp0
  have hT : ContDiff ℝ ∞ T := contDiff_frameRaisingFirst c r hc hr
  have hTA : ContDiff ℝ ∞ TA := contDiff_frameRaisingFirstAdjoint mu c d hm hc hd hp0
  have hSd (l : Fin 3) : ContDiff ℝ ∞ (Sd l) := contDiff_scalarSecondBase _ _ _ ha (hd l)
  have hSAr (l : Fin 3) : ContDiff ℝ ∞ (SAr l) :=
    contDiff_scalarSecondBaseAdjoint _ _ _ _ hm ha (hr l) hp0
  have hcSA : HasCompactSupport SA := hasCompactSupport_scalarSecondBaseAdjoint _ _ _ _ hcu
  have hcTA : HasCompactSupport TA := hasCompactSupport_frameRaisingFirstAdjoint mu c d hcd
  have h1 := compact_frameRaisingFirst_adjoint hF hO hD mu c u S r Sd
    hm hc hu hr hSd hcu hp hrgraph
    (fun l => scalarSecondBase_sphereDerivativeGraph hF hO hD l a u (d l) hu (hd l) (hdgraph l))
  have h2 := compact_scalarSecondBase_adjoint coordinateDirection mu a TA u hm ha hTA hu hcTA hp
  have h3 := compact_scalarSecondBase_adjoint coordinateDirection mu a u T hm ha hu hT hcu hp
  have h4 := compact_frameRaisingFirst_adjoint hF hO hD mu c SA u SAr d
    hm hc hSA hSAr hd hcSA hp
    (fun l => scalarSecondBaseAdjoint_sphereRaisingGraph hF hO hD l mu a u (r l)
      hm ha hu (hr l) (hrgraph l)) hdgraph
  have hl1 := weighted_compact_pair_integrable mu (frameRaisingFirstAdjoint mu c Sd) u hm
    (contDiff_frameRaisingFirstAdjoint mu c Sd hm hc hSd hp0) hu hcu
  have hl2 := weighted_compact_pair_integrable mu (scalarSecondBase coordinateDirection a TA) u hm
    (contDiff_scalarSecondBase _ _ _ ha hTA) hu hcu
  have hr1 := weighted_compact_pair_integrable mu (scalarSecondBaseAdjoint coordinateDirection mu a T) u hm
    (contDiff_scalarSecondBaseAdjoint _ _ _ _ hm ha hT hp0) hu hcu
  have hr2 := weighted_compact_pair_integrable mu (frameRaisingFirst c SAr) u hm
    (contDiff_frameRaisingFirst c SAr hc hSAr) hu hcu
  change (∫ x, mu x*⟪scalarSecondBaseAdjoint coordinateDirection mu a T x-
    frameRaisingFirst c SAr x,u x⟫_ℝ) =
      ∫ x, mu x*⟪frameRaisingFirstAdjoint mu c Sd x-scalarSecondBase coordinateDirection a TA x,u x⟫_ℝ
  simp only [inner_sub_left,mul_sub]
  rw [integral_sub hr1 hr2,integral_sub hl1 hl2]
  have he1 : (∫ x : R3, mu x*⟪scalarSecondBaseAdjoint coordinateDirection mu a T x,u x⟫_ℝ) =
      ∫ x : R3, mu x*⟪frameRaisingFirstAdjoint mu c Sd x,u x⟫_ℝ := by
    calc
      _ = ∫ x : R3, mu x*⟪u x,scalarSecondBaseAdjoint coordinateDirection mu a T x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [real_inner_comm]
      _ = ∫ x : R3, mu x*⟪S x,T x⟫_ℝ := h3.symm
      _ = ∫ x : R3, mu x*⟪T x,S x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [real_inner_comm]
      _ = ∫ x : R3, mu x*⟪u x,frameRaisingFirstAdjoint mu c Sd x⟫_ℝ := h1
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [real_inner_comm]
  have he2 : (∫ x : R3, mu x*⟪frameRaisingFirst c SAr x,u x⟫_ℝ) =
      ∫ x : R3, mu x*⟪scalarSecondBase coordinateDirection a TA x,u x⟫_ℝ := by
    calc
      _ = ∫ x : R3, mu x*⟪SA x,TA x⟫_ℝ := h4
      _ = ∫ x : R3, mu x*⟪TA x,SA x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [real_inner_comm]
      _ = _ := h2.symm
  rw [he1,he2]

/-- Exact source factor: 2[T0 dagger,U2]+2[U2 dagger,T0] gives four times the left form. -/
theorem compact_rawCoordinateMixed_source_pair (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics)
    (mu : R3 → ℝ) (a : MatrixField) (c : Fin 3 → Fin 3 → R3 → ℝ)
    (u : R3 → SphereL2) (d r : Fin 3 → R3 → SphereL2)
    (hm : ContDiff ℝ ∞ mu) (ha : ∀ i j, ContDiff ℝ ∞ (fun y => a y i j))
    (hc : ∀ l k, ContDiff ℝ ∞ (c l k)) (hu : ContDiff ℝ ∞ u)
    (hd : ∀ l, ContDiff ℝ ∞ (d l)) (hr : ∀ l, ContDiff ℝ ∞ (r l))
    (hcu : HasCompactSupport u) (hcd : ∀ l, HasCompactSupport (d l))
    (hp : ∀ y, 0 < mu y)
    (hdgraph : ∀ l y, (u y,d l y) ∈ sphereDerivativeGraph hF hO hD l)
    (hrgraph : ∀ l y, (u y,r l y) ∈ sphereRaisingGraph hF hO hD l) :
    (∫ x : R3, mu x*⟪(2 : ℝ) • rawCoordinateMixedLeft mu a c d x+
      (2 : ℝ) • rawCoordinateMixedRight mu a c r x,u x⟫_ℝ) =
      4*(∫ x : R3, mu x*⟪rawCoordinateMixedLeft mu a c d x,u x⟫_ℝ) := by
  have hp0 (y : R3) : mu y ≠ 0 := ne_of_gt (hp y)
  have hl := weighted_compact_pair_integrable mu _ u hm
    (contDiff_rawCoordinateMixedLeft mu a c d hm ha hc hd hp0) hu hcu
  have hrint := weighted_compact_pair_integrable mu _ u hm
    (contDiff_rawCoordinateMixedRight mu a c r hm ha hc hr hp0) hu hcu
  simp only [inner_add_left,real_inner_smul_left,mul_add]
  have he (F : R3 → SphereL2) (x : R3) : mu x*(2*⟪F x,u x⟫_ℝ) =
      2*(mu x*⟪F x,u x⟫_ℝ) := by ring
  simp_rw [he]
  rw [integral_add (hl.const_mul 2) (hrint.const_mul 2),integral_const_mul,integral_const_mul,
    compact_rawCoordinateMixed_adjoint_partner hF hO hD mu a c u d r hm ha hc hu hd hr hcu hcd hp hdgraph hrgraph]
  ring


open SmoothSphereFields AmbientAngularShift
  PerturbedDensityAdjoint ConformalDepth

/-- The actual coordinate T0/principal left piece on constructed ambient angular fields. -/
def actualAmbientMixedLeft (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (g : MatrixField) (L lam δ R : ℝ) (p : ℕ)
    (h : MatrixField) (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  rawCoordinateMixedLeft (fun x => referenceDensityFamily g L (lam,x))
    (actualPrincipalMatrix g L lam δ R p h)
    (fun l k x => referenceFrameEntryFamily g L l k (lam,x))
    (fun l => ambientDerivativeField hF hO hD l G hG)

/-- The actual coordinate T0/principal right piece, retaining the genuine density adjoint. -/
def actualAmbientMixedRight (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (g : MatrixField) (L lam δ R : ℝ) (p : ℕ)
    (h : MatrixField) (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : R3 → SphereL2 :=
  rawCoordinateMixedRight (fun x => referenceDensityFamily g L (lam,x))
    (actualPrincipalMatrix g L lam δ R p h)
    (fun l k x => referenceFrameEntryFamily g L l k (lam,x))
    (fun l => ambientRaisingField hF hO hD l G hG)



/-- Exactly the paired factor-four principal p quadratic contribution. -/
def actualAmbientPairedPrincipalForm (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (g : MatrixField) (L lam δ R : ℝ) (p : ℕ)
    (h : MatrixField) (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) : ℝ :=
  ∫ x : R3, referenceDensityFamily g L (lam,x)*⟪(4 : ℝ) •
    framePrincipalSecondPart (actualPrincipalMatrix g L lam δ R p h)
      (fun l k y => referenceFrameEntryFamily g L l k (lam,y))
      (fun l => ambientDerivativeField hF hO hD l G hG) x,ambientSphereL2 G hG x⟫_ℝ





/-- Literal lower part, retaining frame Hessians and density/frame rho derivatives. -/
def actualAmbientMixedLowerRemainder (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (g : MatrixField) (L lam δ R : ℝ) (p : ℕ)
    (h : MatrixField) (G : R3 × R3 → ℝ) (hG : ContDiff ℝ ∞ G) (x : R3) : SphereL2 :=
  framePrincipalFirstRemainder (actualPrincipalMatrix g L lam δ R p h)
    (fun l k y => referenceFrameEntryFamily g L l k (lam,y))
    (fun l => ambientDerivativeField hF hO hD l G hG) x+
  frameDensityPrincipalRemainder (fun y => referenceDensityFamily g L (lam,y))
    (actualPrincipalMatrix g L lam δ R p h)
    (fun l k y => referenceFrameEntryFamily g L l k (lam,y))
    (fun l => ambientDerivativeField hF hO hD l G hG) x


end OAI.AnisotropicCalderon.ActualRawMixedPrincipalCollection
