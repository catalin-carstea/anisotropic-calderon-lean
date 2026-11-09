import Calderon.HarmonicDerivativeBounds
import Calderon.SpectralWeightedGraph
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace OAI.AnisotropicCalderon.AngularShiftGraph
open SphereHarmonic SphereHilbertDecomposition SpectralCoreRegularity
  SpectralWeightedGraph HarmonicDerivativeOperator

attribute [local irreducible] harmonicDerivative harmonicDerivativeAdjoint
  sphereHarmonicDecomposition

/-- The maximal actual harmonic-extension derivative, including its constant output. -/
def sphereDerivativeGraph (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (i : Fin 3) : Submodule ℝ (SphereL2 × SphereL2) where
  carrier := {z | ∀ m, sphereHarmonicCoordinate hO hD m z.2 =
    harmonicDerivative hF m i (sphereHarmonicCoordinate hO hD (m+1) z.1)}
  zero_mem' := by intro m; simp
  add_mem' := by
    intro z z' hz hz' m
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    rw [hz m,hz' m]
  smul_mem' := by
    intro c z hz m
    change sphereHarmonicCoordinate hO hD m (c • z.2) =
      harmonicDerivative hF m i (sphereHarmonicCoordinate hO hD (m+1) (c • z.1))
    rw [map_smul,map_smul,map_smul,hz m]

/-- The maximal actual sphere adjoint. The constant input is retained. -/
def sphereRaisingGraph (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (i : Fin 3) : Submodule ℝ (SphereL2 × SphereL2) where
  carrier := {z | sphereHarmonicCoordinate hO hD 0 z.2 = 0 ∧ ∀ m,
    sphereHarmonicCoordinate hO hD (m+1) z.2 =
      harmonicDerivativeAdjoint hF m i (sphereHarmonicCoordinate hO hD m z.1)}
  zero_mem' := by simp
  add_mem' := by
    intro z z' hz hz'
    constructor
    · simp only [Prod.snd_add,map_add,hz.1,hz'.1,add_zero]
    · intro m
      simp only [Prod.fst_add,Prod.snd_add,map_add]
      rw [hz.2 m,hz'.2 m]
  smul_mem' := by
    intro c z hz
    constructor
    · change sphereHarmonicCoordinate hO hD 0 (c • z.2) = 0
      rw [map_smul,hz.1,smul_zero]
    · intro m
      change sphereHarmonicCoordinate hO hD (m+1) (c • z.2) =
        harmonicDerivativeAdjoint hF m i (sphereHarmonicCoordinate hO hD m (c • z.1))
      rw [map_smul,map_smul,map_smul,hz.2 m]

lemma sphereDerivativeGraph_output_unique (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3)
    (u v v' : SphereL2) (hv : (u,v) ∈ sphereDerivativeGraph hF hO hD i)
    (hv' : (u,v') ∈ sphereDerivativeGraph hF hO hD i) : v = v' := by
  apply (sphereHarmonicDecomposition hO hD).injective
  apply lp.ext
  funext m
  exact (hv m).trans (hv' m).symm

lemma sphereRaisingGraph_output_unique (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3)
    (u v v' : SphereL2) (hv : (u,v) ∈ sphereRaisingGraph hF hO hD i)
    (hv' : (u,v') ∈ sphereRaisingGraph hF hO hD i) : v = v' := by
  apply (sphereHarmonicDecomposition hO hD).injective
  apply lp.ext
  funext m
  cases m with
  | zero => exact hv.1.trans hv'.1.symm
  | succ m => exact (hv.2 m).trans (hv'.2 m).symm

lemma isClosed_sphereDerivativeGraph (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3) :
    IsClosed (sphereDerivativeGraph hF hO hD i : Set (SphereL2 × SphereL2)) := by
  change IsClosed {z : SphereL2 × SphereL2 | ∀ m,
    sphereHarmonicCoordinate hO hD m z.2 =
      harmonicDerivative hF m i (sphereHarmonicCoordinate hO hD (m+1) z.1)}
  simp_rw [ofPred_forall]
  apply isClosed_iInter
  intro m
  exact isClosed_eq ((sphereHarmonicCoordinate hO hD m).continuous.comp continuous_snd)
    ((harmonicDerivative hF m i).continuous.comp
      ((sphereHarmonicCoordinate hO hD (m+1)).continuous.comp continuous_fst))

lemma isClosed_sphereRaisingGraph (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3) :
    IsClosed (sphereRaisingGraph hF hO hD i : Set (SphereL2 × SphereL2)) := by
  change IsClosed {z : SphereL2 × SphereL2 | sphereHarmonicCoordinate hO hD 0 z.2 = 0 ∧
    ∀ m, sphereHarmonicCoordinate hO hD (m+1) z.2 =
      harmonicDerivativeAdjoint hF m i (sphereHarmonicCoordinate hO hD m z.1)}
  rw [setOf_and]
  apply IsClosed.inter
  · exact isClosed_eq ((sphereHarmonicCoordinate hO hD 0).continuous.comp continuous_snd)
      continuous_const
  · simp_rw [ofPred_forall]
    apply isClosed_iInter
    intro m
    exact isClosed_eq ((sphereHarmonicCoordinate hO hD (m+1)).continuous.comp continuous_snd)
      ((harmonicDerivativeAdjoint hF m i).continuous.comp
        ((sphereHarmonicCoordinate hO hD m).continuous.comp continuous_fst))

def derivativeCoordinateSequence (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (i : Fin 3) (u : SphereL2) :
    (m : ℕ) → harmonicSphereSubspace m :=
  fun m => harmonicDerivative hF m i (sphereHarmonicCoordinate hO hD (m+1) u)

def raisingCoordinateSequence (hF : SphereFischerInner) (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (i : Fin 3) (u : SphereL2) :
    (m : ℕ) → harmonicSphereSubspace m
  | 0 => 0
  | m+1 => harmonicDerivativeAdjoint hF m i (sphereHarmonicCoordinate hO hD m u)

lemma exists_sphereDerivativeGraph_iff_summable (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3) (u : SphereL2) :
    (∃ v : SphereL2, (u,v) ∈ sphereDerivativeGraph hF hO hD i) ↔
      Summable (fun m : ℕ =>
        ‖harmonicDerivative hF m i (sphereHarmonicCoordinate hO hD (m+1) u)‖^2) := by
  constructor
  · rintro ⟨v,hv⟩
    change ∀ m, sphereHarmonicCoordinate hO hD m v =
      harmonicDerivative hF m i (sphereHarmonicCoordinate hO hD (m+1) u) at hv
    have hs := (lp.memℓp (sphereHarmonicDecomposition hO hD v)).summable
      (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,← sphereHarmonicCoordinate_apply,hv] using hs
  · intro hs
    have hp : Memℓp (derivativeCoordinateSequence hF hO hD i u) 2 := by
      apply (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mpr
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,derivativeCoordinateSequence] using hs
    let q : lp (fun m : ℕ => harmonicSphereSubspace m) 2 :=
      ⟨derivativeCoordinateSequence hF hO hD i u,hp⟩
    refine ⟨(sphereHarmonicDecomposition hO hD).symm q,?_⟩
    intro m
    rw [sphereHarmonicCoordinate_apply,LinearIsometryEquiv.apply_symm_apply]
    rfl

lemma exists_sphereRaisingGraph_iff_summable (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3) (u : SphereL2) :
    (∃ v : SphereL2, (u,v) ∈ sphereRaisingGraph hF hO hD i) ↔
      Summable (fun m : ℕ =>
        ‖harmonicDerivativeAdjoint hF m i (sphereHarmonicCoordinate hO hD m u)‖^2) := by
  constructor
  · rintro ⟨v,hv⟩
    have hs := (lp.memℓp (sphereHarmonicDecomposition hO hD v)).summable
      (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    have ht := (summable_nat_add_iff 1).mpr hs
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,← sphereHarmonicCoordinate_apply,hv.2] using ht
  · intro hs
    have ht : Summable (fun m : ℕ => ‖raisingCoordinateSequence hF hO hD i u m‖^2) := by
      apply (summable_nat_add_iff 1).mp
      simpa only [raisingCoordinateSequence] using hs
    have hp : Memℓp (raisingCoordinateSequence hF hO hD i u) 2 := by
      apply (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mpr
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using ht
    let q : lp (fun m : ℕ => harmonicSphereSubspace m) 2 :=
      ⟨raisingCoordinateSequence hF hO hD i u,hp⟩
    refine ⟨(sphereHarmonicDecomposition hO hD).symm q,?_,?_⟩
    · rw [sphereHarmonicCoordinate_apply,LinearIsometryEquiv.apply_symm_apply]
      rfl
    · intro m
      rw [sphereHarmonicCoordinate_apply,LinearIsometryEquiv.apply_symm_apply]
      rfl

lemma sphereDerivativeGraph_partialSum (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3)
    (u v : SphereL2) (hv : (u,v) ∈ sphereDerivativeGraph hF hO hD i) (n : ℕ) :
    (sphereHarmonicPartialSum hO hD (n+1) u,sphereHarmonicPartialSum hO hD n v) ∈
      sphereDerivativeGraph hF hO hD i := by
  intro m
  simp_rw [sphereHarmonicCoordinate_partialSum]
  by_cases hm : m < n
  · simpa only [if_pos hm,if_pos (show m+1 < n+1 by omega)] using hv m
  · simp only [if_neg hm,if_neg (show ¬ m+1 < n+1 by omega),map_zero]

lemma sphereRaisingGraph_partialSum (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3)
    (u v : SphereL2) (hv : (u,v) ∈ sphereRaisingGraph hF hO hD i) (n : ℕ) :
    (sphereHarmonicPartialSum hO hD n u,sphereHarmonicPartialSum hO hD (n+1) v) ∈
      sphereRaisingGraph hF hO hD i := by
  constructor
  · simpa only [sphereHarmonicCoordinate_partialSum,
      if_pos (show 0 < n+1 by omega)] using hv.1
  · intro m
    simp_rw [sphereHarmonicCoordinate_partialSum]
    by_cases hm : m < n
    · simpa only [if_pos hm,if_pos (show m+1 < n+1 by omega)] using hv.2 m
    · simp only [if_neg hm,if_neg (show ¬ m+1 < n+1 by omega),map_zero]

/-- The same finite harmonic support condition is used for both genuine operators. -/
def finiteHarmonicPair (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) :
    Set (SphereL2 × SphereL2) :=
  {z | ∃ n : ℕ, ∀ k : ℕ, n ≤ k →
    sphereHarmonicCoordinate hO hD k z.1 = 0 ∧ sphereHarmonicCoordinate hO hD k z.2 = 0}

lemma finiteHarmonicPair_partialSum (hO : OrthogonalSphereHarmonics)
    (hD : DenseSphereHarmonics) (u v : SphereL2) (n n' : ℕ) :
    (sphereHarmonicPartialSum hO hD n u,sphereHarmonicPartialSum hO hD n' v) ∈
      finiteHarmonicPair hO hD := by
  refine ⟨max n n',?_⟩
  intro k hk
  simp only [sphereHarmonicCoordinate_partialSum,
    if_neg (show ¬ k < n by omega),if_neg (show ¬ k < n' by omega),and_self]



/-- Adjunction on the maximal all-degree graphs, proved using genuine sphere Parseval. -/
lemma sphereDerivativeGraph_inner_adjoint (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3)
    (u du v rv : SphereL2) (hdu : (u,du) ∈ sphereDerivativeGraph hF hO hD i)
    (hrv : (v,rv) ∈ sphereRaisingGraph hF hO hD i) :
    ⟪du,v⟫_ℝ = ⟪u,rv⟫_ℝ := by
  have hsum : Summable (fun m : ℕ =>
      ⟪sphereHarmonicDecomposition hO hD u m,
        sphereHarmonicDecomposition hO hD rv m⟫_ℝ) :=
    lp.summable_inner (𝕜 := ℝ) (G := fun k : ℕ => harmonicSphereSubspace k)
      (sphereHarmonicDecomposition hO hD u) (sphereHarmonicDecomposition hO hD rv)
  have hcoord : Summable (fun m : ℕ =>
      ⟪sphereHarmonicCoordinate hO hD m u,sphereHarmonicCoordinate hO hD m rv⟫_ℝ) := by
    simpa only [sphereHarmonicCoordinate_apply] using hsum
  rw [inner_sphereHarmonicDecomposition hO hD u rv]
  change ⟪du,v⟫_ℝ = ∑' m : ℕ,
    ⟪sphereHarmonicCoordinate hO hD m u,sphereHarmonicCoordinate hO hD m rv⟫_ℝ
  rw [hcoord.tsum_eq_zero_add]
  rw [hrv.1,inner_zero_right,zero_add,inner_sphereHarmonicDecomposition hO hD du v]
  apply tsum_congr
  intro m
  change ⟪sphereHarmonicCoordinate hO hD m du,sphereHarmonicCoordinate hO hD m v⟫_ℝ = _
  rw [hdu m,hrv.2 m,real_inner_comm,← inner_harmonicDerivativeAdjoint,real_inner_comm]

lemma sphereDerivativeGraph_single (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3)
    (k : ℕ) (a : harmonicSphereSubspace (k+1)) :
    ((a : SphereL2),(harmonicDerivative hF k i a : SphereL2)) ∈
      sphereDerivativeGraph hF hO hD i := by
  intro m
  simp only [sphereHarmonicCoordinate_apply,sphereHarmonicDecomposition_subtype]
  by_cases hm : m = k
  · subst m; simp
  · have hm' : m+1 ≠ k+1 := by omega
    simp [lp.single_apply,hm,hm',map_zero]

lemma sphereDerivativeGraph_constant (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3)
    (a : harmonicSphereSubspace 0) :
    ((a : SphereL2),0) ∈ sphereDerivativeGraph hF hO hD i := by
  intro m
  simp [sphereHarmonicCoordinate_apply,sphereHarmonicDecomposition_subtype,
    lp.single_apply,show m+1 ≠ 0 by omega]

lemma sphereRaisingGraph_single (hF : SphereFischerInner)
    (hO : OrthogonalSphereHarmonics) (hD : DenseSphereHarmonics) (i : Fin 3)
    (k : ℕ) (a : harmonicSphereSubspace k) :
    ((a : SphereL2),(harmonicDerivativeAdjoint hF k i a : SphereL2)) ∈
      sphereRaisingGraph hF hO hD i := by
  constructor
  · simp [sphereHarmonicCoordinate_apply,sphereHarmonicDecomposition_subtype,
      lp.single_apply,show (0:ℕ) ≠ k+1 by omega]
  · intro m
    simp only [sphereHarmonicCoordinate_apply,sphereHarmonicDecomposition_subtype]
    by_cases hm : m = k
    · subst m; simp
    · have hm' : m+1 ≠ k+1 := by omega
      simp [lp.single_apply,hm,hm',map_zero]






end OAI.AnisotropicCalderon.AngularShiftGraph
