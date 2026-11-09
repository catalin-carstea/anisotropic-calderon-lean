import Calderon.MixedKernelConstruction.MixedKernelMonotoneCurrentPair
import Calderon.MixedKernelConstruction.MixedKernelPositiveChartAgreement
import Calderon.MixedKernelConstruction.MixedKernelObservedOutputRooms
import Calderon.MixedKernelConstruction.MixedKernelCurrentCommonPair
import Calderon.MixedKernelConstruction.MixedKernelProductOpenUCP
import Calderon.MixedKernelConstruction.MixedKernelCenteredRooms
import Calderon.MixedKernelConstruction.MixedKernelFiniteInterpolation
import Calderon.MixedKernelConstruction.MixedKernelAnnulusGeometry
import Calderon.MixedKernelConstruction.MixedKernelActualSeparatorAnchors
import Calderon.MixedKernelConstruction.MixedKernelKnownSideNeighborhood
import Calderon.MixedKernelConstruction.MixedKernelCompatibleGluing
import Calderon.MixedKernelConstruction.MixedKernelFullCrossAssembly
import Calderon.MixedKernelConstruction.MixedKernelHessianExtensionConstruction
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open Set Metric Filter
open scoped Topology

/-- Ball propagation: the sphere-step hypothesis `hstep` makes an open reached set
relatively closed in `D`. -/
theorem closure_inter_subset_of_ball_boundary_step
    {R D : Set R3} (hR : IsOpen R) (hD : IsOpen D)
    (hstep : ∀ c ∈ R, ∀ r : ℝ, 0 < r → closedBall c r ⊆ D → ball c r ⊆ R → sphere c r ⊆ R) :
    closure R ∩ D ⊆ R := by
  rintro p ⟨hpcl,hpD⟩
  obtain ⟨rD,hrD,hballD⟩ := Metric.isOpen_iff.mp hD p hpD
  let d := rD/4
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨c,hcp,hcR⟩ := mem_closure_iff.mp hpcl (ball p d) isOpen_ball (mem_ball_self hd)
  have hcpd : dist c p < d := mem_ball.mp hcp
  let A := dist c p+d
  have hA : 0 < A := add_pos_of_nonneg_of_pos dist_nonneg hd
  have hAD : closedBall c A ⊆ D := by
    intro y hy
    apply hballD
    rw [mem_ball]
    have hxy : dist y c ≤ A := mem_closedBall.mp hy
    have ht := dist_triangle y c p
    dsimp [A,d] at hxy hcpd
    linarith
  let F := closedBall c A \ R
  have hF : IsCompact F := (isCompact_closedBall c A).diff hR
  have hFempty : F = ∅ := by
    by_contra hne
    have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr hne
    obtain ⟨x,hx,hmin⟩ := hF.exists_isMinOn hFne (continuous_const.dist continuous_id).continuousOn
    have hxne : c ≠ x := by
      intro heq
      exact hx.2 (heq ▸ hcR)
    let r := dist c x
    have hr : 0 < r := dist_pos.mpr hxne
    have hrA : r ≤ A := by simpa only [r,dist_comm] using mem_closedBall.mp hx.1
    have hbr : ball c r ⊆ R := by
      intro y hy
      by_contra hyR
      have hyd : dist c y < r := by simpa only [dist_comm] using mem_ball.mp hy
      have hyF : y ∈ F := ⟨by rw [mem_closedBall,dist_comm]; exact hyd.le.trans hrA,hyR⟩
      have hle : dist c x ≤ dist c y := hmin hyF
      change r ≤ dist c y at hle
      linarith
    have hcrD : closedBall c r ⊆ D := (closedBall_subset_closedBall hrA).trans hAD
    have hxs : x ∈ sphere c r := by rw [mem_sphere,dist_comm]
    exact hx.2 (hstep c hcR r hr hcrD hbr hxs)
  have hpA : p ∈ closedBall c A := by
    rw [mem_closedBall,dist_comm]
    dsimp [A]
    linarith
  by_contra hpR
  have hpF : p ∈ F := ⟨hpA,hpR⟩
  rw [hFempty] at hpF
  exact hpF

theorem subset_of_connected_ball_boundary_step {R D : Set R3}
    (hR : IsOpen R) (hD : IsOpen D) (hDc : IsConnected D) (hne : (D ∩ R).Nonempty)
    (hstep : ∀ c ∈ R, ∀ r : ℝ, 0 < r → closedBall c r ⊆ D → ball c r ⊆ R → sphere c r ⊆ R) :
    D ⊆ R :=
  hDc.isPreconnected.subset_of_closure_inter_subset hR hne
    (closure_inter_subset_of_ball_boundary_step hR hD hstep)

/-- Exponent composition for the sphere step: a compact-data estimate with exponent `a`
fed into a local interpolation with exponent `b` (local full norm `Dl ≤ D`) gives exponent
`a*b`. Zero observed/full data are included; only nonnegative rpow laws are used. -/
theorem interpolation_compose {S D T O Dl CT Cl a b : ℝ}
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hT : 0 ≤ T) (hCT : 0 ≤ CT) (hCl : 0 ≤ Cl)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hDl0 : 0 ≤ Dl) (hDl : Dl ≤ D)
    (hTb : T ≤ CT*(S^a*D^(1-a))) (hO : O ≤ Cl*(T^b*Dl^(1-b))) :
    O ≤ Cl*CT^b*(S^(a*b)*D^(1-a*b)) := by
  have hSa : 0 ≤ S^a := Real.rpow_nonneg hS _
  have hDa : 0 ≤ D^(1-a) := Real.rpow_nonneg hD _
  have h1 : T^b ≤ (CT*(S^a*D^(1-a)))^b := Real.rpow_le_rpow hT hTb hb0.le
  have h2 : Dl^(1-b) ≤ D^(1-b) := Real.rpow_le_rpow hDl0 hDl (by linarith)
  have hab : a*b < 1 := by nlinarith
  have hne : (1-a)*b+(1-b) ≠ 0 := by
    have he : (1-a)*b+(1-b) = 1-a*b := by ring
    rw [he]
    linarith
  have hDexp : D^((1-a)*b)*D^(1-b) = D^(1-a*b) := by
    rw [← Real.rpow_add' hD hne]
    congr 1
    ring
  calc O ≤ Cl*(T^b*Dl^(1-b)) := hO
    _ ≤ Cl*((CT*(S^a*D^(1-a)))^b*D^(1-b)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h1 h2 (Real.rpow_nonneg hDl0 _) (Real.rpow_nonneg (by positivity) _)) hCl
    _ = Cl*CT^b*(S^(a*b)*D^(1-a*b)) := by
      rw [Real.mul_rpow hCT (mul_nonneg hSa hDa), Real.mul_rpow hSa hDa,
        ← Real.rpow_mul hS, ← Real.rpow_mul hD, ← hDexp]
      ring

/-- The reached set of the second-domain propagation: points having an actual open output room
inside `D` with one positive constant and exponent in `(0,1)` valid for EVERY admissible `q`,
bounded by the SAME observed and full norms. It is open by construction. -/
def ReachedSet (D : Set R3) (Q : (R3 → ℝ) → Prop) (obs full : (R3 → ℝ) → ℝ) : Set R3 :=
  {x | ∃ E : Set R3, IsOpen E ∧ x ∈ E ∧ E ⊆ D ∧ ∃ C gamma : ℝ, 0 < C ∧ 0 < gamma ∧ gamma < 1 ∧
    ∀ q, Q q → Real.sqrt (∫ y in E, q y^2) ≤ C*(obs q^gamma*full q^(1-gamma))}

theorem isOpen_reachedSet (D : Set R3) (Q : (R3 → ℝ) → Prop) (obs full : (R3 → ℝ) → ℝ) :
    IsOpen (ReachedSet D Q obs full) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨E,hE,hxE,hED,C,gamma,hC,hg0,hg1,hb⟩
  exact ⟨E,fun y hy => ⟨E,hE,hy,hED,C,gamma,hC,hg0,hg1,hb⟩,hE,hxE⟩


/-- Seed: the original observed open set `S ⊆ D` is reached with `C=1`, `gamma=1/2`,
for the exact observed/full L2 norms. Zero data are included. -/
theorem observed_subset_reachedSet {D S : Set R3} (hS : IsOpen S) (hSD : S ⊆ D)
    (Q : (R3 → ℝ) → Prop) (hQ : ∀ q, Q q → MeasureTheory.IntegrableOn (fun y => q y^2) D) :
    S ⊆ ReachedSet D Q (fun q => Real.sqrt (∫ y in S, q y^2))
      (fun q => Real.sqrt (∫ y in D, q y^2)) := by
  intro x hx
  refine ⟨S,hS,hx,hSD,1,1/2,one_pos,by norm_num,by norm_num,?_⟩
  intro q hq
  have hint : (∫ y in S, q y^2) ≤ ∫ y in D, q y^2 :=
    MeasureTheory.setIntegral_mono_set (hQ q hq)
      (Filter.Eventually.of_forall (fun y => sq_nonneg (q y)))
      (Filter.Eventually.of_forall hSD)
  set o := Real.sqrt (∫ y in S, q y^2)
  set f := Real.sqrt (∫ y in D, q y^2)
  have ho : 0 ≤ o := Real.sqrt_nonneg _
  have hof : o ≤ f := Real.sqrt_le_sqrt hint
  have hhalf : (1:ℝ)-1/2 = 1/2 := by norm_num
  rw [hhalf,one_mul]
  have hsplit : o = o^((1:ℝ)/2)*o^((1:ℝ)/2) := by
    rw [← Real.rpow_add' ho (by norm_num)]
    norm_num
  calc Real.sqrt (∫ y in S, q y^2) = o := rfl
    _ = o^((1:ℝ)/2)*o^((1:ℝ)/2) := hsplit
    _ ≤ o^((1:ℝ)/2)*f^((1:ℝ)/2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ho hof (by norm_num)) (Real.rpow_nonneg ho _)

/-- Compact-data step: a compact measurable set inside the reached set has ONE estimate,
with exponent the minimum of finitely many reached exponents (and `1/2`) and constant
`sqrt (∑ C_i^2) + 1`. Overlapping rooms and zero data are allowed. -/
theorem compact_subset_reachedSet_estimate {D K : Set R3} (Q : (R3 → ℝ) → Prop)
    (obs full : (R3 → ℝ) → ℝ)
    (hQ : ∀ q, Q q → MeasureTheory.IntegrableOn (fun y => q y^2) D)
    (hobs : ∀ q, Q q → 0 ≤ obs q) (hof : ∀ q, Q q → obs q ≤ full q)
    (hK : IsCompact K) (hKm : MeasurableSet K) (hKR : K ⊆ ReachedSet D Q obs full) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ a < 1 ∧
      ∀ q, Q q → Real.sqrt (∫ y in K, q y^2) ≤ C*(obs q^a*full q^(1-a)) := by
  classical
  have h : ∀ x : K, ∃ E : Set R3, IsOpen E ∧ (x : R3) ∈ E ∧ E ⊆ D ∧ ∃ C gamma : ℝ,
      0 < C ∧ 0 < gamma ∧ gamma < 1 ∧
      ∀ q, Q q → Real.sqrt (∫ y in E, q y^2) ≤ C*(obs q^gamma*full q^(1-gamma)) :=
    fun x => hKR x.2
  choose E hE hxE hED C gam hC hg0 hg1 hb using h
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover E hE
    (fun y hy => mem_iUnion.2 ⟨⟨y,hy⟩,hxE ⟨y,hy⟩⟩)
  let A : Finset ℝ := insert (1/2) (t.image gam)
  have hAne : A.Nonempty := Finset.insert_nonempty _ _
  have hamem : A.min' hAne ∈ A := Finset.min'_mem A hAne
  have hA : ∀ s ∈ A, 0 < s ∧ s < 1 := by
    intro s hs
    rcases Finset.mem_insert.mp hs with h | h
    · rw [h]; norm_num
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨hg0 i,hg1 i⟩
  have hale : ∀ i ∈ t, A.min' hAne ≤ gam i := fun i hi =>
    Finset.min'_le A _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gam hi))
  have hs : 0 ≤ ∑ i ∈ t, (C i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  refine ⟨Real.sqrt (∑ i ∈ t, (C i)^2)+1,A.min' hAne,by positivity,
    (hA _ hamem).1,(hA _ hamem).2,?_⟩
  intro q hq
  have hS := hobs q hq
  have hSD := hof q hq
  have hsq := finite_cover_interpolation_sq t E K D hKm (fun i _ => (hE i).measurableSet)
    (fun i _ => hED i) ht q (hQ q hq) (obs q) (full q) (A.min' hAne) C gam hS hSD
    (hA _ hamem).1 (fun i _ => (hC i).le) hale (fun i _ => by
      have hI : 0 ≤ ∫ y in E i, q y^2 := MeasureTheory.integral_nonneg (fun y => sq_nonneg (q y))
      rw [← Real.sq_sqrt hI]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb i q hq) 2)
  have hw : 0 ≤ obs q^(A.min' hAne)*full q^(1-A.min' hAne) :=
    mul_nonneg (Real.rpow_nonneg hS _) (Real.rpow_nonneg (hS.trans hSD) _)
  calc Real.sqrt (∫ y in K, q y^2)
      ≤ Real.sqrt ((∑ i ∈ t, (C i)^2)*(obs q^(A.min' hAne)*full q^(1-A.min' hAne))^2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i ∈ t, (C i)^2)*(obs q^(A.min' hAne)*full q^(1-A.min' hAne)) := by
        rw [Real.sqrt_mul hs, Real.sqrt_sq hw]
    _ ≤ (Real.sqrt (∑ i ∈ t, (C i)^2)+1)*(obs q^(A.min' hAne)*full q^(1-A.min' hAne)) :=
        mul_le_mul_of_nonneg_right (by linarith) hw

/-- The local analytic sphere-step contract: at every point of a sphere whose closed ball lies
in `D`, a local interpolation with compact data buffer strictly INSIDE the open ball.
This is the shape of `native_scalar_interpolation_positive_side_near_one` for
`psi y = r^2 - ‖y-c‖^2`; discharging it from that theorem is a separate obligation. -/
def LocalSphereInterpolation (D : Set R3) (Q : (R3 → ℝ) → Prop) : Prop :=
  ∀ c : R3, ∀ r : ℝ, 0 < r → closedBall c r ⊆ D → ∀ x ∈ sphere c r,
    ∃ (O KT Dl : Set R3) (Cl b : ℝ), IsOpen O ∧ x ∈ O ∧ O ⊆ D ∧ IsCompact KT ∧
      MeasurableSet KT ∧ KT ⊆ ball c r ∧ Dl ⊆ D ∧ 0 < Cl ∧ 0 < b ∧ b < 1 ∧
      ∀ q, Q q → Real.sqrt (∫ y in O, q y^2) ≤
        Cl*(Real.sqrt (∫ y in KT, q y^2)^b*Real.sqrt (∫ y in Dl, q y^2)^(1-b))

theorem reached_sphere_step {D : Set R3} (Q : (R3 → ℝ) → Prop) (obs : (R3 → ℝ) → ℝ)
    (hQ : ∀ q, Q q → MeasureTheory.IntegrableOn (fun y => q y^2) D)
    (hobs : ∀ q, Q q → 0 ≤ obs q) (hof : ∀ q, Q q → obs q ≤ Real.sqrt (∫ y in D, q y^2))
    (hloc : LocalSphereInterpolation D Q) :
    ∀ c ∈ ReachedSet D Q obs (fun q => Real.sqrt (∫ y in D, q y^2)), ∀ r : ℝ, 0 < r →
      closedBall c r ⊆ D → ball c r ⊆ ReachedSet D Q obs (fun q => Real.sqrt (∫ y in D, q y^2)) →
      sphere c r ⊆ ReachedSet D Q obs (fun q => Real.sqrt (∫ y in D, q y^2)) := by
  intro c _ r hr hcr hbr x hx
  obtain ⟨O,KT,Dl,Cl,b,hO,hxO,hOD,hKT,hKTm,hKTb,hDl,hCl,hb0,hb1,hlocq⟩ := hloc c r hr hcr x hx
  obtain ⟨CT,a,hCT,ha0,ha1,hT⟩ := compact_subset_reachedSet_estimate Q obs
    (fun q => Real.sqrt (∫ y in D, q y^2)) hQ hobs hof hKT hKTm (hKTb.trans hbr)
  refine ⟨O,hO,hxO,hOD,Cl*CT^b,a*b,by positivity,mul_pos ha0 hb0,by nlinarith,?_⟩
  intro q hq
  have hDl' : Real.sqrt (∫ y in Dl, q y^2) ≤ Real.sqrt (∫ y in D, q y^2) :=
    Real.sqrt_le_sqrt (MeasureTheory.setIntegral_mono_set (hQ q hq)
      (Filter.Eventually.of_forall (fun y => sq_nonneg (q y))) (Filter.Eventually.of_forall hDl))
  exact interpolation_compose (hobs q hq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hCT.le
    hCl.le ha0 ha1 hb0 hb1 (Real.sqrt_nonneg _) hDl' (hT q hq) (hlocq q hq)



/-- Lp/integral dictionary for the sphere-step contract: the `L²(D)` norm of a class is the
square root of the set integral of the square of any a.e. representative. -/
theorem lp_norm_eq_sqrt_integral_sq {D : Set R3}
    (u : MeasureTheory.Lp ℝ 2 ((MeasureTheory.volume : MeasureTheory.Measure R3).restrict D))
    (q : R3 → ℝ) (hq : q =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure R3).restrict D]
      (u : R3 → ℝ)) :
    ‖u‖ = Real.sqrt (∫ y in D, q y^2) := by
  rw [(integral_sq_representative_eq_norm_sq u q hq).2, Real.sqrt_sq (norm_nonneg _)]

section NativeSphereStep
open MeasureTheory
open scoped ContDiff
open EnergyBridge DirichletFamily DirichletFamily.DriftBootstrap
open ExteriorSource ConnectionError MetricOperator MetricVolume
open ActualNormalizedSecondMetricDrift NormalizedPrincipalMetric
open CoordinateBootstrapJets ActualHigherRadiusProfile ConformalDepth ReferenceWeightedApproximation

/-- The actual native solution class on `D` for ORIGINAL admissible `g` and literal `lam`. -/
def NativeSolutionClass (g : MatrixField) (lam : ℝ) (D : Set R3) (q : R3 → ℝ) : Prop :=
  ∃ u : Lp ℝ 2 ((volume : Measure R3).restrict D), q =ᵐ[(volume : Measure R3).restrict D]
    (u : R3 → ℝ) ∧ ContDiffOn ℝ ∞ q D ∧
    ∀ x ∈ D, Lop (fun i j y => principalCoefficient g (lam • y) i j) q x = 0


open scoped Matrix.Norms.Elementwise

/-- SUM-condition version of `currentCrossTensorOn_of_arms`: only `0 < γ1+γ2-1` is used;
neither exponent is assumed to exceed `1/2`. Same coefficients and normalization. -/
theorem currentCrossTensorOn_of_arms_sum (F : R3 × R3 → ℝ) (S : KnownSideSourceData)
    (L lam : ℝ) (D1 : Set R3)
    (hD1 : IsOpen D1) (O1 : Set R3) (hO1D1 : O1 ⊆ D1) (T : Set R3) (hTD1 : T ⊆ D1)
    (D2 O2 S2 : Set R3) (hO2D2 : O2 ⊆ D2) {K1i K2i γ1 γ2 M : ℝ} (hK1i : 0 < K1i) (hM : 0 ≤ M)
    (hγ : 0 < γ1 + γ2 - 1)
    (HA : FirstBasisArmOn S lam D1 O1 T K1i γ1)
    (HB : SecondCoefficientInterpolationOn S L lam D2 O2 S2 K2i γ2) {ι : Type}
    (w : HilbertBasis ι ℝ (harmonicSub D1 hD1 (dilatedFirstPrincipal S lam)
      (contDiff_dilatedFirstPrincipal S lam).contDiffOn)) (μ : ι → ℝ)
    (hsys : ActualSingularSystem S lam D1 hD1 T hTD1 ι w μ)
    (hsum : ∀ β : ℝ, 0 < β → Summable fun i => μ i ^ β)
    (harms : ∀ i, SecondCoefficientArmsOn S L lam D2 S2 M (μ i)
      (currentSecondCoefficient F S lam D1 hD1 T hTD1 w μ i)) :
    CurrentCrossTensorOn F S lam D1 hD1 O1 hO1D1 T hTD1 O2 K1i K2i γ1 γ2 M w μ := by
  obtain ⟨hμ, -, hgram⟩ := hsys
  obtain ⟨g, hgae, hg⟩ := second_classes_of_arms S L lam hO2D2 hM HB μ hμ
    (currentSecondCoefficient F S lam D1 hD1 T hTD1 w μ) harms
  have hf : ∀ i, ‖firstRestrictFamily S lam D1 hD1 O1 hO1D1 w i‖ ≤ K1i * μ i ^ γ1 :=
    HA hD1 hO1D1 hTD1 ι w μ hμ hgram
  exact ⟨g, hgae, hg, hf, hγ, tensor_summable_of_rpow_bounds
    (firstRestrictFamily S lam D1 hD1 O1 hO1D1 w) g μ hμ K1i (K2i * M) γ1 γ2 hK1i.le hf hg
    (hsum _ hγ)⟩

/-- SUM-condition version of `current_cross_series_of_rooms` (same actual spectral family,
same `currentCoefficient_both_bounds`), with only `0 < γ1+γ2-1`. -/
theorem current_cross_series_of_rooms_sum (F : R3 × R3 → ℝ) (S : KnownSideSourceData)
    (L lam : ℝ)
    (Ω : Set (R3 × R3)) (hΩ : IsOpen Ω) (hSol : ProductSolutionOn S L lam F Ω)
    (D1 O1 T K1 KT D2 O2 S2 J2 JS : Set R3) (hD1 : IsOpen D1) (hconn : IsConnected D1)
    (hO1D1 : O1 ⊆ D1) (hT : IsOpen T) (hTne : T.Nonempty) (hKT : IsCompact KT)
    (hTKT : T ⊆ KT) (hKTD1 : KT ⊆ D1) (hTD1 : T ⊆ D1) (hK1 : IsCompact K1) (hD1K1 : D1 ⊆ K1)
    (hD2 : IsOpen D2) (hO2D2 : O2 ⊆ D2) (hS2 : IsOpen S2) (hJ2 : IsCompact J2)
    (hD2J2 : D2 ⊆ J2) (hJS : IsCompact JS) (hS2JS : S2 ⊆ JS)
    (hrow : KT ×ˢ J2 ⊆ Ω) (hobs : K1 ×ˢ JS ⊆ Ω)
    {K1i K2i γ1 γ2 : ℝ} (hK1i : 0 < K1i) (hγ : 0 < γ1 + γ2 - 1)
    (HA : FirstBasisArmOn S lam D1 O1 T K1i γ1)
    (HB : SecondCoefficientInterpolationOn S L lam D2 O2 S2 K2i γ2) :
    ∃ (ι : Type) (w : HilbertBasis ι ℝ (harmonicSub D1 hD1 (dilatedFirstPrincipal S lam)
        (contDiff_dilatedFirstPrincipal S lam).contDiffOn)) (μ : ι → ℝ),
      CurrentCrossSeriesOn F S L lam D1 hD1 O1 hO1D1 T hTD1 D2 O2 S2 K1i K2i γ1 γ2 ι w μ := by
  obtain ⟨ι, w, μ, hμ, hμ1, heigen, hgram, hsum⟩ := harmonicRestrict_summable_spectral_data
    D1 hD1 hconn (dilatedFirstPrincipal S lam) (contDiff_dilatedFirstPrincipal S lam).contDiffOn
    (fun x _ => dilatedFirstPrincipal_posDef S lam x) T hT hTne KT hKT hTKT hKTD1
  have hsys : ActualSingularSystem S lam D1 hD1 T hTD1 ι w μ := ⟨hμ, heigen, hgram⟩
  obtain ⟨M, hM, HSF⟩ := currentCoefficient_both_bounds S L lam Ω hΩ F hSol D1 K1 T KT D2 J2 S2
    JS hD1 hK1 hD1K1 hT hKT hTKT hTD1 hD2 hJ2 hD2J2 hS2 hJS hS2JS hrow hobs
  have harms : ∀ i, SecondCoefficientArmsOn S L lam D2 S2 M (μ i)
      (currentSecondCoefficient F S lam D1 hD1 T hTD1 w μ i) := HSF ι w μ hsys
  exact ⟨ι, w, μ, hsys, hμ1, hsum, M, hM, harms,
    currentCrossTensorOn_of_arms_sum F S L lam D1 hD1 O1 hO1D1 T hTD1 D2 O2 S2 hO2D2 hK1i hM hγ
      HA HB w μ hsys hsum harms⟩



/-- Uniform small-`lam` coordinate room for bounded points (from openness at the origin). -/
theorem exists_uniform_scaled_coordinateRoom (S : KnownSideSourceData) (B : ℝ) (hB : 0 < B) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam0 →
      ∀ y : R3, ‖y‖ ≤ B → lam • y ∈ S.coordinateRoom := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp S.coordinateRoom_open 0 S.origin_mem
  refine ⟨ε/(2*B), by positivity, fun lam hlam hle y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  have h1 : lam * ‖y‖ ≤ ε/(2*B) * B := mul_le_mul hle hy (norm_nonneg _) (by positivity)
  have h2 : ε/(2*B) * B = ε/2 := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hB.ne']
  linarith



end NativeSphereStep

end OAI.AnisotropicCalderon.MixedKernelConstructionTask
end
