module

public import Proof.AnisotropicCalderonN.GreenEvaluation

/- Adapted from Proof/CalderonPatch/GreenOffDiagonalConstruction.lean
   and GreenKernelSmooth.lean at a4ac2651. All chart reads are restrictions
   to open subsets of the same Euclidean ball. -/

public section

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

namespace OAI.AnisotropicCalderonN

variable {n : ℕ} {g : MatrixField n}

/-- Interior regularity needed to read off-pole values of the weak
Dirichlet inverse. The representatives belong to the actual inverse class. -/
structure WeakBallLocalRegularity (T : WeakBallInverse g) : Prop where
  harmonic : ∀ {U : Set (Rn n)}, IsOpen U → U ⊆ outerBall n →
    ∀ f : OuterBallL2 n, (f : Rn n → ℝ) =ᵐ[volume.restrict U] 0 →
      ∃ u, CalderonN.Harmonic U g u ∧ (T.value f : Rn n → ℝ) =ᵐ[volume.restrict U] u

/-- An open subset on which to read harmonic point evaluations. -/
structure EvaluationDomain (n : ℕ) where
  set : Set (Rn n)
  isOpen : IsOpen set
  subset : set ⊆ outerBall n

namespace EvaluationDomain

def inter (U V : EvaluationDomain n) : EvaluationDomain n where
  set := U.set ∩ V.set
  isOpen := U.isOpen.inter V.isOpen
  subset := inter_subset_left.trans U.subset

variable [NeZero n]

def source (U : EvaluationDomain n) (hg : IsAdmissibleMetric g) (x : Rn n) : OuterBallL2 n :=
  evaluationSource U.isOpen U.subset
    ⟨fun i j => (hg.smooth i j).contDiffOn, fun z _ => hg.posDef z⟩ x

theorem contDiffOn_source (U : EvaluationDomain n) (hg : IsAdmissibleMetric g) :
    ContDiffOn ℝ ∞ (U.source hg) U.set :=
  contDiffOn_evaluationSource _ _ _

theorem source_ae_zero_on_disjoint (U V : EvaluationDomain n)
    (hUV : Disjoint U.set V.set) (hg : IsAdmissibleMetric g) (y : Rn n) :
    (V.source hg y : Rn n → ℝ) =ᵐ[volume.restrict U.set] 0 := by
  have hMeasure : (volume : Measure (Rn n)).restrict U.set ≤
      (volume.restrict (outerBall n)).restrict V.setᶜ := by
    rw [Measure.restrict_restrict V.isOpen.measurableSet.compl]
    exact Measure.restrict_mono_set _ (fun x hx => ⟨fun hy => Set.disjoint_left.mp hUV hx hy,
      U.subset hx⟩)
  exact (evaluationSource_ae_zero_off V.isOpen V.subset _ y).filter_mono (ae_mono hMeasure)

theorem source_pair (U : EvaluationDomain n) (hg : IsAdmissibleMetric g)
    {x : Rn n} (hx : x ∈ U.set) {f : OuterBallL2 n} {u : Rn n → ℝ}
    (hu : CalderonN.Harmonic U.set g u) (hEq : (f : Rn n → ℝ) =ᵐ[volume.restrict U.set] u) :
    ⟪U.source hg x, f⟫_ℝ = u x :=
  evaluationSource_pair U.isOpen U.subset _ hx hu hEq

end EvaluationDomain

variable [NeZero n]

@[expose] def evaluationKernel (T : WeakBallInverse g) (hg : IsAdmissibleMetric g)
    (U V : EvaluationDomain n) (x y : Rn n) : ℝ :=
  ⟪U.source hg x, T.value (V.source hg y)⟫_ℝ

theorem evaluationKernel_symm (T : WeakBallInverse g) (hg : IsAdmissibleMetric g)
    (U V : EvaluationDomain n) (x y : Rn n) :
    evaluationKernel T hg U V x y = evaluationKernel T hg V U y x := by
  unfold evaluationKernel
  rw [← T.value_inner_symm hg, real_inner_comm]

theorem evaluationKernel_shrink_left (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T)
    (hg : IsAdmissibleMetric g) (U V U' : EvaluationDomain n)
    (hUV : Disjoint U.set V.set) (hU'U : U'.set ⊆ U.set)
    {x y : Rn n} (hx : x ∈ U'.set) :
    evaluationKernel T hg U V x y = evaluationKernel T hg U' V x y := by
  obtain ⟨u, hu, heq⟩ := hT.harmonic U.isOpen U.subset (V.source hg y)
    (U.source_ae_zero_on_disjoint V hUV hg y)
  unfold evaluationKernel
  rw [U.source_pair hg (hU'U hx) hu heq, U'.source_pair hg hx
    ⟨hu.1.mono hU'U, fun z hz => hu.2 z (hU'U hz)⟩
    (ae_restrict_of_ae_restrict_of_subset hU'U heq)]

theorem evaluationKernel_shrink (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T)
    (hg : IsAdmissibleMetric g) (U V U' V' : EvaluationDomain n)
    (hUV : Disjoint U.set V.set) (hU'U : U'.set ⊆ U.set) (hV'V : V'.set ⊆ V.set)
    {x y : Rn n} (hx : x ∈ U'.set) (hy : y ∈ V'.set) :
    evaluationKernel T hg U V x y = evaluationKernel T hg U' V' x y := by
  calc
    _ = evaluationKernel T hg U' V x y := evaluationKernel_shrink_left T hT hg U V U' hUV hU'U hx
    _ = evaluationKernel T hg V U' y x := evaluationKernel_symm T hg U' V x y
    _ = evaluationKernel T hg V' U' y x :=
      evaluationKernel_shrink_left T hT hg V U' V' (hUV.symm.mono_right hU'U) hV'V hy
    _ = _ := evaluationKernel_symm T hg V' U' y x

private theorem evaluationKernel_independent (T : WeakBallInverse g)
    (hT : WeakBallLocalRegularity T) (hg : IsAdmissibleMetric g) (U V U' V' : EvaluationDomain n)
    (hUV : Disjoint U.set V.set) (hU'V' : Disjoint U'.set V'.set)
    {x y : Rn n} (hx : x ∈ U.set) (hy : y ∈ V.set) (hx' : x ∈ U'.set) (hy' : y ∈ V'.set) :
    evaluationKernel T hg U V x y = evaluationKernel T hg U' V' x y :=
  (evaluationKernel_shrink T hT hg U V (U.inter U') (V.inter V') hUV inter_subset_left
    inter_subset_left ⟨hx, hx'⟩ ⟨hy, hy'⟩).trans
    (evaluationKernel_shrink T hT hg U' V' (U.inter U') (V.inter V') hU'V' inter_subset_right
      inter_subset_right ⟨hx, hx'⟩ ⟨hy, hy'⟩).symm

private structure DisjointEvaluationDomains (x y : Rn n) where
  left : EvaluationDomain n
  right : EvaluationDomain n
  mem_left : x ∈ left.set
  mem_right : y ∈ right.set
  disjoint : Disjoint left.set right.set

omit [NeZero n] in
private theorem exists_disjointEvaluationDomains {x y : Rn n}
    (h : (x, y) ∈ CalderonN.OffDiagonal (outerBall n)) :
    Nonempty (DisjointEvaluationDomains x y) := by
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation h.2.2
  exact ⟨⟨⟨U ∩ outerBall n, hU.inter isOpen_ball, inter_subset_right⟩,
    ⟨V ∩ outerBall n, hV.inter isOpen_ball, inter_subset_right⟩,
    ⟨hx, h.1⟩, ⟨hy, h.2.1⟩, hd.mono inter_subset_left inter_subset_left⟩⟩

/-- Off-diagonal kernel from independent local harmonic reads. A diagonal
value of zero fixes a measurable representative without affecting integrals. -/
def offDiagonalKernel (T : WeakBallInverse g) (hg : IsAdmissibleMetric g) (z : Rn n × Rn n) : ℝ := by
  classical
  exact if hz : z ∈ CalderonN.OffDiagonal (outerBall n) then
    let E := Classical.choice (exists_disjointEvaluationDomains hz)
    evaluationKernel T hg E.left E.right z.1 z.2
  else 0

theorem offDiagonalKernel_eq_zero (T : WeakBallInverse g) (hg : IsAdmissibleMetric g)
    {z : Rn n × Rn n} (hz : z ∉ CalderonN.OffDiagonal (outerBall n)) :
    offDiagonalKernel T hg z = 0 := by
  unfold offDiagonalKernel
  exact dite_eq_right hz

theorem offDiagonalKernel_eq_pair (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T)
    (hg : IsAdmissibleMetric g) {U V : EvaluationDomain n} (hUV : Disjoint U.set V.set)
    {x y : Rn n} (hx : x ∈ U.set) (hy : y ∈ V.set) :
    offDiagonalKernel T hg (x, y) = evaluationKernel T hg U V x y := by
  have hne : x ≠ y := fun he => Set.disjoint_left.mp hUV hx (he.symm ▸ hy)
  have h : (x, y) ∈ CalderonN.OffDiagonal (outerBall n) :=
    ⟨U.subset hx, V.subset hy, hne⟩
  unfold offDiagonalKernel
  rw [dite_eq_left h]
  let E := Classical.choice (exists_disjointEvaluationDomains h)
  exact evaluationKernel_independent T hT hg E.left E.right U V E.disjoint hUV
    E.mem_left E.mem_right hx hy

theorem offDiagonalKernel_symmetric (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T)
    (hg : IsAdmissibleMetric g) {z : Rn n × Rn n}
    (hz : z ∈ CalderonN.OffDiagonal (outerBall n)) :
    offDiagonalKernel T hg z = offDiagonalKernel T hg (z.2, z.1) := by
  obtain ⟨E⟩ := exists_disjointEvaluationDomains hz
  rw [offDiagonalKernel_eq_pair T hT hg E.disjoint E.mem_left E.mem_right,
    offDiagonalKernel_eq_pair T hT hg E.disjoint.symm E.mem_right E.mem_left,
    evaluationKernel_symm]

theorem contDiffOn_offDiagonalKernel (T : WeakBallInverse g) (hT : WeakBallLocalRegularity T)
    (hg : IsAdmissibleMetric g) :
    ContDiffOn ℝ ∞ (offDiagonalKernel T hg) (CalderonN.OffDiagonal (outerBall n)) := by
  intro z hz
  obtain ⟨E⟩ := exists_disjointEvaluationDomains hz
  let U := E.left
  let V := E.right
  let P := U.set ×ˢ V.set
  have hP : P ∈ 𝓝 z := (U.isOpen.prod V.isOpen).mem_nhds ⟨E.mem_left, E.mem_right⟩
  have hLeft : ContDiffOn ℝ ∞ (fun w : Rn n × Rn n => U.source hg w.1) P :=
    (U.contDiffOn_source hg).comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hRight : ContDiffOn ℝ ∞ (fun w : Rn n × Rn n => T.value (V.source hg w.2)) P :=
    T.value.contDiff.comp_contDiffOn
      ((V.contDiffOn_source hg).comp contDiff_snd.contDiffOn (fun _ hw => hw.2))
  have hPair := (hLeft.inner ℝ hRight).contDiffAt hP
  have heq : offDiagonalKernel T hg =ᶠ[𝓝 z]
      fun w => ⟪U.source hg w.1, T.value (V.source hg w.2)⟫_ℝ := by
    filter_upwards [hP] with w hw
    exact offDiagonalKernel_eq_pair T hT hg E.disjoint hw.1 hw.2
  exact (hPair.congr_of_eventuallyEq heq).contDiffWithinAt

end OAI.AnisotropicCalderonN
