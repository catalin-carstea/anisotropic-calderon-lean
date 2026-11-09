import Calderon.MixedKernelConstruction.MixedKernelCurrentCommonPair
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
attribute [local instance] Classical.propDecidable
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology ENNReal Matrix.Norms.Elementwise
open EnergyBridge DirichletFamily DirichletFamily.DriftBootstrap
open ExteriorSource ConnectionError MetricOperator MetricVolume
open ActualNormalizedSecondMetricDrift NormalizedPrincipalMetric
open CoordinateBootstrapJets ActualHigherRadiusProfile ConformalDepth ReferenceWeightedApproximation
open Geometry

/-- The actual output cylinder is connected and meets its actual observation collar. -/
theorem chart_output_connected_meets_observation {θ : R3 → ℝ} {p : R3}
    (e : OpenPartialHomeomorph R3 (ℝ × (fderiv ℝ θ p).ker)) {l ε R : ℝ}
    (hε : 0 < ε) (hl : 4 * ε < l) (hR : 0 < R)
    (hDt : PhaseCoordinates.closedD l ε R ⊆ e.target) :
    IsConnected (e.symm '' PhaseCoordinates.roomO l ε R) ∧
    ((e.symm '' PhaseCoordinates.roomO l ε R) ∩
      (e.symm '' (PhaseCoordinates.roomStop l ε R ∪ PhaseCoordinates.roomSlat l ε R))).Nonempty := by
  have hOT : (PhaseCoordinates.roomO l ε R : Set (ℝ × (fderiv ℝ θ p).ker)) ⊆ e.target :=
    PhaseCoordinates.roomO_subset_closedO.trans
      ((PhaseCoordinates.closedO_subset_roomD hε hl hR).trans
        (PhaseCoordinates.roomD_subset_closedD.trans hDt))
  have hconv : Convex ℝ (PhaseCoordinates.roomO l ε R : Set (ℝ × (fderiv ℝ θ p).ker)) :=
    (convex_Ioo _ _).prod (convex_ball _ _)
  have hne : (PhaseCoordinates.roomO l ε R : Set (ℝ × (fderiv ℝ θ p).ker)).Nonempty :=
    ⟨(0,0),⟨⟨by linarith,by linarith⟩,Metric.mem_ball_self (half_pos hR)⟩⟩
  have htopO : ((l+ε,0) : ℝ × (fderiv ℝ θ p).ker) ∈ PhaseCoordinates.roomO l ε R :=
    ⟨⟨by linarith,by linarith⟩,Metric.mem_ball_self (half_pos hR)⟩
  have htopS : ((l+ε,0) : ℝ × (fderiv ℝ θ p).ker) ∈
      PhaseCoordinates.roomStop l ε R ∪ PhaseCoordinates.roomSlat l ε R :=
    Or.inl ⟨⟨by linarith,by linarith⟩,Metric.mem_ball_self (by positivity)⟩
  exact ⟨(hconv.isConnected hne).image _ (e.continuousOn_symm.mono hOT),
    ⟨e.symm (l+ε,0),mem_image_of_mem _ htopO,mem_image_of_mem _ htopS⟩⟩

/-- Existing product UCP propagates first-arm equality through the connected second room. -/
theorem native_product_eq_from_second_seed (S : KnownSideSourceData) (L lam : ℝ)
    (U1 U2 V V0 : Set R3) (hU1 : IsOpen U1) (hU2 : IsOpen U2)
    (hV : IsOpen V) (hVc : IsConnected V) (hV0 : IsOpen V0) (hV0ne : V0.Nonempty)
    (hV0V : V0 ⊆ V) (F G : R3 × R3 → ℝ)
    (hF : ProductSolutionOn S L lam F (U1 ×ˢ V))
    (hG : ProductSolutionOn S L lam G (U2 ×ˢ V))
    (heq : EqOn F G ((U1 ∩ U2) ×ˢ V0)) : EqOn F G ((U1 ∩ U2) ×ˢ V) := by
  intro z hz
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hU1.inter hU2) z.1 hz.1
  have hb1 : ball z.1 r ⊆ U1 := fun x hx => (hball hx).1
  have hb2 : ball z.1 r ⊆ U2 := fun x hx => (hball hx).2
  have hbn : (ball z.1 r).Nonempty := ⟨z.1,mem_ball_self hr⟩
  have hbc : IsConnected (ball z.1 r) := (convex_ball z.1 r).isConnected hbn
  have h := native_product_eq_of_eq_on_box S L lam isOpen_ball hbc hV hVc
    (productSolutionOn_mono hF (prod_mono hb1 subset_rfl))
    (productSolutionOn_mono hG (prod_mono hb2 subset_rfl))
    isOpen_ball hbn subset_rfl hV0 hV0ne hV0V
    (fun x hx y hy => heq ⟨hball hx,hy⟩)
  exact h z.1 (mem_ball_self hr) z.2 hz.2



end OAI.AnisotropicCalderon.MixedKernelConstructionTask
end
