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
import Calderon.MixedKernelConstruction.MixedKernelPropagationAndAnnularSeries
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

/-- BOTH FULL original lower crosses for the SAME current series of the ORIGINAL `initialKernel`.
Second: every `x ∈ O1` with `lam • x ∈ W`, by product UCP on a small ball `B ∋ x` times `O2`
seeded by the ENTIRE first expansion on `O1 × S2`. First: on the connected component of `O1`
containing the separator point `p`, which meets scaled `W` (`hmeet`), by product UCP on
`C × Y` seeded by the full second agreement. `T` is never used as all of `W`. -/
theorem currentCrossKernel_full_crosses (S : KnownSideSourceData) (L lam : ℝ) (hlam : 0 < lam)
    (D1 : Set R3) (hD1 : IsOpen D1) (K1 : Set R3) (hK1 : IsCompact K1) (hD1K1 : D1 ⊆ K1)
    (O1 : Set R3) (hO1 : IsOpen O1) (hO1D1 : O1 ⊆ D1) (T : Set R3) (hTD1 : T ⊆ D1)
    (D2 O2 S2 : Set R3) (hO2 : IsOpen O2) (hO2conn : IsConnected O2) (hO2D2 : O2 ⊆ D2)
    (hS2 : IsOpen S2) (hO2S2 : (O2 ∩ S2).Nonempty)
    (hobs : K1 ×ˢ S2 ⊆ initialCross S lam) (hbox : O1 ×ˢ O2 ⊆ dilatedOffDiagonal S lam)
    (p : R3) (hp : p ∈ O1) (hmeet : ∀ U : Set R3, IsOpen U → p ∈ U → ∃ x ∈ U, lam • x ∈ S.W)
    {K1i K2i γ1 γ2 : ℝ} {ι : Type}
    (w : HilbertBasis ι ℝ (harmonicSub D1 hD1 (dilatedFirstPrincipal S lam)
      (contDiff_dilatedFirstPrincipal S lam).contDiffOn)) (μ : ι → ℝ)
    (h : CurrentCrossSeriesOn (initialKernel S lam) S L lam D1 hD1 O1 hO1D1 T hTD1 D2 O2 S2
      K1i K2i γ1 γ2 ι w μ) :
    ProductSolutionOn S L lam
      (currentCrossKernel (initialKernel S lam) S lam D1 hD1 O1 hO1 hO1D1 T hTD1 w μ)
      (O1 ×ˢ O2) ∧
    EqOn (currentCrossKernel (initialKernel S lam) S lam D1 hD1 O1 hO1 hO1D1 T hTD1 w μ)
      (initialKernel S lam) (O1 ×ˢ S2) ∧
    (∀ x ∈ O1, lam • x ∈ S.W → ∀ y ∈ O2,
      currentCrossKernel (initialKernel S lam) S lam D1 hD1 O1 hO1 hO1D1 T hTD1 w μ (x,y) =
        dilatedKernel2 S lam (x,y)) ∧
    (∀ x ∈ connectedComponentIn O1 p, ∀ y ∈ O2, lam • y ∈ S.W →
      currentCrossKernel (initialKernel S lam) S lam D1 hD1 O1 hO1 hO1D1 T hTD1 w μ (x,y) =
        dilatedKernel1 S lam (x,y)) := by
  obtain ⟨-, hSol, hlow1, hlow2⟩ := v021_initial_cross_product S L lam hlam
  obtain ⟨_, _, t, _, _, _, _, ht, _⟩ :=
    currentCrossSeries_actual_limit (initialKernel S lam) S L lam D1 hD1 O1 hO1D1 T hTD1
      D2 O2 S2 w μ h
  set G := currentCrossKernel (initialKernel S lam) S lam D1 hD1 O1 hO1 hO1D1 T hTD1 w μ
  have hG : ProductSolutionOn S L lam G (O1 ×ˢ O2) :=
    currentCrossKernel_productSolutionOn _ S L lam D1 hD1 O1 hO1 hO1D1 T hTD1
      D2 O2 S2 hO2 hO2D2 w μ h t ht
  have hfirst : EqOn G (initialKernel S lam) (O1 ×ˢ S2) :=
    currentCrossKernel_first_eqOn _ S L lam _ hSol D1 hD1 K1 hK1 hD1K1
      O1 hO1 hO1D1 T hTD1 S2 hobs w μ h.1
  obtain ⟨h2,h1⟩ := native_kernel_full_crosses S L lam hlam O1 hO1 O2 hO2 hO2conn
    S2 hS2 hO2S2 hbox p hp hmeet G hG hfirst
  exact ⟨hG,hfirst,h2,h1⟩






end OAI.AnisotropicCalderon.MixedKernelConstructionTask
end
