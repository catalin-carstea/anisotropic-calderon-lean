import Calderon.ActualFiniteFixedSourceWitnesses
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
noncomputable section
open Set Metric TopologicalSpace Filter
open scoped ContDiff Distributions Topology
namespace OAI.AnisotropicCalderon.ExteriorSource.FixedSourceJetFrame
open EnergyBridge DirichletFamily Literature MetricVolume MetricCompatibleSourceJetAlgebra

def rawJetFreeCoordinates (J : RadiusTwoRawTwoJet) :
    (Fin 1 ⊕ (Fin 3 ⊕ Fin 5)) → ℝ :=
  Sum.elim (fun _ => J.1) (Sum.elim
    (fun i => J.2.1 (coordinateVector i))
    (fun k => ![J.2.2 (coordinateVector 0) (coordinateVector 0),
      J.2.2 (coordinateVector 1) (coordinateVector 1),
      J.2.2 (coordinateVector 0) (coordinateVector 1),
      J.2.2 (coordinateVector 0) (coordinateVector 2),
      J.2.2 (coordinateVector 1) (coordinateVector 2)] k))

def compatibleSourceJetBasis (g : MatrixField) (p : R3) :
    (Fin 1 ⊕ (Fin 3 ⊕ Fin 5)) → RadiusTwoRawTwoJet :=
  Sum.elim (fun _ => (1, (0, 0))) (Sum.elim
    (fun i => (0, (EuclideanSpace.proj i,
      matrixJetBilinear (gradientCorrectionHessianMatrix g p (EuclideanSpace.proj i)))))
    (fun k => (0, (0, matrixJetBilinear (traceFreeHessianMatrix ((g p)⁻¹) k)))))



def radiusTwoSourceFreeJetMatrix
    (g : MatrixField) (hg : IsAdmissibleMetric g)
    (f : (Fin 1 ⊕ (Fin 3 ⊕ Fin 5)) → 𝓓(fixedExteriorSourceOpens, ℝ)) (x : R3) :
    Matrix (Fin 1 ⊕ (Fin 3 ⊕ Fin 5)) (Fin 1 ⊕ (Fin 3 ⊕ Fin 5)) ℝ :=
  fun i j => rawJetFreeCoordinates
    (radiusTwoSmoothSourceJet fixedDirichletRegularity fixedSobolevCalculus g hg x (f j)) i





end OAI.AnisotropicCalderon.ExteriorSource.FixedSourceJetFrame
