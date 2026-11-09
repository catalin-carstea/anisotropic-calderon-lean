import Calderon.PhysicalDegreeCasimirKernelStructureComparison
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff ENNReal
namespace OAI.AnisotropicCalderon.PhysicalDegreeCasimirCompatibility
open SphereHarmonic ClosedScalarCompatibility
/-! Universal original-space proof caches: normalize before any actual constraint family. -/

def physicalDegreeCasimirRestrictionCoeNormalizedCache
    {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] := id (by
  have hValue := scalarCompatibilityRestriction_coe_of_mem
    (E := PhysicalDegreeCasimirData) (X := X) (I := I)
  run_tac do let out ← IO.getStdout; out.putStrLn "RESTRICTION_COE_GENERIC_CACHED"; out.flush
  try simp only [PhysicalDegreeCasimirData, SphereSobolevEndpointPair] at hValue
  run_tac do let out ← IO.getStdout; out.putStrLn "RESTRICTION_COE_GENERIC_NORMALIZED"; out.flush
  exact hValue)

def physicalDegreeCasimirRestrictionSmoothnessNormalizedCache
    {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] := id (by
  have hSmooth := contDiffOn_scalarCompatibilityRestriction
    (E := PhysicalDegreeCasimirData) (X := X) (I := I)
  run_tac do let out ← IO.getStdout; out.putStrLn "RESTRICTION_SMOOTH_GENERIC_CACHED"; out.flush
  try simp only [PhysicalDegreeCasimirData, SphereSobolevEndpointPair] at hSmooth
  run_tac do let out ← IO.getStdout; out.putStrLn "RESTRICTION_SMOOTH_GENERIC_NORMALIZED"; out.flush
  exact hSmooth)

#check @physicalDegreeCasimirRestrictionCoeNormalizedCache
#check @physicalDegreeCasimirRestrictionSmoothnessNormalizedCache
#print axioms OAI.AnisotropicCalderon.PhysicalDegreeCasimirCompatibility.physicalDegreeCasimirRestrictionCoeNormalizedCache
#print axioms OAI.AnisotropicCalderon.PhysicalDegreeCasimirCompatibility.physicalDegreeCasimirRestrictionSmoothnessNormalizedCache
end OAI.AnisotropicCalderon.PhysicalDegreeCasimirCompatibility
