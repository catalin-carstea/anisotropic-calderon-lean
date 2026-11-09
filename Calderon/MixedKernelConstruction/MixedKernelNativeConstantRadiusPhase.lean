import Calderon.MixedKernelConstruction.MixedKernelImplicitSphereFirstJet
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace OAI.AnisotropicCalderon.MixedKernelConstructionTask
open Set Metric Filter ConnectionError ConformalDepth
open scoped ContDiff InnerProductSpace Topology

/-- Freeze the inverse construction radius using the literal degree-zero radius profile. -/
theorem exists_packet_constant_radius_open_phase
    (S : KnownSideSourceData) (L : ℝ) (P : NativeNormalPacket S L)
    (lam : ℝ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (r0 : ℝ) (hrpos : 0 < r0) (y : R3) (hy : y ∈ P.centers)
    (hr : r0 ≤ 4*P.rho) (z : R3) (hz : ‖z‖ = 1) :
    let x := packetEndpoint S L P lam y r0 z
    ∃ U : Set (R3 × R3), ∃ rho : R3 × R3 → ℝ,
      IsOpen U ∧ (x,y) ∈ U ∧ ContDiffOn ℝ ∞ rho U ∧ rho (x,y) = 0 ∧
      (fderiv ℝ rho (x,y)).comp (ContinuousLinearMap.inl ℝ R3 R3) ≠ 0 ∧
      (∀ᶠ w in 𝓝 z, rho (packetEndpoint S L P lam y r0 w,y) = (⟪w,w⟫_ℝ-1)/2) ∧
      ∀ᶠ b : R3 × R3 in 𝓝 (y,z),
        rho (packetEndpoint S L P lam b.1 r0 b.2,b.1) = (⟪b.2,b.2⟫_ℝ-1)/2 := by
  simpa only [referenceRadius,pow_zero,mul_one] using
    exists_packet_referenceRadius_open_first_phase S L P lam hlam 1 r0 0
      (by norm_num) hrpos y hy (by simpa only [referenceRadius,pow_zero,mul_one] using hr) z hz

/-- Rescale the actual framed initial velocity, without changing its native geodesic flow. -/
theorem packetEndpoint_radius_rescaling
    (S : KnownSideSourceData) (L : ℝ) (P : NativeNormalPacket S L)
    (lam : ℝ) (y : R3) (r r0 : ℝ) (hr0 : r0 ≠ 0) (z : R3) :
    packetEndpoint S L P lam y r z =
      packetEndpoint S L P lam y r0 ((r/r0) • z) := by
  let F := conformalReferenceGramFrameOperatorJoint S.g1 L (lam,y)
  have hVel : r0 • F ((r/r0) • z) = r • F z := by
    rw [map_smul,smul_smul]
    congr 1
    field_simp
  change (P.Phi lam (y,r • F z) 1).1 = (P.Phi lam (y,r0 • F ((r/r0) • z)) 1).1
  rw [hVel]


end OAI.AnisotropicCalderon.MixedKernelConstructionTask
end
