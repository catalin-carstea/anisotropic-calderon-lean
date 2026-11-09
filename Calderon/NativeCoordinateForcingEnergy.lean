import Calderon.NativeCoefficientH1ProductDerivative
import Calderon.NativeCoordinateEnergyCancellation
import Calderon.NativeSmoothCoefficientFullEnergy

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace Gradient
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge

theorem energyIntegrand_coordinate_jet_left
    (A : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (c : ℝ) (k : Fin 3) (V : ℝ × R3) :
    TauCeti.PDE.energyIntegrand A b c ((0 : ℝ),EuclideanSpace.single k 1) V =
      (∑ i : Fin 3, V.2 i * A i k) + b k * V.1 := by
  simp [TauCeti.PDE.energyIntegrand_apply,TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.driftForm_apply,TauCeti.PDE.massForm_apply,Matrix.mulVec,dotProduct,
    PiLp.single_apply,EuclideanSpace.inner_single_right]

theorem energyIntegrand_coordinate_jet_right
    (A : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (c : ℝ) (k : Fin 3) (U : ℝ × R3) :
    TauCeti.PDE.energyIntegrand A b c U ((0 : ℝ),EuclideanSpace.single k 1) =
      ∑ j : Fin 3, A k j * U.2 j := by
  simp [TauCeti.PDE.energyIntegrand_apply,TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.driftForm_apply,TauCeti.PDE.massForm_apply,Matrix.mulVec,dotProduct,
    PiLp.single_apply]


theorem nativeL2_integral_finite_inner_sub_add
    (C D R : Fin 3 → Lp ℝ 2 ((volume : Measure R3).restrict ballOpens))
    (d V : Lp ℝ 2 ((volume : Measure R3).restrict ballOpens)) :
    (∫ x in ballOpens, (∑ i : Fin 3, ⟪C i x,D i x⟫_ℝ) -
      (∑ j : Fin 3, ⟪R j x,V x⟫_ℝ) + ⟪d x,V x⟫_ℝ) =
      (∑ i : Fin 3, ⟪C i,D i⟫_ℝ) - (∑ j : Fin 3, ⟪R j,V⟫_ℝ) + ⟪d,V⟫_ℝ := by
  let fc (i : Fin 3) (x : R3) := ⟪C i x,D i x⟫_ℝ
  let fr (j : Fin 3) (x : R3) := ⟪R j x,V x⟫_ℝ
  let fd (x : R3) := ⟪d x,V x⟫_ℝ
  have hic (i : Fin 3) : Integrable (fc i) ((volume : Measure R3).restrict ballOpens) :=
    L2.integrable_inner (𝕜 := ℝ) (C i) (D i)
  have hir (j : Fin 3) : Integrable (fr j) ((volume : Measure R3).restrict ballOpens) :=
    L2.integrable_inner (𝕜 := ℝ) (R j) V
  have hid : Integrable fd ((volume : Measure R3).restrict ballOpens) :=
    L2.integrable_inner (𝕜 := ℝ) d V
  have hsumC := integrable_finsetSum Finset.univ (fun i _ => hic i)
  have hsumR := integrable_finsetSum Finset.univ (fun j _ => hir j)
  have hadd := integral_add (hsumC.sub hsumR) hid
  have hsub := integral_sub hsumC hsumR
  simp only [Pi.sub_apply,Pi.add_apply] at hadd hsub
  change (∫ x in ballOpens, (∑ i : Fin 3, fc i x) - (∑ j : Fin 3, fr j x) + fd x) = _
  rw [hadd,hsub,integral_finsetSum Finset.univ (fun i _ => hic i),
    integral_finsetSum Finset.univ (fun j _ => hir j)]
  rfl


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap

#print axioms OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap.nativeL2_integral_finite_inner_sub_add
