import Calderon.ActualReferenceCoordinateForcingFamily
import Calderon.NativeHalfSmoothMultiplier
import Calderon.NativeRadialFactorZeroClosure
import Calderon.ActualReferenceInvertibleStrongForcing
import Calderon.ActualReferenceOrthogonalWeakData

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace Gradient
namespace OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
open EnergyBridge ConnectionError SphereHarmonic NativeHalfSmoothMultiplier
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable (g : MatrixField) (L : ℝ) (y0 : R3)
  (Φ : ℝ → (R3 × R3) → ℝ → R3 × R3) (B : Set (R3 × R3)) (ε C ρ : ℝ)
  (H a : (ℝ × (R3 × ℝ)) × R3 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : (ℝ × (R3 × ℝ)) × R3 → ℝ)
  (hData : JointConformalReferenceFramedDriftData g L y0 Φ B ε C ρ H a w)

theorem referenceWeakHalfLiftFamily_weak_energy_of_isInvertible
    (hcalc : FixedSobolevCalculus) (hF : SphereFischerInner) (p : ℝ × (R3 × ℝ))
    (hWeak : (referenceWeakDirichletEnergyFamily g L y0 Φ B ε C ρ H a w hData hcalc p).IsInvertible)
    (f : SphereSobolev (1/2 : ℝ)) (v : BallH1Zero) :
    TauCeti.PDE.energyFormH1 (mu := (volume : Measure R3)) (Omega := ballOpens)
      (fun x => a (p,x)) (fun x => conformalReferenceWeightedFramedDrift g L Φ H w (p,x)) 0
      (referenceWeakHalfLiftFamily g L y0 Φ B ε C ρ H a w hData hcalc hF p f) (v : BallH1) = 0 := by
  let hcoeff := referenceNativeEnergy_memLp g L y0 Φ B ε C ρ H a w hData p
  have hi : (TauCeti.PDE.energyFormH1L0 (mu := (volume : Measure R3)) (Omega := ballOpens)
      (a := fun x => a (p,x)) (b := fun x => conformalReferenceWeightedFramedDrift g L Φ H w (p,x))
      (c := 0) hcoeff).IsInvertible :=
    referenceNativeEnergy_isInvertible g L y0 Φ B ε C ρ H a w hData hcalc p hWeak
  have hW := congrArg (fun W : SphereSobolev (1/2 : ℝ) →L[ℝ] BallH1 => W f)
    (referenceWeakHalfLiftFamily_eq_nativeWeakHalfLift g L y0 Φ B ε C ρ H a w hData hcalc hF p hcoeff)
  have hEnergy := congrArg (fun u : BallH1 => TauCeti.PDE.energyFormH1
    (mu := (volume : Measure R3)) (Omega := ballOpens)
    (fun x => a (p,x)) (fun x => conformalReferenceWeightedFramedDrift g L Φ H w (p,x)) 0 u (v : BallH1)) hW
  exact hEnergy.trans (nativeWeakHalfLift_weak_solution (fun x => a (p,x))
    (fun x => conformalReferenceWeightedFramedDrift g L Φ H w (p,x)) 0 hcoeff hF hi f v)


end OAI.AnisotropicCalderon.DirichletFamily.DriftBootstrap
