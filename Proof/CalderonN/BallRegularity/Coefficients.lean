module

public import Proof.CalderonN.BallRegularity.FixedRegularity
public import Proof.CalderonN.BallRegularity.FixedCalculus
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Proof.CalderonN.UniformEllipticExtension

/-! From Proof/Archive/CollaboratorRegularityCoefficientsOct17.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

@[expose] public section

noncomputable section
open MeasureTheory Metric
open scoped ContDiff Matrix.Norms.Elementwise
namespace CalderonN.BallRegularity

variable {dim : ℕ} [NeZero dim]
open TauCeti TauCeti.PDE

def bump (r R : ℝ) (hr : 0 < r) (hrR : r < R) : ContDiffBump (0 : (X dim)) := ⟨r, R, hr, hrR⟩

@[simp] theorem bump_rIn (r R : ℝ) (hr : 0 < r) (hrR : r < R) : (bump (dim := dim) r R hr hrR).rIn = r := rfl
@[simp] theorem bump_rOut (r R : ℝ) (hr : 0 < r) (hrR : r < R) : (bump (dim := dim) r R hr hrR).rOut = R := rfl

theorem exists_smooth_extension {a : (X dim) → Matrix (Fin dim) (Fin dim) ℝ}
    (ha : ContDiffOn ℝ ∞ a (closedBall 0 2)) :
    ∃ â : (X dim) → Matrix (Fin dim) (Fin dim) ℝ, ContDiff ℝ ∞ â ∧
      (∀ x ∈ closedBall (0 : (X dim)) (3 / 2), â x = a x) ∧ HasCompactSupport â := by
  let χ := bump (dim := dim) (3 / 2) (7 / 4) (by norm_num) (by norm_num)
  refine ⟨fun x => χ x • a x, ?_, fun x hx => ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < 2
    · have hmem : closedBall (0 : (X dim)) 2 ∈ nhds x :=
        closedBall_mem_nhds_of_mem (by simpa using hx)
      exact (χ.contDiff.contDiffAt).smul (ha.contDiffAt hmem)
    · have hfar : ∀ᶠ y in nhds x, (fun y => χ y • a y) y = (fun _ => (0 : Matrix _ _ ℝ)) y := by
        have hout : x ∉ closedBall (0 : (X dim)) (7 / 4) := by
          simp only [mem_closedBall, dist_zero_right, not_le]; linarith
        have : ∀ᶠ y in nhds x, y ∉ tsupport χ := by
          rw [χ.tsupport_eq]
          exact isClosed_closedBall.isOpen_compl.mem_nhds hout
        filter_upwards [this] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hfar
  · simp only
    rw [χ.one_of_mem_closedBall (by simpa [χ] using hx), one_smul]
  · refine χ.hasCompactSupport.mono' fun x hx => subset_tsupport _ ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp only [h0, zero_smul])

def ellExt (â : (X dim) → Matrix (Fin dim) (Fin dim) ℝ) (lam : ℝ) : (X dim) → Matrix (Fin dim) (Fin dim) ℝ :=
  fun x => bump (dim := dim) (7 / 8) (15 / 16) (by norm_num) (by norm_num) x • â x +
    (1 - bump (dim := dim) (7 / 8) (15 / 16) (by norm_num) (by norm_num) x) • (lam • (1 : Matrix _ _ ℝ))

private theorem ellExt_eq_shared (â : X dim → Mat dim) (lam : ℝ) :
    ellExt â lam = CalderonN.ellExt â lam := rfl

theorem ellExt_eq {â : (X dim) → Matrix (Fin dim) (Fin dim) ℝ} {lam : ℝ} {x : (X dim)}
    (hx : x ∈ ball (0 : (X dim)) (7 / 8)) : ellExt â lam x = â x := by
  rw [ellExt_eq_shared]
  exact CalderonN.ellExt_eq hx

theorem uniformlyEllipticOn_ellExt {a â : (X dim) → Matrix (Fin dim) (Fin dim) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn ((fixedBallOpens dim) : Set (X dim)) a lam Lam)
    (hâ : ∀ x ∈ closedBall (0 : (X dim)) (3 / 2), â x = a x) :
    UniformlyEllipticOn (Set.univ : Set (X dim)) (ellExt â lam) lam Lam := by
  rw [ellExt_eq_shared]
  exact CalderonN.uniformlyEllipticOn_ellExt hell hâ

theorem exists_lipschitz_entries {â : (X dim) → Matrix (Fin dim) (Fin dim) ℝ} (hâ : ContDiff ℝ ∞ â)
    (hc : HasCompactSupport â) : ∃ K : NNReal, ∀ i j, LipschitzWith K (fun x => â x i j) :=
  CalderonN.exists_lipschitz_entries hâ hc

theorem exists_lipschitz_ellExt {â : (X dim) → Matrix (Fin dim) (Fin dim) ℝ} (hâ : ContDiff ℝ ∞ â)
    (lam : ℝ) : ∃ K : NNReal, ∀ i j, LipschitzWith K (fun x => ellExt â lam x i j) := by
  rw [ellExt_eq_shared]
  exact CalderonN.exists_lipschitz_ellExt hâ lam

end CalderonN.BallRegularity
