module

public import Proof.CalderonN.WeakSolutionLocalization
public import Proof.CalderonN.BallRegularity.WholeSpaceH2
public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.Regularity.Basic
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.CompactSupport
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.TestFunctionLp
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.Tactic

/-! From Proof/Archive/CollaboratorRegularityLocalizationOct17.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

@[expose] public section

noncomputable section
open MeasureTheory TopologicalSpace
open scoped InnerProductSpace ContDiff Distributions Gradient Matrix.Norms.Elementwise
namespace CalderonN.BallRegularity

variable {dim : ℕ} [NeZero dim]
open TauCeti TauCeti.PDE

section Generic

variable {ι : Type*} [Fintype ι]

def divCoeffGradient (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  OAI.AnisotropicCalderon.Regularity.divCoeffGradient a ψ x

variable {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

def locForcing (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) (x : EuclideanSpace ℝ ι) : ℝ :=
  OAI.AnisotropicCalderon.Regularity.locForcing a ψ f u x

alias mbf_eq_sum := OAI.AnisotropicCalderon.Regularity.mbf_eq_sum
alias abs_mbf_le := OAI.AnisotropicCalderon.Regularity.abs_mbf_le
alias continuous_entry := OAI.AnisotropicCalderon.Regularity.continuous_entry
alias continuous_entSum := OAI.AnisotropicCalderon.Regularity.continuous_entSum
alias continuous_mbf := OAI.AnisotropicCalderon.Regularity.continuous_mbf
alias aesm_mbf := OAI.AnisotropicCalderon.Regularity.aesm_mbf
alias contDiff_matrix_entry := OAI.AnisotropicCalderon.Regularity.contDiff_matrix_entry
alias contDiff_coeff_gradient := OAI.AnisotropicCalderon.Regularity.contDiff_coeff_gradient
alias gradient_mul_eq := OAI.AnisotropicCalderon.Regularity.gradient_mul_eq
alias tsupport_coeff_gradient_subset := OAI.AnisotropicCalderon.Regularity.tsupport_coeff_gradient_subset
alias divCoeffGradient_eq_zero_of_notMem_tsupport := OAI.AnisotropicCalderon.Regularity.divCoeffGradient_eq_zero_of_notMem_tsupport
alias continuous_divCoeffGradient := OAI.AnisotropicCalderon.Regularity.continuous_divCoeffGradient
alias setIntegral_value_mul_eq_neg_var := OAI.AnisotropicCalderon.Regularity.setIntegral_value_mul_eq_neg_var
alias locForcing_eq_zero_of_notMem_tsupport := OAI.AnisotropicCalderon.Regularity.locForcing_eq_zero_of_notMem_tsupport
alias memLp_locForcing := OAI.AnisotropicCalderon.Regularity.memLp_locForcing
alias setIntegral_localized_eq := OAI.AnisotropicCalderon.Regularity.setIntegral_localized_eq

theorem exists_wholeSpace_solution {a ã : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ContDiff ℝ ∞ a) {Lam : ℝ} (hLam : 0 ≤ Lam) (hãc : Continuous ã)
    (hãb : ∀ x (η ξ : EuclideanSpace ℝ ι), |dotProduct η (Matrix.mulVec (ã x) ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hΩb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : _ → ℝ) x)
      (W1p.gradient u x) ∂mu = ∫ x in Omega, f x * φ x ∂mu)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (hagree : ∀ x ∈ tsupport ψ, ã x = a x) :
    ∃ w : W1p0 mu ⊤ 2, ∃ g : Lp ℝ 2
        (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))),
      IsWeakSolutionDirichlet ã 0 0 g w ∧
        ∀ᵐ x ∂mu, W1p.value (w : W1p mu ⊤ 2) x =
          (Omega : Set (EuclideanSpace ℝ ι)).indicator (fun y => ψ y * W1p.value u y) x := by
  obtain ⟨w, g, hweak, hvalue, _, _⟩ :=
    OAI.AnisotropicCalderon.Regularity.exists_wholeSpace_solution
      ha hLam hãc hãb hΩb hu hψ hψc hts hagree
  exact ⟨w, g, hweak, hvalue⟩

end Generic

lemma isBounded_ballOpens : Bornology.IsBounded ((fixedBallOpens dim) : Set (X dim)) :=
  Metric.isBounded_ball

theorem exists_localized_forcing_eq {a : (X dim) → Matrix (Fin dim) (Fin dim) ℝ} (ha : ContDiff ℝ ∞ a)
    {f : Lp ℝ 2 ((volume : Measure (X dim)).restrict (fixedBallOpens dim))}
    {u : W1p (volume : Measure (X dim)) (fixedBallOpens dim) 2}
    (hu : ∀ φ : 𝓓((fixedBallOpens dim), ℝ),
      ∫ x in ((fixedBallOpens dim) : Set (X dim)), matrixBilinearForm (a x) (gradient (φ : (X dim) → ℝ) x)
          (W1p.gradient u x) =
        ∫ x in ((fixedBallOpens dim) : Set (X dim)), f x * φ x)
    {ψ : (X dim) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ F : Lp ℝ 2 ((volume : Measure (X dim)).restrict (fixedBallOpens dim)),
      (⇑F =ᵐ[(volume : Measure (X dim)).restrict (fixedBallOpens dim)] locForcing a ψ f u) ∧
      ∀ φ : 𝓓((fixedBallOpens dim), ℝ),
        ∫ x in ((fixedBallOpens dim) : Set (X dim)), matrixBilinearForm (a x) (gradient (φ : (X dim) → ℝ) x)
            (ψ x • W1p.gradient u x + W1p.value u x • gradient ψ x) =
          ∫ x in ((fixedBallOpens dim) : Set (X dim)), F x * φ x := by
  have hG := memLp_locForcing (mu := (volume : Measure (X dim))) ha hψ isBounded_ballOpens f u
  refine ⟨hG.toLp _, hG.coeFn_toLp, fun φ => ?_⟩
  rw [setIntegral_localized_eq ha hu hψ φ]
  refine integral_congr_ae ?_
  filter_upwards [hG.coeFn_toLp] with x hx
  rw [hx]

theorem exists_localized_forcing {a : (X dim) → Matrix (Fin dim) (Fin dim) ℝ} (ha : ContDiff ℝ ∞ a)
    {f : Lp ℝ 2 ((volume : Measure (X dim)).restrict (fixedBallOpens dim))}
    {u : W1p (volume : Measure (X dim)) (fixedBallOpens dim) 2}
    (hu : ∀ φ : 𝓓((fixedBallOpens dim), ℝ),
      ∫ x in ((fixedBallOpens dim) : Set (X dim)), matrixBilinearForm (a x) (gradient (φ : (X dim) → ℝ) x)
          (W1p.gradient u x) =
        ∫ x in ((fixedBallOpens dim) : Set (X dim)), f x * φ x)
    {ψ : (X dim) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ F : Lp ℝ 2 ((volume : Measure (X dim)).restrict (fixedBallOpens dim)),
      ∀ φ : 𝓓((fixedBallOpens dim), ℝ),
        ∫ x in ((fixedBallOpens dim) : Set (X dim)), matrixBilinearForm (a x) (gradient (φ : (X dim) → ℝ) x)
            (ψ x • W1p.gradient u x + W1p.value u x • gradient ψ x) =
          ∫ x in ((fixedBallOpens dim) : Set (X dim)), F x * φ x := by
  obtain ⟨F, _, hF⟩ := exists_localized_forcing_eq ha hu hψ
  exact ⟨F, hF⟩

theorem exists_interior_H2 {a ã : (X dim) → Matrix (Fin dim) (Fin dim) ℝ} (ha : ContDiff ℝ ∞ a)
    {lam Lam : ℝ} {K : NNReal} (hell : UniformlyEllipticOn (Set.univ : Set (X dim)) ã lam Lam)
    (hlip : ∀ i j, LipschitzWith K (fun x => ã x i j))
    (hagree : ∀ x ∈ Metric.ball (0 : (X dim)) (7 / 8), ã x = a x)
    {f : Lp ℝ 2 ((volume : Measure (X dim)).restrict (fixedBallOpens dim))}
    {u : W1p (volume : Measure (X dim)) (fixedBallOpens dim) 2}
    (hu : ∀ φ : 𝓓((fixedBallOpens dim), ℝ),
      ∫ x in ((fixedBallOpens dim) : Set (X dim)), matrixBilinearForm (a x) (gradient (φ : (X dim) → ℝ) x)
          (W1p.gradient u x) =
        ∫ x in ((fixedBallOpens dim) : Set (X dim)), f x * φ x)
    {ψ : (X dim) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Metric.ball (0 : (X dim)) (7 / 8)) :
    ∃ U : Wkp (volume : Measure (X dim)) (fixedBallOpens dim) 2 2,
      W1p.value (Wkp.lowerOrder 1 U) =ᵐ[(volume : Measure (X dim)).restrict (fixedBallOpens dim)]
        fun x => ψ x * W1p.value u x := by
  have hψc : HasCompactSupport ψ :=
    (isCompact_closedBall (0 : (X dim)) (7 / 8)).of_isClosed_subset (isClosed_tsupport ψ)
      (hψs.trans Metric.ball_subset_closedBall)
  have hts : tsupport ψ ⊆ ((fixedBallOpens dim) : Set (X dim)) :=
    hψs.trans (Metric.ball_subset_ball (by norm_num))
  have hãc : Continuous ã :=
    continuous_pi fun i => continuous_pi fun j => (hlip i j).continuous
  have hsol := exists_wholeSpace_solution (mu := (volume : Measure (X dim))) ha hell.upper_nonneg hãc
    (fun x η ξ => hell.upper_bound (Set.mem_univ x) η ξ) isBounded_ballOpens hu hψ hψc hts
    (fun x hx => hagree x (hψs hx))
  obtain ⟨w, g, hwg, hval⟩ := hsol
  obtain ⟨U, hU⟩ := wholeSpace_exists_lowerOrder_eq hell hlip hwg
  have hle : (fixedBallOpens dim) ≤ (⊤ : Opens (X dim)) := le_top
  refine ⟨Wkp.restrictL hle 2 U, ?_⟩
  rw [Wkp.lowerOrder_restrictL, ← Wkp.value_one]
  filter_upwards [Wkp.value_restrictL_ae hle 1 (Wkp.lowerOrder 1 U),
    ae_restrict_of_ae hval, ae_restrict_mem (fixedBallOpens dim).isOpen.measurableSet] with x h1 h2 h3
  rw [h1, Wkp.value_one, hU, h2, Set.indicator_of_mem h3]

end CalderonN.BallRegularity
