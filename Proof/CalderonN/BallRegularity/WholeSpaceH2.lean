module

public import Proof.CalderonN.WholeSpaceVariableH2
public import Proof.CalderonN.BallRegularity.FixedRegularity
public import Proof.CalderonN.BallRegularity.FixedCalculus
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Proof.ReleasedAnalysis.TauCeti.Analysis.PDE.Regularity.Basic
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.DifferenceQuotient
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.W1p.Density

import Mathlib.Tactic

/-! From Proof/Archive/CollaboratorWholeSpaceH2Oct17.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

@[expose] public section

noncomputable section
open MeasureTheory TopologicalSpace
open scoped Matrix InnerProductSpace
namespace CalderonN.BallRegularity

variable {dim : ℕ} [NeZero dim]
open TauCeti TauCeti.PDE

section Generic

variable {ι : Type*} [Fintype ι]

variable {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

alias abs_dotProduct_mulVec_le_of_entry := OAI.AnisotropicCalderon.Regularity.abs_dotProduct_mulVec_le_of_entry
alias continuous_coeff := OAI.AnisotropicCalderon.Regularity.continuous_coeff
alias aestronglyMeasurable_coeff := OAI.AnisotropicCalderon.Regularity.aestronglyMeasurable_coeff
alias coeff_shift_bound := OAI.AnisotropicCalderon.Regularity.coeff_shift_bound
alias memLp_coeff := OAI.AnisotropicCalderon.Regularity.memLp_coeff
alias energyFormH1_sub_coeff := OAI.AnisotropicCalderon.Regularity.energyFormH1_sub_coeff
alias energyFormH1_translate_var := OAI.AnisotropicCalderon.Regularity.energyFormH1_translate_var
alias eLpNorm_comp_add_top := OAI.AnisotropicCalderon.Regularity.eLpNorm_comp_add_top
alias norm_tr := OAI.AnisotropicCalderon.Regularity.norm_tr
alias tr_eq_add_smul_dq := OAI.AnisotropicCalderon.Regularity.tr_eq_add_smul_dq
alias energy_dq_identity := OAI.AnisotropicCalderon.Regularity.energy_dq_identity
alias le_of_quadratic := OAI.AnisotropicCalderon.Regularity.le_of_quadratic
alias weak_eq_dq := OAI.AnisotropicCalderon.Regularity.weak_eq_dq
alias lower_energy := OAI.AnisotropicCalderon.Regularity.lower_energy
alias commutator_bound := OAI.AnisotropicCalderon.Regularity.commutator_bound
alias norm_dq_le := OAI.AnisotropicCalderon.Regularity.norm_dq_le
alias exists_bound_gradient_dq := OAI.AnisotropicCalderon.Regularity.exists_bound_gradient_dq
alias exists_hasWeakLineDerivOn_gradient_var := OAI.AnisotropicCalderon.Regularity.exists_hasWeakLineDerivOn_gradient_var
alias exists_lowerOrder_eq_var := OAI.AnisotropicCalderon.Regularity.exists_lowerOrder_eq_var

end Generic

theorem wholeSpace_exists_lowerOrder_eq {a : (X dim) → Matrix (Fin dim) (Fin dim) ℝ} {lam Lam : ℝ}
    {K : NNReal} (hell : UniformlyEllipticOn (Set.univ : Set (X dim)) a lam Lam)
    (hlip : ∀ i j, LipschitzWith K (fun x => a x i j))
    {f : Lp ℝ 2 ((volume : Measure (X dim)).restrict ((⊤ : Opens (X dim)) : Set (X dim)))}
    {u : W1p0 (volume : Measure (X dim)) ⊤ 2} (hu : IsWeakSolutionDirichlet a 0 0 f u) :
    ∃ U : Wkp (volume : Measure (X dim)) ⊤ 2 2, Wkp.lowerOrder 1 U = (u : W1p (volume : Measure (X dim)) ⊤ 2) :=
  exists_lowerOrder_eq_var hell hlip hu

end CalderonN.BallRegularity
