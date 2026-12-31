module

public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import LagrangianIntermittency.Frozen.Defs.inviscidDiffusion
import LagrangianIntermittency.Frozen.inviscidDiffusion_eq
import SpontaneousStochasticity.Frozen.QuenchedPathSelection

/-! Proof of the theorem `LagrangianIntermittency.ae_isInviscidLaw_inviscidDiffusion`
(`sections/01-statements.tex:338`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem ae_isInviscidLaw_inviscidDiffusion (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γSS : ℝ, 0 < γSS ∧ γSS ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γSS →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∃ hω : ω ∈ OmegaReg d γ,
      IsInviscidLaw hd hγ ⟨ω, hω⟩ (inviscidDiffusion hd hγ ω) ∧
      ∃ K : SubMarkovKernelSemigroup (Vec d),
        IsStrongMarkovPathFamily (inviscidDiffusion hd hγ ω) K ∧ K.IsFellerKernelSemigroup := by
  obtain ⟨g0, hg0⟩ := quenchedPathSelection d hd cstar hcstar
  refine ⟨g0.1, g0.2.1, g0.2.2, fun γ hγ hγSS P hP ↦ ?_⟩
  obtain ⟨V, hV, A, hAreg, L, -, hAmeas, hA1, -, hL⟩ := hg0 γ ⟨hγ.1, hγSS⟩ P hP
  have hae : ∀ᵐ ω ∂P.toMeasure, ω ∈ A :=
    ae_iff.2 (by simpa [Set.compl_def] using (prob_compl_eq_zero_iff hAmeas).2 hA1)
  filter_upwards [hae] with ω hω
  refine ⟨hAreg hω, ?_⟩
  have hVeq : ∀ ν, V ⟨ω, hAreg hω⟩ ν =
      Classical.choose (existsUniqueViscousPathFamily hd hγ ⟨ω, hAreg hω⟩ ν).exists := fun ν ↦
    (existsUniqueViscousPathFamily hd hγ ⟨ω, hAreg hω⟩ ν).unique (hV _ ν)
      (Classical.choose_spec (existsUniqueViscousPathFamily hd hγ ⟨ω, hAreg hω⟩ ν).exists)
  obtain ⟨-, hK, hLP, -, -⟩ := hL ⟨ω, hω⟩
  have hIL : IsInviscidLaw hd hγ ⟨ω, hAreg hω⟩ (L ⟨ω, hω⟩) := by
    intro E hE eps heps
    obtain ⟨δ, hδ, h⟩ := hLP E hE eps heps
    exact ⟨δ, hδ, fun ν hν x hx ↦ by rw [← hVeq ν]; exact h ν hν x hx⟩
  rw [inviscidDiffusion_eq hd hγ (hAreg hω) hIL]
  exact ⟨hIL, hK⟩

end LagrangianIntermittency.Provider
