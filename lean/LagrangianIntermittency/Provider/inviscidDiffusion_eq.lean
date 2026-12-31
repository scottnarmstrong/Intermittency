module

public import LagrangianIntermittency.Frozen.Defs.inviscidDiffusion

/-! Proof of the theorem `LagrangianIntermittency.inviscidDiffusion_eq` (`sections/01-statements.tex:338`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem inviscidDiffusion_eq (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {L : Vec d → PathLaw d}
    (hL : IsInviscidLaw hd hγ ⟨ω, hω⟩ L) : inviscidDiffusion hd hγ ω = L := by
  let _ : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  have _ : BorelSpace (ContinuousPath (Vec d)) := ⟨rfl⟩
  have huniq : ∀ L₁ L₂ : Vec d → PathLaw d, IsInviscidLaw hd hγ ⟨ω, hω⟩ L₁ →
      IsInviscidLaw hd hγ ⟨ω, hω⟩ L₂ → L₁ = L₂ := by
    intro L₁ L₂ h₁ h₂
    funext x
    have hzero : levyProkhorovDist (L₁ x).toMeasure (L₂ x).toMeasure = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ENNReal.toReal_nonneg
      obtain ⟨δ₁, hδ₁, h₁'⟩ := h₁ {x} isCompact_singleton (ε / 2) (by positivity)
      obtain ⟨δ₂, hδ₂, h₂'⟩ := h₂ {x} isCompact_singleton (ε / 2) (by positivity)
      let ν : {v : ℝ // 0 < v} := ⟨min δ₁ δ₂ / 2, by positivity⟩
      have hν₁ : ν.1 < δ₁ := by
        show min δ₁ δ₂ / 2 < δ₁; linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂]
      have hν₂ : ν.1 < δ₂ := by
        show min δ₁ δ₂ / 2 < δ₂; linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂]
      have a := h₁' ν hν₁ x rfl
      have b := h₂' ν hν₂ x rfl
      calc levyProkhorovDist (L₁ x).toMeasure (L₂ x).toMeasure
          ≤ levyProkhorovDist (L₁ x).toMeasure
              (Classical.choose (existsUniqueViscousPathFamily hd hγ ⟨ω, hω⟩ ν).exists x).toMeasure +
            levyProkhorovDist
              (Classical.choose (existsUniqueViscousPathFamily hd hγ ⟨ω, hω⟩ ν).exists x).toMeasure
              (L₂ x).toMeasure := levyProkhorovDist_triangle _ _ _
        _ ≤ 0 + ε := by rw [levyProkhorovDist_comm] at a; linarith
    have h0 : dist (LevyProkhorov.ofMeasure (L₁ x)) (LevyProkhorov.ofMeasure (L₂ x)) = 0 := hzero
    exact congrArg LevyProkhorov.toMeasure (dist_eq_zero.mp h0)
  have hex : ∃! L' : Vec d → PathLaw d, IsInviscidLaw hd hγ ⟨ω, hω⟩ L' :=
    ⟨L, hL, fun L' hL' ↦ huniq L' L hL' hL⟩
  funext x
  simp only [inviscidDiffusion, hω, hex, ↓reduceDIte]
  exact congrFun (huniq _ _ (Classical.choose_spec hex).1 hL) x

end LagrangianIntermittency.Provider
