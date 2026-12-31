module

public import LagrangianIntermittency.Peclet.Faces.Pathwise
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.chainOscillation
import LagrangianIntermittency.Peclet.Upper.Scale
import LagrangianIntermittency.Cubes.Oscillation.Measurable

/-! # The Hölder bound for the increments across the cells (`sections/05-peclet.tex:121-123`)

`lipeu_scale` (`liholder_main` at `α = 1/2`) at `j = n + 3`, with `lifaces_increment_le`: almost surely, for every cell
`Q = y + □_n` of `𝒞_n(□_{m-2})`, every direction `eₖ` and every face point,
`|3^{-n}(u[eₖ](x + 3^n eᵢ) - u[eₖ](x))| ≤ 3^{3/2} C_reg 3^{X_y/4} M_{n+3}(Q; eₖ)`, with the scale
`X_y` (of SS) of exponential moments `E[e^{λX}] ≤ (1 + C_reg) e^{λ (C_reg + 2)}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lifaces_holder (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ Creg * Real.sqrt γSS ≤ 1 / 4 ∧
    ∀ γ : ℝ, γ ≤ γSS → ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ n : ℤ,
      ∃ X : Vec d → (ℤ → ShellField d) → ℝ, (∀ y, Measurable (X y)) ∧
        (∀ y (lam : ℝ), 0 ≤ lam → lam ≤ (8 * Creg * γ)⁻¹ →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X y ω)) ∂M.P.toMeasure ≤
            ENNReal.ofReal ((1 + Creg) * Real.exp (lam * (Creg + 2)))) ∧
        ∀ m : ℤ, n + 6 ≤ m → ∀ᵐ ω ∂M.P.toMeasure, ∀ z ∈ cellIndex d n (m - 2), ∀ (k i : Fin d),
          ∀ t ∈ cube (0 : Vec d) 0,
            |(3 : ℝ) ^ (-n) * (continuousSolution M m (Pi.single k 1) ω
              (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) +
                (3 : ℝ) ^ n • Pi.single i 1) -
            continuousSolution M m (Pi.single k 1) ω
              (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| ≤
            Creg * (3 : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (X (latticePt n z) ω / 4) *
              chainOscillation M m (Pi.single k 1) n z (n + 3) ω := by
  obtain ⟨Creg, γSS, hCreg, hγSS, hγ32, hcap, hscale⟩ := lipeu_scale d cstar hc
  refine ⟨Creg, γSS, hCreg, hγSS, hγ32, hcap, fun γ hγ M hM n ↦ ?_⟩
  obtain ⟨X, hXm, hXe, hXp⟩ := hscale γ hγ M hM (n + 3)
  refine ⟨X, hXm, hXe, fun m hnm ↦ ?_⟩
  rw [ae_all_iff]
  intro z
  by_cases hz : z ∈ cellIndex d n (m - 2)
  · have hsub : cube (latticePt n z) (n + 3) ⊆ cube (0 : Vec d) m :=
      liosc_cube_subset (by omega) hz
    have h1 : ∀ k i : Fin d, ∀ᵐ ω ∂M.P.toMeasure, ∀ t ∈ cube (0 : Vec d) 0,
        |(3 : ℝ) ^ (-n) * (continuousSolution M m (Pi.single k 1) ω
          (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) +
            (3 : ℝ) ^ n • Pi.single i 1) -
        continuousSolution M m (Pi.single k 1) ω
          (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| ≤
        Creg * (3 : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (X (latticePt n z) ω / 4) *
          chainOscillation M m (Pi.single k 1) n z (n + 3) ω := fun k i ↦ by
      filter_upwards [hXp (latticePt n z) m (by omega) hsub] with ω hω t ht
      obtain ⟨v, hvc, hvu, hv⟩ := hω (Pi.single k 1)
      exact lifaces_increment_le M hsub ω _ i hvc hvu hv ht
    filter_upwards [ae_all_iff.2 fun k ↦ ae_all_iff.2 fun i ↦ h1 k i] with ω h _ k i using h k i
  · exact Filter.Eventually.of_forall fun ω h ↦ absurd h hz

end LagrangianIntermittency
