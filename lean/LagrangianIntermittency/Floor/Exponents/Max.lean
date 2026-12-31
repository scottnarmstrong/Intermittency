module

public import LagrangianIntermittency.Floor.Face.Holder
public import LagrangianIntermittency.Floor.Face.Count
public import LagrangianIntermittency.Peclet.Holder.Main

/-! # The largest cell gradient (`sections/06-floor.tex:15-47`, (e.floor.tail) and (e.floor.max))

`lifloor_holder` combines `liholder_main` (the SS Hölder estimate on `□_m`, with the scale separation
`Z_m(α)`) with `liface_max_le`: for `α ∈ (0, 1 - C_reg √γ]` there is a measurable `ℕ`-valued
`Z = Z_m(α)` with the tail (e.floor.tail), and almost surely, for every `ξ` and every `n ≤ m - 2`,
`g_{m,n}(ξ) ≤ (d/2) C_reg 3^{-α(m-n) + (1-α) Z/2} |ξ|` (e.floor.max). The constants `C_reg, γ_SS` are
those of `liholder_main`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- **(e.floor.tail) and (e.floor.max)** on the AZ carriers. -/
theorem lifloor_holder (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ Creg * Real.sqrt γSS ≤ 1 / 4 ∧
      ∀ γ : ℝ, γ ≤ γSS → ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ (m : ℤ) (α : ℝ), 0 < α →
        α ≤ 1 - Creg * Real.sqrt γ →
        ∃ Z : (ℤ → ShellField d) → ℕ, Measurable Z ∧
          (∀ N : ℕ, M.P.toMeasure {ω | N ≤ Z ω} ≤ ENNReal.ofReal (Creg * Real.exp
            (-((1 - α) ^ 2 * ((N : ℝ) - Creg)) / (Creg * γ)))) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (n : ℤ), n + 2 ≤ m →
            lifaceGradMax M m n ξ ω ≤ d / 2 * Creg * (3 : ℝ) ^ ((1 - α) * (Z ω : ℝ) / 2) *
              (3 : ℝ) ^ (-α * ((m : ℝ) - n)) * vecNorm ξ := by
  obtain ⟨kC, C1, Creg, γSS, -, -, hC, hγ, hγ32, hcap, H⟩ := liholder_main d cstar hc
  refine ⟨Creg, γSS, hC, hγ, hγ32, hcap, fun γ hγγ M hM m α hα hαC ↦ ?_⟩
  obtain ⟨h1, -, h3, h4, -⟩ := H γ hγγ M hM m α hα hαC
  refine ⟨_, h1 0, h3 0, ?_⟩
  filter_upwards [h4 0 m le_rfl (Set.Subset.refl _)] with ω hω ξ n hnm
  obtain ⟨v, -, hvu, hv⟩ := hω ξ
  refine Real.iSup_le (fun z ↦ ?_) (by positivity [vecNorm_nonneg ξ])
  exact liface_max_le M hnm z.2 ω ξ hα.le (zero_le_one.trans hC) (by positivity) hvu fun x hx w hw ↦ (hv x hx w hw).2

end LagrangianIntermittency
