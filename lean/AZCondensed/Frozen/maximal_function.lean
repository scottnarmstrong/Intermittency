module

import AZCondensed.Provider.maximal_function
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.maximalHistory

/-! # `maximal_function` (Proposition 6.3)

Proposition 6.3. The common constant and smallness threshold depend only on `d, cstar` (Section 4).
The order constraints are (6.1), and the option chooses either observation in (3.26), with unit
direction and admissible radius and offset. The finite maximum over `0 ≤ a ≤ k` is indexed by
`Fin (k+1)`. Expectations of nonnegative variables are extended integrals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed

noncomputable section

/-- The spatial second moment (6.20) and both weighted inequalities (6.21), with the history
condition through `k` only on the latter. -/
theorem maximal_function (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      p * Real.sqrt γ ≤ (blockLength γ : ℝ) ^ (-(1 / 2 : ℝ)) →
      Real.sqrt (p * γ) ≤ (γ / blockLength γ) ^ (1 / 4 : ℝ) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ,
      let g := ladderScale g₀ (blockLength γ)
      let S := fun m ↦ observationMoment M n e' obs p m 0
      let R := maximalAverage M n e' obs p
      let μ := M.P.toMeasure.completion
      (∀ (m : ℤ) (y : Fin d → ℤ), n + 2 ≤ m → AEMeasurable (R m y) μ) ∧
      (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) ≤
        ENNReal.ofReal C * max 1 (⨆ a : Fin (k + 1), (S (g a)) ^ (1 / p)) ∧
      (maximalHistory S n g₀ (blockLength γ) k →
        ∀ (y : Fin d → ℤ) (X : (ℤ → ShellField d) → ℝ), AEMeasurable X μ →
          (∀ᵐ ω ∂μ, 0 ≤ X ω) →
          (∫⁻ ω, (ENNReal.ofReal (X ω) * R (g k) y ω) ^ p ∂μ) ^ (1 / p) ≤
            (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ∧
          (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
            ENNReal.ofReal C * (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (S (g k)) ^ (1 / p)) :=
  by exact AZCondensed.Provider.maximal_function d hd cstar hcstar

end

end AZCondensed
