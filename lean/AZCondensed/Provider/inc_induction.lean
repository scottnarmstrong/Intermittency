module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
import AZCondensed.Induction.Step2.Growth
import AZCondensed.Frozen.startup
import AZCondensed.Frozen.band_row
import AZCondensed.Frozen.tilt_stability
import AZCondensed.Frozen.fresh_multiplier

/-! # Proof of `AZCondensed.inc_induction` -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Provider

noncomputable section

/-- The statement `AZCondensed.inc_induction`, from the statements of the sections. -/
theorem inc_induction (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, 256 ≤ C₀ ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ m : ℤ, n + 2 ≤ m → ∀ k : Fin d → ℤ,
      let S := observationMoment M n e' obs p m k
      0 < S ∧ S < ⊤ ∧
        |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (m - n - 2)| ≤
          C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - n - 2) :=
  by exact AZCondensed.Induction.inc_induction_from_frozen_of_inputs d hd cstar hcstar AZCondensed.startup AZCondensed.band_row AZCondensed.tilt_stability AZCondensed.fresh_multiplier

end

end AZCondensed.Provider
