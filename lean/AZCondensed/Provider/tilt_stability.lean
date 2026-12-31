module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.taylorRemainder
import AZCondensed.Assembly.TiltStability.Sections
import AZCondensed.Frozen.conditional_slopes
import AZCondensed.Frozen.second_remainder
import AZCondensed.Frozen.startup

/-! # Proof of `AZCondensed.tilt_stability` -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Provider

noncomputable section

/-- The statement `AZCondensed.tilt_stability`, from the statements of the sections. -/
theorem tilt_stability (d : ℕ) (hd : 2 ≤ d) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let h := blockLength γ
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ h (k - 1) →
    let m := ladderScale g₀ h k
    let L := m - h
    let L' := m - ((J : ℤ) + 1) * h
    S m < ⊤ ∧
    Integrable (topMeanIntegrand M n e' obs p m L L') M.P.toMeasure ∧
    Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
    |taylorRemainder M n e' obs p m L L'| ≤ C * p ^ 2 * γ * (S L').toReal :=
  by exact AZCondensed.Assembly.tilt_stability_of_sections d hd AZCondensed.conditional_slopes AZCondensed.second_remainder AZCondensed.startup

end

end AZCondensed.Provider
