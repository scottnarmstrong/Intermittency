module

import AnomalousScaling.Provider.inner_smallest_scale
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.betaAt

/-! # `inner_smallest_scale` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

/-- AZ Proposition 3.8 (the inner matrix and the smallest scale). Its first sentence, `E Q_{□_l} = (1 + β(ν 3^{−γl})) I`
for every model, `l` and `ν > 0`, is the first conjunct, with `β = meanInnerFactor` given by its value at `l = 0`. -/
theorem inner_smallest_scale (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    (∀ M : ABKModel d, haveI := neZero_of_model M
      ∀ (l : ℤ) (ν : ℝ) (hν : 0 < ν), Integrable (fun ω ↦ innerMatrix hν l 0 ω) M.P.toMeasure ∧
        ∫ ω, innerMatrix hν l 0 ω ∂M.P.toMeasure =
          (1 + meanInnerFactor M ⟨ν * (3 : ℝ) ^ (-(M.gamma * l)), mul_pos hν (by positivity)⟩) •
            (1 : Mat d)) ∧
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    haveI := neZero_of_model M
    ((∀ t, |meanInnerFactor M t| ≤ C * Real.sqrt γ) ∧
      ∀ l : ℤ, (∀ᵐ ω ∂M.P.toMeasure,
          Book.Ch02.matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1) ≤ C) ∧
        ∀ q : ℝ, 1 ≤ q → eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
          (innerMatrix M.nu_pos l 0 ω - 1)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
      (∀ l : ℤ, n + 2 ≤ l → ∀ p : ℝ, 2 ≤ p →
        0 < 1 + betaAt M l ∧ (3 / 4 : ℝ) ^ p ≤ (1 + betaAt M l) ^ p ∧
        ENNReal.ofReal ((1 + betaAt M l) ^ p) ≤ structureFunction M n e e' p l) ∧
      ∀ p : ℝ, 2 ≤ p → p ≤ γ ^ (-(1 / 2 : ℝ)) →
        0 < structureFunction M n e e' p (n + 2) ∧ structureFunction M n e e' p (n + 2) < ⊤ ∧
        |Real.log (structureFunction M n e e' p (n + 2)).toReal| ≤ C * p * Real.sqrt γ :=
  by exact AnomalousScaling.Provider.inner_smallest_scale d hd cstar hcstar

end

end AnomalousScaling
