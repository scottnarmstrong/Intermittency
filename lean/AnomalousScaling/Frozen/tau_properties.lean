module

import AnomalousScaling.Provider.tau_properties
public import AnomalousScaling.Frozen.Defs.tau

/-! # `tau_properties` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

/-- AZ Lemma 3.6 (properties of `τ`). -/
theorem tau_properties (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (ν : ℝ) (hν : 0 < ν) :
    (∀ (l : ℤ) (g g' : ℕ), tau ν γ cstar l (g + g') = tau ν γ cstar l g + tau ν γ cstar (l + g) g') ∧
    (∀ (l : ℤ) (g : ℕ), Real.log 3 * γ * g / (1 + molecularRatio ν γ cstar l) ≤ tau ν γ cstar l g ∧
      tau ν γ cstar l g ≤ Real.log 3 * γ * g) ∧
    (∀ (l : ℤ) (g : ℕ), 0 ≤ Real.log 3 * γ * g - tau ν γ cstar l g ∧
      Real.log 3 * γ * g - tau ν γ cstar l g ≤ min (molecularRatio ν γ cstar l * (Real.log 3 * γ * g))
        (1 / 2 * Real.log (1 + molecularRatio ν γ cstar l))) ∧
    Antitone (molecularRatio ν γ cstar) :=
  by exact AnomalousScaling.Provider.tau_properties cstar hcstar γ hγ ν hν

end

end AnomalousScaling
