module

import IntermittentField.Provider.card_badScales_tail
public import IntermittentField.Frozen.Defs.cubeError

/-! # `card_badScales_tail`

Source: *The intermittent field*, `sections/05-dissipation.tex:31-40`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 8.2, (8.4) `e.osc.count`: the number of bad scales. -/
theorem card_badScales_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ Cε γε : ℝ, 1 ≤ Cε ∧ 0 < γε ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γε →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (x : Vec d) (j i : ℤ), j ≤ i → i ≤ m →
    ∀ t : ℝ, Cε * γ * ((i : ℝ) - j + 1) ≤ t →
      M.P.toMeasure {ω | t < ((((Finset.Icc j i).filter fun l ↦
          ε < cubeError M m x l (1 / 32) ω).card : ℕ) : ℝ)} ≤
        ENNReal.ofReal (2 * Real.exp (-(t / (Cε * γ)))) :=
  by exact IntermittentField.Provider.card_badScales_tail d hd cstar hcstar

end

end IntermittentField
