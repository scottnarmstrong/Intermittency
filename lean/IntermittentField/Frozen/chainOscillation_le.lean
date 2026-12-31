module

import IntermittentField.Provider.chainOscillation_le
public import AnomalousScaling.SecondOrder.Crude.Chain
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.cubeError

/-! # `chainOscillation_le`

Source: *The intermittent field*, `sections/01-statements.tex:562-572`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 4.5, `e.chain`. -/
theorem chainOscillation_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ (kb : ℕ) (Kb ε : ℝ), 4 ≤ kb ∧ 1 ≤ Kb ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 →
    ∃ γσ : ℝ, 0 < γσ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γσ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
    ∀ n m : ℤ, n + kb + 6 ≤ m → ∀ y ∈ cellIndex d n (m - 2), ∀ ω : ℤ → ShellField d,
      haveI := neZero_of_model M
      let Hb : ℕ := kb + 2
      let Jb : ℤ := m - kb - 3
      let g : ℤ → Vec d := fun i ↦ AnomalousScaling.cubeAverage M.nu_pos m 0 ω
        (cube (latticePt n (SecondOrder.soCentre n (i - 1) y)) (i - 3)) e
      ∀ j : ℤ, n + 3 ≤ j → j ≤ Jb →
        let N : ℤ → ℕ := fun i ↦
          ((Finset.Icc j (i + Hb)).filter fun l ↦ ε < cubeError M m (latticePt n y) l (1 / 32) ω).card
        chainOscillation M m e n y j ω ≤
          ∑ i ∈ Finset.Icc j Jb, (4 : ℝ) ^ (-((i - j : ℤ) : ℝ) / Hb) * (4 * Kb) ^ (4 * N i) *
              Book.Ch02.vecNorm (g i) +
            Real.sqrt d * (3 : ℝ) ^ Hb * Kb * (4 : ℝ) ^ (-((Jb + 1 - j : ℤ) : ℝ) / Hb) *
              (4 * Kb) ^ (4 * N Jb) :=
  by exact IntermittentField.Provider.chainOscillation_le d hd

end

end IntermittentField
