module

import IntermittentField.Provider.log_columnMoment_sub_height_le
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.height

/-! # `log_columnMoment_sub_height_le`

Source: *The intermittent field*, `sections/01-statements.tex:471-487`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Proposition 4.1(3), `e.cross.columns`: the columns `𝔹_Q ξ`. -/
theorem log_columnMoment_sub_height_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hstar : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∃ CR : ℝ,
    ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ (m : ℤ) (hm : n + 2 ≤ m),
      haveI := neZero_of_model M
      let Λ := height M.nu γ cstar m n
      let X := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        Book.Ch02.vecNorm (matVecMul (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω) ξ) ^ p)
          ∂M.P.toMeasure
      0 < X ∧ X < ⊤ ∧
        |Real.log X.toReal - growthExponent d p * Λ| ≤ C * p + CR * p ^ 2 * Λ / blockLength κ γ :=
  by exact IntermittentField.Provider.log_columnMoment_sub_height_le d hd cstar hcstar κ hκ

end

end IntermittentField
