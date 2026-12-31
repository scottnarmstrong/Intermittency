module

public import IntermittentField.Frozen.Defs.height

/-! Proof of the theorem `IntermittentField.height_zero` (`sections/01-statements.tex:206-211`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

variable {d : ℕ}

theorem height_zero {γ cstar : ℝ} {m l : ℤ} (hl : l ≤ m - 2) :
    height 0 γ cstar m l = γ * (m - l - 2) * Real.log 3 := by
  have h0 : (0 : ℤ) ≤ m - l - 2 := by omega
  have hg : (((m - l - 2).toNat : ℕ) : ℝ) = (m : ℝ) - l - 2 := by
    have : (((m - l - 2).toNat : ℕ) : ℝ) = (((m - l - 2).toNat : ℤ) : ℝ) := by norm_cast
    rw [this, Int.toNat_of_nonneg h0]; push_cast; ring
  simp only [height, tau, molecularRatio, hg]
  rw [show (0 : ℝ) ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * ((l + 2 : ℤ) : ℝ))) = 0 by simp]
  rw [zero_add, add_zero, div_one, Real.log_rpow (by norm_num)]
  ring

end IntermittentField.Provider
