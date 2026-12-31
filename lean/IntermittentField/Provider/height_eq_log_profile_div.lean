module

public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.profile

/-! Proof of the theorem `IntermittentField.height_eq_log_profile_div` (`sections/01-statements.tex:60`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem height_eq_log_profile_div (ν : ℝ) {γ cstar : ℝ} (hγ : 0 < γ) (hcstar : 0 < cstar)
    {m l : ℤ} (hlm : l ≤ m - 2) :
    height ν γ cstar m l = Real.log (profile ν γ cstar m / profile ν γ cstar (l + 2)) := by
  have hg : (((m - l - 2).toNat : ℕ) : ℝ) = (m : ℝ) - ((l : ℝ) + 2) := by
    rw [show (((m - l - 2).toNat : ℕ) : ℝ) = (((m - l - 2).toNat : ℤ) : ℝ) from rfl,
      Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  set E : ℝ := (3 : ℝ) ^ (2 * γ * (((m - l - 2).toNat : ℕ) : ℝ)) with hE
  set A : ℝ := cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * ((l : ℝ) + 2)) with hA
  have hA0 : 0 < A := by positivity
  have hE0 : 0 < E := by positivity
  have hX : ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ)) = ν ^ 2 + A * E := by
    rw [hA, hE, mul_assoc _ ((3 : ℝ) ^ _), ← Real.rpow_add (by norm_num), hg]
    ring_nf
  have hϱ : molecularRatio ν γ cstar (l + 2) = ν ^ 2 / A := by
    simp only [molecularRatio, hA]; push_cast; field_simp
  simp only [height, tau, profile]
  rw [hϱ, hX, ← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ ν ^ 2 + A),
    Real.log_sqrt (by positivity),
    show (ν ^ 2 / A + E) / (1 + ν ^ 2 / A) = (ν ^ 2 + A * E) / (ν ^ 2 + A) by
      field_simp; ring]
  ring

end IntermittentField.Provider
