module

public import IntermittentField.Frozen.Defs.height
import IntermittentField.Ceiling.Basic.Molecular

/-! # The height against `γ (m - n) log 3`

`sections/01-statements.tex:403-405` (Remark 3.14 (ii), (iv)). With `r = ϱ_{n+2}` and `g = m - n - 2`,
`H_m(n) = ½ log ((r + 3^{2γg}) / (1 + r))`, hence `γ g log 3 - ½ log (1 + r) ≤ H_m(n) ≤ γ g log 3`. -/

public section

open AnomalousScaling

namespace IntermittentField

private theorem height_bounds (ν : ℝ) {γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {m n : ℤ}
    (hn : n + 2 ≤ m) :
    γ * ((m : ℝ) - n - 2) * Real.log 3 - 1 / 2 * Real.log (1 + molecularRatio ν γ cstar (n + 2)) ≤
        height ν γ cstar m n ∧
      height ν γ cstar m n ≤ γ * ((m : ℝ) - n - 2) * Real.log 3 := by
  have hr := molecularRatio_nonneg ν hγ hc (n + 2)
  set r := molecularRatio ν γ cstar (n + 2) with hrdef
  have hg : (((m - n - 2).toNat : ℕ) : ℝ) = (m : ℝ) - n - 2 := by
    have : (((m - n - 2).toNat : ℕ) : ℤ) = m - n - 2 := Int.toNat_of_nonneg (by omega)
    rw [← Int.cast_natCast, this]
    push_cast
    ring
  have hlogE : Real.log ((3 : ℝ) ^ (2 * γ * (((m - n - 2).toNat : ℕ) : ℝ))) =
      2 * (γ * ((m : ℝ) - n - 2) * Real.log 3) := by
    rw [Real.log_rpow (by norm_num), hg]; ring
  have hE : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * γ * (((m - n - 2).toNat : ℕ) : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  set E := (3 : ℝ) ^ (2 * γ * (((m - n - 2).toNat : ℕ) : ℝ)) with hEdef
  have hh : height ν γ cstar m n = 1 / 2 * Real.log ((r + E) / (1 + r)) := rfl
  have h1r : (0 : ℝ) < 1 + r := by linarith
  have hE0 : (0 : ℝ) < E := by linarith
  rw [hh]
  constructor
  · have hle : E / (1 + r) ≤ (r + E) / (1 + r) := by gcongr; linarith
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_div hE0.ne' h1r.ne', hlogE] at this
    linarith
  · have hle : (r + E) / (1 + r) ≤ E := by
      rw [div_le_iff₀ h1r]; nlinarith
    have := Real.log_le_log (by positivity) hle
    rw [hlogE] at this
    linarith

theorem height_le_mul_sub (ν : ℝ) {γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {m n : ℤ}
    (hn : n + 2 ≤ m) : height ν γ cstar m n ≤ γ * ((m : ℝ) - n) * Real.log 3 := by
  have := (height_bounds ν hγ hc hn).2
  have h3 : 0 ≤ γ * Real.log 3 := by positivity
  nlinarith

theorem abs_height_sub_mul_le (ν : ℝ) {γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {m n : ℤ}
    (hn : n + 2 ≤ m) :
    |height ν γ cstar m n - γ * ((m : ℝ) - n) * Real.log 3| ≤
      1 / 2 * Real.log (1 + molecularRatio ν γ cstar (n + 2)) + 2 * γ * Real.log 3 := by
  obtain ⟨h1, h2⟩ := height_bounds ν hγ hc hn
  rw [abs_le]
  constructor <;> nlinarith [mul_pos hγ (Real.log_pos (show (1 : ℝ) < 3 by norm_num))]

end IntermittentField
