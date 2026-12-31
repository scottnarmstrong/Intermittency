module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exponential change of measure (Lemma 4.4, `sections/04:62-96`)

Pure probability on `(Ω, μ)` for a random variable `Z ≥ 0` whose moments `E[Z^t]`, `t₀ ≤ t ≤ t₁`,
satisfy `|log E[Z^t] - F(t) H| ≤ δ t² H + K₀` with `F(t) = β t + v/2 t²`. Moments are lintegrals of
`ENNReal.ofReal (Z ^ t)`, and the hypothesis carries their positivity and finiteness, so no junk value
enters. Part (i) is Markov's inequality for `Z^p`. In part (ii) the tilted measure `Z^t e^{-Λ(t)} μ` is
not constructed: Markov's inequality under it for `Z^{±s}` is the pointwise bound `litilt_pointwise`
integrated against `μ`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency.Tilt

/-- A two-sided bound on `M ∈ (0, ∞)` from `|log M - A| ≤ B`. -/
theorem ofReal_exp_le_and_le_ofReal_exp {M : ℝ≥0∞} {A B : ℝ} (h0 : 0 < M) (h1 : M < ⊤)
    (h : |Real.log M.toReal - A| ≤ B) :
    ENNReal.ofReal (Real.exp (A - B)) ≤ M ∧ M ≤ ENNReal.ofReal (Real.exp (A + B)) := by
  have hpos : 0 < M.toReal := ENNReal.toReal_pos h0.ne' h1.ne
  rw [abs_le] at h
  refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal h1.ne),
    (ENNReal.ofReal_toReal h1.ne).symm.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [← Real.log_le_log_iff (Real.exp_pos _) hpos, Real.log_exp]; linarith
  · rw [← Real.log_le_log_iff hpos (Real.exp_pos _), Real.log_exp]; linarith

/-- The pointwise form of Markov's inequality under the tilted measure `Z^t μ`, for `Z^s` and `Z^{-s}`:
`Z^t ≤ E₃^t 1_{[E₁, E₃]}(Z) + E₃^{-s} Z^{t+s} + E₁^s Z^{t-s}`. -/
theorem litilt_pointwise {z E₁ E₃ t s : ℝ} (hz : 0 ≤ z) (hE₁ : 0 < E₁) (hE₃ : 0 < E₃) (hs : 0 < s)
    (hts : 0 < t - s) :
    ENNReal.ofReal (z ^ t) ≤ (Set.Icc E₁ E₃).indicator (fun _ ↦ ENNReal.ofReal (E₃ ^ t)) z +
      ENNReal.ofReal (E₃ ^ (-s)) * ENNReal.ofReal (z ^ (t + s)) +
      ENNReal.ofReal (E₁ ^ s) * ENNReal.ofReal (z ^ (t - s)) := by
  have ht : 0 < t := by linarith
  have hzt : 0 ≤ z ^ t := Real.rpow_nonneg hz t
  by_cases h1 : z < E₁
  · have : z ^ t ≤ E₁ ^ s * z ^ (t - s) := by
      have : z ^ t = z ^ (t - s) * z ^ s := by
        rw [← Real.rpow_add' hz (by linarith)]; congr 1; ring
      rw [this, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hz h1.le hs.le) (Real.rpow_nonneg hz _)
    refine (ENNReal.ofReal_le_ofReal this).trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hE₁.le _)]
    exact le_add_self
  by_cases h3 : E₃ < z
  · have : z ^ t ≤ E₃ ^ (-s) * z ^ (t + s) := by
      rw [Real.rpow_add' hz (by linarith), Real.rpow_neg hE₃.le]
      have h := Real.rpow_le_rpow hE₃.le h3.le hs.le
      have hE : 0 < E₃ ^ s := Real.rpow_pos_of_pos hE₃ s
      calc z ^ t = (E₃ ^ s)⁻¹ * (E₃ ^ s * z ^ t) := by field_simp
        _ ≤ (E₃ ^ s)⁻¹ * (z ^ s * z ^ t) := by gcongr
        _ = (E₃ ^ s)⁻¹ * (z ^ t * z ^ s) := by ring
    refine (ENNReal.ofReal_le_ofReal this).trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hE₃.le _)]
    exact le_add_self.trans le_self_add
  · have hmem : z ∈ Set.Icc E₁ E₃ := ⟨not_lt.1 h1, not_lt.1 h3⟩
    rw [Set.indicator_of_mem hmem]
    exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hz (not_lt.1 h3) ht.le)).trans
      (le_self_add.trans le_self_add)

end LagrangianIntermittency.Tilt
