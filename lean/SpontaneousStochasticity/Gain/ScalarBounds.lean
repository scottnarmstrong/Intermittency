module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Scalar estimates for the comparison contraction -/

public section

namespace SpontaneousStochasticity.Gain

/-- Substitution of the relative variance error in the spectral bounds,
as in sections/04-fixed-cutoff.tex:833–836. -/
theorem comparison_absolute_bounds {μ μtr S D : ℝ} (hμ : 0 ≤ μ)
    (htr : |μtr - μ| ≤ μ / 20)
    (hS : 1 + μtr / (101 / 100) ≤ S ∧ S ≤ 1 + μtr)
    (hD : 1 - μtr ≤ D ∧ D ≤ 1 - (97 / 100) * μtr) :
    1 + (47 / 50) * μ ≤ S ∧ S ≤ 1 + (21 / 20) * μ ∧
      1 - (21 / 20) * μ ≤ D ∧ D ≤ 1 - (23 / 25) * μ := by
  obtain ⟨hl, hu⟩ := abs_le.mp htr
  obtain ⟨hSl, hSu⟩ := hS
  obtain ⟨hDl, hDu⟩ := hD
  constructor
  · linarith only [hl, hμ, hSl]
  constructor
  · linarith only [hu, hSu]
  constructor
  · linarith only [hu, hDl]
  · linarith only [hl, hμ, hDu]

/-- Division of the derivative bounds by the positive normalized flux,
as in sections/04-fixed-cutoff.tex:837. -/
theorem comparison_log_derivative_bounds {μ S D : ℝ}
    (hμ : 0 ≤ μ) (hsmall : μ ≤ 1 / 50)
    (hSl : 1 + (47 / 50) * μ ≤ S) (hSu : S ≤ 1 + (21 / 20) * μ)
    (hDl : 1 - (21 / 20) * μ ≤ D) (hDu : D ≤ 1 - (23 / 25) * μ) :
    D / S ∈ Set.Icc (1 - (21 / 10) * μ) (1 - (21 / 16) * μ) := by
  have hS : 0 < S := by linarith only [hμ, hSl]
  have hl : 0 ≤ 1 - (21 / 10) * μ := by linarith only [hsmall]
  have hu : 0 ≤ 1 - (21 / 16) * μ := by linarith only [hsmall]
  refine ⟨(le_div_iff₀ hS).2 ?_, (div_le_iff₀ hS).2 ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hSu hl
    nlinarith only [hm, hDl, sq_nonneg μ]
  · have hm := mul_le_mul_of_nonneg_left hSl hu
    have hs := mul_le_mul_of_nonneg_left hsmall hμ
    nlinarith only [hm, hDu, hs, hμ]

end SpontaneousStochasticity.Gain
