module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import QuenchedIntermittency.Lower.Cells.Scales

/-! # The cutoff depth in test (d)

The depth tail of Lemma 7.1 is evaluated at the successor of
`j_* = Δ - j_d - 2` in Step 3 (`05-lower.tex:32`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace QuenchedIntermittency

/-- Uniformly for every cutoff depth with the tail in Lemma 7.1, the
failure probability of the depth test in (d) is at most `1/1000` once
`Δ ≥ j_d + 2 + J`, with `J` depending only on `Creg`. -/
theorem qilowB_test_depth {Creg : ℝ} (hC : 0 ≤ Creg) :
    ∃ J : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℕ),
      (∀ j : ℕ, μ {ω | j ≤ X ω} ≤
        ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j)))) →
      ∀ Δ jd : ℕ, jd + 2 + J ≤ Δ →
        μ {ω | Δ - jd - 2 < X ω} ≤ 1 / 1000 := by
  obtain ⟨J, hJ⟩ := exists_depth_threshold hC
  refine ⟨J, fun μ X hX Δ jd hΔ ↦ ?_⟩
  let j := Δ - jd - 2
  change μ {ω | j + 1 ≤ X ω} ≤ 1 / 1000
  refine (hX (j + 1)).trans ?_
  have h := hJ j (by dsimp [j]; omega)
  simpa only [Nat.cast_add, Nat.cast_one, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1000),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h

end QuenchedIntermittency
