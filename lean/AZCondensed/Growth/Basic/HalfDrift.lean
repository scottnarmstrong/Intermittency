module

public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.growthExponent
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coarse control of the induction errors
-/

public section

open scoped ENNReal

namespace AZCondensed.Growth

/-- Lemma 9.1 (half drift). For sufficiently large block length, the previous induction errors are
at most half the drift, so the scalar-corrected log ratios lie between one half and three halves of
the drift. Here `x i` is the moment at the ladder scale `g i`, and `b` is the scalar correction from
(8.29).
The argument uses only the numerical induction hypothesis, for either observation. -/
theorem half_drift_of_growth_cmp (d : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ H : ℤ, ∀ (γ p : ℝ), 0 < γ → 2 ≤ p → H ≤ blockLength γ →
      ∀ (g₀ : ℤ) (x : ℕ → ℝ≥0∞) (b : ℤ → ℝ) (J k : ℕ), 3 * J ≤ k →
      (∀ i < k, 0 < x i ∧ x i < ⊤) →
      let g : ℕ → ℤ := fun i ↦ g₀ + (i : ℤ) * blockLength γ
      let D := Real.log 3 * growthExponent d p * γ * blockLength γ
      (∀ j, 3 * J ≤ j → j ≤ k - 1 →
        |Real.log ((x j).toReal / (x (j - 1)).toReal) - D -
          p * (b (g j) - b (g (j - 1)))| ≤ C * p ^ 2 * γ) →
      C * p ^ 2 * γ ≤ D / 2 ∧
        ∀ j, 3 * J ≤ j → j ≤ k - 1 →
          D / 2 ≤ Real.log ((x j).toReal / (x (j - 1)).toReal) -
            p * (b (g j) - b (g (j - 1))) ∧
          Real.log ((x j).toReal / (x (j - 1)).toReal) -
            p * (b (g j) - b (g (j - 1))) ≤ 3 * D / 2 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨⌈4 * C * ((d : ℝ) + 2) / Real.log 3⌉, ?_⟩
  intro γ p hγ hp hh g₀ x b J k _hk _hx g D hcmp
  have hA : 0 ≤ growthExponent d p := by
    unfold growthExponent
    positivity
  have hAp : p ^ 2 ≤ 2 * ((d : ℝ) + 2) * growthExponent d p := by
    rw [growthExponent, mul_div_cancel₀ _ (by positivity)]
    nlinarith only [mul_nonneg (show 0 ≤ p by linarith only [hp])
      (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hH : 4 * C * ((d : ℝ) + 2) / Real.log 3 ≤ (blockLength γ : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast hh)
  have hh' := (div_le_iff₀ hlog).mp hH
  have herr : C * p ^ 2 * γ ≤ D / 2 := calc
    C * p ^ 2 * γ ≤ C * (2 * ((d : ℝ) + 2) * growthExponent d p) * γ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAp hC) hγ.le
    _ = (4 * C * ((d : ℝ) + 2)) * (growthExponent d p * γ / 2) := by ring
    _ ≤ ((blockLength γ : ℝ) * Real.log 3) * (growthExponent d p * γ / 2) :=
      mul_le_mul_of_nonneg_right hh' (by positivity)
    _ = D / 2 := by dsimp [D]; ring
  refine ⟨herr, fun j hj hjk ↦ ?_⟩
  have h := abs_le.mp (hcmp j hj hjk)
  constructor <;> linarith only [h.1, h.2, herr]

end AZCondensed.Growth
