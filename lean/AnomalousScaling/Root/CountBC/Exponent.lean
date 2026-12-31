module

public import AnomalousScaling.Root.Algebra.Expansion
import Mathlib.Tactic.Linarith

/-!
# Exponentiating the count transfer

The scalar calculation in the proofs of AZ Lemma l.root.count(b) and (c)
(sections/07-root.tex:423–425,439), including the extended count convention.
-/

public section

open scoped ENNReal

namespace AnomalousScaling.Root

open AnomalousScaling.Root.Algebra

/-- Exponentiating one heredity step, with the positive part bounded by the
sum of the two exponential terms. -/
theorem countExponential_step {CX O g δ : ℝ} (hCX : 0 ≤ CX) (hO : 0 ≤ O)
    (hg : 0 ≤ g) (hδ : 0 ≤ δ) (a : ℕ) (bad : Prop) [Decidable bad] {X₀ X₁ : ℝ≥0∞}
    (hX : X₀ ≤ ENNReal.ofReal (O + (if bad then g else 0)) +
      (X₁ - ENNReal.ofReal (δ * g))) :
    countExponential CX X₀ ^ a ≤
      (1 + ENNReal.ofReal (if bad then Real.exp ((a : ℝ) * CX * g) - 1 else 0)) *
        (ENNReal.ofReal (Real.exp ((a : ℝ) * CX * O)) +
          ENNReal.ofReal (Real.exp ((a : ℝ) * CX * (O - δ * g))) *
            countExponential CX X₁ ^ a) := by
  by_cases ha : a = 0
  · subst a
    simp
  by_cases hx₁ : X₁ = ⊤
  · have hre : ENNReal.ofReal (Real.exp ((a : ℝ) * CX * (O - δ * g))) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    simp [countExponential, hx₁, ENNReal.top_pow ha, ENNReal.mul_top, hre]
  have hi : 0 ≤ (if bad then g else 0) := by split <;> first | exact hg | exact le_rfl
  have hx₀ : X₀ ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ne_top_of_le_ne_top hx₁ tsub_le_self⟩) hX
  have hreal := ENNReal.toReal_mono (by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ne_top_of_le_ne_top hx₁ tsub_le_self⟩) hX
  have hsub : (X₁ - ENNReal.ofReal (δ * g)).toReal = max 0 (X₁.toReal - δ * g) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hx₁, ← ENNReal.ofReal_sub _ (mul_nonneg hδ hg)]
    rw [ENNReal.toReal_ofReal', max_comm]
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hx₁ tsub_le_self),
    ENNReal.toReal_ofReal (add_nonneg hO hi), hsub] at hreal
  let A := (a : ℝ) * CX
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg a) hCX
  have hfactor :
      1 + ENNReal.ofReal (if bad then Real.exp (A * g) - 1 else 0) =
        ENNReal.ofReal (Real.exp (A * (if bad then g else 0))) := by
    by_cases hb : bad
    · simp only [ite_eq_left hb]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
        (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA hg))), add_sub_cancel]
    · simp [hb]
  have hsplit : Real.exp (A * max 0 (X₁.toReal - δ * g)) ≤
      1 + Real.exp (A * (X₁.toReal - δ * g)) := by
    rw [mul_max_of_nonneg _ _ hA, mul_zero, Real.exp_monotone.map_max, Real.exp_zero]
    exact max_le (le_add_of_nonneg_right (Real.exp_nonneg _)) (le_add_of_nonneg_left zero_le_one)
  simp only [countExponential, ite_eq_right hx₀, ite_eq_right hx₁, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← Real.exp_nat_mul, ← mul_assoc]
  rw [hfactor, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (A * X₀.toReal) ≤
      Real.exp (A * (O + (if bad then g else 0) + max 0 (X₁.toReal - δ * g))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hreal hA)
    _ = Real.exp (A * (if bad then g else 0)) *
        (Real.exp (A * O) * Real.exp (A * max 0 (X₁.toReal - δ * g))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp (A * (if bad then g else 0)) *
        (Real.exp (A * O) * (1 + Real.exp (A * (X₁.toReal - δ * g)))) := by gcongr
    _ = _ := by
      rw [mul_add, mul_one, ← Real.exp_add, ← Real.exp_add]
      congr 3
      dsimp only [A]
      ring

end AnomalousScaling.Root
