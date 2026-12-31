module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Extended self-similarity: the real-number arithmetic of Corollary 3.7 (`sections/04:5-12`)

From the recall bound `(e.E.recall)` at `p = 2` and at `p`, with the error `B ≤ (1 + R) H`, the
inequalities `(e.E.ess)` and `(e.E.gess)` with the constant `8 C₀ + C₁` (`e.sim.two` and the lines after it). -/

public section

namespace LagrangianIntermittency.ESS

/-- `(e.E.ess)` and `(e.E.gess)` from the recall bounds at `2` and at `p`, with `A = A_d(p)`,
`B = B_R(H)`, `s = √γ`, `p ≤ 2A` and `h ≥ 2 C₀ (1 + R)`. -/
theorem ess_combine {C0 C1 s h R H a p B X2 Xp : ℝ} (hC0 : 1 ≤ C0) (hC1 : 0 ≤ C1) (hs : 0 ≤ s)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (hh : 2 * C0 * (1 + R) ≤ h) (hp : 2 ≤ p) (ha : p / 2 ≤ a)
    (hB : B ≤ (1 + R) * H) (h2 : |X2 - H| ≤ C0 * 2 * s + C0 * 1 / h * B)
    (hX : |Xp - a * H| ≤ C0 * p * s + C0 * a / h * B) :
    |Xp - a * X2| ≤ (8 * C0 + C1) * a * s + (8 * C0 + C1) * (1 + R) / h * a * |X2| ∧
    |Xp - p / 2 * X2 - (a - p / 2) * H| ≤
      (8 * C0 + C1) * p * s + (8 * C0 + C1) * (1 + R) / h * a * H := by
  have hh0 : 0 < h := by nlinarith
  have ha0 : 0 ≤ a := by linarith
  -- `ε = C₀ (1 + R) / h ≤ 1 / 2`
  set ε := C0 * (1 + R) / h with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by rw [hε, div_le_iff₀ hh0]; linarith
  have hu : C0 / h * B ≤ ε * H := by
    calc C0 / h * B ≤ C0 / h * ((1 + R) * H) := by gcongr
      _ = ε * H := by rw [hε]; ring
  have hX2 : |X2 - H| ≤ C0 * 2 * s + ε * H := by
    have : C0 * 1 / h * B = C0 / h * B := by ring
    linarith
  have hXa : |Xp - a * H| ≤ C0 * p * s + a * (ε * H) := by
    have : C0 * a / h * B = a * (C0 / h * B) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hu ha0]
  have hHb : H ≤ 2 * |X2| + 4 * C0 * s := by
    have h1 : H ≤ |X2| + |X2 - H| := by
      have := abs_sub_abs_le_abs_sub H X2
      rw [abs_sub_comm] at this
      have := le_abs_self H
      linarith [abs_sub_comm X2 H, abs_sub_abs_le_abs_sub H X2]
    nlinarith [mul_le_mul_of_nonneg_right hε2 hH]
  have hT : |Xp - a * X2| ≤ |Xp - a * H| + a * |X2 - H| := by
    calc |Xp - a * X2| = |(Xp - a * H) + a * (H - X2)| := by ring_nf
      _ ≤ |Xp - a * H| + |a * (H - X2)| := abs_add_le _ _
      _ = |Xp - a * H| + a * |X2 - H| := by rw [abs_mul, abs_of_nonneg ha0, abs_sub_comm H X2]
  have hG : |Xp - p / 2 * X2 - (a - p / 2) * H| ≤ |Xp - a * H| + p / 2 * |X2 - H| := by
    calc |Xp - p / 2 * X2 - (a - p / 2) * H| = |(Xp - a * H) + p / 2 * (H - X2)| := by ring_nf
      _ ≤ |Xp - a * H| + |p / 2 * (H - X2)| := abs_add_le _ _
      _ = |Xp - a * H| + p / 2 * |X2 - H| := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ p / 2), abs_sub_comm H X2]
  have hT8 : 8 * ε ≤ (8 * C0 + C1) * (1 + R) / h := by
    have : 8 * ε = 8 * C0 * (1 + R) / h := by rw [hε]; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by nlinarith) hh0.le
  have hsa : 0 ≤ a * s := mul_nonneg ha0 hs
  have hX0 : 0 ≤ |X2| := abs_nonneg _
  constructor
  · have k1 : a * (ε * H) ≤ a * (ε * (2 * |X2| + 4 * C0 * s)) := by gcongr
    have k2 : a * ε * (4 * C0 * s) ≤ a * (4 * C0 * s) / 2 := by
      nlinarith [mul_nonneg ha0 (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * C0) hs)]
    have k3 : 8 * ε * (a * |X2|) ≤ (8 * C0 + C1) * (1 + R) / h * (a * |X2|) := by
      gcongr
    have k4 : p * C0 * s ≤ 2 * a * C0 * s := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ C0) hs
      nlinarith
    have k5 : 0 ≤ C1 * (a * s) := mul_nonneg hC1 hsa
    have k0 : a * |X2 - H| ≤ a * (C0 * 2 * s + ε * H) := by gcongr
    have k6 : 0 ≤ (8 * C0 + C1) * (1 + R) / h * (a * |X2|) :=
      mul_nonneg ((by positivity : (0 : ℝ) ≤ 8 * ε).trans hT8) (mul_nonneg ha0 hX0)
    linarith
  · have k1 : p / 2 * (ε * H) ≤ a * (ε * H) := by gcongr
    have k3 : 8 * ε * (a * H) ≤ (8 * C0 + C1) * (1 + R) / h * (a * H) := by
      gcongr
    have k5 : 0 ≤ C1 * (p * s) := mul_nonneg hC1 (by positivity)
    have k0 : p / 2 * |X2 - H| ≤ p / 2 * (C0 * 2 * s + ε * H) := by gcongr
    have k6 : 0 ≤ ε * H := mul_nonneg hε0 hH
    have k7 : (p / 2) * (ε * H) ≤ a * (ε * H) := k1
    have k8 : 0 ≤ C0 * p * s := by positivity
    have k9 : 0 ≤ a * (ε * H) := mul_nonneg ha0 k6
    linarith

end LagrangianIntermittency.ESS
