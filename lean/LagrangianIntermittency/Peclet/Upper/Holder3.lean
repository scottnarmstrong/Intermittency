module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The Hölder step of Theorem 3.13, Step 4 (`sections/05:92-96`)

For measurable `a, b, D` the integral of `a b D^p` is at most `‖a‖_{2h} ‖b‖_{2h} ‖D^p‖_{q/p}` with
`q = p h/(h-1)` (`lipeu_holder3`); averaging over finitely many cells and using Jensen for the
concave power `t ↦ t^{p/q}` gives `lipeu_expect_bound`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency

/-- Hölder with exponents `2h, 2h, q/p`. -/
theorem lipeu_holder3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p q h : ℝ} (hp : 0 < p)
    (hh : 1 < h) (hq : q = p * h / (h - 1)) {a b D : Ω → ℝ≥0∞} (ha : AEMeasurable a μ)
    (hb : AEMeasurable b μ) (hD : AEMeasurable D μ) :
    ∫⁻ ω, a ω * b ω * D ω ^ p ∂μ ≤ (∫⁻ ω, a ω ^ (2 * h) ∂μ) ^ (1 / (2 * h)) *
      (∫⁻ ω, b ω ^ (2 * h) ∂μ) ^ (1 / (2 * h)) * (∫⁻ ω, D ω ^ q ∂μ) ^ (p / q) := by
  have h0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have hqp : p / q = (h - 1) / h := by
    rw [hq]; field_simp
  have hs : ∑ i : Fin 3, (![1 / (2 * h), 1 / (2 * h), p / q] : Fin 3 → ℝ) i = 1 := by
    simp [Fin.sum_univ_three, hqp]
    field_simp
    ring
  have key := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ
    (f := ![fun ω ↦ a ω ^ (2 * h), fun ω ↦ b ω ^ (2 * h), fun ω ↦ D ω ^ q])
    (p := ![1 / (2 * h), 1 / (2 * h), p / q]) (by
      intro i _
      fin_cases i
      · exact ha.pow_const _
      · exact hb.pow_const _
      · exact hD.pow_const _) hs (by
      intro i _
      have : 0 ≤ p / q := by rw [hqp]; positivity
      fin_cases i <;> simp <;> positivity)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at key
  refine le_trans (le_of_eq ?_) key
  refine lintegral_congr fun ω ↦ ?_
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have e1 : 2 * h * (1 / (2 * h)) = 1 := by field_simp
  have e2 : q * (p / q) = p := by
    have : q ≠ 0 := by rw [hq]; positivity
    field_simp
  rw [e1, e2, ENNReal.rpow_one, ENNReal.rpow_one]

/-- Jensen for the concave power: `avg t^s ≤ (avg t)^s` for `0 < s ≤ 1`. -/
theorem lipeu_avg_rpow_le {Y : Type*} [Fintype Y] [Nonempty Y] {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (t : Y → ℝ≥0∞) :
    (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ y, t y ^ s ≤ ((Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ y, t y) ^ s := by
  have hc0 : (Fintype.card Y : ℝ≥0∞) ≠ 0 := by simp
  have hw : ∑ _y : Y, (Fintype.card Y : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _)
  have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Y ↦ (Fintype.card Y : ℝ≥0∞)⁻¹)
    (fun y ↦ t y ^ s) hw (one_le_inv_iff₀.2 ⟨hs0, hs1⟩)
  simp_rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs0.ne', ENNReal.rpow_one, ← Finset.mul_sum] at h
  have h2 := ENNReal.rpow_le_rpow h hs0.le
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one] at h2
  exact h2

/-- **The expectation bound of Step 4** (`sections/05:92-96`): the average over cells `y` and
sub-cells `w` of `a b D^p`, integrated over the environment. -/
theorem lipeu_expect_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Y W : Type*}
    [Fintype Y] [Fintype W] [Nonempty Y] [Nonempty W] {p q h : ℝ} (hp : 0 < p) (hh : 1 < h)
    (hq : q = p * h / (h - 1)) {a : Y → W → Ω → ℝ≥0∞} {b D : Y → Ω → ℝ≥0∞}
    (ha : ∀ y w, AEMeasurable (a y w) μ) (hb : ∀ y, AEMeasurable (b y) μ)
    (hD : ∀ y, AEMeasurable (D y) μ) {Ka Kb : ℝ≥0∞}
    (hKa : ∀ y w, ∫⁻ ω, a y w ω ^ (2 * h) ∂μ ≤ Ka) (hKb : ∀ y, ∫⁻ ω, b y ω ^ (2 * h) ∂μ ≤ Kb) :
    ∫⁻ ω, (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ y, ((Fintype.card W : ℝ≥0∞)⁻¹ *
        ∑ w, a y w ω * b y ω * D y ω ^ p) ∂μ ≤
      Ka ^ (1 / (2 * h)) * Kb ^ (1 / (2 * h)) *
        (∫⁻ ω, (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ y, D y ω ^ q ∂μ) ^ (p / q) := by
  have hh0 : 0 < h := by linarith
  have hqp : p / q = (h - 1) / h := by rw [hq]; field_simp
  have hs0 : 0 < p / q := by rw [hqp]; apply div_pos <;> linarith
  have hs1 : p / q ≤ 1 := by rw [hqp, div_le_one hh0]; linarith
  have hcY : (Fintype.card Y : ℝ≥0∞) ≠ 0 := by simp
  have hcW : (Fintype.card W : ℝ≥0∞) ≠ 0 := by simp
  have e1 : ∀ c : ℝ≥0∞, (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ _w : W, c = c := fun c ↦ by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hcW (ENNReal.natCast_ne_top _), one_mul]
  have step : ∀ y w, ∫⁻ ω, a y w ω * b y ω * D y ω ^ p ∂μ ≤
      Ka ^ (1 / (2 * h)) * Kb ^ (1 / (2 * h)) * (∫⁻ ω, D y ω ^ q ∂μ) ^ (p / q) := fun y w ↦
    (lipeu_holder3 μ hp hh hq (ha y w) (hb y) (hD y)).trans (by
      gcongr
      · exact hKa y w
      · exact hKb y)
  have hmeas : ∀ y w, AEMeasurable (fun ω ↦ a y w ω * b y ω * D y ω ^ p) μ := fun y w ↦
    ((ha y w).mul (hb y)).mul ((hD y).pow_const _)
  have hY : (Fintype.card Y : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hcY
  have hW : (Fintype.card W : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hcW
  have hinner : ∀ y, ∫⁻ ω, (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w, a y w ω * b y ω * D y ω ^ p ∂μ ≤
      Ka ^ (1 / (2 * h)) * Kb ^ (1 / (2 * h)) * (∫⁻ ω, D y ω ^ q ∂μ) ^ (p / q) := fun y ↦ by
    rw [lintegral_const_mul' _ _ hW, lintegral_finsetSum' _ fun w _ ↦ hmeas y w]
    refine le_trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun w _ ↦ step y w)) (le_of_eq (e1 _))
  have hD' : ∫⁻ ω, (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ y, D y ω ^ q ∂μ =
      (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ y, ∫⁻ ω, D y ω ^ q ∂μ := by
    rw [lintegral_const_mul' _ _ hY, lintegral_finsetSum' _ fun y _ ↦ (hD y).pow_const _]
  rw [lintegral_const_mul' _ _ hY, lintegral_finsetSum' _ fun y _ ↦
    (Finset.aemeasurable_fun_sum _ fun w _ ↦ hmeas y w).const_mul _, hD']
  calc (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ y, ∫⁻ ω, (Fintype.card W : ℝ≥0∞)⁻¹ *
        ∑ w, a y w ω * b y ω * D y ω ^ p ∂μ
      ≤ (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ y, (Ka ^ (1 / (2 * h)) * Kb ^ (1 / (2 * h)) *
          (∫⁻ ω, D y ω ^ q ∂μ) ^ (p / q)) := mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ ↦ hinner y)
    _ = Ka ^ (1 / (2 * h)) * Kb ^ (1 / (2 * h)) * ((Fintype.card Y : ℝ≥0∞)⁻¹ *
          ∑ y, (∫⁻ ω, D y ω ^ q ∂μ) ^ (p / q)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul' le_rfl (lipeu_avg_rpow_le hs0 hs1 _)

end LagrangianIntermittency
