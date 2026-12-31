module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Averages over a finite family of nonnegative variables

`sections/12-order.tex:511` (Step 8.4, the event `B₃`): Markov's inequality for the average of the discarded
parts, and for an average of test events. -/

public section

open MeasureTheory
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

omit [Fintype ι] in
/-- A nonnegative variable with a finite second moment, given as a lower Lebesgue integral. -/
theorem memLp_two_of_lintegral_sq_le {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (hZ0 : ∀ ω, 0 ≤ Z ω) {B : ℝ}
    (hB : 0 ≤ B) (h : ∫⁻ ω, ENNReal.ofReal (Z ω) ^ 2 ∂P ≤ ENNReal.ofReal B) :
    MemLp Z 2 P ∧ ∫ ω, Z ω ^ 2 ∂P ≤ B := by
  have h' : ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
    simpa only [ENNReal.ofReal_pow (hZ0 _)] using h
  have hi : Integrable (fun ω ↦ Z ω ^ 2) P := by
    refine ⟨(hZ.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ sq_nonneg _)]
    exact h'.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).2 hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ sq_nonneg _) hi.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB h'

/-- The average of the probabilities that nonnegative variables exceed `θ` is at most the mean of their average
divided by `θ`. -/
theorem average_prob_gt_le {X : ι → Ω → ℝ≥0∞} (hX : ∀ j, AEMeasurable (X j) P) {θ : ℝ≥0∞} (hθ : θ ≠ 0)
    (hθ' : θ ≠ ⊤) :
    (∑ j, P {ω | θ < X j ω}) / (Fintype.card ι : ℝ≥0∞) ≤
      (∫⁻ ω, (∑ j, X j ω) / (Fintype.card ι : ℝ≥0∞) ∂P) / θ := by
  have h : ∑ j, P {ω | θ < X j ω} ≤ (∫⁻ ω, ∑ j, X j ω ∂P) / θ := by
    rw [lintegral_finsetSum' _ fun j _ ↦ hX j, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ (measure_mono fun ω hω ↦ ?_).trans
      ((meas_ge_le_lintegral_div (hX j) hθ hθ').trans_eq (div_eq_mul_inv _ _))
    exact le_of_lt (show θ < X j ω from hω)
  refine (ENNReal.div_le_div_right h _).trans_eq ?_
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const'' _ (Finset.aemeasurable_fun_sum _ fun j _ ↦ hX j), mul_right_comm]

/-- **The discarded part of the average** (the event `B₃`). If the mean of `Z_j` over `N_j` is at most
`ε_j m + b`, where the average of the `ε_j` is at most `ε`, then the average of the discarded parts exceeds
`m / 4` with probability at most `4 (ε m + b) / m`. -/
theorem prob_discarded_gt_quarter_le [Nonempty ι] {Z : ι → Ω → ℝ} (hZ : ∀ j, AEMeasurable (Z j) P)
    (hZ0 : ∀ j ω, 0 ≤ Z j ω) {N : ι → Set Ω} (hN : ∀ j, MeasurableSet (N j)) {m : ℝ} (hm : 0 < m)
    {E : ι → ℝ≥0∞} {ε b : ℝ≥0∞} (hE : (∑ j, E j) / (Fintype.card ι : ℝ≥0∞) ≤ ε)
    (h : ∀ j, ∫⁻ ω, (N j).indicator (fun ω ↦ ENNReal.ofReal (Z j ω)) ω ∂P ≤ E j * ENNReal.ofReal m + b) :
    P {ω | m / 4 < (∑ j, (N j).indicator (Z j) ω) / Fintype.card ι} ≤
      (ε * ENNReal.ofReal m + b) / ENNReal.ofReal (m / 4) := by
  let X (ω : Ω) : ℝ≥0∞ := (∑ j, (N j).indicator (fun ω ↦ ENNReal.ofReal (Z j ω)) ω) / (Fintype.card ι : ℝ≥0∞)
  have hc0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
  have hct : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hXj (j : ι) : AEMeasurable ((N j).indicator fun ω ↦ ENNReal.ofReal (Z j ω)) P :=
    (hZ j).ennreal_ofReal.indicator (hN j)
  have hX : AEMeasurable X P := (Finset.aemeasurable_fun_sum _ fun j _ ↦ hXj j).div_const _
  have hEX : ∫⁻ ω, X ω ∂P ≤ ε * ENNReal.ofReal m + b := by
    simp only [X, div_eq_mul_inv]
    rw [lintegral_mul_const'' _ (Finset.aemeasurable_fun_sum _ fun j _ ↦ hXj j),
      lintegral_finsetSum' _ fun j _ ↦ hXj j]
    refine (mul_le_mul_left (Finset.sum_le_sum fun j _ ↦ h j) _).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_mul, mul_right_comm, ← div_eq_mul_inv]
    refine add_le_add (mul_le_mul_left hE _) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_right_comm, ENNReal.mul_inv_cancel hc0 hct,
      one_mul]
  have hm4 : ENNReal.ofReal (m / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine (measure_mono fun ω hω ↦ ?_).trans ((meas_ge_le_lintegral_div hX hm4 ENNReal.ofReal_ne_top).trans
    (ENNReal.div_le_div_right hEX _))
  have hω : m / 4 < (∑ j, (N j).indicator (Z j) ω) / Fintype.card ι := hω
  have hind (j : ι) : (N j).indicator (fun ω ↦ ENNReal.ofReal (Z j ω)) ω =
      ENNReal.ofReal ((N j).indicator (Z j) ω) := by
    by_cases hj : ω ∈ N j <;> simp [hj]
  change ENNReal.ofReal (m / 4) ≤ X ω
  simp only [X, hind]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Set.indicator_nonneg (fun ω _ ↦ hZ0 j ω) ω,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos)]
  exact ENNReal.ofReal_le_ofReal hω.le

end QuenchedIntermittency.OrderLocalWindow
