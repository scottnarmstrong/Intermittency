module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnomalousScaling.Fresh.Vector.Moments
import IntermittentField.Variance.Fresh.Variance
import Mathlib.Probability.Moments.Variance

/-! # The empirical lower tail in Proposition 6.3

Chebyshev's bound for the event (B_2) in `sections/04-window.tex:84`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace QuenchedIntermittency.Window

/-- The probability of (B_2) is at most (4 B/(N a^2)) for (N) pairwise independent
local averages with common positive mean (a) and second moments at most (B). -/
theorem qiwinlowB_prob_average_lt_half {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ} {a B : ℝ}
    (ha : 0 < a) (hZ : ∀ i, MemLp (Z i) 2 P)
    (hmean : ∀ i, ∫ ω, Z i ω ∂P = a)
    (hsecond : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂P ≤ B)
    (hind : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P) :
    P {ω | (∑ i, Z i ω) / Fintype.card ι < a / 2} ≤
      ENNReal.ofReal (4 * B / ((Fintype.card ι : ℝ) * a ^ 2)) := by
  classical
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let X : Ω → ℝ := fun ω ↦ (∑ i, Z i ω) / N
  have hX : MemLp X 2 P := by
    simpa only [X, div_eq_mul_inv] using
      (memLp_finsetSum Finset.univ fun i _ ↦ hZ i).mul_const N⁻¹
  have hEX : ∫ ω, X ω ∂P = a := by
    simp only [X, integral_div, integral_finsetSum _ (fun i _ ↦ (hZ i).integrable (by norm_num)),
      hmean, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_div_cancel_left₀ a hN.ne'
  have hv : variance X P ≤ N⁻¹ * B := by
    have hB (i : ι) : variance (Z i) P ≤ B :=
      (variance_le_expectation_sq (hZ i).aestronglyMeasurable).trans (hsecond i)
    have hB0 : 0 ≤ B := (variance_nonneg _ _).trans (hB (Classical.choice ‹Nonempty ι›))
    refine IntermittentField.Variance.variance_average_le_of_range hZ hB0 hB (· = ·) ?_ hind
    intro i
    have heq : Finset.univ.filter (i = ·) = {i} := by
      ext j
      simp [eq_comm]
    rw [heq, Finset.card_singleton, Nat.cast_one]
    exact (mul_inv_cancel₀ hN.ne').symm.le
  change P {ω | X ω < a / 2} ≤ _
  calc
    _ ≤ P {ω | a / 2 ≤ |X ω - ∫ ω', X ω' ∂P|} := by
      apply measure_mono
      intro ω hω
      simp only [Set.mem_ofPred_eq, hEX] at hω ⊢
      exact le_abs.mpr (Or.inr (by linarith))
    _ ≤ ENNReal.ofReal (variance X P / (a / 2) ^ 2) :=
      meas_ge_le_variance_div_sq hX (by positivity)
    _ ≤ ENNReal.ofReal (4 * B / (N * a ^ 2)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (N⁻¹ * B) / (a / 2) ^ 2 := div_le_div_of_nonneg_right hv (sq_nonneg _)
        _ = _ := by field_simp; norm_num

/-- Cauchy–Schwarz and Markov give the probability bound for (B_3). The discarded
events may be specified using outer measure. -/
theorem qiwinlowB_prob_discarded_average_gt_quarter {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ}
    (A : ι → Set Ω) {a B b : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hZ0 : ∀ i ω, 0 ≤ Z i ω)
    (hsecond : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂P ≤ B)
    (hA : ∀ i, P (A i) ≤ ENNReal.ofReal b) :
    P {ω | a / 4 < (∑ i, (A i).indicator (Z i) ω) / Fintype.card ι} ≤
      ENNReal.ofReal (4 * Real.sqrt B * Real.sqrt b / a) := by
  classical
  let G (i : ι) := (toMeasurable P (A i)).indicator (fun _ : Ω ↦ (1 : ℝ))
  have hGm (i : ι) : Measurable (G i) := measurable_const.indicator (measurableSet_toMeasurable ..)
  have hG0 (i : ι) (ω : Ω) : 0 ≤ G i ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hGsq (i : ι) (ω : Ω) : (G i ω) ^ 2 = G i ω := by
    by_cases h : ω ∈ toMeasurable P (A i) <;> simp [G, h]
  have hGi (i : ι) : Integrable (G i) P :=
    (integrable_const _).indicator (measurableSet_toMeasurable ..)
  have hGB (i : ι) : (∫ ω, (G i ω) ^ 2 ∂P) ≤ (Real.sqrt b) ^ 2 := by
    simp_rw [hGsq]
    rw [Real.sq_sqrt hb]
    have hInt : (∫ ω, G i ω ∂P) = (P (A i)).toReal := by
      dsimp only [G]
      rw [integral_indicator (measurableSet_toMeasurable ..), setIntegral_const, measureReal_def,
        measure_toMeasurable, smul_eq_mul, mul_one]
    rw [hInt]
    exact ENNReal.toReal_le_of_le_ofReal hb (hA i)
  have hprod (i : ι) : Integrable (fun ω ↦ Z i ω * G i ω) P ∧
      (∫ ω, Z i ω * G i ω ∂P) ≤ Real.sqrt B * Real.sqrt b := by
    apply AnomalousScaling.Fresh.Vector.integrable_mul_and_integral_mul_le
      (hZ i).aemeasurable (hGm i).aemeasurable (hZ0 i) (hG0 i) (hZ i).integrable_sq
      (by simpa only [hGsq] using hGi i) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by simpa only [Real.sq_sqrt hB] using hsecond i) (hGB i)
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let X (ω : Ω) := (∑ i, Z i ω * G i ω) / N
  have hX0 (ω : Ω) : 0 ≤ X ω :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hZ0 i ω) (hG0 i ω)) hN.le
  have hXi : Integrable X P := (integrable_finsetSum _ fun i _ ↦ (hprod i).1).div_const _
  have hEX : (∫ ω, X ω ∂P) ≤ Real.sqrt B * Real.sqrt b := by
    dsimp only [X]
    rw [integral_div, integral_finsetSum _ (fun i _ ↦ (hprod i).1), div_le_iff₀ hN]
    exact (Finset.sum_le_sum fun i _ ↦ (hprod i).2).trans_eq (by simp [N, mul_comm])
  refine (measure_mono (t := {ω | a / 4 ≤ X ω}) ?_).trans ?_
  · intro ω hω
    refine le_of_lt (lt_of_lt_of_le hω (div_le_div_of_nonneg_right ?_ hN.le))
    apply Finset.sum_le_sum
    intro i _
    by_cases h : ω ∈ A i
    · simp [G, h, subset_toMeasurable P (A i) h]
    · simpa only [Set.indicator_of_notMem h] using mul_nonneg (hZ0 i ω) (hG0 i ω)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hX0) hXi (a / 4)
  have hreal : P.real {ω | a / 4 ≤ X ω} ≤ 4 * Real.sqrt B * Real.sqrt b / a := by
    rw [le_div_iff₀ ha]
    linarith only [hMarkov.trans hEX]
  calc
    _ = ENNReal.ofReal (P.real {ω | a / 4 ≤ X ω}) := (ofReal_measureReal (measure_ne_top P _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end QuenchedIntermittency.Window
