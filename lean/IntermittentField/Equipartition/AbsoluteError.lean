module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! From one-sided error and equal limiting means to convergence of the absolute error. -/

public section

open MeasureTheory AnomalousScaling Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- If two nonnegative cell observables have the same finite limiting mean and the
mean positive part of their difference vanishes, then their mean absolute difference
vanishes, also after scaling by coefficients with the same limit. -/
theorem tendsto_equi_absolute_errors {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : ℕ → Measure Ω) (I : ℕ → Set (Fin d → ℤ)) [∀ i, Fintype (I i)]
    (X Y : (i : ℕ) → I i → Ω → ℝ)
    (hXm : ∀ i y, Measurable (X i y)) (hYm : ∀ i y, Measurable (Y i y))
    (hX₀ : ∀ i y ω, 0 ≤ X i y ω) (hY₀ : ∀ i y ω, 0 ≤ Y i y ω)
    {L : ℝ≥0∞} (hL : L ≠ ⊤) {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b)) :
    let J (i : ℕ) (F : I i → Ω → ℝ) :=
      ∫⁻ ω, ENNReal.ofReal (cellAvg (I i) fun y ↦ F y ω) ∂μ i
    Tendsto (fun i ↦ J i (X i)) atTop (𝓝 L) →
    Tendsto (fun i ↦ J i (Y i)) atTop (𝓝 L) →
    Tendsto (fun i ↦ J i (fun y ω ↦ max (X i y ω - Y i y ω) 0)) atTop (𝓝 0) →
    Tendsto (fun i ↦ J i (fun y ω ↦ |X i y ω - Y i y ω|)) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ J i (fun y ω ↦ |a i * Y i y ω - b * X i y ω|)) atTop (𝓝 0) := by
  intro J hX hY hplus
  have havg₀ {i} {F : I i → Ω → ℝ} (hF : ∀ y ω, 0 ≤ F y ω) (ω : Ω) :
      0 ≤ cellAvg (I i) (fun y ↦ F y ω) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ hF y ω) (Nat.cast_nonneg _)
  have havgm {i} {F : I i → Ω → ℝ} (hF : ∀ y, Measurable (F y)) :
      Measurable (fun ω ↦ ENNReal.ofReal (cellAvg (I i) fun y ↦ F y ω)) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact ((Finset.measurable_sum _ fun y _ ↦ hF y).div_const _).ennreal_ofReal
  have hadd {i} {F G : I i → Ω → ℝ} (hF : ∀ y, Measurable (F y))
      (hF₀ : ∀ y ω, 0 ≤ F y ω) (hG₀ : ∀ y ω, 0 ≤ G y ω) :
      J i (fun y ω ↦ F y ω + G y ω) = J i F + J i G := by
    have hh (ω : Ω) :
        (cellAvg (I i) fun y ↦ F y ω + G y ω) =
          cellAvg (I i) (fun y ↦ F y ω) + cellAvg (I i) (fun y ↦ G y ω) := by
      simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, add_div]
    simp only [J, hh, ENNReal.ofReal_add (havg₀ hF₀ _) (havg₀ hG₀ _)]
    exact lintegral_add_left (havgm hF) _
  have hmul {i} {F : I i → Ω → ℝ} (hF : ∀ y, Measurable (F y)) {c : ℝ} (hc : 0 ≤ c) :
      J i (fun y ω ↦ c * F y ω) = ENNReal.ofReal c * J i F := by
    have hh (ω : Ω) :
        (cellAvg (I i) fun y ↦ c * F y ω) = c * cellAvg (I i) (fun y ↦ F y ω) := by
      simp only [cellAvg, finsum_eq_sum_of_fintype, ← Finset.mul_sum, mul_div_assoc]
    simp only [J, hh, ENNReal.ofReal_mul hc]
    exact lintegral_const_mul _ (havgm hF)
  have hmono {i} {F G : I i → Ω → ℝ} (hle : ∀ y ω, F y ω ≤ G y ω) : J i F ≤ J i G := by
    apply lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ hle y ω) (Nat.cast_nonneg _)
  let A (i : ℕ) (y : I i) (ω : Ω) := |X i y ω - Y i y ω|
  let P (i : ℕ) (y : I i) (ω : Ω) := max (X i y ω - Y i y ω) 0
  have hAm (i : ℕ) (y : I i) : Measurable (A i y) :=
    continuous_abs.measurable.comp ((hXm i y).sub (hYm i y))
  have hPm (i : ℕ) (y : I i) : Measurable (P i y) := (hXm i y |>.sub (hYm i y)).max measurable_const
  have hsum (i : ℕ) : J i (A i) + J i (X i) = J i (Y i) + ENNReal.ofReal 2 * J i (P i) := by
    rw [← hadd (hAm i) (fun _ _ ↦ abs_nonneg _) (hX₀ i), ← hmul (hPm i) zero_le_two,
      ← hadd (hYm i) (hY₀ i) (fun _ _ ↦ mul_nonneg zero_le_two (le_max_right _ _))]
    congr 1
    funext y ω
    dsimp only [A, P]
    rcases le_total (X i y ω) (Y i y ω) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  have hA : Tendsto (fun i ↦ J i (A i)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub
      (hY.add (ENNReal.Tendsto.const_mul hplus (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))))
      hX (Or.inr hL)
    rw [mul_zero, add_zero, tsub_self] at h
    refine h.congr' ?_
    filter_upwards [hX.eventually (gt_mem_nhds hL.lt_top)] with i hi
    simpa only [ENNReal.ofReal_ofNat, P] using (ENNReal.eq_sub_of_add_eq hi.ne (hsum i)).symm
  have ha' : Tendsto (fun i ↦ ENNReal.ofReal |a i|) atTop (𝓝 (ENNReal.ofReal |b|)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha.abs
  have hab : Tendsto (fun i ↦ ENNReal.ofReal |a i - b|) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ha.sub_const b).abs
    simpa only [Function.comp_def, sub_self, abs_zero, ENNReal.ofReal_zero] using h
  have hbound := (ENNReal.Tendsto.mul ha' (Or.inr ENNReal.zero_ne_top) hA
    (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.mul hab (Or.inr hL) hX (Or.inr ENNReal.zero_ne_top))
  rw [mul_zero, zero_mul, add_zero] at hbound
  refine ⟨hA, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ zero_le) fun i ↦ ?_⟩
  rw [← hmul (hAm i) (abs_nonneg (a i)), ← hmul (hXm i) (abs_nonneg (a i - b)),
    ← hadd (fun y ↦ (hAm i y).const_mul _) (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun y ω ↦ mul_nonneg (abs_nonneg _) (hX₀ i y ω))]
  apply hmono fun y ω ↦ ?_
  have h : a i * Y i y ω - b * X i y ω =
      a i * (Y i y ω - X i y ω) + (a i - b) * X i y ω := by ring
  rw [h]
  simpa only [abs_mul, abs_sub_comm (Y i y ω), abs_of_nonneg (hX₀ i y ω)] using
    abs_add_le (a i * (Y i y ω - X i y ω)) ((a i - b) * X i y ω)

end IntermittentField
