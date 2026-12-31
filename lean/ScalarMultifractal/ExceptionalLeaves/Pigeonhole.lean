module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Genealogy.Descent.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import ScalarMultifractal.WeightedRecursion.Defs

/-! # The pigeonhole argument for the exceptional leaves (Lemma 5.6)

Source: `sections/05-dimension.tex:236`. If for at least half of the shifts a proportion `δ` of the
cells violates one of four conditions, then one condition is violated by a proportion `δ/4` for more
than an eighth of the shifts. Markov's inequality over the shifts reduces this to one shift. -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.ExceptionalLeaves

open Classical in
/-- **Pigeonhole.** If fewer than `m/2` of the `m` shifts have at least `(1 - δ)#I` good indices, one of
the four conditions fails for more than `δ#I/4` indices at more than `m/8` shifts. -/
theorem exists_many_failures {m : ℕ} {I : Finset ℕ} {δ : ℝ} {G : ℕ → ℕ → Prop}
    {C : Fin 4 → ℕ → ℕ → Prop} (hG : ∀ ι j, (∀ c, C c ι j) → G ι j)
    (hbad : (((Finset.range m).filter fun ι ↦
      (1 - δ) * I.card ≤ ((I.filter fun j ↦ G ι j).card : ℝ)).card : ℝ) < m / 2) :
    ∃ c, (m : ℝ) < 8 * ((Finset.range m).filter fun ι ↦
      δ * I.card / 4 < ((I.filter fun j ↦ ¬ C c ι j).card : ℝ)).card := by
  by_contra! h
  have hsub : ((Finset.range m).filter fun ι ↦
      ¬ (1 - δ) * I.card ≤ ((I.filter fun j ↦ G ι j).card : ℝ)) ⊆
      Finset.univ.biUnion fun c ↦ (Finset.range m).filter fun ι ↦
        δ * I.card / 4 < ((I.filter fun j ↦ ¬ C c ι j).card : ℝ) := by
    intro ι hι
    obtain ⟨hι, hlt⟩ := Finset.mem_filter.1 hι
    by_contra hc
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, hι, not_exists,
      not_lt] at hc
    have h1 : (I.filter fun j ↦ ¬ G ι j) ⊆
        Finset.univ.biUnion fun c ↦ I.filter fun j ↦ ¬ C c ι j := fun j hj ↦ by
      obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
      obtain ⟨c, hc⟩ := not_forall.1 (mt (hG ι j) hj')
      exact Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, Finset.mem_filter.2 ⟨hj, hc⟩⟩
    have h2 : ((I.filter fun j ↦ ¬ G ι j).card : ℝ) ≤ ∑ c, ((I.filter fun j ↦ ¬ C c ι j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    have h3 := h2.trans (Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hc c)
    have h4 : ((I.filter fun j ↦ G ι j).card : ℝ) + (I.filter fun j ↦ ¬ G ι j).card = I.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not _
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h3
    linarith only [h3, h4, hlt]
  have h1 : (((Finset.range m).filter fun ι ↦
      ¬ (1 - δ) * I.card ≤ ((I.filter fun j ↦ G ι j).card : ℝ)).card : ℝ) ≤
      ∑ c, (((Finset.range m).filter fun ι ↦
        δ * I.card / 4 < ((I.filter fun j ↦ ¬ C c ι j).card : ℝ)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 := h1.trans (Finset.sum_le_card_nsmul _ _ ((m : ℝ) / 8) fun c _ ↦ by linarith only [h c])
  have h3 : (((Finset.range m).filter fun ι ↦
      (1 - δ) * I.card ≤ ((I.filter fun j ↦ G ι j).card : ℝ)).card : ℝ) + ((Finset.range m).filter
        fun ι ↦ ¬ (1 - δ) * I.card ≤ ((I.filter fun j ↦ G ι j).card : ℝ)).card = m := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range m)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h2
  linarith only [h2, h3, hbad]

open Classical in
/-- **Markov's inequality over the shifts.** If each of `m` events has probability at most `a`, more
than `m/8` of them occur with probability at most `8a`. -/
theorem measure_many_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} (hm : 0 < m)
    (E : ℕ → Set Ω) {a : ℝ≥0∞} (hE : ∀ ι < m, μ (E ι) ≤ a) :
    μ {ω | (m : ℝ) < 8 * ((Finset.range m).filter fun ι ↦ ω ∈ E ι).card} ≤ 8 * a := by
  let f (ω : Ω) : ℝ≥0∞ := ∑ ι ∈ Finset.range m, (toMeasurable μ (E ι)).indicator 1 ω
  have hf : Measurable fun ω ↦ 8 * f ω := (Finset.measurable_sum _ fun ι _ ↦
    measurable_one.indicator (measurableSet_toMeasurable _ _)).const_mul 8
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hsub : {ω | (m : ℝ) < 8 * ((Finset.range m).filter fun ι ↦ ω ∈ E ι).card} ⊆
      {ω | (m : ℝ≥0∞) ≤ 8 * f ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω
    have h1 : m ≤ 8 * ((Finset.range m).filter fun ι ↦ ω ∈ E ι).card := by exact_mod_cast hω.le
    have h2 : (((Finset.range m).filter fun ι ↦ ω ∈ E ι).card : ℝ≥0∞) ≤ f ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun ι _ ↦ ?_
      split_ifs with h
      · rw [Set.indicator_of_mem (subset_toMeasurable _ _ h), Nat.cast_one, Pi.one_apply]
      · rw [Nat.cast_zero]
        exact zero_le
    refine le_trans ?_ (mul_le_mul_right h2 8)
    exact_mod_cast h1
  have h := (mul_le_mul_right (measure_mono (μ := μ) hsub) (m : ℝ≥0∞)).trans
    (mul_meas_ge_le_lintegral hf m)
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum _ fun ι _ ↦
    measurable_one.indicator (measurableSet_toMeasurable _ _)] at h
  have h' : ∑ ι ∈ Finset.range m, ∫⁻ ω, (toMeasurable μ (E ι)).indicator 1 ω ∂μ ≤ m * a := by
    refine (Finset.sum_le_card_nsmul _ _ a fun ι hι ↦ ?_).trans_eq (by
      rw [Finset.card_range, nsmul_eq_mul])
    rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    exact hE ι (Finset.mem_range.1 hι)
  have h2 := h.trans (mul_le_mul_right h' 8)
  rw [mul_left_comm] at h2
  exact (ENNReal.mul_le_mul_iff_right hm0 (ENNReal.natCast_ne_top m)).1 h2

/-- Markov's inequality over the shifts for the average over cells. -/
theorem cellAvg_many_le {d : ℕ} {S : Set (Fin d → ℤ)} (hS : S.Finite) {m : ℕ} (hm : 0 < m)
    (E : ℕ → S → Prop) [∀ ι y, Decidable (E ι y)] {a : ℝ}
    (hE : ∀ ι < m, (cellAvg S fun y ↦ if E ι y then (1 : ℝ) else 0) ≤ a) :
    (cellAvg S fun y ↦ if (m : ℝ) < 8 * ((Finset.range m).filter fun ι ↦ E ι y).card then (1 : ℝ)
      else 0) ≤ 8 * a := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine (IntermittentField.dpair_cellAvg_mono hS (g := fun y ↦ 8 / m * ∑ ι ∈ Finset.range m,
    if E ι y then (1 : ℝ) else 0) fun y ↦ ?_).trans ?_
  · rw [Finset.sum_boole]
    split_ifs with h
    · rw [div_mul_eq_mul_div, le_div_iff₀ hm0, one_mul]
      exact h.le
    · positivity
  · rw [IntermittentField.dpair_cellAvg_const_mul hS,
      IntermittentField.gndesc_cellAvg_sum hS (Finset.range m)]
    have h := Finset.sum_le_card_nsmul (Finset.range m) _ a fun ι hι ↦ hE ι (Finset.mem_range.1 hι)
    rw [Finset.card_range, nsmul_eq_mul] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp

end ScalarMultifractal.ExceptionalLeaves
