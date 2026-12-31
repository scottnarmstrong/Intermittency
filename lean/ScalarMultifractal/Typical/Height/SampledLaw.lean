module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # The energy-sampled cell and its relative entropy (Proposition 10.8, Step 8)

Source: `sections/10b-heights.tex:47,86-87`. For cell masses `m_Q ≥ 0` with a positive sum, `w_Q = m_Q/∑ m`; on zero total mass
`w` is the uniform cell law. With `Ȳ` the average of the densities `Y_Q`, the `w`-mean of `|H⁻¹ log Y - c|` is
`(H Ȳ)⁻¹ ⨍ Y |log Y - c H|`, and the relative entropy with respect to the uniform law is `∑ w log Y - log Ȳ`. -/

public section

open MeasureTheory InformationTheory AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

variable {d : ℕ} {I : Set (Fin d → ℤ)}

/-- The normalized cell masses `w`; on zero total mass, the uniform weights. -/
@[expose] noncomputable def cellWeight (m : I → ℝ) (y : I) : ℝ :=
  if ∑ᶠ z, m z = 0 then (Nat.card I : ℝ)⁻¹ else m y / ∑ᶠ z, m z

/-- The law on the cells with the weights `p`. -/
@[expose] noncomputable def cellLaw (p : I → ℝ) : Measure I :=
  Measure.sum fun y ↦ ENNReal.ofReal (p y) • Measure.dirac y

/-- The uniform law on the cells. -/
@[expose] noncomputable def uniformCellLaw (I : Set (Fin d → ℤ)) : Measure I :=
  cellLaw fun _ ↦ (Nat.card I : ℝ)⁻¹

/-- The weights do not change if all masses are multiplied by the same number `c ≠ 0`. -/
theorem cellWeight_const_mul {c : ℝ} (hc : c ≠ 0) (m : I → ℝ) : (cellWeight fun y ↦ c * m y) = cellWeight m := by
  funext y
  simp only [cellWeight, ← mul_finsum, mul_eq_zero, hc, false_or, mul_div_mul_left _ _ hc]

theorem cellLaw_singleton (p : I → ℝ) (y : I) : cellLaw p {y} = ENNReal.ofReal (p y) := by
  rw [cellLaw, Measure.sum_apply _ (measurableSet_singleton y), tsum_eq_single y]
  · simp
  · intro z hz
    simp [hz]

variable [Fintype I]

/-- The weights are nonnegative with sum one. -/
theorem cellWeight_nonneg_sum [Nonempty I] {m : I → ℝ} (h0 : ∀ y, 0 ≤ m y) :
    (∀ y, 0 ≤ cellWeight m y) ∧ ∑ y, cellWeight m y = 1 := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hS : 0 ≤ ∑ y, m y := Finset.sum_nonneg fun y _ ↦ h0 y
  simp only [cellWeight, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  split_ifs with h
  · refine ⟨fun y ↦ by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]
  · exact ⟨fun y ↦ div_nonneg (h0 y) hS, by rw [← Finset.sum_div, div_self h]⟩

theorem cellLaw_univ {p : I → ℝ} (hp : ∀ y, 0 ≤ p y) : cellLaw p Set.univ = ENNReal.ofReal (∑ y, p y) := by
  rw [cellLaw, Measure.sum_apply _ .univ, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hp y]
  simp

/-- Every law on the cells has a density with respect to the uniform law. -/
private theorem cellLaw_eq_withDensity [Nonempty I] (p : I → ℝ) :
    cellLaw p = (uniformCellLaw I).withDensity fun y ↦ ENNReal.ofReal (Nat.card I * p y) := by
  have hc : (0 : ℝ) < Nat.card I := by exact_mod_cast Nat.card_pos (α := I)
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton y), Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    uniformCellLaw, cellLaw_singleton, cellLaw_singleton, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel_left₀ hc.ne']

/-- The relative entropy of a law on the cells with respect to the uniform law is finite. -/
theorem klDiv_uniformCellLaw_ne_top [Nonempty I] (p : I → ℝ) : klDiv (cellLaw p) (uniformCellLaw I) ≠ ⊤ := by
  have h (p : I → ℝ) : IsFiniteMeasure (cellLaw p) := ⟨by
    rw [cellLaw, Measure.sum_apply _ .univ, tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun y _ ↦ by simp⟩
  have := h p
  exact klDiv_ne_top (cellLaw_eq_withDensity p ▸ withDensity_absolutelyContinuous _ _) .of_finite

/-- The relative entropy `∑ p log (#I p)` of a probability on the cells with respect to the uniform law. -/
private theorem toReal_klDiv_uniformCellLaw [Nonempty I] {p : I → ℝ} (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) :
    (klDiv (cellLaw p) (uniformCellLaw I)).toReal = ∑ y, p y * Real.log (Nat.card I * p y) := by
  have hc : (0 : ℝ) < Nat.card I := by exact_mod_cast Nat.card_pos (α := I)
  have hp1 : IsProbabilityMeasure (cellLaw p) := ⟨by rw [cellLaw_univ hp, h1, ENNReal.ofReal_one]⟩
  have hu1 : IsProbabilityMeasure (uniformCellLaw I) := ⟨by
    rw [uniformCellLaw, cellLaw_univ fun _ ↦ by positivity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]⟩
  have hac : cellLaw p ≪ uniformCellLaw I := cellLaw_eq_withDensity p ▸ withDensity_absolutelyContinuous _ _
  have hd : (cellLaw p).rnDeriv (uniformCellLaw I) =ᵐ[cellLaw p] fun y ↦ ENNReal.ofReal (Nat.card I * p y) := by
    refine hac.ae_eq ?_
    conv_lhs => rw [cellLaw_eq_withDensity p]
    exact Measure.rnDeriv_withDensity _ (measurable_of_countable _)
  rw [toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
    integral_congr_ae (g := fun y ↦ Real.log (Nat.card I * p y)) ?_, integral_fintype .of_finite]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [measureReal_def, cellLaw_singleton, ENNReal.toReal_ofReal (hp y), smul_eq_mul]
  · filter_upwards [hd] with y hy
    rw [llr, hy, ENNReal.toReal_ofReal (mul_nonneg hc.le (hp y))]

/-- On positive mass, `#I w_Q = Y_Q/Ȳ`. -/
private theorem card_mul_cellWeight [Nonempty I] {Y : I → ℝ} (hY : 0 < cellAvg I Y) (y : I) :
    (Nat.card I : ℝ) * cellWeight Y y = Y y / cellAvg I Y := by
  have hc : (Nat.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := I)).ne'
  have hS : ∑ᶠ z, Y z ≠ 0 := fun h ↦ by rw [cellAvg, h, zero_div] at hY; exact lt_irrefl _ hY
  rw [cellWeight, ite_eq_right hS, cellAvg]
  field_simp

/-- The mean of `|H⁻¹ log Y - c|` for the energy-sampled cell. -/
theorem sum_cellWeight_mul_abs [Nonempty I] {Y : I → ℝ} (hY : 0 < cellAvg I Y) {H : ℝ} (hH : 0 < H) (c : ℝ) :
    ∑ y, cellWeight Y y * |H⁻¹ * Real.log (Y y) - c| =
      (H * cellAvg I Y)⁻¹ * cellAvg I fun y ↦ Y y * |Real.log (Y y) - c * H| := by
  have hc : (Nat.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := I)).ne'
  have e : (cellAvg I fun y ↦ Y y * |Real.log (Y y) - c * H|) =
      ∑ y, Y y * |Real.log (Y y) - c * H| / Nat.card I := by
    rw [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_div]
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h1 : cellWeight Y y = Y y / cellAvg I Y / Nat.card I := by
    rw [← card_mul_cellWeight hY, mul_div_cancel_left₀ _ hc]
  have h2 : H⁻¹ * Real.log (Y y) - c = H⁻¹ * (Real.log (Y y) - c * H) := by field_simp
  rw [h1, h2, abs_mul, abs_of_pos (inv_pos.2 hH), mul_inv]
  ring

/-- The relative entropy of the energy-sampled cell is `∑ w log Y - log Ȳ`. -/
theorem toReal_klDiv_cellWeight [Nonempty I] {Y : I → ℝ} (h0 : ∀ y, 0 ≤ Y y) (hY : 0 < cellAvg I Y) :
    (klDiv (cellLaw (cellWeight Y)) (uniformCellLaw I)).toReal =
      (∑ y, cellWeight Y y * Real.log (Y y)) - Real.log (cellAvg I Y) := by
  obtain ⟨hw, hw1⟩ := cellWeight_nonneg_sum h0
  rw [toReal_klDiv_uniformCellLaw hw hw1, ← one_mul (Real.log (cellAvg I Y)), ← hw1, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [card_mul_cellWeight hY, ← mul_sub]
  rcases (h0 y).eq_or_lt with h | h
  · have hc : (Nat.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := I)).ne'
    have h1 : cellWeight Y y = 0 := by
      have := card_mul_cellWeight hY y
      rw [← h, zero_div, mul_eq_zero] at this
      exact this.resolve_left hc
    rw [h1, zero_mul, zero_mul]
  · rw [Real.log_div h.ne' hY.ne']

/-- The relative entropy per unit height is as close to `c` as the sampled log density, up to `|log Ȳ|/H`. -/
theorem abs_klDiv_div_sub_le [Nonempty I] {Y : I → ℝ} (h0 : ∀ y, 0 ≤ Y y) (hY : 0 < cellAvg I Y) {H : ℝ} (hH : 0 < H)
    (c : ℝ) : |(klDiv (cellLaw (cellWeight Y)) (uniformCellLaw I)).toReal / H - c| ≤
      (∑ y, cellWeight Y y * |H⁻¹ * Real.log (Y y) - c|) + |Real.log (cellAvg I Y)| / H := by
  obtain ⟨hw, hw1⟩ := cellWeight_nonneg_sum h0
  have e : (klDiv (cellLaw (cellWeight Y)) (uniformCellLaw I)).toReal / H - c =
      (∑ y, cellWeight Y y * (H⁻¹ * Real.log (Y y) - c)) - Real.log (cellAvg I Y) / H := by
    have h1 : ∑ y, cellWeight Y y * (H⁻¹ * Real.log (Y y) - c) = H⁻¹ * (∑ y, cellWeight Y y * Real.log (Y y)) - c := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [toReal_klDiv_cellWeight h0 hY, h1]
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)) ?_)
  · rw [abs_mul, abs_of_nonneg (hw y)]
  · rw [abs_div, abs_of_pos hH]

end ScalarMultifractal.Typical.Height
