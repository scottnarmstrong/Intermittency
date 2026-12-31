module

public import IntermittentField.Zero.Dissipation.Sandwich
import IntermittentField.Corollaries.DissPair.Count

/-! # The pair ratio of a measure between two averages of products of cell densities (09:10)

For a finite measure `ρ` with null faces of the children `Q_a` of `P = x + □_n`, and
`X_a = ρ(Q_a) / |Q_a|`, the ratio `(ρ ⊗ ρ)(A(P)) / |A(P)|` is at least `∑_{A^-} X_a X_{a'} / |A^+|`
and at most `∑_{A^+} X_a X_{a'} / |A^-|` (counting boxes).
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem zdiss_pair_bounds (x : Vec d) {n n' : ℤ} (hn : n' ≤ n) (ρ : Measure (Vec d))
    [IsFiniteMeasure ρ] (hfr : ∀ a ∈ dpairIdx d n n', ρ (frontier (dpairQ x n' a)) = 0)
    (hL : 0 < (dpairLow d n n').card) :
    (∑ p ∈ dpairLow d n n', (ρ (dpairQ x n' p.1)).toReal / ((3 : ℝ) ^ n') ^ d *
        ((ρ (dpairQ x n' p.2)).toReal / ((3 : ℝ) ^ n') ^ d)) / (dpairHigh d n n').card ≤
        ((ρ.prod ρ) (dpairA x n)).toReal / (volume (dpairA x n)).toReal ∧
      ((ρ.prod ρ) (dpairA x n)).toReal / (volume (dpairA x n)).toReal ≤
        (∑ p ∈ dpairHigh d n n', (ρ (dpairQ x n' p.1)).toReal / ((3 : ℝ) ^ n') ^ d *
          ((ρ (dpairQ x n' p.2)).toReal / ((3 : ℝ) ^ n') ^ d)) / (dpairLow d n n').card := by
  obtain ⟨hs1, hs2⟩ := zdiss_sandwich_measure x hn ρ hfr
  have hvol := dpair_volume_bounds x hn
  have hv : (0 : ℝ) < ((3 : ℝ) ^ n') ^ d := by positivity
  have hw : 0 < ((3 : ℝ) ^ n') ^ d * ((3 : ℝ) ^ n') ^ d := by positivity
  have hfin : ∀ S : Finset ((Fin d → ℤ) × (Fin d → ℤ)),
      (∑ p ∈ S, ρ (dpairQ x n' p.1) * ρ (dpairQ x n' p.2)) ≠ ⊤ := fun S ↦
    (ENNReal.sum_lt_top.2 fun p _ ↦ ENNReal.mul_lt_top (measure_lt_top ρ _)
      (measure_lt_top ρ _)).ne
  have hAfin : (ρ.prod ρ) (dpairA x n) ≠ ⊤ := measure_ne_top _ _
  have h1 := ENNReal.toReal_mono hAfin hs1
  have h2 := ENNReal.toReal_mono (hfin _) hs2
  rw [ENNReal.toReal_sum (fun p _ ↦ ENNReal.mul_ne_top (measure_ne_top ρ _) (measure_ne_top ρ _))]
    at h1 h2
  simp only [ENNReal.toReal_mul] at h1 h2
  have e : ∀ S : Finset ((Fin d → ℤ) × (Fin d → ℤ)),
      ∑ p ∈ S, (ρ (dpairQ x n' p.1)).toReal * (ρ (dpairQ x n' p.2)).toReal =
        (((3 : ℝ) ^ n') ^ d * ((3 : ℝ) ^ n') ^ d) *
          ∑ p ∈ S, (ρ (dpairQ x n' p.1)).toReal / ((3 : ℝ) ^ n') ^ d *
            ((ρ (dpairQ x n' p.2)).toReal / ((3 : ℝ) ^ n') ^ d) := fun S ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    field_simp
  rw [e] at h1 h2
  set SL := ∑ p ∈ dpairLow d n n', (ρ (dpairQ x n' p.1)).toReal / ((3 : ℝ) ^ n') ^ d *
        ((ρ (dpairQ x n' p.2)).toReal / ((3 : ℝ) ^ n') ^ d) with hSL
  set SH := ∑ p ∈ dpairHigh d n n', (ρ (dpairQ x n' p.1)).toReal / ((3 : ℝ) ^ n') ^ d *
        ((ρ (dpairQ x n' p.2)).toReal / ((3 : ℝ) ^ n') ^ d) with hSH
  have hSL0 : 0 ≤ SL := Finset.sum_nonneg fun p _ ↦ mul_nonneg (div_nonneg ENNReal.toReal_nonneg hv.le)
    (div_nonneg ENNReal.toReal_nonneg hv.le)
  have hSH0 : 0 ≤ SH := Finset.sum_nonneg fun p _ ↦ mul_nonneg (div_nonneg ENNReal.toReal_nonneg hv.le)
    (div_nonneg ENNReal.toReal_nonneg hv.le)
  have hLH : (dpairLow d n n').card ≤ (dpairHigh d n n').card :=
    Finset.card_le_card (dpairLow_subset_high n n')
  have hLr : (0 : ℝ) < (dpairLow d n n').card := by exact_mod_cast hL
  have hHr : (0 : ℝ) < (dpairHigh d n n').card := lt_of_lt_of_le hLr (by exact_mod_cast hLH)
  have hVA : 0 < (volume (dpairA x n)).toReal := lt_of_lt_of_le (by positivity) hvol.1
  constructor
  · rw [div_le_div_iff₀ hHr hVA]
    nlinarith [mul_le_mul_of_nonneg_left hvol.2 hSL0]
  · rw [div_le_div_iff₀ hVA hLr]
    nlinarith [mul_le_mul_of_nonneg_left hvol.1 hSH0]

end IntermittentField
