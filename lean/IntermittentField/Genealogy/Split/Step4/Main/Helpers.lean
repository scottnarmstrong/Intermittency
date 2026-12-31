module

public import IntermittentField.Genealogy.Split.Step4.Main.Ext
import IntermittentField.Genealogy.Split.Moment
import AnomalousScaling.FirstOrder.Decoupling.Upper

/-! # Two small facts for Step 4 of Lemma 9.2 (`06:84-88`)

A pair scale is at most `z` if the scales and the distance are at most `3^z`, and the second moment of a tuple
is at most the sum of the Frobenius second moments of its entries. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d k : ℕ}

theorem gnsplit_pairScale_le {m z na nb : ℤ} (hna : na ≤ z) (hnb : nb ≤ z) {x y : Vec d}
    (hxy : ‖x - y‖ ≤ (3 : ℝ) ^ z) : pairScale m x y na nb ≤ z := by
  refine (min_le_right _ _).trans (Int.ceil_le.2 ?_)
  have h3 : (1 : ℝ) < 3 := by norm_num
  rw [Real.logb_le_iff_le_rpow h3 (lt_max_of_lt_left (lt_max_of_lt_left (zpow_pos (by norm_num) _))),
    Real.rpow_intCast]
  exact max_le (max_le (zpow_le_zpow_right₀ h3.le hna) (zpow_le_zpow_right₀ h3.le hnb)) hxy

/-- The second moment of a tuple is at most the sum of the second moments of its entries. -/
theorem gnsplit_lintegral_norm_sq_le {Θ : Type*} [MeasurableSpace Θ] {ρ : Measure Θ} {Z : Θ → Fin k → Mat d}
    (hZ : AEMeasurable Z ρ) {c : Fin k → ℝ≥0∞}
    (h : ∀ i, ∫⁻ θ, ENNReal.ofReal (matInner (Z θ i) (Z θ i)) ∂ρ ≤ c i) :
    ∫⁻ θ, ENNReal.ofReal (‖Z θ‖ ^ 2) ∂ρ ≤ ∑ i, c i := by
  have hnn : ∀ θ i, 0 ≤ matInner (Z θ i) (Z θ i) := fun θ i ↦ by
    simp only [FirstOrder.dec_matInner_eq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hmeas : ∀ i, AEMeasurable (fun θ ↦ ENNReal.ofReal (matInner (Z θ i) (Z θ i))) ρ := fun i ↦ by
    have h1 : Measurable fun B : Fin k → Mat d ↦ matInner (B i) (B i) := by
      simp only [FirstOrder.dec_matInner_eq]; fun_prop
    exact h1.ennreal_ofReal.comp_aemeasurable hZ
  calc ∫⁻ θ, ENNReal.ofReal (‖Z θ‖ ^ 2) ∂ρ
      ≤ ∫⁻ θ, ∑ i, ENNReal.ofReal (matInner (Z θ i) (Z θ i)) ∂ρ := lintegral_mono fun θ ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn θ i]
        exact ENNReal.ofReal_le_ofReal (gnsplit_norm_sq_le _)
    _ = ∑ i, ∫⁻ θ, ENNReal.ofReal (matInner (Z θ i) (Z θ i)) ∂ρ := lintegral_finsetSum' _ fun i _ ↦ hmeas i
    _ ≤ ∑ i, c i := Finset.sum_le_sum fun i _ ↦ h i

end IntermittentField
