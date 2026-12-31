module

public import IntermittentField.Inviscid.Uniqueness.Determination
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# A signed measure that is nonnegative on nonnegative bounded continuous functions is nonnegative

The positive part `g ⊔ 0` of a bounded continuous approximation of `1_E` in `L¹(|S|)` is again an
approximation, and `∫ (g ⊔ 0) dS ≥ 0`.
-/

public section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace IntermittentField

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem ivmeasA_abs_sub_max_le {a b : ℝ} (ha : 0 ≤ a) : |a - max b 0| ≤ |a - b| := by
  rcases le_total b 0 with h | h
  · rw [max_eq_right h, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left h]

theorem ivmeasA_nonneg_of_integral (S : SignedMeasure X)
    (h : ∀ g : X →ᵇ ℝ, 0 ≤ g → 0 ≤ ∫ᵛ x, g x ∂•S) {E : Set X} (hE : MeasurableSet E) : 0 ≤ S E := by
  have hfin := ivuniq_isFiniteMeasure_variation S
  have hint : MemLp (E.indicator fun _ ↦ (1 : ℝ)) 1 S.variation :=
    memLp_indicator_const 1 hE 1 (Or.inr (measure_ne_top _ _))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hg, -⟩ := hint.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
    (ENNReal.ofReal_pos.2 hε).ne'
  set g' : X →ᵇ ℝ := g ⊔ 0 with hg'
  have hpt (x : X) : ‖(E.indicator (fun _ ↦ (1 : ℝ)) - (g' : X → ℝ)) x‖ ≤
      ‖(E.indicator (fun _ ↦ (1 : ℝ)) - (g : X → ℝ)) x‖ := by
    simp only [Pi.sub_apply, hg', BoundedContinuousFunction.coe_sup, Pi.sup_apply,
      BoundedContinuousFunction.coe_zero, Pi.zero_apply, Real.norm_eq_abs]
    refine ivmeasA_abs_sub_max_le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have h1 := VectorMeasure.integral_indicator_const (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := S) (1 : ℝ) hE
  have h2 := VectorMeasure.integral_sub (μ := S) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (f := E.indicator fun _ ↦ (1 : ℝ)) (g := g') (memLp_one_iff_integrable.1 hint)
    (g'.integrable _)
  have h3 := VectorMeasure.enorm_integral_le_lintegral_enorm (μ := S)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := (E.indicator fun _ ↦ (1 : ℝ)) - (g' : X → ℝ))
  rw [h2, h1, ContinuousLinearMap.lsmul_apply, one_smul] at h3
  have hB : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact ContinuousLinearMap.opNorm_lsmul_le
  have hint' : MemLp (E.indicator (fun _ ↦ (1 : ℝ)) - (g' : X → ℝ)) 1 S.variation :=
    hint.sub (g'.memLp_top.mono_exponent (by simp) |>.mono_measure le_rfl)
  rw [← eLpNorm_one_eq_lintegral_enorm hint'.aestronglyMeasurable] at h3
  have h4 : ‖S E - ∫ᵛ x, g' x ∂•S‖ₑ ≤ ENNReal.ofReal ε :=
    h3.trans ((mul_le_mul' hB ((eLpNorm_mono hint'.aestronglyMeasurable hpt).trans hg)).trans_eq (one_mul _))
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le, Real.norm_eq_abs] at h4
  have := h g' (le_sup_right)
  linarith [(abs_le.1 h4).1]

end IntermittentField
