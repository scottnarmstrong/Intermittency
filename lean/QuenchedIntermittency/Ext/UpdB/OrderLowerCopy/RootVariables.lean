module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.TiltedCopy

/-! # The root variables of the copy

Section 11, Step 6g (`12-order.tex:382`). If the root variables `Ξ_1, Ξ_2, Ξ_3` of the window satisfy
`E[Ξ_i² | 𝒢] ≤ 8`, then their sum `Σ` at the copy `ω` satisfies `P_K[Σ > 100 | ω'] ≤ 72/100²`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerCopy

/-- **The root variables** (`12-order.tex:382`): `P_K[Σ > 100 | ω'] ≤ 72/100²`, tested on the events of
`ω'`, for the sum `Σ` of three variables with `E[Ξ_i² | 𝒢] ≤ 8`. -/
theorem tiltCopyLaw_rootSum_gt_le {d : ℕ} [NeZero d] (M : ABKModel d) (cstar : ℝ) (r : ℕ) (x₀ : Vec d)
    {I : Finset ℤ} (K : ℝ) (Q : Set (Vec d)) {l : ℤ} (hI : ∀ k ∈ I, l < k)
    [IsProbabilityMeasure (shellTilt M cstar r x₀ I K)]
    {Ξ : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞} (hΞ : ∀ i, AEMeasurable (Ξ i) M.P.toMeasure)
    (h8 : ∀ i, ∀ᵐ ω ∂completedLaw M,
      condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) (fun η ↦ Ξ i η ^ (2 : ℝ)) ω ≤ 8)
    {E : Set (ℤ → ShellField d)} (hE : MeasurableSet E) :
    tiltCopyLaw M cstar r x₀ I K l Q ({q | 100 < ∑ i, Ξ i q.2} ∩ Prod.fst ⁻¹' E) ≤
      ENNReal.ofReal (72 / 100 ^ 2) * shellTilt M cstar r x₀ I K E := by
  set μ := tiltCopyLaw M cstar r x₀ I K l Q with hμ
  have hΞm (i : Fin 3) : AEMeasurable (fun q : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ Ξ i q.2) μ := by
    have h1 : μ ≪ exjLaw M l Q := tiltCopyLaw_absolutelyContinuous M cstar r x₀ K Q
    have h2 := hΞ i
    rw [← exjLaw_map_snd M l Q] at h2
    exact (h2.comp_measurable measurable_snd).mono_ac h1
  have h1 : ∫⁻ q in Prod.fst ⁻¹' E, (∑ i, Ξ i q.2) ^ (2 : ℝ) ∂μ ≤ 72 * shellTilt M cstar r x₀ I K E := by
    calc _ ≤ ∫⁻ q in Prod.fst ⁻¹' E, 3 * ∑ i, Ξ i q.2 ^ (2 : ℝ) ∂μ := by
          refine lintegral_mono fun q ↦ ?_
          have h := ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i ↦ Ξ i q.2)
            (one_le_two (α := ℝ))
          norm_num at h ⊢
          exact h
      _ = 3 * ∑ i, ∫⁻ q in Prod.fst ⁻¹' E, Ξ i q.2 ^ (2 : ℝ) ∂μ := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum' _ fun i _ ↦
            ((hΞm i).pow_const _).restrict]
      _ ≤ 3 * ∑ _i : Fin 3, 8 * shellTilt M cstar r x₀ I K E := by
          refine mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
          exact tiltCopyLaw_setLIntegral_le M cstar r x₀ K Q hI ((hΞ i).pow_const _) (h8 i) hE
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ← mul_assoc]
          norm_num
  have h2 := meas_ge_le_lintegral_div (μ := μ.restrict (Prod.fst ⁻¹' E))
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hΞm i).restrict).pow_const (2 : ℝ))
    (ε := 100 ^ (2 : ℝ)) (by norm_num) (by norm_num)
  calc μ ({q | 100 < ∑ i, Ξ i q.2} ∩ Prod.fst ⁻¹' E)
      = μ.restrict (Prod.fst ⁻¹' E) {q | 100 < ∑ i, Ξ i q.2} :=
        (Measure.restrict_apply' (measurable_fst hE)).symm
    _ ≤ _ := measure_mono fun q hq ↦ ENNReal.rpow_le_rpow (le_of_lt hq) zero_le_two
    _ ≤ _ := h2
    _ ≤ 72 * shellTilt M cstar r x₀ I K E / 100 ^ (2 : ℝ) := ENNReal.div_le_div_right h1 _
    _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
        norm_num

end QuenchedIntermittency.OrderLowerCopy
