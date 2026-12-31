module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Integrating the per-shell estimates

The probability and integral estimates in AZ 13:285–287, from a bound on the weighted
moment of the sum of the root majorants.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Hölder on the measure with density `W / S`, as used in AZ 13:287. -/
theorem lintegral_oneShell_weight_mul_le
    {W Y : Ω → ℝ≥0∞} (hW : Measurable W) (hY : Measurable Y)
    {p : ℝ} (hp : 1 ≤ p) {S B : ℝ≥0∞} (hS : ∫⁻ ω, W ω ∂μ = S) (hSfin : S ≠ ∞)
    (h : ∫⁻ ω, W ω * Y ω ^ p ∂μ ≤ B ^ p * S) :
    ∫⁻ ω, W ω * Y ω ∂μ ≤ B * S := by
  let ν := μ.withDensity W
  have hνS : ν Set.univ = S := by
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hS]
  have hlin := lintegral_withDensity_eq_lintegral_mul μ hW hY
  simp only [Pi.mul_apply] at hlin
  rw [← hlin]
  change ∫⁻ ω, Y ω ∂ν ≤ _
  by_cases hS0 : S = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1 (hνS.trans hS0)
    simp only [hν0, lintegral_zero_measure, zero_le]
  let P := S⁻¹ • ν
  have hP : P Set.univ = 1 := by
    rw [Measure.smul_apply, smul_eq_mul, hνS, ENNReal.inv_mul_cancel hS0 hSfin]
  let : IsProbabilityMeasure P := ⟨hP⟩
  have hp0 := zero_lt_one.trans_le hp
  have hm : ∫⁻ ω, Y ω ^ p ∂P ≤ B ^ p := by
    dsimp only [P]
    have hlinp := lintegral_withDensity_eq_lintegral_mul μ hW (hY.pow_const p)
    simp only [Pi.mul_apply] at hlinp
    rw [lintegral_smul_measure, smul_eq_mul, hlinp]
    refine (mul_le_mul_right h S⁻¹).trans_eq ?_
    rw [mul_comm (B ^ p), ← mul_assoc, ENNReal.inv_mul_cancel hS0 hSfin, one_mul]
  have hb : eLpNorm Y (ENNReal.ofReal p) P ≤ B := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
      hY.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    simp only [enorm_eq_self]
    simpa only [one_div, ENNReal.rpow_rpow_inv hp0.ne'] using
      ENNReal.rpow_le_rpow hm (one_div_nonneg.mpr hp0.le)
  have he : ∫⁻ ω, Y ω ∂P ≤ B := by
    rw [← show eLpNorm Y 1 P = ∫⁻ ω, Y ω ∂P by
      simpa only [enorm_eq_self] using eLpNorm_one_eq_lintegral_enorm hY.aestronglyMeasurable]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.2 hp)).trans hb
  have hs : ν = S • P := by
    dsimp only [P]
    rw [smul_smul, ENNReal.mul_inv_cancel hS0 hSfin, one_smul]
  rw [hs, lintegral_smul_measure, smul_eq_mul, mul_comm B S]
  exact mul_le_mul_right he S

/-- The integral step of the per-shell reduction. `Y` is the weighted sum of the conditional
majorants, and `B` bounds its weighted (L^p) norm and the sum of the unweighted remainders. -/
theorem lintegral_oneShell_le_of_weighted_moment [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {ι : Type*} (s : Finset ι) {D c r : ι → Ω → ℝ≥0∞}
    (hc : ∀ i ∈ s, Measurable[mΩ] (c i)) (hr : ∀ i ∈ s, Measurable[mΩ] (r i))
    (hD : ∀ i ∈ s, D i ≤ᵐ[μ] fun ω ↦ c i ω + r i ω)
    {a : ℝ≥0∞} {A ρ : ι → ℝ≥0∞}
    (hcond : ∀ i ∈ s, @foCondNorm Ω mΩ G μ 4 (c i) ≤ᵐ[μ] fun _ ↦ A i)
    (hplain : ∀ i ∈ s, eLpNorm (r i) (ENNReal.ofReal 4) μ ≤ ρ i)
    {p : ℝ} (hp : 1 ≤ p) {S B : ℝ≥0∞} (hSfin : S ≠ ∞)
    {W Y : Ω → ℝ≥0∞} (hW : Measurable[mΩ] W) (hY : Measurable[mΩ] Y)
    (hS : ∫⁻ ω, W ω ∂μ = S)
    (hdom : (fun ω ↦ ∑ i ∈ s, a * @foCondNorm Ω mΩ G μ 4 (r i) ω) ≤ᵐ[μ] Y)
    (hYp : ∫⁻ ω, W ω * Y ω ^ p ∂μ ≤ B ^ p * S)
    (hA : ∑ i ∈ s, a * A i ≤ B) (hρ : ∑ i ∈ s, a * ρ i ≤ B) :
    ∫⁻ ω, (S + W ω) * ∑ i ∈ s, a * @foCondNorm Ω mΩ G μ 4 (D i) ω ∂μ ≤ 4 * B * S := by
  let R (ω : Ω) := ∑ i ∈ s, a * @foCondNorm Ω mΩ G μ 4 (r i) ω
  have hmR : Measurable[mΩ] R := s.measurable_fun_sum fun i _ ↦
    measurable_const.mul ((@measurable_foCondNorm Ω mΩ G μ 4 (r i)).mono hG le_rfl)
  have hR : ∫⁻ ω, R ω ∂μ ≤ B := by
    dsimp only [R]
    have hsum := @lintegral_finsetSum Ω _ mΩ μ s
      (fun i ω ↦ a * @foCondNorm Ω mΩ G μ 4 (r i) ω) (fun i _ ↦
        measurable_const.mul ((@measurable_foCondNorm Ω mΩ G μ 4 (r i)).mono hG le_rfl))
    rw [hsum]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hρ
    rw [lintegral_const_mul a ((@measurable_foCondNorm Ω mΩ G μ 4 (r i)).mono hG le_rfl)]
    exact mul_le_mul_right ((lintegral_foCondNorm_le (mΩ := mΩ) (μ := μ) hG (by norm_num) (hr i hi).aemeasurable).trans
      (hplain i hi)) a
  have hb : ∀ᵐ ω ∂μ, ∀ i ∈ s, @foCondNorm Ω mΩ G μ 4 (D i) ω ≤
      A i + @foCondNorm Ω mΩ G μ 4 (r i) ω := by
    refine (Filter.eventually_all_finset s).2 fun i hi ↦ ?_
    filter_upwards [foCondNorm_mono (G := G) (mΩ := mΩ) (μ := μ) (by norm_num : (0 : ℝ) ≤ 4) (hD i hi),
      foCondNorm_add_le (mΩ := mΩ) (μ := μ) hG (by norm_num : (1 : ℝ) ≤ 4) (hc i hi) (hr i hi), hcond i hi]
      with ω h₁ h₂ h₃
    exact h₁.trans (h₂.trans (add_le_add_left h₃ _))
  have hsplit (ω : Ω) : (S + W ω) * (B + R ω) =
      (B * S + B * W ω) + (S * R ω + W ω * R ω) := by
    simp only [mul_add, add_mul, mul_comm S B, mul_comm (W ω) B]
  calc
    _ ≤ ∫⁻ ω, (S + W ω) * (B + R ω) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hb] with ω hb
      refine mul_le_mul_right ((Finset.sum_le_sum fun i hi ↦ mul_le_mul_right (hb i hi) a).trans ?_) _
      simp only [mul_add, Finset.sum_add_distrib, R]
      exact add_le_add_left hA _
    _ = (∫⁻ _ : Ω, B * S ∂μ) + (∫⁻ ω, B * W ω ∂μ) +
          ((∫⁻ ω, S * R ω ∂μ) + ∫⁻ ω, W ω * R ω ∂μ) := by
      simp_rw [hsplit]
      have hmBW : Measurable[mΩ] (fun ω ↦ B * W ω) := measurable_const.mul hW
      have hmSR : Measurable[mΩ] (fun ω ↦ S * R ω) := measurable_const.mul hmR
      have hmBS : Measurable[mΩ] (fun _ : Ω ↦ B * S) := measurable_const
      have hmBSW : Measurable[mΩ] (fun ω ↦ B * S + B * W ω) := hmBS.add hmBW
      rw [@lintegral_add_left Ω mΩ μ _ hmBSW, @lintegral_add_left Ω mΩ μ _ hmBS,
        @lintegral_add_left Ω mΩ μ _ hmSR]
    _ ≤ 4 * B * S := by
      rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul B hW, hS,
        lintegral_const_mul S hmR]
      have hR' : ∫⁻ ω, W ω * R ω ∂μ ≤ B * S := by
        refine (lintegral_mono_ae ?_).trans (lintegral_oneShell_weight_mul_le (mΩ := mΩ) (μ := μ) hW hY hp hS hSfin hYp)
        exact hdom.mono fun ω hω ↦ mul_le_mul_right hω _
      calc
        _ ≤ (B * S + B * S) + (B * S + B * S) := by
          exact add_le_add_right (add_le_add ((mul_le_mul_right hR S).trans_eq (mul_comm S B)) hR') _
        _ = _ := by
          rw [show (4 : ℝ≥0∞) = 1 + 1 + (1 + 1) by norm_num,
            add_mul, add_mul, add_mul, one_mul, add_mul]

end AnomalousScaling.FirstOrder
