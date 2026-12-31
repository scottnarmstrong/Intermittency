module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Finite cell averages of nonnegative moments -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace IntermittentField

/-- A nonnegative cell average commutes with the shell integral. -/
theorem osc_lintegral_cellAvg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (I : Set (Fin d → ℤ)) [Fintype I] (f : I → Ω → ℝ)
    (hf : ∀ y, Measurable (f y)) (hf₀ : ∀ y ω, 0 ≤ f y ω) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω) ∂μ) =
      ENNReal.ofReal ((Nat.card I : ℝ)⁻¹) * ∑ y, ∫⁻ ω, ENNReal.ofReal (f y ω) ∂μ := by
  have hm (y : I) := (hf y).ennreal_ofReal
  simp only [cellAvg, finsum_eq_sum_of_fintype, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hf₀ y _)]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun y _ ↦ hm y),
    lintegral_finsetSum _ fun y _ ↦ hm y]

/-- Jensen's inequality for deterministic weights, integrated over the cells and the shells. -/
theorem osc_weighted_moment_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (I : Set (Fin d → ℤ)) [Fintype I] {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} {F : ι → I → Ω → ℝ} {U : I → Ω → ℝ} {q L K : ℝ}
    (hq : 1 ≤ q) (hw : ∀ i ∈ s, 0 ≤ w i) (hS : 0 < ∑ i ∈ s, w i)
    (hL : (∑ i ∈ s, w i) ≤ L) (hU : ∀ y ω, 0 ≤ U y ω)
    (hF : ∀ i ∈ s, ∀ y, Measurable (F i y)) (hF₀ : ∀ i ∈ s, ∀ y ω, 0 ≤ F i y ω)
    (hle : ∀ y ω, U y ω ≤ ∑ i ∈ s, w i * F i y ω)
    (hMoment : ∀ i ∈ s, (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ F i y ω ^ q) ∂μ) ≤
      ENNReal.ofReal K) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ U y ω ^ q) ∂μ) ≤ ENNReal.ofReal (L ^ q * K) := by
  let S := ∑ i ∈ s, w i
  let b (i : ι) := w i / S
  have hb₀ (i : ι) (hi : i ∈ s) : 0 ≤ b i := div_nonneg (hw i hi) hS.le
  have hb : ∑ i ∈ s, b i = 1 := by
    rw [show (∑ i ∈ s, b i) = S / S from (Finset.sum_div _ _ _).symm, div_self hS.ne']
  have hq₀ : 0 ≤ q := by linarith
  have hFq (i : ι) (hi : i ∈ s) (y : I) : Measurable (fun ω ↦ F i y ω ^ q) :=
    (Real.continuous_rpow_const hq₀).measurable.comp (hF i hi y)
  have hJ (y : I) (ω : Ω) : U y ω ^ q ≤ S ^ q * ∑ i ∈ s, b i * (F i y ω) ^ q := by
    have hh := Real.rpow_arith_mean_le_arith_mean_rpow s b (fun i ↦ F i y ω) hb₀ hb
      (fun i hi ↦ hF₀ i hi y ω) hq
    have hs : S * (∑ i ∈ s, b i * F i y ω) = ∑ i ∈ s, w i * F i y ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change S * (w i / S * F i y ω) = _
      rw [← mul_assoc, mul_comm S (w i / S), div_mul_cancel₀ _ hS.ne']
    have hnon : 0 ≤ ∑ i ∈ s, b i * F i y ω :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hb₀ i hi) (hF₀ i hi y ω)
    calc
      _ ≤ (S * (∑ i ∈ s, b i * F i y ω)) ^ q :=
        Real.rpow_le_rpow (hU y ω) (hs ▸ hle y ω) hq₀
      _ ≤ _ := by
        rw [Real.mul_rpow hS.le hnon]
        exact mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hS.le _)
  have hdistrib (ω : Ω) :
      (cellAvg I fun y ↦ S ^ q * ∑ i ∈ s, b i * (F i y ω) ^ q) =
        S ^ q * ∑ i ∈ s, b i * cellAvg I (fun y ↦ F i y ω ^ q) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, mul_div_assoc]
  have hlin (i : ι) (hi : i ∈ s) :
      Measurable (fun ω ↦ ENNReal.ofReal (cellAvg I fun y ↦ F i y ω ^ q)) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact ((Finset.measurable_sum _ fun y _ ↦ hFq i hi y).div_const _).ennreal_ofReal
  have hen (ω : Ω) :
      ENNReal.ofReal (S ^ q * ∑ i ∈ s, b i * cellAvg I (fun y ↦ F i y ω ^ q)) =
        ENNReal.ofReal (S ^ q) * ∑ i ∈ s, ENNReal.ofReal (b i) *
          ENNReal.ofReal (cellAvg I fun y ↦ F i y ω ^ q) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hS.le _), ENNReal.ofReal_sum_of_nonneg]
    · exact congrArg (ENNReal.ofReal (S ^ q) * ·)
        (Finset.sum_congr rfl fun i hi ↦ ENNReal.ofReal_mul (hb₀ i hi))
    · intro i hi
      apply mul_nonneg (hb₀ i hi)
      simp only [cellAvg, finsum_eq_sum_of_fintype]
      exact div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hF₀ i hi y ω) _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ S ^ q * ∑ i ∈ s, b i * (F i y ω) ^ q) ∂μ := by
      apply lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      simp only [cellAvg, finsum_eq_sum_of_fintype]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ hJ y ω) (Nat.cast_nonneg _)
    _ = ENNReal.ofReal (S ^ q) * ∑ i ∈ s, ENNReal.ofReal (b i) *
          (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ F i y ω ^ q) ∂μ) := by
      simp only [hdistrib, hen]
      let f (i : ι) (ω : Ω) := ENNReal.ofReal (b i) * ENNReal.ofReal (cellAvg I fun y ↦ F i y ω ^ q)
      have hf : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ measurable_const.mul (hlin i hi)
      change (∫⁻ ω, ENNReal.ofReal (S ^ q) * ∑ i ∈ s, f i ω ∂μ) = _
      rw [lintegral_const_mul _ (Finset.measurable_sum _ hf), lintegral_finsetSum _ hf]
      exact congrArg (ENNReal.ofReal (S ^ q) * ·)
        (Finset.sum_congr rfl fun i hi ↦ lintegral_const_mul _ (hlin i hi))
    _ ≤ ENNReal.ofReal (S ^ q) * (∑ i ∈ s, ENNReal.ofReal (b i)) * ENNReal.ofReal K := by
      rw [mul_assoc, Finset.sum_mul]
      exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i hi ↦ mul_le_mul' le_rfl (hMoment i hi))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg hb₀, hb, ENNReal.ofReal_one, mul_one,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hS.le.trans hL) _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hS.le hL hq₀)) le_rfl

end IntermittentField
