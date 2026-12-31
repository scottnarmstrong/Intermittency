module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The sum of patch energy moments from a bounded overlap estimate -/

public section

namespace SpontaneousStochasticity.Dirmean

open MeasureTheory
open scoped ENNReal

/-- An almost sure overlap estimate for squared energies controls the
sum of the local L² seminorms by the outer-cube L² seminorm. -/
theorem dirichlet_sum_patch_moment {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Finset ι) {D : ι → Ω → ℝ} {E : Ω → ℝ} {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hD : ∀ l ∈ T, AEMeasurable (D l) μ) (hE : eLpNorm' E 2 μ ≤ ENNReal.ofReal B)
    (hbound : ∀ᵐ ω ∂μ, (∑ l ∈ T, D l ω ^ (2 : ℕ)) ≤ K * E ω ^ (2 : ℕ)) :
    ∑ l ∈ T, (∫⁻ ω, (ENNReal.ofReal |D l ω|) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt ((T.card : ℝ) * K) * B) := by
  let L (l : ι) := ∫⁻ ω, (ENNReal.ofReal (D l ω ^ (2 : ℕ))) ∂μ
  let N := ∫⁻ ω, ENNReal.ofReal (E ω ^ (2 : ℕ)) ∂μ
  have he (x : ℝ) : ENNReal.ofReal |x| ^ (2 : ℝ) = ENNReal.ofReal (x ^ (2 : ℕ)) := by
    rw [show (2 : ℝ) = (2 : ℕ) from rfl, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hN : N ^ (1 / 2 : ℝ) = eLpNorm' E 2 μ := by
    simp only [N, eLpNorm'_eq_lintegral_enorm, Real.enorm_eq_ofReal_abs, he]
  have hN' : N ≤ ENNReal.ofReal (B ^ (2 : ℕ)) := by
    have hh := ENNReal.rpow_le_rpow (hN ▸ hE) (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      show (2 : ℝ) = (2 : ℕ) from rfl, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hB] at hh
  have hsum : ∑ l ∈ T, L l ≤ ENNReal.ofReal (K * B ^ 2) := by
    change (∑ l ∈ T, ∫⁻ ω, ENNReal.ofReal (D l ω ^ (2 : ℕ)) ∂μ) ≤ _
    have hm (l) (hl : l ∈ T) : AEMeasurable (fun ω => ENNReal.ofReal (D l ω ^ (2 : ℕ))) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable ((hD l hl).pow_const (2 : ℕ))
    rw [← lintegral_finsetSum' T hm]
    have h := lintegral_mono_ae (hbound.mono fun ω hω => ENNReal.ofReal_le_ofReal hω)
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ENNReal.ofReal_mul hK] at h
    exact h.trans ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le.trans
      (by rw [ENNReal.ofReal_mul hK]; exact mul_le_mul_right hN' _))
  have hLt (l) (hl : l ∈ T) : L l ≠ ⊤ :=
    ((Finset.single_le_sum (f := L) (fun _ _ => zero_le) hl).trans hsum).trans_lt
      ENNReal.ofReal_lt_top |>.ne
  let l₂ (l : ι) := (L l).toReal
  have hl₂ (l : ι) : 0 ≤ l₂ l := ENNReal.toReal_nonneg
  have hsum' : ∑ l ∈ T, l₂ l ≤ K * B ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
    rwa [ENNReal.toReal_sum hLt, ENNReal.toReal_ofReal (by positivity)] at h
  have hCS : (∑ l ∈ T, Real.sqrt (l₂ l)) ^ 2 ≤ (T.card : ℝ) * (K * B ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun l => Real.sqrt (l₂ l)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Real.sq_sqrt (hl₂ _), Finset.sum_const, nsmul_eq_mul] at h
    exact h.trans (by
      rw [mul_comm (∑ l ∈ T, l₂ l)]
      exact mul_le_mul_of_nonneg_left hsum' (Nat.cast_nonneg _))
  have hS : ∑ l ∈ T, Real.sqrt (l₂ l) ≤ Real.sqrt ((T.card : ℝ) * K) * B := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hCS.trans_eq (mul_assoc ..).symm
  have hL (l : ι) (hl : l ∈ T) :
      L l ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (l₂ l)) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (hl₂ l) (by norm_num),
      show ENNReal.ofReal (l₂ l) = L l from ENNReal.ofReal_toReal (hLt l hl)]
  calc
    _ = ∑ l ∈ T, ENNReal.ofReal (Real.sqrt (l₂ l)) := by
      apply Finset.sum_congr rfl
      intro l hl
      simp only [he]
      exact hL l hl
    _ = ENNReal.ofReal (∑ l ∈ T, Real.sqrt (l₂ l)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hS

end SpontaneousStochasticity.Dirmean
