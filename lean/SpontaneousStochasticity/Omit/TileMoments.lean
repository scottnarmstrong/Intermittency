module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Moments of a spatial average of squared tile bounds -/

public section

namespace SpontaneousStochasticity.Omit

open MeasureTheory
open scoped ENNReal

/-- A deterministic probability average over tiles preserves any common
order-p bound, for p at least two, after taking the square root of the
average of squares. -/
theorem omission_finite_square_mean_moment {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (T : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hs : ∑ i ∈ T, w i = 1)
    (D : ι → Ω → ℝ) {p B : ℝ} (hp : 2 ≤ p) (hB : 0 ≤ B)
    (hD : ∀ i ∈ T, AEStronglyMeasurable (D i) μ)
    (hDn : ∀ i ∈ T, eLpNorm (D i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) :
    let E := fun ω => Real.sqrt (∑ i ∈ T, w i * (D i ω) ^ 2)
    MemLp E (ENNReal.ofReal p) μ ∧ eLpNorm E (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B := by
  intro E
  let Z := fun ω => ∑ i ∈ T, w i * (D i ω) ^ 2
  have hZnn (ω : Ω) : 0 ≤ Z ω :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hzsum : Z = ∑ i ∈ T, (fun ω => w i * D i ω ^ 2) := by
    funext ω
    rw [Finset.sum_apply]
  have hZ : AEStronglyMeasurable Z μ := by
    rw [hzsum]
    exact Finset.aestronglyMeasurable_sum T fun i hi => ((hD i hi).pow 2).const_mul (w i)
  have hE : AEStronglyMeasurable E μ := Real.continuous_sqrt.comp_aestronglyMeasurable hZ
  let q := ENNReal.ofReal (p / 2)
  have hq : 1 ≤ q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hqp : q * ENNReal.ofReal 2 = ENNReal.ofReal p := by
    change ENNReal.ofReal (p / 2) * ENNReal.ofReal 2 = _
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hi (i : ι) (hi : i ∈ T) :
      eLpNorm (fun ω => w i * (D i ω) ^ 2) q μ ≤ ENNReal.ofReal (w i * B ^ 2) := by
    change eLpNorm (w i • fun ω => D i ω ^ 2) q μ ≤ _
    have H := eLpNorm_norm_rpow (p := q) (D i) (hD i hi) (by norm_num : (0 : ℝ) < 2)
    rw [hqp] at H
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ENNReal.rpow_ofNat] at H
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (hw i hi), H,
      ENNReal.ofReal_mul (hw i hi), ENNReal.ofReal_pow hB]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (hDn i hi) 2)
  have hsum : eLpNorm Z q μ ≤ ENNReal.ofReal (B ^ 2) := by
    have H := eLpNorm_sum_le (μ := μ) (p := q) (f := fun i ω => w i * D i ω ^ 2) (s := T) hq
    have h' : (∑ i ∈ T, ENNReal.ofReal (w i * B ^ 2)) = ENNReal.ofReal (B ^ 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ hi => mul_nonneg (hw _ hi) (sq_nonneg _)),
        ← Finset.sum_mul, hs, one_mul]
    rw [hzsum]
    exact H.trans ((Finset.sum_le_sum hi).trans_eq h')
  have hpow := eLpNorm_norm_rpow (p := q) E hE (by norm_num : (0 : ℝ) < 2)
  have he (ω : Ω) : ‖E ω‖ ^ (2 : ℝ) = Z ω := by
    rw [Real.rpow_two, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (hZnn ω)
  rw [hqp] at hpow
  simp_rw [he] at hpow
  rw [hpow, ENNReal.ofReal_pow hB, ← ENNReal.rpow_ofNat] at hsum
  have hnorm := ENNReal.rpow_le_rpow hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at hnorm
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, hnorm⟩

end SpontaneousStochasticity.Omit
