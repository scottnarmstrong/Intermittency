module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Prelim.Count.ExcessMoment
import Mathlib.Basic.Real.ENatENNReal

/-!
# The boundary minimal scale has an exponential moment

AZ sections/10-block.tex:133–139 uses the tail in ABK (1.16) at order
`1024p`. The tail is first shifted past its fixed threshold.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Block

/-- A minimal-scale variable with the ABK (1.16) tail, at rate at least `2 * q * b`, has a uniform
`L^q` bound for `exp (b * X)`. The finite scale is recovered almost surely from its extended-natural
carrier. -/
theorem blk_minimal_scale_exp_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ∞} (hX : Measurable X)
    {A B b q r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 < b) (hq : 1 ≤ q)
    (hr : 2 * q * b ≤ r)
    (htail : ∀ N : ℕ, μ {ω | (N : ℕ∞) ≤ X ω} ≤
      ENNReal.ofReal (A * Real.exp (-(r * ((N : ℝ) - B))))) :
    (∀ᵐ ω ∂μ, X ω ≠ ⊤) ∧
      eLpNorm (fun ω ↦ Real.exp (b * (X ω).toNat)) (ENNReal.ofReal q) μ
        ≤ ENNReal.ofReal (Real.exp (b * (B + 1)) * (1 + A)) := by
  let τ : ℝ := (2 * q * b)⁻¹
  let Z : Ω → ℝ≥0∞ := fun ω ↦ (X ω : ℝ≥0∞)
  let Y : Ω → ℝ≥0∞ := fun ω ↦ Z ω - ENNReal.ofReal (B + 1)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hτ : 0 < τ := inv_pos.2 (by positivity)
  have hZm : Measurable Z := (measurable_of_countable ENat.toENNReal).comp hX
  have hYm : Measurable Y := hZm.sub_const _
  have hYtail (t : ℝ) (ht : 0 ≤ t) :
      μ {ω | ENNReal.ofReal t < Y ω} ≤ ENNReal.ofReal (A * Real.exp (-t / τ)) := by
    let N := ⌊t + B + 1⌋₊
    have hN0 : (N : ℝ) ≤ t + B + 1 := Nat.floor_le (by positivity)
    have hN1 : t ≤ N - B := by
      have h := Nat.lt_floor_add_one (t + B + 1)
      linarith only [h]
    refine (measure_mono fun ω hω ↦ ?_).trans ((htail N).trans ?_)
    · change ENNReal.ofReal t < Z ω - ENNReal.ofReal (B + 1) at hω
      have h := (lt_tsub_iff_right.mp hω).le
      rw [← ENNReal.ofReal_add ht (by positivity)] at h
      change (N : ℕ∞) ≤ X ω
      rw [← ENat.toENNReal_le, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_le_ofReal (by linarith only [hN0])).trans h
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
      have hr0 : 0 ≤ r := (by positivity : 0 ≤ 2 * q * b).trans hr
      have h := mul_le_mul hr hN1 ht hr0
      dsimp only [τ]
      rw [div_inv_eq_mul]
      linarith only [h]
  obtain ⟨hYfin, hmoment⟩ := pre_count_exponential_moment hYm hA hτ hYtail
  have hXfin : ∀ᵐ ω ∂μ, X ω ≠ ⊤ := by
    filter_upwards [hYfin] with ω hω
    intro hx
    apply hω
    simp [Y, Z, hx]
  have hqτ : q * b ≤ (2 * τ)⁻¹ := by
    dsimp only [τ]
    rw [show 2 * (2 * q * b)⁻¹ = (q * b)⁻¹ by field_simp, inv_inv]
  obtain ⟨hint, hmoment_bound⟩ := hmoment (q * b) (by positivity) hqτ
  have hconst : 2 * A * (q * b) * τ = A := by
    dsimp only [τ]
    field_simp
  rw [hconst] at hmoment_bound
  set F : Ω → ℝ := fun ω ↦ Real.exp (b * (X ω).toNat) with hF
  have hFm : Measurable F :=
    ((measurable_of_countable (fun n : ℕ∞ ↦ (n.toNat : ℝ))).comp hX |>.const_mul _).exp
  have hpt : ∀ᵐ ω ∂μ, F ω ^ q ≤
      Real.exp (q * (b * (B + 1))) * Real.exp (q * b * (Y ω).toReal) := by
    filter_upwards [hXfin] with ω hx
    have hZ : (Z ω).toReal = ((X ω).toNat : ℝ) := by
      dsimp only [Z]
      simpa only [ENat.toENNReal_coe, ENNReal.toReal_natCast] using
        congrArg (fun n : ℕ∞ ↦ (n : ℝ≥0∞).toReal) (ENat.natCast_toNat hx).symm
    have hZY : (Z ω).toReal ≤ B + 1 + (Y ω).toReal := by
      dsimp only [Y]
      have hYeq : (Z ω - ENNReal.ofReal (B + 1)).toReal =
          max ((Z ω).toReal - (B + 1)) 0 := by
        have hZfin : Z ω ≠ ⊤ := ENat.toENNReal_ne_top.2 hx
        conv_lhs => rw [← ENNReal.ofReal_toReal hZfin, ← ENNReal.ofReal_sub _ (by positivity),
          ENNReal.toReal_ofReal']
      rw [hYeq]
      linarith only [le_max_left ((Z ω).toReal - (B + 1)) 0]
    rw [hF, ← Real.exp_mul, ← Real.exp_add, ← hZ]
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul_of_nonneg_left hZY (show 0 ≤ q * b by positivity)
    linarith only [h, show q * b * (B + 1 + (Y ω).toReal) =
      q * (b * (B + 1)) + q * b * (Y ω).toReal by ring,
      show b * (Z ω).toReal * q = q * b * (Z ω).toReal by ring]
  refine ⟨hXfin, ?_⟩
  have hp := ENNReal.ofReal_pos.2 hq0
  have hpos ω : 0 ≤ F ω := Real.exp_nonneg _
  have hIq : ∫⁻ ω, ENNReal.ofReal (F ω) ^ q ∂μ ≤
      ENNReal.ofReal ((Real.exp (b * (B + 1)) * (1 + A)) ^ q) := by
    refine (lintegral_mono_ae (g := fun ω ↦ ENNReal.ofReal
      (Real.exp (q * (b * (B + 1))) * Real.exp (q * b * (Y ω).toReal)))
      (hpt.mono fun ω h ↦ ?_)).trans ?_
    · rw [ENNReal.ofReal_rpow_of_nonneg (hpos ω) hq0.le]
      exact ENNReal.ofReal_le_ofReal h
    have hnon : ∀ᵐ ω ∂μ, 0 ≤
      Real.exp (q * (b * (B + 1))) * Real.exp (q * b * (Y ω).toReal) :=
      Filter.Eventually.of_forall fun _ ↦ by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) hnon, integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hmoment_bound
      (Real.exp_nonneg _)).trans ?_)
    rw [Real.mul_rpow (Real.exp_nonneg _) (by positivity), ← Real.exp_mul, mul_comm q]
    gcongr
    exact (Real.rpow_one (1 + A)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hA) hq)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp.ne' ENNReal.ofReal_ne_top
    hFm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  simp only [Real.enorm_of_nonneg (hpos _)]
  refine (ENNReal.rpow_le_rpow hIq (by positivity)).trans_eq ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end AnomalousScaling.Block
