module

public import AZCondensed.Frozen.Defs.blockLength
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import AZCondensed.Maximal.Basic.OrderRange
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The restriction witness and its moment

The witness uses the parent regularity variable and the local error sum.
The product moment only uses Hölder and the two auxiliary moments. -/

public section

open MeasureTheory
open scoped ENNReal

namespace AZCondensed.Maximal

/-- The common restriction witness of the proof of Lemma 6.2, with the parent regularity variable
`D` and the error sum `X`. -/
@[expose] noncomputable def restrictionWitness {Ω : Type*} (C γ q : ℝ) (j i : ℤ)
    (D X : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D ω *
    (1 + X ω / Real.sqrt (q * γ))

private theorem root_moment_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (k : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, (k * f ω) ^ p ∂μ) ^ (1 / p) = k * (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul'' _ (hf.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, show p * (1 / p) = 1 by field_simp, ENNReal.rpow_one]

private theorem restriction_witness_moment_bound (C₀ C₁ : ℝ) (hC₀ : 1 ≤ C₀) (hC₁ : 0 < C₁) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ (γ q : ℝ), 0 < γ → 1 ≤ q → ∀ (j i : ℤ), i ≤ j →
      ∀ (D X : Ω → ℝ), AEMeasurable D μ → AEMeasurable X μ →
      (∀ᵐ ω ∂μ, 1 ≤ D ω) → (∀ᵐ ω ∂μ, 0 ≤ X ω) →
      (∫⁻ ω, ENNReal.ofReal (D ω) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ≤ 2 →
      (∫⁻ ω, ENNReal.ofReal (X ω) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ≤
        ENNReal.ofReal (C₁ * Real.sqrt (q * γ)) →
      (∫⁻ ω, ENNReal.ofReal (restrictionWitness C₀ γ q j i D X ω) ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) := by
  let C := 2 * C₀ * (1 + C₁)
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ γ q hγ hq j i hij D X hDm hXm hD hX hDmomt hXmomt
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  let k := C₀ * (3 : ℝ) ^ (C₀ * Real.sqrt γ * ((j : ℝ) - i))
  let s := Real.sqrt (q * γ)
  let d := fun ω ↦ ENNReal.ofReal (D ω)
  let x := fun ω ↦ ENNReal.ofReal (X ω)
  let z := fun ω ↦ (1 : ℝ≥0∞) + (ENNReal.ofReal s)⁻¹ * x ω
  have hd : AEMeasurable d μ := hDm.ennreal_ofReal
  have hx : AEMeasurable x μ := hXm.ennreal_ofReal
  have hz : AEMeasurable z μ := aemeasurable_const.add (aemeasurable_const.mul hx)
  have hs : 0 < s := by dsimp [s]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hZ : (∫⁻ ω, z ω ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ≤ ENNReal.ofReal (1 + C₁) := by
    have hm := ENNReal.lintegral_Lp_add_le (μ := μ) (f := fun _ ↦ 1)
      aemeasurable_const (aemeasurable_const.mul hx : AEMeasurable (fun ω ↦ (ENNReal.ofReal s)⁻¹ * x ω) μ)
      (show 1 ≤ 2 * q by linarith)
    calc
      _ ≤ (∫⁻ _ : Ω, (1 : ℝ≥0∞) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) +
          (∫⁻ ω, ((ENNReal.ofReal s)⁻¹ * x ω) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) := hm
      _ = 1 + (ENNReal.ofReal s)⁻¹ * (∫⁻ ω, x ω ^ (2 * q) ∂μ) ^ (1 / (2 * q)) := by
        rw [root_moment_const_mul hx _ (by positivity)]
        simp
      _ ≤ 1 + (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (C₁ * s) := by gcongr
      _ = ENNReal.ofReal (1 + C₁) := by
        rw [ENNReal.ofReal_mul hC₁.le, mul_left_comm, ENNReal.inv_mul_cancel
          (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top, mul_one,
          ENNReal.ofReal_add zero_le_one hC₁.le, ENNReal.ofReal_one]
  have hW : (fun ω ↦ ENNReal.ofReal (restrictionWitness C₀ γ q j i D X ω) ^ q) =ᵐ[μ]
      fun ω ↦ (ENNReal.ofReal k * (d ω * z ω)) ^ q := by
    filter_upwards [hD, hX] with ω hDω hXω
    dsimp only [restrictionWitness, k, d, z, x, s]
    rw [ENNReal.ofReal_mul (mul_nonneg hk (by linarith)), ENNReal.ofReal_mul hk,
      ENNReal.ofReal_add zero_le_one (div_nonneg hXω hs.le), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos hs, div_eq_mul_inv, mul_comm (ENNReal.ofReal (X ω)), mul_assoc]
  have hprod := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr (p := q) (q := 2 * q) (r := 2 * q)
    hqpos (by linarith) (by field_simp; ring) μ hd hz
  have hcoef : C₀ ≤ C := by
    dsimp only [C]
    nlinarith only [hC₀, hC₁, mul_nonneg hC₀pos.le hC₁.le]
  have hgap : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
  calc
    _ = ENNReal.ofReal k * (∫⁻ ω, (d ω * z ω) ^ q ∂μ) ^ (1 / q) := by
      rw [lintegral_congr_ae hW]
      exact root_moment_const_mul (show AEMeasurable (fun ω ↦ d ω * z ω) μ from hd.mul hz) _ hqpos
    _ ≤ ENNReal.ofReal k * ((∫⁻ ω, d ω ^ (2 * q) ∂μ) ^ (1 / (2 * q)) *
        (∫⁻ ω, z ω ^ (2 * q) ∂μ) ^ (1 / (2 * q))) := by
      gcongr
      exact hprod
    _ ≤ ENNReal.ofReal k * (2 * ENNReal.ofReal (1 + C₁)) := by
      gcongr
    _ = ENNReal.ofReal (C * (3 : ℝ) ^ (C₀ * Real.sqrt γ * ((j : ℝ) - i))) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ← ENNReal.ofReal_mul hk]
      congr 1
      dsimp [k, C]
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg γ)) hgap


/-- The factor in the common witness simultaneously absorbs the slope,
the forcing error, and the sum of scale decay and error in the budget. -/
theorem restrictionWitness_bounds {Ω : Type*} [MeasurableSpace Ω] {C γ q : ℝ}
    (hC : 1 ≤ C) (hγ : 0 < γ) (hq : 1 ≤ q) {i j : ℤ} (hij : i ≤ j)
    {D X : Ω → ℝ} (hD : Measurable D) (hX : Measurable X)
    {μ : Measure Ω} (hD₁ : ∀ᵐ ω ∂μ, 1 ≤ D ω) (hX₀ : ∀ᵐ ω ∂μ, 0 ≤ X ω) :
    let E := restrictionWitness C γ q j i D X
    let s := Real.sqrt (q * γ)
    let r := (3 : ℝ) ^ (-((j : ℝ) - i) / 4)
    Measurable E ∧
      ∀ᵐ ω ∂μ, 1 ≤ E ω ∧
        let B := C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D ω
        B * X ω ≤ s * E ω ∧ B ≤ E ω ∧ B * (r + X ω) ≤ (r + s) * E ω := by
  intro E s r
  have hs : 0 < s := by dsimp [s]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  refine ⟨?_, ?_⟩
  · exact (measurable_const.mul hD).mul (measurable_const.add (hX.div_const _))
  · filter_upwards [hD₁, hX₀] with ω hDω hXω
    let B := C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D ω
    have hexp : 0 ≤ C * Real.sqrt γ * ((j : ℝ) - i) :=
      mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        (sub_nonneg.mpr (by exact_mod_cast hij))
    have hB : 1 ≤ B :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow (by norm_num) hexp)) hDω
    have hE : E ω = B * (1 + X ω / s) := rfl
    have hBE : B ≤ E ω := by
      rw [hE]
      exact le_mul_of_one_le_right (by linarith) (by linarith [div_nonneg hXω hs.le])
    have hBX : B * X ω ≤ s * E ω := by
      rw [hE]
      calc
        _ ≤ B * (s + X ω) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = _ := by field_simp [hs.ne']
    refine ⟨hB.trans hBE, hBX, hBE, ?_⟩
    rw [mul_add, add_mul, mul_comm B r]
    exact add_le_add (mul_le_mul_of_nonneg_left hBE hr) hBX


/-- Lemma 6.2 (moment). The common restriction witness has the claimed auxiliary moment, using the
parent regularity moment and the `2q` moment of the local error sum. -/
theorem restriction_witness_moment_of_inputs (C₀ C₁ Creg : ℝ)
    (hC₀ : 1 ≤ C₀) (hC₁ : 0 < C₁) (hCreg : 0 < Creg) :
    ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
      ∃ γ₀ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {p : ℝ}, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ {q : ℝ}, 1 ≤ q → q ≤ A * p → ∀ {j i : ℤ}, i ≤ j →
      ∀ (D X : Ω → ℝ), AEMeasurable D μ → AEMeasurable X μ →
      (∀ᵐ ω ∂μ, 1 ≤ D ω) → (∀ᵐ ω ∂μ, 0 ≤ X ω) →
      (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (Creg * Real.sqrt γ)) ∂μ) ≤ 2 →
      (∫⁻ ω, ENNReal.ofReal (X ω) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ≤
        ENNReal.ofReal (C₁ * Real.sqrt (q * γ)) →
      (∫⁻ ω, ENNReal.ofReal (restrictionWitness C₀ γ q j i D X ω) ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) := by
  obtain ⟨C, hC, hbound⟩ := restriction_witness_moment_bound C₀ C₁ hC₀ hC₁
  refine ⟨C, hC, ?_⟩
  intro A hA
  let L : ℝ := 2 * A * Creg
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min (1 / 4) ((3 : ℝ) ^ (-(4 / 3) * L ^ 2)), by positivity, ?_⟩
  intro Ω _ μ _ γ hγ hγmax p hp hpr q hq hqr j i hij D X hDm hXm hD hX hDmomt hXmomt
  have hγ₁ : γ ≤ 1 / 4 := hγmax.trans (min_le_left _ _)
  have hlog : Real.logb 3 γ ≤ -(4 / 3) * L ^ 2 :=
    (Real.logb_le_iff_le_rpow (by norm_num) hγ).2 (hγmax.trans (min_le_right _ _))
  have hh : L ^ 2 ≤ (blockLength γ : ℝ) := by
    refine le_trans ?_ (Int.le_ceil _)
    rw [abs_of_nonpos (by linarith [sq_nonneg L] : Real.logb 3 γ ≤ 0)]
    linarith
  have hpow : (blockLength γ : ℝ) ^ (-1 / 2 : ℝ) ≤ L⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by linarith [sq_nonneg L]),
      ← Real.sqrt_eq_rpow]
    exact inv_anti₀ hL (by rwa [Real.le_sqrt hL.le (by linarith [sq_nonneg L])])
  have hps := (order_range_bounds hγ hγ₁ hp hpr).1.trans hpow
  have hqC : 2 * q ≤ 1 / (Creg * Real.sqrt γ) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2 * (A * p) * (Creg * Real.sqrt γ) := by gcongr
      _ = L * (p * Real.sqrt γ) := by dsimp only [L]; ring
      _ ≤ L * L⁻¹ := mul_le_mul_of_nonneg_left hps hL.le
      _ = _ := mul_inv_cancel₀ hL.ne'
  have hD₂ : (∫⁻ ω, ENNReal.ofReal (D ω) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ≤ 2 := by
    have hle : (∫⁻ ω, ENNReal.ofReal (D ω) ^ (2 * q) ∂μ) ≤ 2 := by
      refine (lintegral_mono_ae ?_).trans hDmomt
      filter_upwards [hD] with ω hw
      apply ENNReal.rpow_le_rpow_of_exponent_le _ hqC
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hw
    calc
      _ ≤ (2 : ℝ≥0∞) ^ (1 / (2 * q)) := ENNReal.rpow_le_rpow hle (by positivity)
      _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
          (by simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one (show 1 ≤ 2 * q by linarith))
      _ = _ := ENNReal.rpow_one _
  exact hbound μ γ q hγ hq j i hij D X hDm hXm hD hX hD₂ hXmomt

end AZCondensed.Maximal
