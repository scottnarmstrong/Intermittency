module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # From `L²` bounds on `Δ` to the expectation of `C (Δ^{1/2} + Δ + Δ²)` (`03-cubes.tex:46-47`)

On a probability space: `‖α E + β E²‖₂ ≤ α ‖E‖₂ + β ‖E‖₄²` for `E ≥ 0`, and
`𝔼[Δ^{1/2} + Δ + Δ²] ≤ η^{1/2} + η + η²` when `‖Δ‖₂ ≤ η`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `‖α E + β E²‖₂ ≤ α a + β b²` if `‖E‖₂ ≤ a`, `‖E‖₄ ≤ b`, `E ≥ 0`. -/
theorem liequi_L2_quad {E : Ω → ℝ} (hE : AEStronglyMeasurable E μ) (h0 : ∀ ω, 0 ≤ E ω) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : eLpNorm E 2 μ ≤ ENNReal.ofReal a)
    (hb : eLpNorm E 4 μ ≤ ENNReal.ofReal b) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    eLpNorm (fun ω ↦ α * E ω + β * E ω ^ 2) 2 μ ≤ ENNReal.ofReal (α * a + β * b ^ 2) := by
  have h1 : eLpNorm (fun ω ↦ α * E ω) 2 μ ≤ ENNReal.ofReal (α * a) := by
    have := eLpNorm_const_smul α E 2 μ
    change eLpNorm (α • E) 2 μ ≤ _
    rw [this, ENNReal.ofReal_mul hα, Real.enorm_eq_ofReal hα]
    exact mul_le_mul_right ha _
  have h2 : eLpNorm (fun ω ↦ β * E ω ^ 2) 2 μ ≤ ENNReal.ofReal (β * b ^ 2) := by
    have hq := eLpNorm_norm_rpow E hE (q := 2) (p := 2) two_pos
    have hE2 : (fun ω ↦ ‖E ω‖ ^ (2 : ℝ)) = fun ω ↦ E ω ^ 2 := by
      funext ω; rw [Real.norm_of_nonneg (h0 ω)]; exact Real.rpow_two _
    rw [hE2, show (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 by norm_num [ENNReal.ofReal_ofNat]] at hq
    have := eLpNorm_const_smul β (fun ω ↦ E ω ^ 2) 2 μ
    change eLpNorm (β • fun ω ↦ E ω ^ 2) 2 μ ≤ _
    rw [this, hq, ENNReal.ofReal_mul hβ, Real.enorm_eq_ofReal hβ]
    refine mul_le_mul_right ?_ _
    calc eLpNorm E 4 μ ^ (2 : ℝ) ≤ ENNReal.ofReal b ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hb (by norm_num)
      _ = ENNReal.ofReal (b ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hb0 (by norm_num)]; norm_cast
  refine (eLpNorm_add_le (p := 2) (f := fun ω ↦ α * E ω) (g := fun ω ↦ β * E ω ^ 2)
    (by norm_num)).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]

/-- `𝔼[Δ] ≤ η` and `𝔼[Δ²] ≤ η²` if `‖Δ‖₂ ≤ η`, on a probability space. -/
private theorem liequi_lintegral_le_of_L2 [IsProbabilityMeasure μ] {Δ : Ω → ℝ}
    (hΔm : AEStronglyMeasurable Δ μ) (hΔ0 : ∀ ω, 0 ≤ Δ ω)
    {η : ℝ} (hη : 0 ≤ η) (hL2 : eLpNorm Δ 2 μ ≤ ENNReal.ofReal η) :
    ∫⁻ ω, ENNReal.ofReal (Δ ω) ∂μ ≤ ENNReal.ofReal η ∧
      ∫⁻ ω, ENNReal.ofReal (Δ ω ^ 2) ∂μ ≤ ENNReal.ofReal (η ^ 2) := by
  have hen (ω : Ω) : ‖Δ ω‖ₑ = ENNReal.ofReal (Δ ω) := Real.enorm_of_nonneg (hΔ0 ω)
  refine ⟨?_, ?_⟩
  · have := (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := Δ) (p := 1) (q := 2)
      (by norm_num)).trans hL2
    rwa [eLpNorm_one_eq_lintegral_enorm, lintegral_congr hen] at this
  · have h2 := lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := μ) (f := Δ) (q := 2) two_pos
    have e := eLpNorm_eq_eLpNorm' (μ := μ) (f := Δ) (p := 2) (by norm_num) (by norm_num) hΔm
    rw [ENNReal.toReal_ofNat] at e
    rw [← e] at h2
    simp only [hen] at h2
    calc ∫⁻ ω, ENNReal.ofReal (Δ ω ^ 2) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (Δ ω) ^ (2 : ℝ) ∂μ := by
          refine lintegral_congr fun ω ↦ ?_
          rw [ENNReal.ofReal_pow (hΔ0 ω)]; norm_cast
      _ = eLpNorm Δ 2 μ ^ (2 : ℝ) := h2
      _ ≤ ENNReal.ofReal η ^ (2 : ℝ) := ENNReal.rpow_le_rpow hL2 (by norm_num)
      _ = ENNReal.ofReal (η ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hη (by norm_num)]; norm_cast

private theorem liequi_sqrt_le {t b : ℝ} (ht : 0 ≤ t) (hb : 0 < b) :
    Real.sqrt t ≤ 1 / (2 * b) * t + b / 2 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ t = a ^ 2 := ⟨Real.sqrt t, Real.sqrt_nonneg _,
    (Real.sq_sqrt ht).symm⟩
  rw [Real.sqrt_sq ha, ← sub_nonneg]
  have : 1 / (2 * b) * a ^ 2 + b / 2 - a = (a - b) ^ 2 / (2 * b) := by field_simp; ring
  rw [this]; positivity

/-- `𝔼[X] ≤ C (η^{1/2} + η + η²)` if `X ≤ C (Δ^{1/2} + Δ + Δ²)` and `‖Δ‖₂ ≤ η`. -/
theorem liequi_lintegral_le [IsProbabilityMeasure μ] {X Δ : Ω → ℝ} (hΔm : AEMeasurable Δ μ)
    (hΔ0 : ∀ ω, 0 ≤ Δ ω) {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ ω, X ω ≤ C * (Real.sqrt (Δ ω) + Δ ω + Δ ω ^ 2)) {η : ℝ} (hη : 0 < η)
    (hL2 : eLpNorm Δ 2 μ ≤ ENNReal.ofReal η) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ ENNReal.ofReal (C * (Real.sqrt η + η + η ^ 2)) := by
  obtain ⟨h1, h2⟩ := liequi_lintegral_le_of_L2 hΔm.aestronglyMeasurable hΔ0 hη.le hL2
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ η = b ^ 2 := ⟨Real.sqrt η, Real.sqrt_pos.2 hη,
    (Real.sq_sqrt hη.le).symm⟩
  rw [Real.sqrt_sq hb.le]
  have h3 : ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Δ ω)) ∂μ ≤ ENNReal.ofReal b := by
    have hpt (ω : Ω) : ENNReal.ofReal (Real.sqrt (Δ ω)) ≤
        ENNReal.ofReal (1 / (2 * b)) * ENNReal.ofReal (Δ ω) + ENNReal.ofReal (b / 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg (by positivity) (hΔ0 ω)) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (liequi_sqrt_le (hΔ0 ω) hb)
    calc ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Δ ω)) ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal (1 / (2 * b)) * ENNReal.ofReal (Δ ω) +
          ENNReal.ofReal (b / 2)) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (1 / (2 * b)) * ∫⁻ ω, ENNReal.ofReal (Δ ω) ∂μ +
          ENNReal.ofReal (b / 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp
      _ ≤ ENNReal.ofReal (1 / (2 * b)) * ENNReal.ofReal (b ^ 2) +
          ENNReal.ofReal (b / 2) := by gcongr
      _ = ENNReal.ofReal b := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1
          field_simp; ring
  have hm1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.sqrt (Δ ω))) μ :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable hΔm).ennreal_ofReal
  have hm2 : AEMeasurable (fun ω ↦ ENNReal.ofReal (Δ ω)) μ := hΔm.ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt (Δ ω)) + ENNReal.ofReal (Δ ω) +
          ENNReal.ofReal (Δ ω ^ 2)) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        have := hΔ0 ω
        rw [← ENNReal.ofReal_add (by positivity) (hΔ0 ω), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (hX ω)
    _ = ENNReal.ofReal C * (∫⁻ ω, ENNReal.ofReal (Real.sqrt (Δ ω)) ∂μ +
          ∫⁻ ω, ENNReal.ofReal (Δ ω) ∂μ + ∫⁻ ω, ENNReal.ofReal (Δ ω ^ 2) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have h4 := lintegral_add_left' (hm1.add hm2) (fun ω ↦ ENNReal.ofReal (Δ ω ^ 2)) (μ := μ)
        have h5 := lintegral_add_left' hm1 (fun ω ↦ ENNReal.ofReal (Δ ω)) (μ := μ)
        simp only [Pi.add_apply] at h4 h5
        rw [h4, h5]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal b + ENNReal.ofReal (b ^ 2) +
          ENNReal.ofReal ((b ^ 2) ^ 2)) := by gcongr
    _ = ENNReal.ofReal (C * (b + b ^ 2 + (b ^ 2) ^ 2)) := by
        rw [← ENNReal.ofReal_add hb.le (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_mul hC]

end LagrangianIntermittency
