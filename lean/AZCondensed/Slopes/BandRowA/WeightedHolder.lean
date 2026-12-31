module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Integration

/-! Hölder with exponents (3,6,2) under the fine observation weight. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AZCondensed.Slopes

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem eLpNorm_withDensity_indep {Z : Ω → ℝ≥0∞} (hZ : Measurable Z)
    (hmean : (∫⁻ ω, Z ω ∂μ) = 1) {X : Ω → ℝ} (hX : Measurable X)
    (hind : IndepFun Z X μ) {q : ℝ≥0∞} (hq : q ≠ 0) (hq' : q ≠ ⊤) :
    eLpNorm X q (μ.withDensity Z) = eLpNorm X q μ := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ ‖x‖ₑ ^ q.toReal
  have hf : Measurable f := measurable_enorm.pow_const _
  have hx : Measurable (fun ω ↦ f (X ω)) := hf.comp hX
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq' hX.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq' hX.aestronglyMeasurable]
  change ((∫⁻ ω, f (X ω) ∂μ.withDensity Z) ^ (1 / q.toReal)) =
    (∫⁻ ω, f (X ω) ∂μ) ^ (1 / q.toReal)
  rw [lintegral_withDensity_eq_lintegral_mul μ hZ hx]
  have hi : (∫⁻ ω, (Z * fun ω ↦ f (X ω)) ω ∂μ) =
      (∫⁻ ω, Z ω ∂μ) * ∫⁻ ω, f (X ω) ∂μ :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hZ hx (hind.comp measurable_id hf)
  rw [hi, hmean, one_mul]

/-- The Hölder estimate in the proof of Proposition 8.4.
The independent factors use ordinary moments and the last factor uses its
second moment under the weight. -/
theorem lintegral_band_row_holder {Z : Ω → ℝ≥0∞} (hZ : Measurable Z)
    (hmean : (∫⁻ ω, Z ω ∂μ) = 1) {X Y T : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T)
    (hindX : IndepFun Z X μ) (hindY : IndepFun Z Y μ) :
    (∫⁻ ω, Z ω * ‖X ω * Y ω * T ω‖ₑ ∂μ) ≤
      eLpNorm X 3 μ * eLpNorm Y 6 μ * eLpNorm T 2 (μ.withDensity Z) := by
  let ν := μ.withDensity Z
  have hF : Measurable (fun ω ↦ X ω * Y ω * T ω) := (hX.mul hY).mul hT
  have hXY := (hX.mul hY).aestronglyMeasurable (μ := ν)
  have : ENNReal.HolderTriple 3 6 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have : ENNReal.HolderTriple 2 2 1 := inferInstance
  change _ ≤ eLpNorm X 3 μ * eLpNorm Y 6 μ * eLpNorm T 2 ν
  rw [← eLpNorm_withDensity_indep hZ hmean hX hindX (by norm_num : (3 : ℝ≥0∞) ≠ 0)
      (by norm_num),
    ← eLpNorm_withDensity_indep hZ hmean hY hindY (by norm_num : (6 : ℝ≥0∞) ≠ 0)
      (by norm_num)]
  calc
    _ = eLpNorm (fun ω ↦ X ω * Y ω * T ω) 1 ν := by
      rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable,
        lintegral_withDensity_eq_lintegral_mul μ hZ hF.enorm]
      rfl
    _ ≤ eLpNorm (fun ω ↦ X ω * Y ω) 2 ν * eLpNorm T 2 ν :=
      eLpNorm_smul_le_mul_eLpNorm hXY hT.aestronglyMeasurable
    _ ≤ _ := by
      gcongr
      exact eLpNorm_smul_le_mul_eLpNorm hX.aestronglyMeasurable hY.aestronglyMeasurable

end AZCondensed.Slopes
