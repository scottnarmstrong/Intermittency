module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import Mathlib.Tactic.FieldSimp

/-!
# Conditional Minkowski inequality

The triangle inequality for the conditional moments used at
`sections/08-weighted.tex:599–620`. For a weighted moment with density `S`,
apply it to the summands multiplied by `S ^ (1 / p)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω : Type*} {m g : MeasurableSpace Ω} {μ : @Measure Ω m}

private theorem tree_minkowski_cancel {p : ℝ} (hp : 1 < p) {A B : ℝ≥0∞}
    (hA : A ≠ ∞) (h : A ≤ B * A ^ (1 - 1 / p)) : A ^ (1 / p) ≤ B := by
  by_cases h0 : A = 0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have he : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one (by positivity) |>.mpr hp.le)
  have hc0 : A ^ (1 - 1 / p) ≠ 0 := by
    exact (ENNReal.rpow_pos (bot_lt_iff_ne_bot.mpr h0) hA).ne'
  have hcT : A ^ (1 - 1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg he hA
  apply (ENNReal.mul_le_mul_iff_left hc0 hcT).mp
  rwa [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) he,
    show 1 / p + (1 - 1 / p) = (1 : ℝ) by ring, ENNReal.rpow_one]

/-- Minkowski's inequality for conditional Lebesgue expectations. -/
theorem tree_condLExp_rpow_add_le_of_one_le [IsFiniteMeasure μ] (hg : g ≤ m) {p : ℝ} (hp : 1 ≤ p)
    {f k : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hk : AEMeasurable k μ) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ (f η + k η) ^ p | g] ω ^ (1 / p) ≤
      μ⁻[fun η ↦ f η ^ p | g] ω ^ (1 / p) + μ⁻[fun η ↦ k η ^ p | g] ω ^ (1 / p) := by
  rcases hp.eq_or_lt with rfl | hp
  · filter_upwards [condLExp_add_left (mΩ := g) k hf] with ω h
    simpa only [one_div_one, ENNReal.rpow_one, Pi.add_def] using h.le
  let F := fun η ↦ (f η + k η) ^ p
  let H := fun η ↦ (f η + k η) ^ (p - 1)
  let A := μ⁻[F | g]
  let B := μ⁻[fun η ↦ f η ^ p | g]
  let C := μ⁻[fun η ↦ k η ^ p | g]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hH : AEMeasurable H μ := (hf.add hk).pow_const _
  have hq := Real.HolderConjugate.conjExponent hp
  have hq₁ : (p - 1) * (p / (p - 1)) = p := by field_simp
  have hq₂ : 1 / (p / (p - 1)) = 1 - 1 / p := by field_simp
  have hHq : (fun η ↦ H η ^ (Real.conjExponent p)) = F := by
    funext η
    dsimp only [H, F, Real.conjExponent]
    rw [← ENNReal.rpow_mul, hq₁]
  have hF : F = fun η ↦ f η * H η + k η * H η := by
    funext η
    dsimp only [F, H]
    rw [← add_mul]
    simpa only [ENNReal.rpow_one, show 1 + (p - 1) = p by ring] using
      ENNReal.rpow_add_of_nonneg (x := f η + k η) 1 (p - 1) (by norm_num) hp1.le
  have hrough : A ≤ᵐ[μ] fun ω ↦ (2 : ℝ≥0∞) ^ p * (B ω + C ω) := by
    have H₀ := condLExp_mono (mΩ := g) (P := μ)
      (ae_of_all _ fun η ↦ ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (f η) (k η) hp0.le)
    have H₁ := condLExp_smul (mΩ := g) (fun η ↦ f η ^ p + k η ^ p)
      ((hf.pow_const p).add (hk.pow_const p)) ((2 : ℝ≥0∞) ^ p)
    have H₂ := condLExp_add_left (mΩ := g) (fun η ↦ k η ^ p) (hf.pow_const p)
    filter_upwards [H₀, H₁, H₂] with ω h₀ h₁ h₂
    exact h₀.trans_eq (h₁.trans (congrArg (((2 : ℝ≥0∞) ^ p) * ·) h₂))
  have hAB := wtCondLExp_holder hg hf hH hq
  have hAC := wtCondLExp_holder hg hk hH hq
  have hadd := condLExp_add_left (mΩ := g) (fun η ↦ k η * H η) (hf.mul hH)
  filter_upwards [hrough, hAB, hAC, hadd] with ω hr hb hc ha
  change A ω ^ (1 / p) ≤ B ω ^ (1 / p) + C ω ^ (1 / p)
  by_cases hB : B ω = ∞
  · rw [hB, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0), top_add]
    exact le_top
  by_cases hC : C ω = ∞
  · rw [hC, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0), add_top]
    exact le_top
  have hAt : A ω ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨hB, hC⟩)) hr
  apply tree_minkowski_cancel hp hAt
  have hE : A ω = μ⁻[fun η ↦ f η * H η | g] ω + μ⁻[fun η ↦ k η * H η | g] ω := by
    unfold A
    rw [hF]
    exact ha
  rw [hHq, show 1 / Real.conjExponent p = 1 - 1 / p from hq₂] at hb hc
  rw [add_mul]
  exact hE.le.trans (add_le_add hb hc)

/-- The order specialization of `tree_condLExp_rpow_add_le_of_one_le`. -/
theorem tree_condLExp_rpow_add_le [IsFiniteMeasure μ] (hg : g ≤ m) {p : ℝ} (hp : 1 < p)
    {f k : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hk : AEMeasurable k μ) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ (f η + k η) ^ p | g] ω ^ (1 / p) ≤
      μ⁻[fun η ↦ f η ^ p | g] ω ^ (1 / p) + μ⁻[fun η ↦ k η ^ p | g] ω ^ (1 / p) :=
  tree_condLExp_rpow_add_le_of_one_le hg hp.le hf hk

end AnomalousScaling.Weighted
