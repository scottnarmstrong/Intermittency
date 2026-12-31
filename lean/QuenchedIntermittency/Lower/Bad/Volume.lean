module

public import QuenchedIntermittency.Lower.Bad.Path

/-! # The bad-volume tail with outer measures (`05-lower.tex:34–36`). -/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- The per-cell estimates control bad volume even for events for which only
an outer-measure bound is available. Cover each cell event by a measurable
hull of the same measure before applying the volume estimate. -/
theorem qilowB_bad_cell_volume_outer {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω)
    (ν : Measure (Vec d)) (L : ℤ) (Δ T : ℕ) {Ω₀ U : Set (Vec d)}
    (hfin : {z : Fin d → ℤ | latticePt L z ∈ Ω₀}.Finite)
    (hU : ∀ z, latticePt L z ∈ Ω₀ → cube (latticePt L z) L ⊆ U)
    (hU₀ : ν U ≠ 0) (hUtop : ν U ≠ ⊤)
    {good : ℤ → (Fin d → ℤ) → Set Ω}
    (hq : ∀ z, latticePt L z ∈ Ω₀ → μ (lowBadCellEvent L Δ T good z) ≤ 3 * (1 / 9) ^ T) :
    μ {ω | (1 / 3) ^ T * ν U < ν (lowBadRegion L Ω₀ (lowBadCellEvent L Δ T good) ω)} ≤ 3 * (1 / 3) ^ T := by
  let bad := lowBadCellEvent L Δ T good
  let cover (z : Fin d → ℤ) := toMeasurable μ (bad z)
  have ha₀ : (1 / 3 : ℝ≥0∞) ^ T ≠ 0 := by norm_num
  have haTop : (1 / 3 : ℝ≥0∞) ^ T ≠ ⊤ := by norm_num
  refine (measure_mono (t := {ω | (1 / 3) ^ T * ν U < ν (lowBadRegion L Ω₀ cover ω)}) ?_).trans
    ((qilowB_bad_region_volume μ ν L hfin hU hU₀ hUtop cover (fun _ ↦ measurableSet_toMeasurable _ _)
      (fun z hz ↦ (measure_toMeasurable (bad z)).trans_le (hq z hz)) ha₀ haTop).trans_eq ?_)
  · intro ω hω
    have H : lowBadRegion L Ω₀ bad ω ⊆ lowBadRegion L Ω₀ cover ω := by
      intro x hx
      simp only [lowBadRegion, Set.mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨z, hz, hbad, hx⟩ := hx
      exact ⟨z, hz, subset_toMeasurable μ (bad z) hbad, hx⟩
    exact hω.trans_le (measure_mono H)
  · have h9 : (1 / 3 : ℝ≥0∞) * (1 / 3) = 1 / 9 := by norm_num [div_eq_mul_inv, ← ENNReal.mul_inv]
    rw [← h9, mul_pow, ← mul_assoc, ENNReal.mul_div_cancel_right ha₀ haTop]

end QuenchedIntermittency
