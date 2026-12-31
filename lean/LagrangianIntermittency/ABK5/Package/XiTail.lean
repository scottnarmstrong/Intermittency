module

public import AnomalousScaling.Exports.LagrangianP2

/-!
# The tail of `Ξ_i(z) = 3^{max(Y_i(τ_zω), Y_i(−τ_zω))}`

The tail bound (5.18) for `Y` transfers to `max (Y ∘ τ_z) (Y ∘ (−τ_z))` with the factor `2`, by the invariance
of the law of the cutoff sample under translations and under `ω ↦ −ω`. `01:529`, `07:112` (Proposition
4.5(a)).
-/

public section

open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff MeasureTheory Homogenization
open scoped ENNReal

namespace LagrangianIntermittency

/-- **The `Ξ` tail.** If `P[N ≤ Y] ≤ B` then `P[N ≤ max (Y ∘ τ_z) (Y ∘ (−τ_z))] ≤ 2B`, for the translation
`τ_z` and the reflection `−` of the cutoff sample. -/
theorem liabk5_Xi_tail {d : ℕ} (M : ABKModel d) (Y : CutoffSample d → ℕ) (hY : Measurable Y)
    (N : ℕ) (B : ℝ≥0∞) (h : (cutoffSampleLaw M).toMeasure {omega | N ≤ Y omega} ≤ B)
    (z : Vec d) :
    (cutoffSampleLaw M).toMeasure
        {omega | N ≤ max (Y (translateCutoffSample z omega))
          (Y (negateCutoffSample (translateCutoffSample z omega)))} ≤ 2 * B := by
  have hS : MeasurableSet {omega : CutoffSample d | N ≤ Y omega} :=
    measurableSet_le measurable_const hY
  have hT := measurable_translateCutoffSample (d := d) z
  have hNg := measurable_negateCutoffSample (d := d)
  have h1 : (cutoffSampleLaw M).toMeasure (translateCutoffSample z ⁻¹' {omega | N ≤ Y omega}) =
      (cutoffSampleLaw M).toMeasure {omega | N ≤ Y omega} := by
    rw [← Measure.map_apply hT hS, map_translateCutoffSample_cutoffSampleLaw]
  have h2 : (cutoffSampleLaw M).toMeasure
      ((fun omega => negateCutoffSample (translateCutoffSample z omega)) ⁻¹'
        {omega | N ≤ Y omega}) = (cutoffSampleLaw M).toMeasure {omega | N ≤ Y omega} := by
    have hmap : (cutoffSampleLaw M).toMeasure.map
        ((negateCutoffSample (d := d)) ∘ translateCutoffSample z) =
        (cutoffSampleLaw M).toMeasure := by
      rw [← Measure.map_map hNg hT, map_translateCutoffSample_cutoffSampleLaw,
        map_negateCutoffSample_cutoffSampleLaw]
    have := Measure.map_apply (hNg.comp hT) hS (μ := (cutoffSampleLaw M).toMeasure)
    rw [hmap] at this
    exact this.symm
  calc (cutoffSampleLaw M).toMeasure _ ≤ (cutoffSampleLaw M).toMeasure
        (translateCutoffSample z ⁻¹' {omega | N ≤ Y omega} ∪
          (fun omega => negateCutoffSample (translateCutoffSample z omega)) ⁻¹'
            {omega | N ≤ Y omega}) := by
        refine measure_mono ?_
        intro omega hω
        simp only [Set.mem_ofPred_eq, le_max_iff] at hω
        rcases hω with hω | hω
        · exact Or.inl hω
        · exact Or.inr hω
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ 2 * B := by rw [h1, h2, two_mul]; exact add_le_add h h

end LagrangianIntermittency
