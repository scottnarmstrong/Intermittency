module

public import MatrixChaos.Composition.Driver.Basic
import MatrixChaos.Composition.Moments.Steps
import MatrixChaos.Composition.Moments.Jets

/-! # The derivative of an increment at a random point

For an increment `f = V_{u'} - V_u` of a flow driver and a point `Y` known at time `u`, the derivative
`f'(Y)` has second moment of order `u' - u` (freezing `Y`, `sections/07-pf-composition.tex:3`; used for the
term `f'(Y)[ρ]` of the Stratonovich correction).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

universe u

variable {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The derivative of an increment at a random point.** -/
theorem IsFlowDriver.exists_lintegral_fderiv_sq_le (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {u u' : ℝ≥0}, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∀ {Y : Ω → EuclideanSpace ℝ (Fin d)}, Measurable[𝓕 u] Y →
      Measurable (fun ω => ‖fderiv ℝ (fun z => V u' ω z - V u ω z) (Y ω)‖ₑ) ∧
      ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) (Y ω)‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (A * ((u' - u : ℝ≥0) : ℝ)) := by
  obtain ⟨c, hc0, hc⟩ := h.exists_lintegral_jet_le 2
  refine ⟨c, hc0, fun {u u'} hu huu' hu' {Y} hY => ?_⟩
  have hw : ∀ y, ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) y‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ)) := fun y => by
    have := (hc 2 (Or.inl rfl) u u' hu huu' hu' y y).2.1
    simpa using this
  have hA : ∀ y, Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance]
      fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y := fun y =>
    (h.stronglyMeasurable_jets u u' (m := ⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance)
      (fun y => flowDriver_stronglyMeasurable_increment_iSup u u' y) y 0).1.measurable
  have hAc : ∀ ω, Continuous (fderiv ℝ (fun z => V u' ω z - V u ω z)) := fun ω =>
    (h.contDiff_increment u u' ω).continuous_fderiv (by norm_num)
  obtain ⟨hm, hb⟩ := h.enorm_field_bound hu huu' hu' hA hAc (m := 2)
    (w := fun _ => ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ))) hw hY
  refine ⟨hm, ?_⟩
  simpa using hb 1 measurable_const

end MatrixChaos
