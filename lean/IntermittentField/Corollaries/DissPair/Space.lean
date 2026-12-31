module

public import AnomalousScaling.Model.Core.Rotation
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # Two independent copies of the limit `F_t` on a product space -/

public section

open MeasureTheory ProbabilityTheory Homogenization MatrixChaos
open scoped NNReal

namespace IntermittentField

variable {d : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}

/-- A probability space with independent `X_0, X_1` of the laws of `F_{t₀}, F_{t₁}`. -/
theorem dpair_exists_indep (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (t : Fin 2 → ℝ≥0) :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
      (Xl : Fin 2 → Ω₁ → Matrix (Fin d) (Fin d) ℝ), iIndepFun Xl P₁ ∧
      ∀ j, IdentDistrib (Xl j) (brownianSL hG₀ (t j)) P₁ P₀ := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  refine ⟨Fin 2 → Ω₀, inferInstance, Measure.pi fun _ ↦ P₀, inferInstance,
    fun j ω ↦ brownianSL hG₀ (t j) (ω j), iIndepFun_pi (X := fun j ↦ brownianSL hG₀ (t j))
      fun j ↦ (brownianSL hG₀ (t j)).measurable.aemeasurable, fun j ↦ ?_⟩
  refine ⟨((brownianSL hG₀ (t j)).measurable.comp (measurable_pi_apply j)).aemeasurable,
    (brownianSL hG₀ (t j)).measurable.aemeasurable, ?_⟩
  have h1 : Measure.map (fun ω : Fin 2 → Ω₀ ↦ brownianSL hG₀ (t j) (ω j)) (Measure.pi fun _ ↦ P₀) =
      Measure.map (brownianSL hG₀ (t j)) (Measure.map (fun ω : Fin 2 → Ω₀ ↦ ω j)
        (Measure.pi fun _ ↦ P₀)) :=
    (Measure.map_map (brownianSL hG₀ (t j)).measurable (measurable_pi_apply j)).symm
  rw [h1, (measurePreserving_eval (fun _ : Fin 2 ↦ P₀) j).map_eq]

end IntermittentField
