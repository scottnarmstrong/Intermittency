module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import MatrixChaos.Frozen.Defs.brownianSL

/-! Proof of `IntermittentField.exists_iIndepFun_brownianSL`: take `Ω₁ = Fin r → Ω₀` with the
product measure and `Xl j ω = F_{t_j}(ω j)`; independence is `iIndepFun_pi`, the laws are those of
the coordinate maps. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem exists_iIndepFun_brownianSL {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {r : ℕ} (t : Fin r → ℝ≥0) :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (Xl : Fin r → Ω₁ → Mat d),
      IsProbabilityMeasure P₁ ∧ iIndepFun Xl P₁ ∧
        ∀ j, IdentDistrib (Xl j) (MatrixChaos.brownianSL hG₀ (t j)) P₁ P₀ := by
  have : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm : ∀ j : Fin r, AEMeasurable (MatrixChaos.brownianSL hG₀ (t j)) P₀ :=
    fun j ↦ (MatrixChaos.brownianSL hG₀ (t j)).aemeasurable
  refine ⟨Fin r → Ω₀, inferInstance, Measure.pi fun _ ↦ P₀,
    fun j ω ↦ MatrixChaos.brownianSL hG₀ (t j) (ω j), inferInstance,
    iIndepFun_pi (μ := fun _ : Fin r ↦ P₀) (X := fun j ↦ ⇑(MatrixChaos.brownianSL hG₀ (t j))) hm,
    fun j ↦ ⟨(hm j).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ j), hm j, ?_⟩⟩
  have hj := hm j
  show Measure.map (fun ω : Fin r → Ω₀ ↦ ⇑(MatrixChaos.brownianSL hG₀ (t j)) (ω j)) _ = _
  generalize ⇑(MatrixChaos.brownianSL hG₀ (t j)) = g at hj ⊢
  have h1 := (measurePreserving_eval (fun _ : Fin r ↦ P₀) j).map_eq
  calc Measure.map (fun ω : Fin r → Ω₀ ↦ g (ω j)) (Measure.pi fun _ ↦ P₀)
      = Measure.map g (Measure.map (fun ω : Fin r → Ω₀ ↦ ω j) (Measure.pi fun _ ↦ P₀)) :=
        (AEMeasurable.map_map_of_aemeasurable (h1.symm ▸ hj)
          (measurable_pi_apply j).aemeasurable).symm
    _ = Measure.map g P₀ := by rw [h1]

end

end IntermittentField.Provider
