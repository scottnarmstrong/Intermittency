module

public import IntermittentField.Frozen.Defs.designLaw
public import AnomalousScaling.Frozen.Defs.cellAvg
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Frozen.designAverage_eq_integral_designLaw
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Measurability and normalisation of the laws

`designLaw` is a probability measure; the tuples carry the Borel structure of the product topology.

`(A, ω) ↦ A · F_t(ω)` and `(A, ω, ω') ↦ (A¹ · F_t(ω), A² · F_t(ω'))` are almost everywhere measurable for the product
measures `π₀ ⊗ P₀` and `π₀ ⊗ P₀ ⊗ P₀`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d r : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Mat d}

theorem pglaw_designLaw_prob (M : ABKModel d) (D : Design d r) (s : ℤ) (hs : D.ambient + 2 ≤ s) :
    IsProbabilityMeasure (designLaw M D s hs) :=
  (designAverage_eq_integral_designLaw M D s hs 0).1

theorem pglaw_borel (d r : ℕ) : BorelSpace (Fin r → Mat d) := by
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  infer_instance

theorem pglaw_borel_two (d r : ℕ) : BorelSpace ((Fin r → Mat d) × (Fin r → Mat d)) := by
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have := pglaw_borel d r
  infer_instance

theorem pglaw_integrable_cs {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (h : BorelSpace E)
    (μ : Measure E) [IsFiniteMeasure μ] {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable f μ := by
  have := h
  exact hf.integrable_of_hasCompactSupport hfc

theorem pglaw_integrable_bcf {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (h : BorelSpace E)
    (μ : Measure E) [IsFiniteMeasure μ] (g : E →ᵇ ℝ) : Integrable g μ := by
  have := h
  exact g.integrable μ

theorem pglaw_aesm {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (h : BorelSpace E)
    (μ : Measure E) {g : E → ℝ} (hg : Continuous g) : AEStronglyMeasurable g μ := by
  have := h
  exact hg.aestronglyMeasurable

theorem pglaw_aem_one (hG : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (t : ℝ≥0)
    (π₀ : Measure (Fin r → Mat d)) [IsProbabilityMeasure π₀] :
    AEMeasurable (fun q : (Fin r → Mat d) × Ω₀ ↦ fun j ↦ q.1 j * MatrixChaos.brownianSL hG t q.2)
      (π₀.prod P₀) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  refine aemeasurable_pi_iff.2 fun j ↦ gndesc_aemeasurable_mul
    ((measurable_pi_apply j).comp measurable_fst).aemeasurable ?_
  exact (MatrixChaos.brownianSL hG t).aemeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd

theorem pglaw_aem_two (hG : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (t : ℝ≥0)
    (π₀ : Measure ((Fin r → Mat d) × (Fin r → Mat d))) [IsProbabilityMeasure π₀] :
    AEMeasurable (fun q : ((Fin r → Mat d) × (Fin r → Mat d)) × (Ω₀ × Ω₀) ↦
      ((fun j ↦ q.1.1 j * MatrixChaos.brownianSL hG t q.2.1),
        (fun j ↦ q.1.2 j * MatrixChaos.brownianSL hG t q.2.2))) (π₀.prod (P₀.prod P₀)) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  refine AEMeasurable.prodMk (aemeasurable_pi_iff.2 fun j ↦ gndesc_aemeasurable_mul
    ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)).aemeasurable ?_)
    (aemeasurable_pi_iff.2 fun j ↦ gndesc_aemeasurable_mul
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).aemeasurable ?_)
  · exact (MatrixChaos.brownianSL hG t).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
  · exact (MatrixChaos.brownianSL hG t).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)

end IntermittentField
