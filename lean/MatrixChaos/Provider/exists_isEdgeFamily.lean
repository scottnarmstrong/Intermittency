module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
import Mathlib.Probability.Independence.Basic

/-! # Proof of `MatrixChaos.exists_isEdgeFamily`

Non-vacuity of Definition 2.7 (`sections/01-statements.tex:139`): the sample space is the product
over the finite edge set, with the product of the laws of `Y_{|E|}`, and `Ξ_E` is the coordinate
of the edge `E` (and `0` off the edge set). -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem exists_isEdgeFamily {m : ℕ} (T : RootedMetricTree m) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsEdgeFamily T P Ξ P₀ Y := by
  classical
  have := T.finite
  have := Fintype.ofFinite T.G.edgeSet
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hY (t : ℝ≥0) : AEMeasurable (Y t) P₀ := (Y t).aestronglyMeasurable.aemeasurable
  let μ (E : T.G.edgeSet) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
    P₀.map (Y (T.len E).toNNReal)
  have (E : T.G.edgeSet) : IsProbabilityMeasure (μ E) :=
    inferInstanceAs (IsProbabilityMeasure (P₀.map _))
  refine ⟨T.G.edgeSet → Matrix (Fin d) (Fin d) ℝ, inferInstance, Measure.pi μ,
    fun E ω => if h : E ∈ T.G.edgeSet then ω ⟨E, h⟩ else 0, inferInstance, ?_, fun E hE => ?_⟩
  · simp only [Subtype.coe_prop, dite_true, Subtype.coe_eta]
    exact iIndepFun_pi (X := fun _ M => M) fun _ => aemeasurable_id
  · simp only [dite_eq_left hE]
    exact ⟨(measurable_pi_apply _).aemeasurable, hY _,
      (measurePreserving_eval μ ⟨E, hE⟩).map_eq⟩

end MatrixChaos.Provider
